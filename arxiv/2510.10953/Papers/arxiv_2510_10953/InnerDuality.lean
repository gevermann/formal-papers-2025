module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu, Xian Yu, and Yu-Li Huang, "Distributionally Robust Optimization for Chemotherapy
Scheduling under Asymmetric and Multi-Modal Uncertainty", arXiv:2510.10953 (2025),
https://arxiv.org/abs/2510.10953. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2510.10953/README.md. -/

public import Papers.arxiv_2510_10953.Formulation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import PaperLib.Optimization.Conic.Duality

/-!
# Inner Mode Strong Duality and Split Dual Reformulation (`arXiv:2510.10953`)

Dual representation of the inner mode worst-case cost $\Pi_l(t_g)$ (Theorem 1), the
split-moment dual reformulation used in Appendix A.3 (Eq. 14), strong duality under Isii's
moment-cone interiority condition, and a compact-support counterexample for Zhu, Yu, and Huang
(`arXiv:2510.10953`).

## Main declarations

- **Inner dual ($\Pi_l$, Theorem 1 & Eq. 14)**: `piDualExpr`, `piDualObj`, `IsPiDualFeasible`,
  `splitPiDualObj`, `IsSplitPiDualFeasible`, `isPiDualFeasible_iff_split`, `piDualObj_of_split`,
  `isPiDualFeasible_of_split`, `integral_newsvendorCost_le_piDualObj`,
  `innerModeCost_le_piDualObj`, `innerModeCost_le_splitPiDualObj`, `eqMomentCone`,
  `exists_piDual_eq_innerModeCost_of_interior`, `modeAmbiguitySet_Icc_empty_witness`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{thm: dual of Pi}`, `\label{eq:continuous ul ambiguity set}`,
  lines 398–434).
- Appendix A.1 & A.3 (`\label{pf:theorem 1}`, `\label{eq:dual1}`, lines 2864–2938).

## Formalization notes

Theorem 1 (line 398) invokes Proposition 2.1 of Natarajan–Sim–Uichanco (which applies to
$\Xi = [0, \infty)$) to claim strong duality over an arbitrary compact support $\Xi$. On a
bounded interval such as $\Xi = [0, 15]$ with $(m, \sigma, s) = (10, 10, 0)$, Assumption 1 holds
yet $U_l(\Xi) = \emptyset$ and the dual is unbounded below (`modeAmbiguitySet_Icc_empty_witness`).
Strong duality with dual attainment holds generally under Isii's moment-cone interiority condition
(`exists_piDual_eq_innerModeCost_of_interior`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2510_10953

/-! ### 1. Inner Mode Dual Representation (Theorem 1 and Appendix A.3 Split Dual) -/

section InnerModeDual

/-- Dual quadratic/piecewise-quadratic majorant in Theorem 1 (Eq. 7 / Eq. 9c). -/
def piDualExpr (m ξ γ ν κ ζ : ℝ) : ℝ :=
  γ + ν * ξ + κ * (ξ - m) ^ 2 + ζ * ((max (ξ - m) 0) ^ 2 - (max (m - ξ) 0) ^ 2)

lemma piDualExpr_def (m ξ γ ν κ ζ : ℝ) :
    piDualExpr m ξ γ ν κ ζ =
      γ + ν * ξ + κ * (ξ - m) ^ 2 + ζ * ((max (ξ - m) 0) ^ 2 - (max (m - ξ) 0) ^ 2) := rfl

@[simp, grind =] lemma piDualExpr_apply (m ξ γ ν κ ζ : ℝ) :
    piDualExpr m ξ γ ν κ ζ =
      γ + ν * ξ + κ * (ξ - m) ^ 2 + ζ * ((max (ξ - m) 0) ^ 2 - (max (m - ξ) 0) ^ 2) := rfl

/-- Dual objective $\gamma + \nu m + \kappa \sigma^2 + \zeta s \sigma^2$ in Theorem 1. -/
def piDualObj (m σ s γ ν κ ζ : ℝ) : ℝ :=
  γ + ν * m + κ * σ ^ 2 + ζ * (s * σ ^ 2)

lemma piDualObj_def (m σ s γ ν κ ζ : ℝ) :
    piDualObj m σ s γ ν κ ζ = γ + ν * m + κ * σ ^ 2 + ζ * (s * σ ^ 2) := rfl

@[simp, grind =] lemma piDualObj_apply (m σ s γ ν κ ζ : ℝ) :
    piDualObj m σ s γ ν κ ζ = γ + ν * m + κ * σ ^ 2 + ζ * (s * σ ^ 2) := rfl

/-- Dual feasibility predicate for $\Pi_l(t_g)$ on support $\Xi$ (Theorem 1). -/
def IsPiDualFeasible (Ξ : Set ℝ) (m b q t γ ν κ ζ : ℝ) : Prop :=
  ∀ ξ ∈ Ξ, newsvendorCost b q t ξ ≤ piDualExpr m ξ γ ν κ ζ

lemma isPiDualFeasible_def (Ξ : Set ℝ) (m b q t γ ν κ ζ : ℝ) :
    IsPiDualFeasible Ξ m b q t γ ν κ ζ =
      (∀ ξ ∈ Ξ, newsvendorCost b q t ξ ≤ piDualExpr m ξ γ ν κ ζ) := rfl

@[simp, grind =] lemma isPiDualFeasible_iff {Ξ : Set ℝ} {m b q t γ ν κ ζ : ℝ} :
    IsPiDualFeasible Ξ m b q t γ ν κ ζ ↔
      ∀ ξ ∈ Ξ, newsvendorCost b q t ξ ≤ piDualExpr m ξ γ ν κ ζ := .rfl

/-- Split-moment dual objective $\beta + w_1 y_1 + w_2 y_2$ from Appendix A.3 (Eq. 14). -/
noncomputable def splitPiDualObj (σ s β y₁ y₂ : ℝ) : ℝ :=
  β + w1Val σ s * y₁ + w2Val σ s * y₂

lemma splitPiDualObj_def (σ s β y₁ y₂ : ℝ) :
    splitPiDualObj σ s β y₁ y₂ = β + w1Val σ s * y₁ + w2Val σ s * y₂ := rfl

@[simp, grind =] lemma splitPiDualObj_apply (σ s β y₁ y₂ : ℝ) :
    splitPiDualObj σ s β y₁ y₂ = β + w1Val σ s * y₁ + w2Val σ s * y₂ := rfl

/-- Split-moment dual feasibility predicate on support $\Xi$ from Appendix A.3 (Eq. 14). -/
def IsSplitPiDualFeasible (Ξ : Set ℝ) (m b q t β α y₁ y₂ : ℝ) : Prop :=
  (∀ ξ ∈ Ξ, m ≤ ξ → newsvendorCost b q t ξ ≤ β + α * (ξ - m) + y₁ * (ξ - m) ^ 2) ∧
    (∀ ξ ∈ Ξ, ξ < m → newsvendorCost b q t ξ ≤ β + α * (ξ - m) + y₂ * (ξ - m) ^ 2)

lemma isSplitPiDualFeasible_def (Ξ : Set ℝ) (m b q t β α y₁ y₂ : ℝ) :
    IsSplitPiDualFeasible Ξ m b q t β α y₁ y₂ =
      ((∀ ξ ∈ Ξ, m ≤ ξ → newsvendorCost b q t ξ ≤ β + α * (ξ - m) + y₁ * (ξ - m) ^ 2) ∧
        (∀ ξ ∈ Ξ, ξ < m → newsvendorCost b q t ξ ≤ β + α * (ξ - m) + y₂ * (ξ - m) ^ 2)) := rfl

@[simp, grind =] lemma isSplitPiDualFeasible_iff {Ξ : Set ℝ} {m b q t β α y₁ y₂ : ℝ} :
    IsSplitPiDualFeasible Ξ m b q t β α y₁ y₂ ↔
      (∀ ξ ∈ Ξ, m ≤ ξ → newsvendorCost b q t ξ ≤ β + α * (ξ - m) + y₁ * (ξ - m) ^ 2) ∧
        (∀ ξ ∈ Ξ, ξ < m → newsvendorCost b q t ξ ≤ β + α * (ξ - m) + y₂ * (ξ - m) ^ 2) := .rfl

/-- Evaluation of `piDualExpr` above `m`. -/
theorem piDualExpr_of_ge {m ξ γ ν κ ζ : ℝ} (h : m ≤ ξ) :
    piDualExpr m ξ γ ν κ ζ = (γ + ν * m) + ν * (ξ - m) + (κ + ζ) * (ξ - m) ^ 2 := by
  rw [piDualExpr_def, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
  ring

/-- Evaluation of `piDualExpr` below `m`. -/
theorem piDualExpr_of_lt {m ξ γ ν κ ζ : ℝ} (h : ξ < m) :
    piDualExpr m ξ γ ν κ ζ = (γ + ν * m) + ν * (ξ - m) + (κ - ζ) * (ξ - m) ^ 2 := by
  rw [piDualExpr_def, max_eq_right (sub_nonpos.mpr h.le), max_eq_left (sub_nonneg.mpr h.le)]
  ring

/-- Algebraic equivalence between the Theorem 1 dual objective and the split dual objective. -/
theorem piDualObj_eq_split (m σ s γ ν κ ζ : ℝ) :
    piDualObj m σ s γ ν κ ζ = splitPiDualObj σ s (γ + ν * m) (κ + ζ) (κ - ζ) := by
  rw [piDualObj_def, splitPiDualObj_def, w1Val_def, w2Val_def]
  ring

/-- Bijective equivalence between `IsPiDualFeasible` and `IsSplitPiDualFeasible`. -/
theorem isPiDualFeasible_iff_split {Ξ : Set ℝ} {m b q t γ ν κ ζ : ℝ} :
    IsPiDualFeasible Ξ m b q t γ ν κ ζ ↔
      IsSplitPiDualFeasible Ξ m b q t (γ + ν * m) ν (κ + ζ) (κ - ζ) := by
  rw [isPiDualFeasible_iff, isSplitPiDualFeasible_iff]
  refine ⟨fun h ↦ ⟨fun ξ hξ hm ↦ ?_, fun ξ hξ hm ↦ ?_⟩, fun ⟨h1, h2⟩ ξ hξ ↦ ?_⟩
  · exact (h ξ hξ).trans_eq (piDualExpr_of_ge hm)
  · exact (h ξ hξ).trans_eq (piDualExpr_of_lt hm)
  · rcases le_or_gt m ξ with hm | hm
    · rw [piDualExpr_of_ge hm]; exact h1 ξ hξ hm
    · rw [piDualExpr_of_lt hm]; exact h2 ξ hξ hm

/-- Inverse parameter translation from split dual variables `(β, α, y₁, y₂)` to Theorem 1 dual
variables `(γ, ν, κ, ζ)`: `piDualObj` coincides with `splitPiDualObj`. -/
theorem piDualObj_of_split (m σ s β α y₁ y₂ : ℝ) :
    piDualObj m σ s (β - α * m) α ((y₁ + y₂) / 2) ((y₁ - y₂) / 2) =
      splitPiDualObj σ s β y₁ y₂ := by
  rw [piDualObj_eq_split]; congr 1 <;> ring

/-- Inverse feasibility translation from split dual variables `(β, α, y₁, y₂)` to Theorem 1 dual
variables `(γ, ν, κ, ζ)`. -/
theorem isPiDualFeasible_of_split {Ξ : Set ℝ} {m b q t β α y₁ y₂ : ℝ} :
    IsPiDualFeasible Ξ m b q t (β - α * m) α ((y₁ + y₂) / 2) ((y₁ - y₂) / 2) ↔
      IsSplitPiDualFeasible Ξ m b q t β α y₁ y₂ := by
  rw [isPiDualFeasible_iff_split, show β - α * m + α * m = β by ring,
    show (y₁ + y₂) / 2 + (y₁ - y₂) / 2 = y₁ by ring,
    show (y₁ + y₂) / 2 - (y₁ - y₂) / 2 = y₂ by ring]

/-- Pointwise weak duality for $\Pi_l(t_g)$: for any $\mu \in U_l(\Xi)$ and any dual-feasible
`(\gamma, \nu, \kappa, \zeta)`, the expected newsvendor cost is at most `piDualObj`. -/
theorem integral_newsvendorCost_le_piDualObj {Ξ : Set ℝ} {m σ s b q t γ ν κ ζ : ℝ}
    {μ : Measure ℝ} (hμ : μ ∈ modeAmbiguitySet Ξ m σ s)
    (hdual : IsPiDualFeasible Ξ m b q t γ ν κ ζ) :
    ∫ ξ, newsvendorCost b q t ξ ∂μ ≤ piDualObj m σ s γ ν κ ζ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hid_fun : Integrable (fun ξ : ℝ ↦ ξ) μ := hμ.2.2.1
  have hint_nv := integrable_newsvendorCost_of_mem_modeAmbiguitySet hμ b q t
  have hint_pos2 := integrable_posPart_sq_of_mem_modeAmbiguitySet hμ
  have hint_neg2 := integrable_negPart_sq_of_mem_modeAmbiguitySet hμ
  have hint_expr : Integrable (fun ξ ↦ piDualExpr m ξ γ ν κ ζ) μ :=
    (((integrable_const γ).add (hid_fun.const_mul ν)).add (hμ.2.2.2.1.const_mul κ)).add
      ((hint_pos2.sub hint_neg2).const_mul ζ)
  have hae : ∀ᵐ ξ ∂μ, newsvendorCost b q t ξ ≤ piDualExpr m ξ γ ν κ ζ :=
    (ae_iff.mpr hμ.2.1).mono fun ξ hξ ↦ hdual ξ hξ
  have h1 : Integrable (fun ξ ↦ γ + ν * ξ) μ := (integrable_const γ).add (hid_fun.const_mul ν)
  have hnu : Integrable (fun ξ ↦ ν * ξ) μ := hid_fun.const_mul ν
  have hk : Integrable (fun ξ ↦ κ * (ξ - m) ^ 2) μ := hμ.2.2.2.1.const_mul κ
  have h2 : Integrable (fun ξ ↦ γ + ν * ξ + κ * (ξ - m) ^ 2) μ := h1.add hk
  have h3 : Integrable (fun ξ ↦ ζ * ((max (ξ - m) 0) ^ 2 - (max (m - ξ) 0) ^ 2)) μ :=
    (hint_pos2.sub hint_neg2).const_mul ζ
  have hint_eq : ∫ ξ, piDualExpr m ξ γ ν κ ζ ∂μ = piDualObj m σ s γ ν κ ζ := by
    simp only [piDualExpr_def]
    rw [integral_add h2 h3, integral_add h1 hk, integral_add (integrable_const γ) hnu,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_sub hint_pos2 hint_neg2]
    change γ + ν * ∫ ξ, ξ ∂μ + κ * ∫ ξ, (ξ - m) ^ 2 ∂μ +
        ζ * (∫ ξ, (max (ξ - m) 0) ^ 2 ∂μ - ∫ ξ, (max (m - ξ) 0) ^ 2 ∂μ) =
      piDualObj m σ s γ ν κ ζ
    rw [hμ.2.2.2.2.1, hμ.2.2.2.2.2.1, hμ.2.2.2.2.2.2, piDualObj_def]
  exact (integral_mono_ae hint_nv hint_expr hae).trans_eq hint_eq

/-- Weak duality for `innerModeCost`: whenever $U_l(\Xi)$ is nonempty, `innerModeCost` is bounded
above by every dual-feasible `piDualObj`. -/
theorem innerModeCost_le_piDualObj {Ξ : Set ℝ} {m σ s b q t γ ν κ ζ : ℝ}
    (hU : (modeAmbiguitySet Ξ m σ s).Nonempty) (hdual : IsPiDualFeasible Ξ m b q t γ ν κ ζ) :
    innerModeCost Ξ m σ s b q t ≤ piDualObj m σ s γ ν κ ζ := by
  rw [innerModeCost_def]
  exact csSup_le (hU.image _) fun _ ⟨_, hμ, h_eq⟩ ↦
    h_eq ▸ integral_newsvendorCost_le_piDualObj hμ hdual

/-- Weak duality in split-moment form (Appendix A.3 Eq. 14). -/
theorem innerModeCost_le_splitPiDualObj {Ξ : Set ℝ} {m σ s b q t β α y₁ y₂ : ℝ}
    (hU : (modeAmbiguitySet Ξ m σ s).Nonempty)
    (hdual : IsSplitPiDualFeasible Ξ m b q t β α y₁ y₂) :
    innerModeCost Ξ m σ s b q t ≤ splitPiDualObj σ s β y₁ y₂ := by
  rw [← piDualObj_of_split m]
  exact innerModeCost_le_piDualObj hU (isPiDualFeasible_of_split.mpr hdual)

/-- Equality-constrained asymmetric moment cone over support $\Xi$: pairs `(mass, moments)`
attained by finite measures $\mu$ supported on $\Xi$ integrating $\xi$ and $(\xi - m)^2$. -/
def eqMomentCone (Ξ : Set ℝ) (m : ℝ) : Set (ℝ × (Fin 3 → ℝ)) :=
  {z | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Ξᶜ = 0 ∧ Integrable id μ ∧
    Integrable (fun ξ ↦ (ξ - m) ^ 2) μ ∧
    z.1 = μ.real Set.univ ∧
    z.2 0 = ∫ ξ, ξ ∂μ ∧
    z.2 1 = ∫ ξ, (ξ - m) ^ 2 ∂μ ∧
    z.2 2 = ∫ ξ, (max (ξ - m) 0) ^ 2 ∂μ - ∫ ξ, (max (m - ξ) 0) ^ 2 ∂μ}

lemma eqMomentCone_def (Ξ : Set ℝ) (m : ℝ) :
    eqMomentCone Ξ m =
      {z | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Ξᶜ = 0 ∧ Integrable id μ ∧
        Integrable (fun ξ ↦ (ξ - m) ^ 2) μ ∧
        z.1 = μ.real Set.univ ∧
        z.2 0 = ∫ ξ, ξ ∂μ ∧
        z.2 1 = ∫ ξ, (ξ - m) ^ 2 ∂μ ∧
        z.2 2 = ∫ ξ, (max (ξ - m) 0) ^ 2 ∂μ - ∫ ξ, (max (m - ξ) 0) ^ 2 ∂μ} := rfl

@[simp, grind =] lemma mem_eqMomentCone_iff {Ξ : Set ℝ} {m : ℝ} {z : ℝ × (Fin 3 → ℝ)} :
    z ∈ eqMomentCone Ξ m ↔
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Ξᶜ = 0 ∧ Integrable id μ ∧
        Integrable (fun ξ ↦ (ξ - m) ^ 2) μ ∧
        z.1 = μ.real Set.univ ∧
        z.2 0 = ∫ ξ, ξ ∂μ ∧
        z.2 1 = ∫ ξ, (ξ - m) ^ 2 ∂μ ∧
        z.2 2 = ∫ ξ, (max (ξ - m) 0) ^ 2 ∂μ - ∫ ξ, (max (m - ξ) 0) ^ 2 ∂μ := .rfl

private lemma isFiniteMeasure_ofReal_smul (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal t • μ) := by
  refine ⟨?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

private lemma integrable_posPart_sq_of_sq {μ : Measure ℝ} {m : ℝ}
    (hsq : Integrable (fun ξ ↦ (ξ - m) ^ 2) μ) :
    Integrable (fun ξ ↦ (max (ξ - m) 0) ^ 2) μ ∧
      Integrable (fun ξ ↦ (max (m - ξ) 0) ^ 2) μ := by
  have h1 : Integrable (fun ξ ↦ (max (ξ - m) 0) ^ 2) μ :=
    hsq.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rcases le_total m ξ with h | h
      · rw [max_eq_left (sub_nonneg.mpr h)]
      · rw [max_eq_right (sub_nonpos.mpr h)]; nlinarith [sq_nonneg (ξ - m)])
  have h2 : Integrable (fun ξ ↦ (max (m - ξ) 0) ^ 2) μ :=
    hsq.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rcases le_total ξ m with h | h
      · rw [max_eq_left (sub_nonneg.mpr h)]; ring_nf; rfl
      · rw [max_eq_right (sub_nonpos.mpr h)]; nlinarith [sq_nonneg (ξ - m)])
  exact ⟨h1, h2⟩

/-- **Theorem 1 (General Strong Moment Duality under Isii's Moment-Cone Interiority)**: for any
support set $\Xi \subseteq \mathbb{R}$, $0 \le b$, $0 \le q$, and $(1, (m, \sigma^2, s\sigma^2))$
lying in the interior of `eqMomentCone Ξ m`, strong duality holds with dual attainment:
there exist $(\gamma, \nu, \kappa, \zeta) \in \mathbb{R}^4$ feasible for the dual of $\Pi_l(t)$
whose dual objective equals `innerModeCost Ξ m σ s b q t`. -/
theorem exists_piDual_eq_innerModeCost_of_interior {Ξ : Set ℝ} {m σ s b q : ℝ}
    (hb : 0 ≤ b) (hq : 0 ≤ q) (t : ℝ)
    (hintCone : ((1 : ℝ), ![m, σ ^ 2, s * σ ^ 2]) ∈ interior (eqMomentCone Ξ m)) :
    ∃ γ ν κ ζ : ℝ, IsPiDualFeasible Ξ m b q t γ ν κ ζ ∧
      piDualObj m σ s γ ν κ ζ = innerModeCost Ξ m σ s b q t := by
  have hmem0 : ((1 : ℝ), ![m, σ ^ 2, s * σ ^ 2]) ∈ eqMomentCone Ξ m :=
    interior_subset hintCone
  obtain ⟨μ₀, hfin₀, hsupp₀, hid₀, hsq₀, hmass₀, hm₀, hvar₀, hsemi₀⟩ := hmem0
  have hprob₀ : IsProbabilityMeasure μ₀ := ⟨by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ Set.univ), ← measureReal_def,
      ← hmass₀, ENNReal.ofReal_one]⟩
  have hμ₀_mem : μ₀ ∈ modeAmbiguitySet Ξ m σ s :=
    ⟨hprob₀, hsupp₀, hid₀, hsq₀, hm₀.symm, hvar₀.symm, hsemi₀.symm⟩
  have hU_ne : (modeAmbiguitySet Ξ m σ s).Nonempty := ⟨μ₀, hμ₀_mem⟩
  have hbdd : BddAbove ((fun μ : Measure ℝ ↦ ∫ ξ, newsvendorCost b q t ξ ∂μ) ''
      modeAmbiguitySet Ξ m σ s) := bddAbove_innerModeCost m σ s hb hq t
  let pStar : ℝ := innerModeCost Ξ m σ s b q t
  let cVec : Fin 3 → ℝ := ![m, σ ^ 2, s * σ ^ 2]
  let H := WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ))
  let pack (a : ℝ) (u : Fin 3 → ℝ) (d : ℝ) : H :=
    WithLp.toLp 2 (a, WithLp.toLp 2 (WithLp.toLp 2 u, d))
  have hinner (α₀ : ℝ) (ψ₀ : EuclideanSpace ℝ (Fin 3)) (δ₀ a : ℝ) (u : Fin 3 → ℝ) (d : ℝ) :
      inner ℝ (pack α₀ ψ₀ δ₀) (pack a u d) = α₀ * a + (∑ i : Fin 3, ψ₀ i * u i) + δ₀ * d := by
    have hsub : inner ℝ (WithLp.toLp 2 (ψ₀, δ₀)) (WithLp.toLp 2 (WithLp.toLp 2 u, d)) =
        (∑ i : Fin 3, ψ₀ i * u i) + δ₀ * d := by
      rw [WithLp.prod_inner_apply]
      simp [PiLp.inner_apply, mul_comm]
    rw [WithLp.prod_inner_apply, hsub]
    simp [pack, mul_comm]
    ring
  let Valid (μ : Measure ℝ) : Prop :=
    IsFiniteMeasure μ ∧ μ Ξᶜ = 0 ∧ Integrable id μ ∧ Integrable (fun ξ ↦ (ξ - m) ^ 2) μ
  let momVec (μ : Measure ℝ) : Fin 3 → ℝ :=
    ![∫ ξ, ξ ∂μ, ∫ ξ, (ξ - m) ^ 2 ∂μ,
      ∫ ξ, (max (ξ - m) 0) ^ 2 ∂μ - ∫ ξ, (max (m - ξ) 0) ^ 2 ∂μ]
  let W : Set H :=
    {z | ∃ (μ : Measure ℝ) (ε : ℝ), Valid μ ∧ 0 < ε ∧
      z = pack (μ.real Set.univ - 1) (fun i ↦ momVec μ i - cVec i)
        (pStar - ∫ ξ, newsvendorCost b q t ξ ∂μ + ε)}
  have hW_ne : W.Nonempty :=
    ⟨_, μ₀, 1, ⟨hfin₀, hsupp₀, hid₀, hsq₀⟩, zero_lt_one, rfl⟩
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨μ₁, ε₁, hV₁, hε₁, rfl⟩ _ ⟨μ₂, ε₂, hV₂, hε₂, rfl⟩ u v hu hv huv
    rcases hV₁ with ⟨hfin₁, hsupp₁, hid₁, hsq₁⟩
    rcases hV₂ with ⟨hfin₂, hsupp₂, hid₂, hsq₂⟩
    let μ : Measure ℝ := ENNReal.ofReal u • μ₁ + ENNReal.ofReal v • μ₂
    have hfinU := isFiniteMeasure_ofReal_smul μ₁ u
    have hfinV := isFiniteMeasure_ofReal_smul μ₂ v
    have hV : Valid μ := ⟨inferInstance, by simp [μ, hsupp₁, hsupp₂],
      (hid₁.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hid₂.smul_measure ENNReal.ofReal_ne_top),
      (hsq₁.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hsq₂.smul_measure ENNReal.ofReal_ne_top)⟩
    have hε : 0 < u * ε₁ + v * ε₂ := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · rw [zero_add] at huv; subst huv; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hu' hε₁) (mul_nonneg hv hε₂.le)
    obtain ⟨hp1, hn1⟩ := integrable_posPart_sq_of_sq hsq₁
    obtain ⟨hp2, hn2⟩ := integrable_posPart_sq_of_sq hsq₂
    have hnv1 := integrable_newsvendorCost hid₁ b q t
    have hnv2 := integrable_newsvendorCost hid₂ b q t
    refine ⟨μ, u * ε₁ + v * ε₂, hV, hε, ?_⟩
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ((WithLp.equiv 2 _).injective (Prod.ext
      ((WithLp.equiv 2 _).injective (funext fun i ↦ ?_)) ?_))
    · change u * (μ₁.real Set.univ - 1) + v * (μ₂.real Set.univ - 1) = μ.real Set.univ - 1
      dsimp [μ]
      rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
        measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
        ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv]
      linarith
    · change u * (momVec μ₁ i - cVec i) + v * (momVec μ₂ i - cVec i) = momVec μ i - cVec i
      have hsub_add : ∀ a b₁ b₂ : ℝ, u * (b₁ - a) + v * (b₂ - a) = (u * b₁ + v * b₂) - a :=
        fun a b₁ b₂ ↦ by linear_combination -a * huv
      rw [hsub_add]; congr 1
      fin_cases i
      · dsimp [momVec, μ]
        have hid₁' : Integrable (fun ξ : ℝ ↦ ξ) μ₁ := hid₁
        have hid₂' : Integrable (fun ξ : ℝ ↦ ξ) μ₂ := hid₂
        rw [integral_add_measure (hid₁'.smul_measure ENNReal.ofReal_ne_top)
            (hid₂'.smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
          ENNReal.toReal_ofReal hv, smul_eq_mul, smul_eq_mul]
      · dsimp [momVec, μ]
        rw [integral_add_measure (hsq₁.smul_measure ENNReal.ofReal_ne_top)
            (hsq₂.smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
          ENNReal.toReal_ofReal hv, smul_eq_mul, smul_eq_mul]
      · dsimp [momVec, μ]
        rw [integral_add_measure (hp1.smul_measure ENNReal.ofReal_ne_top)
            (hp2.smul_measure ENNReal.ofReal_ne_top),
          integral_add_measure (hn1.smul_measure ENNReal.ofReal_ne_top)
            (hn2.smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure, integral_smul_measure,
          integral_smul_measure, ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
    · have hnv1' : Integrable (fun ξ ↦ newsvendorCost b q t ξ) μ₁ := hnv1
      have hnv2' : Integrable (fun ξ ↦ newsvendorCost b q t ξ) μ₂ := hnv2
      have hnv_add : ∫ ξ, newsvendorCost b q t ξ ∂μ =
          u * ∫ ξ, newsvendorCost b q t ξ ∂μ₁ + v * ∫ ξ, newsvendorCost b q t ξ ∂μ₂ := by
        dsimp only [μ]
        rw [integral_add_measure (hnv1'.smul_measure (c := ENNReal.ofReal u) ENNReal.ofReal_ne_top)
            (hnv2'.smul_measure (c := ENNReal.ofReal v) ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
          ENNReal.toReal_ofReal hv, smul_eq_mul, smul_eq_mul]
      change u * (pStar - ∫ ξ, newsvendorCost b q t ξ ∂μ₁ + ε₁) +
            v * (pStar - ∫ ξ, newsvendorCost b q t ξ ∂μ₂ + ε₂) =
          pStar - ∫ ξ, newsvendorCost b q t ξ ∂μ + (u * ε₁ + v * ε₂)
      rw [hnv_add]
      linear_combination pStar * huv
  have h0_not_mem : (0 : H) ∉ W := by
    rintro ⟨μ, ε, ⟨hfin, hsupp, hid, hsq⟩, hε, heq⟩
    have h1 : μ.real Set.univ - 1 = 0 := congrArg (fun z : H ↦ z.fst) heq.symm
    have h2 : ∀ i, momVec μ i - cVec i = 0 := fun i ↦
      congrFun (congrArg (fun z : H ↦ (z.snd.fst : Fin 3 → ℝ)) heq.symm) i
    have h3 : pStar - ∫ ξ, newsvendorCost b q t ξ ∂μ + ε = 0 :=
      congrArg (fun z : H ↦ z.snd.snd) heq.symm
    have hprob : IsProbabilityMeasure μ := ⟨by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def,
        sub_eq_zero.mp h1, ENNReal.ofReal_one]⟩
    have hmem : μ ∈ modeAmbiguitySet Ξ m σ s :=
      ⟨hprob, hsupp, hid, hsq, by simpa [momVec, cVec] using sub_eq_zero.mp (h2 0),
        by simpa [momVec, cVec] using sub_eq_zero.mp (h2 1),
        by simpa [momVec, cVec] using sub_eq_zero.mp (h2 2)⟩
    have hle : ∫ ξ, newsvendorCost b q t ξ ∂μ ≤ pStar :=
      le_csSup hbdd ⟨μ, hmem, rfl⟩
    linarith
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let α₀ : ℝ := v.fst
  let ψ₀ : EuclideanSpace ℝ (Fin 3) := v.snd.fst
  let δ₀ : ℝ := v.snd.snd
  have hv_eq : v = pack α₀ ψ₀ δ₀ := (WithLp.equiv 2 _).injective
    (Prod.ext rfl ((WithLp.equiv 2 _).injective (Prod.ext rfl rfl)))
  have hsep {μ : Measure ℝ} (hV : Valid μ) {ε : ℝ} (hε : 0 < ε) :
      0 ≤ α₀ * (μ.real Set.univ - 1) + (∑ i : Fin 3, ψ₀ i * (momVec μ i - cVec i)) +
        δ₀ * (pStar - ∫ ξ, newsvendorCost b q t ξ ∂μ + ε) := by
    have hle := hvW _ ⟨μ, ε, hV, hε, rfl⟩
    rw [hv_eq, hinner] at hle
    exact hle
  have hV₀ : Valid μ₀ := ⟨hfin₀, hsupp₀, hid₀, hsq₀⟩
  have hδ_nonneg : 0 ≤ δ₀ := by
    by_contra hδ; push Not at hδ
    let A : ℝ := α₀ * (μ₀.real Set.univ - 1) + (∑ i : Fin 3, ψ₀ i * (momVec μ₀ i - cVec i)) +
      δ₀ * (pStar - ∫ ξ, newsvendorCost b q t ξ ∂μ₀)
    let ε : ℝ := (|A| + 1) / (-δ₀)
    have hε : 0 < ε := div_pos (by positivity) (neg_pos.mpr hδ)
    have hle := hsep hV₀ hε
    have hcancel : δ₀ * ε = -(|A| + 1) := by
      have hne : δ₀ ≠ 0 := hδ.ne
      dsimp [ε]; field_simp
    have hsplit : α₀ * (μ₀.real Set.univ - 1) + (∑ i : Fin 3, ψ₀ i * (momVec μ₀ i - cVec i)) +
        δ₀ * (pStar - ∫ ξ, newsvendorCost b q t ξ ∂μ₀ + ε) = A + δ₀ * ε := by
      dsimp [A]; ring
    linarith [le_abs_self A]
  have hδ_pos : 0 < δ₀ := by
    refine lt_of_le_of_ne hδ_nonneg fun h0 ↦ ?_
    have hδ0 : δ₀ = 0 := h0.symm
    have hcone_nonneg : ∀ z ∈ eqMomentCone Ξ m,
        0 ≤ α₀ * (z.1 - 1) + ∑ i : Fin 3, ψ₀ i * (z.2 i - cVec i) := by
      rintro ⟨a, u⟩ ⟨μ, hfin, hsupp, hid, hsq, rfl, hu0, hu1, hu2⟩
      have hV : Valid μ := ⟨hfin, hsupp, hid, hsq⟩
      have hle := hsep hV zero_lt_one
      have hu_eq : u = momVec μ := funext fun i ↦ by
        fin_cases i <;> [exact hu0; exact hu1; exact hu2]
      simpa [hu_eq, hδ0] using hle
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hintCone)
    let nrm : ℝ := |α₀| + ∑ i : Fin 3, |ψ₀ i| + 1
    have hnrm_pos : 0 < nrm := by
      have hs : 0 ≤ ∑ i : Fin 3, |ψ₀ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp [nrm]; linarith [abs_nonneg α₀]
    let η : ℝ := r / (2 * nrm)
    have hη_pos : 0 < η := div_pos hr_pos (by positivity)
    let z : ℝ × (Fin 3 → ℝ) := (1 - η * α₀, fun i ↦ cVec i - η * ψ₀ i)
    have hz_ball : z ∈ Metric.ball ((1 : ℝ), cVec) r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, show (1 - η * α₀) - 1 = -(η * α₀) by ring, abs_neg, abs_mul,
          abs_of_pos hη_pos]
        dsimp [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        have hle_nrm : |α₀| ≤ nrm := by
          have hs : 0 ≤ ∑ i : Fin 3, |ψ₀ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          dsimp [nrm]; linarith
        nlinarith
      · rw [dist_pi_lt_iff hr_pos]
        intro i
        rw [Real.dist_eq, show (cVec i - η * ψ₀ i) - cVec i = -(η * ψ₀ i) by ring, abs_neg,
          abs_mul, abs_of_pos hη_pos]
        dsimp [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        have hle_nrm : |ψ₀ i| ≤ nrm := by
          have hs : |ψ₀ i| ≤ ∑ j : Fin 3, |ψ₀ j| :=
            Finset.single_le_sum (f := fun j ↦ |ψ₀ j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
          dsimp [nrm]; linarith [abs_nonneg α₀]
        nlinarith
    have hz_cone : z ∈ eqMomentCone Ξ m := hr_ball hz_ball
    have hzn := hcone_nonneg z hz_cone
    have hneg_sq : α₀ * (z.1 - 1) + ∑ i : Fin 3, ψ₀ i * (z.2 i - cVec i) =
        -(η * (α₀ ^ 2 + ∑ i : Fin 3, (ψ₀ i) ^ 2)) := by
      dsimp [z]
      simp only [sub_sub_cancel_left, mul_neg, Finset.sum_neg_distrib]
      have hterm : ∀ i : Fin 3, ψ₀ i * (η * ψ₀ i) = η * (ψ₀ i) ^ 2 := fun i ↦ by ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    rw [hneg_sq] at hzn
    have hsum_sq_nn : 0 ≤ α₀ ^ 2 + ∑ i : Fin 3, (ψ₀ i) ^ 2 := by
      exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hzero_sq : α₀ ^ 2 + ∑ i : Fin 3, (ψ₀ i) ^ 2 = 0 := by nlinarith
    have hα_zero : α₀ = 0 := by
      have : α₀ ^ 2 ≤ 0 := by
        have hsum_ψ : 0 ≤ ∑ i : Fin 3, (ψ₀ i) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    have hψ_zero : ψ₀ = 0 := by
      ext i
      have hsi : (ψ₀ i) ^ 2 ≤ ∑ j : Fin 3, (ψ₀ j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ (ψ₀ j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have : (ψ₀ i) ^ 2 ≤ 0 := by linarith [sq_nonneg α₀]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    apply hv0; rw [hv_eq]
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext hα_zero ((WithLp.equiv 2 _).injective (Prod.ext hψ_zero hδ0))
  let γ : ℝ := pStar - δ₀⁻¹ * (∑ i : Fin 3, ψ₀ i * cVec i)
  let ν : ℝ := δ₀⁻¹ * ψ₀ 0
  let κ : ℝ := δ₀⁻¹ * ψ₀ 1
  let ζ : ℝ := δ₀⁻¹ * ψ₀ 2
  have hfeas : IsPiDualFeasible Ξ m b q t γ ν κ ζ := by
    intro ξ hξ
    have hVξ : Valid (Measure.dirac ξ) :=
      ⟨inferInstance,
        by rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξ)],
        integrable_dirac (by simp), integrable_dirac (by simp)⟩
    have hineq : ∀ ε : ℝ, 0 < ε →
        newsvendorCost b q t ξ ≤ piDualExpr m ξ γ ν κ ζ + ε := by
      intro ε hε
      have hle := mul_nonneg (inv_nonneg.mpr hδ_pos.le) (hsep hVξ hε)
      have hdirac1 : (Measure.dirac ξ).real Set.univ = 1 := by simp [Measure.real]
      have hdirac_mom : momVec (Measure.dirac ξ) =
          ![ξ, (ξ - m) ^ 2, (max (ξ - m) 0) ^ 2 - (max (m - ξ) 0) ^ 2] := by
        ext i; fin_cases i <;> simp [momVec, integral_dirac]
      rw [hdirac1, hdirac_mom] at hle
      simp only [sub_self, mul_zero, zero_add, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hle
      have hrew : δ₀⁻¹ * (ψ₀ 0 * (ξ - cVec 0) + ψ₀ 1 * ((ξ - m) ^ 2 - cVec 1) +
            ψ₀ 2 * (((max (ξ - m) 0) ^ 2 - (max (m - ξ) 0) ^ 2) - cVec 2) +
            δ₀ * (pStar - newsvendorCost b q t ξ + ε)) =
          piDualExpr m ξ γ ν κ ζ - newsvendorCost b q t ξ + ε := by
        have hne : δ₀ ≠ 0 := hδ_pos.ne'
        dsimp [γ, ν, κ, ζ, piDualExpr]
        rw [Fin.sum_univ_three]
        field_simp
        ring
      have hint_nv_dirac : ∫ x, newsvendorCost b q t x ∂(Measure.dirac ξ) =
          newsvendorCost b q t ξ := integral_dirac _ _
      rw [hint_nv_dirac] at hle
      rw [hrew] at hle
      linarith
    have hle := le_of_forall_pos_le_add (a := newsvendorCost b q t ξ - piDualExpr m ξ γ ν κ ζ)
      (b := 0) fun ε hε ↦ by linarith [hineq ε hε]
    linarith
  have hobj_eq : piDualObj m σ s γ ν κ ζ = pStar := by
    have hne : δ₀ ≠ 0 := hδ_pos.ne'
    have hc0 : cVec 0 = m := rfl
    have hc1 : cVec 1 = σ ^ 2 := rfl
    have hc2 : cVec 2 = s * σ ^ 2 := rfl
    dsimp only [piDualObj, γ, ν, κ, ζ]
    rw [Fin.sum_univ_three, hc0, hc1, hc2]
    field_simp
    ring
  exact ⟨γ, ν, κ, ζ, hfeas, hobj_eq⟩

/-- **Counterexample to Theorem 1 on general compact supports**: the parameters
`(m, σ, s) = (10, 10, 0)` satisfy Assumption 1 (`IsAsymmetricMomentFeasible 10 10 0`), yet on
the compact interval `Ξ = [0, 15]` (with `t = 5, b = 20, q = 30`), Popoviciu/Bhatia–Davis
variance bounds force `modeAmbiguitySet (Icc 0 15) 10 10 0 = ∅` while the Theorem 1 dual
objective is unbounded below. -/
theorem modeAmbiguitySet_Icc_empty_witness :
    IsAsymmetricMomentFeasible 10 10 0 ∧
      modeAmbiguitySet (Set.Icc (0 : ℝ) 15) 10 10 0 = ∅ ∧
      ∀ M : ℝ, ∃ γ ν κ ζ : ℝ,
        IsPiDualFeasible (Set.Icc (0 : ℝ) 15) 10 20 30 5 γ ν κ ζ ∧
          piDualObj 10 10 0 γ ν κ ζ < M := by
  refine ⟨by rw [isAsymmetricMomentFeasible_iff]; norm_num, ?_, ?_⟩
  · ext μ
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hμ
    have : IsProbabilityMeasure μ := hμ.1
    have hsupp : ∀ᵐ ξ ∂μ, ξ ∈ Set.Icc (0 : ℝ) 15 := (ae_iff.mpr hμ.2.1).mono fun _ h ↦ h
    have hsq_le : ∀ ξ ∈ Set.Icc (0 : ℝ) 15, (ξ - 10) ^ 2 ≤ 100 - 5 * ξ := fun ξ ⟨h0, h15⟩ ↦ by
      nlinarith
    have hid_fun : Integrable (fun ξ : ℝ ↦ ξ) μ := hμ.2.2.1
    have hint_rhs : Integrable (fun ξ : ℝ ↦ 100 - 5 * ξ) μ :=
      (integrable_const 100).sub (hid_fun.const_mul 5)
    have hle := integral_mono_ae hμ.2.2.2.1 hint_rhs (hsupp.mono hsq_le)
    rw [integral_sub (integrable_const 100) (hid_fun.const_mul 5), integral_const,
      probReal_univ, one_smul, integral_const_mul, hμ.2.2.2.2.1, hμ.2.2.2.2.2.1] at hle
    norm_num at hle
  · intro M
    let c : ℝ := max 0 ((300 - M) / 50) + 1
    have hc_pos : 0 < c := by positivity
    refine ⟨300 + 100 * c, -5 * c, -c, 0, fun ξ ⟨h0, h15⟩ ↦ ?_, ?_⟩
    · have hnv : newsvendorCost 20 30 5 ξ ≤ 300 := by
        rw [newsvendorCost_apply]
        rcases le_total ξ 5 with hle5 | hge5
        · rw [max_eq_right (sub_nonpos.mpr hle5), max_eq_left (sub_nonneg.mpr hle5)]
          linarith
        · rw [max_eq_left (sub_nonneg.mpr hge5), max_eq_right (sub_nonpos.mpr hge5)]
          linarith
      have hquad : piDualExpr 10 ξ (300 + 100 * c) (-5 * c) (-c) 0 =
          300 + c * (ξ * (15 - ξ)) := by
        rw [piDualExpr_apply]; ring
      rw [hquad]
      have hprod : 0 ≤ ξ * (15 - ξ) := mul_nonneg h0 (sub_nonneg.mpr h15)
      nlinarith [mul_nonneg hc_pos.le hprod]
    · have hobj : piDualObj 10 10 0 (300 + 100 * c) (-5 * c) (-c) 0 = 300 - 50 * c := by
        rw [piDualObj_apply]; ring
      rw [hobj]
      have hc_ge : (300 - M) / 50 + 1 ≤ c := by
        dsimp [c]; linarith [le_max_right (0 : ℝ) ((300 - M) / 50)]
      linarith

end InnerModeDual

end Papers.arxiv_2510_10953
