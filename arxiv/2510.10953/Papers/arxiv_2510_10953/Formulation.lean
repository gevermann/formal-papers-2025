module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu, Xian Yu, and Yu-Li Huang, "Distributionally Robust Optimization for Chemotherapy
Scheduling under Asymmetric and Multi-Modal Uncertainty", arXiv:2510.10953 (2025),
https://arxiv.org/abs/2510.10953. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2510.10953/README.md. -/

public import Papers.arxiv_2510_10953.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Multimodal Ambiguity Sets, Minimax Decomposition, and Scheduling Model (`arXiv:2510.10953`)

Total-variation mode probability ambiguity set ($\Delta_g$), multimodal ambiguity set ($\Theta_g$),
inner and group worst-case costs ($\Pi_l, \Omega_g$), minimax decomposition, mixed-integer
scheduling constraints, overall MMA-DRO objective, and Mayo Clinic Table 1 non-vacuity check for
Zhu, Yu, and Huang (`arXiv:2510.10953`).

## Main declarations

- **Mode probability variation set ($\Delta_g$)**: `modeVariationSet`, `convex_modeVariationSet`,
  `isCompact_modeVariationSet`, `modeVariationSet_rho_zero_eq_singleton`,
  `nonempty_modeVariationSet_of_binary`.
- **Multimodal ambiguity set ($\Theta_g$) & worst-case costs ($\Pi_l$, $\Omega_g$)**:
  `multimodalAmbiguitySet`, `innerModeCost`, `groupWorstCaseCost`, `bddAbove_innerModeCost`,
  `innerModeCost_le_max_mul`, `innerModeCost_ge_newsvendorCost_mean`, `convexOn_innerModeCost`,
  `groupWorstCaseCost_eq_sSup_multimodalAmbiguitySet`.
- **Scheduling constraints & MMA-DRO objective**: `boolIndicator`, `IsFeasibleSchedule`,
  `IsFeasibleRealSchedule`, `isFeasibleSchedule_iff_real`,
  `exists_bool_of_isFeasibleRealSchedule`, `mmaDroObjective`,
  `mmaDroObjective_eq_sum_sSup_multimodalAmbiguitySet`, `mayoClinic_table1_feasible`.

## Source correspondence

Corresponds to `main.tex`:
- Table 1 (`\label{tab:duration-stats}`, lines 220–237): `mayoMean`, `mayoStd`, `mayoSemivar`,
  `mayoProportion`, `mayoClinic_table1_feasible`.
- Section 2 (`\label{eq:MMA-DRO}`, `\label{eq:MMA-DRO objective}`,
  `\label{eq:sum to one}`–`\label{eq:t range}`, `\label{eq:ambiguity set}`,
  `\label{eq:variation distance}`, `\label{eq:two stage problem objective}`,
  `\label{eq:pl known inner}`, lines 317–437): `IsFeasibleSchedule`, `mmaDroObjective`,
  `multimodalAmbiguitySet`, `modeVariationSet`, `innerModeCost`, `groupWorstCaseCost`,
  `groupWorstCaseCost_eq_sSup_multimodalAmbiguitySet`.

## Formalization notes

None. Note that in Appendix A.2 (line 2900), forming $p_l = x_{lg} \hat{p}_l /
\sum_k x_{kg} \hat{p}_k$ when $y_g = 1$ implicitly assumes $\sum_k x_{kg} \hat{p}_k > 0$
(satisfied when $\hat{p}_k > 0$ as in Table 1); `nonempty_modeVariationSet_of_binary` covers both
$\sum_k x_{kg} \hat{p}_k > 0$ and $= 0$.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_10953

private lemma sq_integral_le_integral_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ξ ↦ (f ξ) ^ 2) μ) :
    (∫ ξ, f ξ ∂μ) ^ 2 ≤ ∫ ξ, (f ξ) ^ 2 ∂μ := by
  let c : ℝ := ∫ ξ, f ξ ∂μ
  have hnn : 0 ≤ ∫ ξ, (f ξ - c) ^ 2 ∂μ := integral_nonneg fun ξ ↦ sq_nonneg (f ξ - c)
  have hlin : Integrable (fun ξ ↦ 2 * c * f ξ - c ^ 2) μ :=
    (hf.const_mul (2 * c)).sub (integrable_const (c ^ 2))
  rw [show (fun ξ ↦ (f ξ - c) ^ 2) = fun ξ ↦ (f ξ) ^ 2 - (2 * c * f ξ - c ^ 2) by ext ξ; ring,
    integral_sub hf2 hlin, integral_sub (hf.const_mul (2 * c)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  change 0 ≤ ∫ ξ, (f ξ) ^ 2 ∂μ - (2 * c * c - c ^ 2) at hnn
  nlinarith


/-! ### 4. Decision-Dependent Mode Probability Variation Set ($\Delta_g$) -/

section ModeVariationSet

/-- Decision-dependent total-variation mode probability ambiguity set $\Delta_g(\hat{p}, x, y)$. -/
def modeVariationSet {L : ℕ} (pHat x : Fin L → ℝ) (y ρ : ℝ) : Set (Fin L → ℝ) :=
  {p | (∀ l, 0 ≤ p l) ∧ (∀ l, p l ≤ x l) ∧ ∑ l, p l = y ∧
    ∑ l, |p l * (∑ k, x k * pHat k) - x l * pHat l| ≤ ρ * (∑ k, x k * pHat k)}

lemma modeVariationSet_def {L : ℕ} (pHat x : Fin L → ℝ) (y ρ : ℝ) :
    modeVariationSet pHat x y ρ =
      {p | (∀ l, 0 ≤ p l) ∧ (∀ l, p l ≤ x l) ∧ ∑ l, p l = y ∧
        ∑ l, |p l * (∑ k, x k * pHat k) - x l * pHat l| ≤ ρ * (∑ k, x k * pHat k)} := rfl

@[simp, grind =] lemma mem_modeVariationSet_iff {L : ℕ} {pHat x : Fin L → ℝ} {y ρ : ℝ}
    {p : Fin L → ℝ} :
    p ∈ modeVariationSet pHat x y ρ ↔
      (∀ l, 0 ≤ p l) ∧ (∀ l, p l ≤ x l) ∧ ∑ l, p l = y ∧
        ∑ l, |p l * (∑ k, x k * pHat k) - x l * pHat l| ≤ ρ * (∑ k, x k * pHat k) := .rfl

/-- `modeVariationSet pHat x y ρ` is convex in `ℝ^L`. -/
theorem convex_modeVariationSet {L : ℕ} (pHat x : Fin L → ℝ) (y ρ : ℝ) :
    Convex ℝ (modeVariationSet pHat x y ρ) := by
  intro p ⟨hp0, hpx, hpy, hpv⟩ q ⟨hq0, hqx, hqy, hqv⟩ a b ha hb hab
  let S : ℝ := ∑ k, x k * pHat k
  refine ⟨fun l ↦ add_nonneg (mul_nonneg ha (hp0 l)) (mul_nonneg hb (hq0 l)), fun l ↦ ?_, ?_, ?_⟩
  · exact (add_le_add (mul_le_mul_of_nonneg_left (hpx l) ha)
      (mul_le_mul_of_nonneg_left (hqx l) hb)).trans_eq (by linear_combination x l * hab)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hpy, hqy]
    linear_combination y * hab
  · calc ∑ l, |(a • p + b • q) l * S - x l * pHat l|
        ≤ ∑ l, (a * |p l * S - x l * pHat l| + b * |q l * S - x l * pHat l|) :=
          Finset.sum_le_sum fun l _ ↦ by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [show (a * p l + b * q l) * S - x l * pHat l =
              a * (p l * S - x l * pHat l) + b * (q l * S - x l * pHat l) by
                linear_combination (x l * pHat l) * hab]
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha,
              abs_of_nonneg hb])
      _ = a * (∑ l, |p l * S - x l * pHat l|) + b * (∑ l, |q l * S - x l * pHat l|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ρ * S := (add_le_add (mul_le_mul_of_nonneg_left hpv ha)
        (mul_le_mul_of_nonneg_left hqv hb)).trans_eq (by linear_combination (ρ * S) * hab)

/-- `modeVariationSet pHat x y ρ` is compact in `Fin L → ℝ`. -/
theorem isCompact_modeVariationSet {L : ℕ} (pHat x : Fin L → ℝ) (y ρ : ℝ) :
    IsCompact (modeVariationSet pHat x y ρ) := by
  refine (isCompact_univ_pi fun l : Fin L ↦ isCompact_Icc (a := 0) (b := x l)).of_isClosed_subset
    ?_ (fun p hp l _ ↦ ⟨hp.1 l, hp.2.1 l⟩)
  have hc1 : IsClosed (⋂ l : Fin L, {p : Fin L → ℝ | 0 ≤ p l}) :=
    isClosed_iInter fun l ↦ isClosed_le continuous_const (continuous_apply l)
  have hc2 : IsClosed (⋂ l : Fin L, {p : Fin L → ℝ | p l ≤ x l}) :=
    isClosed_iInter fun l ↦ isClosed_le (continuous_apply l) continuous_const
  have hc3 : IsClosed {p : Fin L → ℝ | ∑ l, p l = y} := isClosed_eq (by fun_prop) continuous_const
  have hc4 : IsClosed {p : Fin L → ℝ |
      ∑ l, |p l * (∑ k, x k * pHat k) - x l * pHat l| ≤ ρ * (∑ k, x k * pHat k)} :=
    isClosed_le (by fun_prop) continuous_const
  convert ((hc1.inter hc2).inter hc3).inter hc4 using 1
  ext p; simp [and_assoc]

/-- For an inactive group (`y = 0`, `x = 0`), `modeVariationSet pHat 0 0 ρ = {0}`. -/
theorem modeVariationSet_eq_singleton_zero {L : ℕ} (pHat : Fin L → ℝ) (ρ : ℝ) :
    modeVariationSet pHat 0 0 ρ = {0} := by
  ext p
  exact ⟨fun ⟨hp0, hpx, _, _⟩ ↦ funext fun l ↦ le_antisymm (hpx l) (hp0 l),
    fun h ↦ by subst h; simp⟩

private lemma nominalGroupProb_mem_modeVariationSet {L : ℕ} {pHat x : Fin L → ℝ} {ρ : ℝ}
    (hpHat : ∀ l, 0 ≤ pHat l) (hρ : 0 ≤ ρ) (hx : ∀ l, x l = 0 ∨ x l = 1)
    (hS : 0 < ∑ k, x k * pHat k) :
    (fun l ↦ x l * pHat l / ∑ k, x k * pHat k) ∈ modeVariationSet pHat x 1 ρ := by
  let S : ℝ := ∑ k, x k * pHat k
  have hS_pos : 0 < S := hS
  have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ by rcases hx k with hk | hk <;> simp [hk]
  rw [mem_modeVariationSet_iff]
  refine ⟨fun l ↦ div_nonneg (mul_nonneg (hx_nn l) (hpHat l)) hS_pos.le, fun l ↦ ?_,
    by rw [← Finset.sum_div]; exact div_self hS_pos.ne', ?_⟩
  · rcases hx l with hl0 | hl1
    · simp [hl0]
    · rw [hl1, one_mul, div_le_one hS_pos, show pHat l = x l * pHat l by rw [hl1, one_mul]]
      exact Finset.single_le_sum (fun k _ ↦ mul_nonneg (hx_nn k) (hpHat k)) (Finset.mem_univ l)
  · change ∑ l, |(x l * pHat l / S) * S - x l * pHat l| ≤ ρ * S
    have hzero : ∀ l : Fin L, |(x l * pHat l / S) * S - x l * pHat l| = 0 := fun l ↦ by
      rw [div_mul_cancel₀ _ hS_pos.ne', sub_self, abs_zero]
    simp only [hzero, Finset.sum_const_zero]
    exact mul_nonneg hρ hS_pos.le

/-- At radius `ρ = 0` with `y = 1` and `∑ k, x k * pHat k > 0`, `modeVariationSet` collapses to
the conditional nominal distribution singleton. -/
theorem modeVariationSet_rho_zero_eq_singleton {L : ℕ} {pHat x : Fin L → ℝ}
    (hpHat : ∀ l, 0 ≤ pHat l) (hx : ∀ l, x l = 0 ∨ x l = 1) (hS : 0 < ∑ k, x k * pHat k) :
    modeVariationSet pHat x 1 0 = {fun l ↦ x l * pHat l / ∑ k, x k * pHat k} := by
  let S : ℝ := ∑ k, x k * pHat k
  have hS_pos : 0 < S := hS
  ext p
  refine ⟨fun ⟨_, _, _, hv⟩ ↦ ?_, fun hp ↦ ?_⟩
  · rw [zero_mul] at hv
    ext l
    have hle : |p l * S - x l * pHat l| ≤ ∑ k, |p k * S - x k * pHat k| :=
      Finset.single_le_sum (f := fun k ↦ |p k * S - x k * pHat k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
    have h0 := abs_eq_zero.mp (le_antisymm (hle.trans hv) (abs_nonneg _))
    exact (eq_div_iff hS_pos.ne').mpr (by linarith)
  · rw [Set.mem_singleton_iff] at hp; subst hp
    exact nominalGroupProb_mem_modeVariationSet hpHat le_rfl hx hS

/-- Nonemptiness of `modeVariationSet pHat x y ρ` for binary group decisions `(y = 0 ∧ x = 0)` or
`(y = 1 ∧ ∃ l, x l = 1)` whenever `pHat ≥ 0` and `ρ ≥ 0` (both `∑ x * pHat > 0` and `= 0`). -/
theorem nonempty_modeVariationSet_of_binary {L : ℕ} {pHat x : Fin L → ℝ} {y ρ : ℝ}
    (hpHat : ∀ l, 0 ≤ pHat l) (hρ : 0 ≤ ρ) (hx : ∀ l, x l = 0 ∨ x l = 1)
    (hxy : (y = 0 ∧ ∀ l, x l = 0) ∨ (y = 1 ∧ ∃ l, x l = 1)) :
    (modeVariationSet pHat x y ρ).Nonempty := by
  classical
  have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ by rcases hx k with hk | hk <;> simp [hk]
  rcases hxy with ⟨rfl, hx0⟩ | ⟨rfl, l₀, hl₀⟩
  · exact ⟨0, by rw [mem_modeVariationSet_iff]; simp [hx0]⟩
  · let S : ℝ := ∑ k, x k * pHat k
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hx_nn k) (hpHat k) : 0 ≤ S)
      with hS0 | hS_pos
    · refine ⟨fun l ↦ if l = l₀ then 1 else 0, ?_⟩
      have hS_zero : S = 0 := hS0.symm
      have hterm0 : ∀ l : Fin L, x l * pHat l = 0 := fun l ↦
        le_antisymm ((Finset.single_le_sum (fun k _ ↦ mul_nonneg (hx_nn k) (hpHat k))
          (Finset.mem_univ l)).trans hS_zero.le) (mul_nonneg (hx_nn l) (hpHat l))
      rw [mem_modeVariationSet_iff]
      refine ⟨fun l ↦ by split_ifs <;> norm_num,
        fun l ↦ by split_ifs with hll <;> [exact hll ▸ hl₀.ge; exact hx_nn l], by simp, ?_⟩
      change ∑ l, |(if l = l₀ then (1 : ℝ) else 0) * S - x l * pHat l| ≤ ρ * S
      simp only [hS_zero, hterm0, mul_zero, sub_zero, abs_zero, Finset.sum_const_zero, le_rfl]
    · exact ⟨_, nominalGroupProb_mem_modeVariationSet hpHat hρ hx hS_pos⟩

end ModeVariationSet

/-! ### 5. Multimodal Ambiguity Set ($\Theta_g$), Costs ($\Pi_l$, $\Omega_g$), and Bounds -/

section MultimodalAmbiguityAndCosts

/-- Two-layer multimodal ambiguity set $\Theta_g(x, y)$ (Eq. 2). -/
def multimodalAmbiguitySet {L : ℕ} (Ξ : Set ℝ) (m σ s pHat x : Fin L → ℝ) (y ρ : ℝ) :
    Set (Measure ℝ) :=
  {P | ∃ p ∈ modeVariationSet pHat x y ρ,
    ∃ μ : Fin L → Measure ℝ, (∀ l, μ l ∈ modeAmbiguitySet Ξ (m l) (σ l) (s l)) ∧
      P = ∑ l, ENNReal.ofReal (p l) • μ l}

lemma multimodalAmbiguitySet_def {L : ℕ} (Ξ : Set ℝ) (m σ s pHat x : Fin L → ℝ) (y ρ : ℝ) :
    multimodalAmbiguitySet Ξ m σ s pHat x y ρ =
      {P | ∃ p ∈ modeVariationSet pHat x y ρ,
        ∃ μ : Fin L → Measure ℝ, (∀ l, μ l ∈ modeAmbiguitySet Ξ (m l) (σ l) (s l)) ∧
          P = ∑ l, ENNReal.ofReal (p l) • μ l} := rfl

@[simp, grind =] lemma mem_multimodalAmbiguitySet_iff {L : ℕ} {Ξ : Set ℝ}
    {m σ s pHat x : Fin L → ℝ} {y ρ : ℝ} {P : Measure ℝ} :
    P ∈ multimodalAmbiguitySet Ξ m σ s pHat x y ρ ↔
      ∃ p ∈ modeVariationSet pHat x y ρ,
        ∃ μ : Fin L → Measure ℝ, (∀ l, μ l ∈ modeAmbiguitySet Ξ (m l) (σ l) (s l)) ∧
          P = ∑ l, ENNReal.ofReal (p l) • μ l := .rfl

/-- Inner mode worst-case expected newsvendor cost $\Pi_l(t)$ (Eq. 6). -/
noncomputable def innerModeCost (Ξ : Set ℝ) (m σ s b q t : ℝ) : ℝ :=
  sSup ((fun μ : Measure ℝ ↦ ∫ ξ, newsvendorCost b q t ξ ∂μ) '' modeAmbiguitySet Ξ m σ s)

lemma innerModeCost_def (Ξ : Set ℝ) (m σ s b q t : ℝ) :
    innerModeCost Ξ m σ s b q t =
      sSup ((fun μ : Measure ℝ ↦ ∫ ξ, newsvendorCost b q t ξ ∂μ) '' modeAmbiguitySet Ξ m σ s) :=
  rfl

@[simp, grind =] lemma innerModeCost_apply (Ξ : Set ℝ) (m σ s b q t : ℝ) :
    innerModeCost Ξ m σ s b q t =
      sSup ((fun μ : Measure ℝ ↦ ∫ ξ, newsvendorCost b q t ξ ∂μ) '' modeAmbiguitySet Ξ m σ s) :=
  rfl

/-- Group-level worst-case expected cost
$\Omega_g(t) = \sup_{p \in \Delta_g} \sum_l p_l \Pi_l(t)$. -/
noncomputable def groupWorstCaseCost {L : ℕ} (Ξ : Set ℝ) (m σ s pHat x : Fin L → ℝ)
    (y ρ b q t : ℝ) : ℝ :=
  sSup ((fun p : Fin L → ℝ ↦ ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q t) ''
    modeVariationSet pHat x y ρ)

lemma groupWorstCaseCost_def {L : ℕ} (Ξ : Set ℝ) (m σ s pHat x : Fin L → ℝ) (y ρ b q t : ℝ) :
    groupWorstCaseCost Ξ m σ s pHat x y ρ b q t =
      sSup ((fun p : Fin L → ℝ ↦ ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q t) ''
        modeVariationSet pHat x y ρ) := rfl

@[simp, grind =] lemma groupWorstCaseCost_apply {L : ℕ} (Ξ : Set ℝ) (m σ s pHat x : Fin L → ℝ)
    (y ρ b q t : ℝ) :
    groupWorstCaseCost Ξ m σ s pHat x y ρ b q t =
      sSup ((fun p : Fin L → ℝ ↦ ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q t) ''
        modeVariationSet pHat x y ρ) := rfl

/-- Pointwise expectation bound $\int \mathrm{newsvendorCost} \, d\mu \le \max(b, q) (|\sigma| +
|m - t|)$ for $\mu \in U_l$. -/
theorem integral_newsvendorCost_le_max_mul_abs {Ξ : Set ℝ} {m σ s b q : ℝ} (hb : 0 ≤ b)
    (hq : 0 ≤ q) (t : ℝ) {μ : Measure ℝ} (hμ : μ ∈ modeAmbiguitySet Ξ m σ s) :
    ∫ ξ, newsvendorCost b q t ξ ∂μ ≤ max b q * (|σ| + |m - t|) := by
  have : IsProbabilityMeasure μ := hμ.1
  have hint_nv := integrable_newsvendorCost_of_mem_modeAmbiguitySet hμ b q t
  have hint_abs : Integrable (fun ξ ↦ |ξ - m|) μ := (hμ.2.2.1.sub (integrable_const m)).abs
  have habs_le : ∫ ξ, |ξ - m| ∂μ ≤ |σ| := by
    refine le_of_sq_le_sq ?_ (abs_nonneg σ)
    rw [sq_abs, ← hμ.2.2.2.2.2.1]
    simpa [sq_abs] using sq_integral_le_integral_sq hint_abs
      (by simpa [sq_abs] using hμ.2.2.2.1 : Integrable (fun ξ ↦ |ξ - m| ^ 2) μ)
  have hmax_nn : 0 ≤ max b q := by
    have hbq : 0 ≤ b + q := add_nonneg hb hq
    rcases le_total b q with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
  calc ∫ ξ, newsvendorCost b q t ξ ∂μ
      ≤ ∫ ξ, max b q * (|ξ - m| + |m - t|) ∂μ :=
        integral_mono hint_nv ((hint_abs.add (integrable_const |m - t|)).const_mul (max b q))
          fun ξ ↦ (newsvendorCost_le_max_mul_abs b q t ξ).trans
            (mul_le_mul_of_nonneg_left (by
              rw [show ξ - t = (ξ - m) + (m - t) by ring]; exact abs_add_le _ _) hmax_nn)
    _ = max b q * (∫ ξ, |ξ - m| ∂μ + |m - t|) := by
      rw [integral_const_mul, integral_add hint_abs (integrable_const _), integral_const,
        probReal_univ, one_smul]
    _ ≤ max b q * (|σ| + |m - t|) := mul_le_mul_of_nonneg_left (add_le_add habs_le le_rfl) hmax_nn

/-- Boundedness above of the expectation image defining `innerModeCost`. -/
theorem bddAbove_innerModeCost {Ξ : Set ℝ} (m σ s : ℝ) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (t : ℝ) :
    BddAbove ((fun μ : Measure ℝ ↦ ∫ ξ, newsvendorCost b q t ξ ∂μ) '' modeAmbiguitySet Ξ m σ s) :=
  ⟨max b q * (|σ| + |m - t|), fun _ ⟨_, hμ, h_eq⟩ ↦
    h_eq ▸ integral_newsvendorCost_le_max_mul_abs hb hq t hμ⟩

/-- Cauchy–Schwarz upper bound $\Pi_l(t) \le \max(b, q) (\sigma + |m - t|)$ for
$b, q, \sigma \ge 0$. -/
theorem innerModeCost_le_max_mul {Ξ : Set ℝ} {m σ s b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hσ : 0 ≤ σ) (t : ℝ) : innerModeCost Ξ m σ s b q t ≤ max b q * (σ + |m - t|) := by
  rw [innerModeCost_def]
  rcases (modeAmbiguitySet Ξ m σ s).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]
    exact mul_nonneg (hb.trans (le_max_left b q)) (add_nonneg hσ (abs_nonneg _))
  · refine csSup_le (hne.image _) fun _ ⟨_, hμ, h_eq⟩ ↦ h_eq ▸ ?_
    simpa [abs_of_nonneg hσ] using integral_newsvendorCost_le_max_mul_abs hb hq t hμ

/-- Jensen lower bound $\mathrm{newsvendorCost}(b, q, t, m) \le \Pi_l(t)$ when
$U_l \neq \emptyset$. -/
theorem innerModeCost_ge_newsvendorCost_mean {Ξ : Set ℝ} {m σ s b q : ℝ} (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hU : (modeAmbiguitySet Ξ m σ s).Nonempty) (t : ℝ) :
    newsvendorCost b q t m ≤ innerModeCost Ξ m σ s b q t := by
  obtain ⟨μ, hμ⟩ := hU
  have : IsProbabilityMeasure μ := hμ.1
  have hid_fun : Integrable (fun ξ : ℝ ↦ ξ) μ := hμ.2.2.1
  have hint_nv := integrable_newsvendorCost_of_mem_modeAmbiguitySet hμ b q t
  have hmean_le : newsvendorCost b q t m ≤ ∫ ξ, newsvendorCost b q t ξ ∂μ := by
    rw [newsvendorCost_eq_max (add_nonneg hb hq)]
    refine max_le ?_ ?_
    · calc q * (m - t) = ∫ ξ, q * (ξ - t) ∂μ := by
            rw [integral_const_mul, integral_sub hid_fun (integrable_const t), integral_const,
              probReal_univ, one_smul, hμ.2.2.2.2.1]
        _ ≤ ∫ ξ, newsvendorCost b q t ξ ∂μ :=
          integral_mono ((hid_fun.sub (integrable_const t)).const_mul q) hint_nv fun ξ ↦ by
            rw [newsvendorCost_eq_max (add_nonneg hb hq)]; exact le_max_left _ _
    · calc b * (t - m) = ∫ ξ, b * (t - ξ) ∂μ := by
            rw [integral_const_mul, integral_sub (integrable_const t) hid_fun, integral_const,
              probReal_univ, one_smul, hμ.2.2.2.2.1]
        _ ≤ ∫ ξ, newsvendorCost b q t ξ ∂μ :=
          integral_mono (((integrable_const t).sub hid_fun).const_mul b) hint_nv fun ξ ↦ by
            rw [newsvendorCost_eq_max (add_nonneg hb hq)]; exact le_max_right _ _
  exact hmean_le.trans (le_csSup (bddAbove_innerModeCost m σ s hb hq t)
    (Set.mem_image_of_mem _ hμ))

/-- `innerModeCost Ξ m σ s b q` is convex in `t` when `0 ≤ b`, `0 ≤ q`, and `U_l` is nonempty. -/
theorem convexOn_innerModeCost {Ξ : Set ℝ} {m σ s b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hU : (modeAmbiguitySet Ξ m σ s).Nonempty) :
    ConvexOn ℝ Set.univ (innerModeCost Ξ m σ s b q) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, innerModeCost_apply]
  refine csSup_le (hU.image _) fun _ ⟨μ, hμ, h_eq⟩ ↦ h_eq ▸ ?_
  have hint1 := integrable_newsvendorCost_of_mem_modeAmbiguitySet hμ b q t₁
  have hint2 := integrable_newsvendorCost_of_mem_modeAmbiguitySet hμ b q t₂
  calc ∫ ξ, newsvendorCost b q (u * t₁ + v * t₂) ξ ∂μ
      ≤ ∫ ξ, (u * newsvendorCost b q t₁ ξ + v * newsvendorCost b q t₂ ξ) ∂μ :=
        integral_mono (integrable_newsvendorCost_of_mem_modeAmbiguitySet hμ b q (u * t₁ + v * t₂))
          ((hint1.const_mul u).add (hint2.const_mul v)) fun ξ ↦
            (convexOn_newsvendorCost_t hb hq ξ).2 trivial trivial hu hv huv
    _ = u * ∫ ξ, newsvendorCost b q t₁ ξ ∂μ + v * ∫ ξ, newsvendorCost b q t₂ ξ ∂μ := by
      rw [integral_add (hint1.const_mul u) (hint2.const_mul v), integral_const_mul,
        integral_const_mul]
    _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (le_csSup (bddAbove_innerModeCost m σ s hb hq t₁)
          (Set.mem_image_of_mem _ hμ)) hu)
        (mul_le_mul_of_nonneg_left (le_csSup (bddAbove_innerModeCost m σ s hb hq t₂)
          (Set.mem_image_of_mem _ hμ)) hv)

/-- Attainment of `groupWorstCaseCost` over `modeVariationSet` by compactness. -/
theorem exists_mem_modeVariationSet_eq_groupWorstCaseCost {L : ℕ} (Ξ : Set ℝ)
    (m σ s pHat x : Fin L → ℝ) (y ρ b q t : ℝ) (hne : (modeVariationSet pHat x y ρ).Nonempty) :
    ∃ p ∈ modeVariationSet pHat x y ρ,
      ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q t =
        groupWorstCaseCost Ξ m σ s pHat x y ρ b q t := by
  let φ : (Fin L → ℝ) → ℝ := fun p ↦ ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q t
  have hcont : Continuous φ := by fun_prop
  have hK := isCompact_modeVariationSet pHat x y ρ
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  exact ⟨p, hp, le_antisymm (le_csSup (hK.image hcont).bddAbove (Set.mem_image_of_mem _ hp))
    (csSup_le (hne.image _) fun _ ⟨p', hp', h_eq⟩ ↦ h_eq ▸ hmax hp')⟩

private lemma integral_finset_sum_ofReal_smul_measure {ι : Type*} (S : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) {μ : ι → Measure ℝ} {f : ℝ → ℝ} (hf : ∀ i ∈ S, Integrable f (μ i)) :
    Integrable f (∑ i ∈ S, ENNReal.ofReal (p i) • μ i) ∧
      ∫ ξ, f ξ ∂(∑ i ∈ S, ENNReal.ofReal (p i) • μ i) = ∑ i ∈ S, p i * ∫ ξ, f ξ ∂(μ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a S ha ih =>
    have hp_a := hp a (Finset.mem_insert_self a S)
    have hf_a := (hf a (Finset.mem_insert_self a S)).smul_measure
      (c := ENNReal.ofReal (p a)) ENNReal.ofReal_ne_top
    obtain ⟨hf_S, hint_S⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hf_a.add_measure hf_S, by rw [integral_add_measure hf_a hf_S, integral_smul_measure,
      ENNReal.toReal_ofReal hp_a, smul_eq_mul, hint_S]⟩

/-- Exact minimax decomposition bridging the single-stage multimodal DRO supremum over
$\Theta_g(x, y)$ (Eq. 1a) and the two-layer mode-weighted supremum $\Omega_g(t)$ (Eq. 5). -/
theorem groupWorstCaseCost_eq_sSup_multimodalAmbiguitySet {L : ℕ} (Ξ : Set ℝ)
    (m σ s pHat x : Fin L → ℝ) (y ρ : ℝ) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (t : ℝ)
    (hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty) :
    groupWorstCaseCost Ξ m σ s pHat x y ρ b q t =
      sSup ((fun P : Measure ℝ ↦ ∫ ξ, newsvendorCost b q t ξ ∂P) ''
        multimodalAmbiguitySet Ξ m σ s pHat x y ρ) := by
  rw [groupWorstCaseCost_def]
  let Δ := modeVariationSet pHat x y ρ
  let Θ := multimodalAmbiguitySet Ξ m σ s pHat x y ρ
  let φ : (Fin L → ℝ) → ℝ := fun p ↦ ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q t
  let ψ : Measure ℝ → ℝ := fun P ↦ ∫ ξ, newsvendorCost b q t ξ ∂P
  change sSup (φ '' Δ) = sSup (ψ '' Θ)
  rcases Δ.eq_empty_or_nonempty with hΔ_emp | hΔ_ne
  · simp [hΔ_emp, show Θ = ∅ by ext P; simp [Θ, multimodalAmbiguitySet_def, Δ, hΔ_emp]]
  · have hcont : Continuous φ := by fun_prop
    have hbdd_Δ : BddAbove (φ '' Δ) :=
      ((isCompact_modeVariationSet pHat x y ρ).image hcont).bddAbove
    have hΘ_ne : Θ.Nonempty := by
      obtain ⟨p, hp⟩ := hΔ_ne; choose μ₀ hμ₀ using hU
      exact ⟨∑ l, ENNReal.ofReal (p l) • μ₀ l, p, hp, μ₀, hμ₀, rfl⟩
    have hP_le_φ : ∀ P ∈ Θ, ψ P ≤ sSup (φ '' Δ) := by
      rintro P ⟨p, hp, μ, hμ, rfl⟩
      rw [show ψ (∑ l, ENNReal.ofReal (p l) • μ l) =
        ∑ l, p l * ∫ ξ, newsvendorCost b q t ξ ∂(μ l) from
        (integral_finset_sum_ofReal_smul_measure Finset.univ (fun l _ ↦ hp.1 l)
          (fun l _ ↦ integrable_newsvendorCost_of_mem_modeAmbiguitySet (hμ l) b q t)).2]
      exact (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_innerModeCost (m l) (σ l) (s l) hb hq t)
          (Set.mem_image_of_mem _ (hμ l))) (hp.1 l)).trans
        (le_csSup hbdd_Δ (Set.mem_image_of_mem _ hp))
    have hbdd_Θ : BddAbove (ψ '' Θ) := ⟨sSup (φ '' Δ), fun _ ⟨P, hP, h_eq⟩ ↦ h_eq ▸ hP_le_φ P hP⟩
    refine le_antisymm (csSup_le (hΔ_ne.image _) ?_)
      (csSup_le (hΘ_ne.image _) fun _ ⟨P, hP, h_eq⟩ ↦ h_eq ▸ hP_le_φ P hP)
    rintro _ ⟨p, hp, rfl⟩
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have hy_nn : 0 ≤ y := hp.2.2.1 ▸ Finset.sum_nonneg fun l _ ↦ hp.1 l
    let η : ℝ := δ / (y + 1)
    have hη_pos : 0 < η := div_pos hδ (by linarith)
    have hchoose : ∀ l : Fin L, ∃ ν ∈ modeAmbiguitySet Ξ (m l) (σ l) (s l),
        innerModeCost Ξ (m l) (σ l) (s l) b q t - η < ∫ ξ, newsvendorCost b q t ξ ∂ν := fun l ↦ by
      obtain ⟨_, ⟨ν, hν, rfl⟩, hv⟩ := exists_lt_of_lt_csSup ((hU l).image _) (sub_lt_self _ hη_pos)
      exact ⟨ν, hν, hv⟩
    choose μ hμ hμ_lt using hchoose
    let P : Measure ℝ := ∑ l, ENNReal.ofReal (p l) • μ l
    have hint_P := (integral_finset_sum_ofReal_smul_measure Finset.univ (fun l _ ↦ hp.1 l)
      (fun l _ ↦ integrable_newsvendorCost_of_mem_modeAmbiguitySet (hμ l) b q t)).2
    have hsum_le : φ p - y * η ≤ ψ P := by
      have hstep := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hμ_lt l).le (hp.1 l)
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2.2.1] at hstep
      rwa [← hint_P] at hstep
    have hyη_lt : y * η < δ := by
      dsimp [η]; rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]; linarith
    linarith [le_csSup hbdd_Θ (Set.mem_image_of_mem _ (⟨p, hp, μ, hμ, rfl⟩ : P ∈ Θ))]

end MultimodalAmbiguityAndCosts

/-! ### 6. MMA-DRO Schedule Feasibility and Objective -/

section ScheduleAndObjective

/-- Real `{0, 1}` indicator embedding of a Boolean decision variable. -/
def boolIndicator (b : Bool) : ℝ := if b then 1 else 0

lemma boolIndicator_def (b : Bool) : boolIndicator b = if b then 1 else 0 := rfl

@[simp, grind =] lemma boolIndicator_apply (b : Bool) : boolIndicator b = if b then 1 else 0 := rfl

/-- Nonnegativity of `boolIndicator`. -/
theorem boolIndicator_nonneg (b : Bool) : 0 ≤ boolIndicator b := by cases b <;> simp

/-- `boolIndicator` takes values in `{0, 1}`. -/
theorem boolIndicator_eq_zero_or_one (b : Bool) : boolIndicator b = 0 ∨ boolIndicator b = 1 := by
  cases b <;> simp

/-- Combinatorial MMA-DRO schedule feasibility over `Bool` decisions and slot durations `t`
corresponding to constraints (1b)–(1e). -/
def IsFeasibleSchedule {L G : ℕ} (T : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool)
    (t : Fin G → ℝ) : Prop :=
  (∀ l, ∃! g, x l g = true) ∧ (∀ l g, x l g = true → y g = true) ∧
    (∀ g, y g = true → ∃ l, x l g = true) ∧ (∀ g, 0 ≤ t g ∧ t g ≤ T)

lemma isFeasibleSchedule_def {L G : ℕ} (T : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool)
    (t : Fin G → ℝ) :
    IsFeasibleSchedule T x y t =
      ((∀ l, ∃! g, x l g = true) ∧ (∀ l g, x l g = true → y g = true) ∧
        (∀ g, y g = true → ∃ l, x l g = true) ∧ (∀ g, 0 ≤ t g ∧ t g ≤ T)) := rfl

@[simp, grind =] lemma isFeasibleSchedule_iff {L G : ℕ} {T : ℝ} {x : Fin L → Fin G → Bool}
    {y : Fin G → Bool} {t : Fin G → ℝ} :
    IsFeasibleSchedule T x y t ↔
      (∀ l, ∃! g, x l g = true) ∧ (∀ l g, x l g = true → y g = true) ∧
        (∀ g, y g = true → ∃ l, x l g = true) ∧ (∀ g, 0 ≤ t g ∧ t g ≤ T) := .rfl

/-- `{0, 1}`-valued real linear formulation of constraints (1b)–(1e). -/
def IsFeasibleRealSchedule {L G : ℕ} (T : ℝ) (x : Fin L → Fin G → ℝ) (y : Fin G → ℝ)
    (t : Fin G → ℝ) : Prop :=
  (∀ l g, x l g = 0 ∨ x l g = 1) ∧ (∀ g, y g = 0 ∨ y g = 1) ∧
    (∀ l, ∑ g, x l g = 1) ∧ (∀ l g, x l g ≤ y g) ∧
    (∀ g, y g ≤ ∑ l, x l g) ∧ (∀ g, 0 ≤ t g ∧ t g ≤ T)

lemma isFeasibleRealSchedule_def {L G : ℕ} (T : ℝ) (x : Fin L → Fin G → ℝ) (y : Fin G → ℝ)
    (t : Fin G → ℝ) :
    IsFeasibleRealSchedule T x y t =
      ((∀ l g, x l g = 0 ∨ x l g = 1) ∧ (∀ g, y g = 0 ∨ y g = 1) ∧
        (∀ l, ∑ g, x l g = 1) ∧ (∀ l g, x l g ≤ y g) ∧
        (∀ g, y g ≤ ∑ l, x l g) ∧ (∀ g, 0 ≤ t g ∧ t g ≤ T)) := rfl

@[simp, grind =] lemma isFeasibleRealSchedule_iff {L G : ℕ} {T : ℝ} {x : Fin L → Fin G → ℝ}
    {y : Fin G → ℝ} {t : Fin G → ℝ} :
    IsFeasibleRealSchedule T x y t ↔
      (∀ l g, x l g = 0 ∨ x l g = 1) ∧ (∀ g, y g = 0 ∨ y g = 1) ∧
        (∀ l, ∑ g, x l g = 1) ∧ (∀ l g, x l g ≤ y g) ∧
        (∀ g, y g ≤ ∑ l, x l g) ∧ (∀ g, 0 ≤ t g ∧ t g ≤ T) := .rfl

/-- Equivalence between `Bool` schedule feasibility and `{0, 1}` real constraints (1b)–(1e). -/
theorem isFeasibleSchedule_iff_real {L G : ℕ} {T : ℝ} {x : Fin L → Fin G → Bool}
    {y : Fin G → Bool} {t : Fin G → ℝ} :
    IsFeasibleSchedule T x y t ↔
      IsFeasibleRealSchedule T (fun l g ↦ boolIndicator (x l g))
        (fun g ↦ boolIndicator (y g)) t := by
  rw [isFeasibleSchedule_iff, isFeasibleRealSchedule_iff]
  refine ⟨fun ⟨huniq, hxy, hyx, ht⟩ ↦ ?_, fun ⟨_, _, hsum1, hle, hsum_ge, ht⟩ ↦ ?_⟩
  · refine ⟨fun _ _ ↦ boolIndicator_eq_zero_or_one _, fun _ ↦ boolIndicator_eq_zero_or_one _,
      fun l ↦ ?_, fun l g ↦ ?_, fun g ↦ ?_, ht⟩
    · obtain ⟨g₀, hg₀, huniq₀⟩ := huniq l
      rw [Finset.sum_eq_single g₀]
      · simp [hg₀]
      · intro g _ hne; cases hval : x l g <;>
          [simp; exact False.elim (hne (huniq₀ g hval))]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ g₀))
    · cases hx : x l g <;> cases hy : y g <;>
        [simp; simp; exact False.elim (Bool.false_ne_true (hy ▸ hxy l g hx)); simp]
    · cases hy : y g
      · simp only [boolIndicator_apply, Bool.false_eq_true, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ ↦ boolIndicator_nonneg _
      · obtain ⟨l₀, hl₀⟩ := hyx g hy
        exact (show boolIndicator true = boolIndicator (x l₀ g) by simp [hl₀]).trans_le
          (Finset.single_le_sum (f := fun l ↦ boolIndicator (x l g))
            (fun _ _ ↦ boolIndicator_nonneg _) (Finset.mem_univ l₀))
  · refine ⟨fun l ↦ ?_, fun l g hx ↦ ?_, fun g hy ↦ ?_, ht⟩
    · have hex : ∃ g, x l g = true := by
        by_contra hall; push Not at hall
        have h0 : ∑ g, boolIndicator (x l g) = 0 :=
          Finset.sum_eq_zero fun g _ ↦ by simp [Bool.eq_false_iff.mpr (hall g)]
        linarith [hsum1 l]
      obtain ⟨g₀, hg₀⟩ := hex
      refine ⟨g₀, hg₀, fun g₁ hg₁ ↦ ?_⟩
      by_contra hne
      classical
      have hpair : boolIndicator (x l g₁) + boolIndicator (x l g₀) ≤ ∑ g, boolIndicator (x l g) :=
        (Finset.sum_pair hne).symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ ↦ boolIndicator_nonneg _)
      have h2 : boolIndicator (x l g₁) + boolIndicator (x l g₀) = 2 := by simp [hg₁, hg₀]; norm_num
      linarith [hsum1 l]
    · have hle_lg := hle l g
      cases hy : y g
      · simp only [hx, hy, boolIndicator_apply, ↓reduceIte, Bool.false_eq_true] at hle_lg; linarith
      · rfl
    · by_contra hall; push Not at hall
      have h0 : ∑ l, boolIndicator (x l g) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by simp [Bool.eq_false_iff.mpr (hall l)]
      have hy1 : boolIndicator (y g) = 1 := by simp [hy]
      linarith [hsum_ge g]

/-- Bijective correspondence between `{0, 1}`-valued real schedules and `Bool` schedules. -/
theorem exists_bool_of_isFeasibleRealSchedule {L G : ℕ} {T : ℝ} {xR : Fin L → Fin G → ℝ}
    {yR : Fin G → ℝ} {t : Fin G → ℝ} :
    IsFeasibleRealSchedule T xR yR t ↔
      ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool),
        (∀ l g, xR l g = boolIndicator (x l g)) ∧ (∀ g, yR g = boolIndicator (y g)) ∧
          IsFeasibleSchedule T x y t := by
  refine ⟨fun hreal ↦ ?_, fun ⟨x, y, hx_eq, hy_eq, hfeas⟩ ↦ ?_⟩
  · classical
    let x : Fin L → Fin G → Bool := fun l g ↦ decide (xR l g = 1)
    let y : Fin G → Bool := fun g ↦ decide (yR g = 1)
    have hx_eq : ∀ l g, xR l g = boolIndicator (x l g) := fun l g ↦ by
      rcases hreal.1 l g with h0 | h1 <;> [simp [x, h0]; simp [x, h1]]
    have hy_eq : ∀ g, yR g = boolIndicator (y g) := fun g ↦ by
      rcases hreal.2.1 g with h0 | h1 <;> [simp [y, h0]; simp [y, h1]]
    refine ⟨x, y, hx_eq, hy_eq, isFeasibleSchedule_iff_real.mpr ?_⟩
    rwa [show (fun l g ↦ boolIndicator (x l g)) = xR from funext fun l ↦ funext fun g ↦
        (hx_eq l g).symm,
      show (fun g ↦ boolIndicator (y g)) = yR from funext fun g ↦ (hy_eq g).symm]
  · rw [show xR = fun l g ↦ boolIndicator (x l g) from funext fun l ↦ funext fun g ↦ hx_eq l g,
      show yR = fun g ↦ boolIndicator (y g) from funext fun g ↦ hy_eq g]
    exact isFeasibleSchedule_iff_real.mp hfeas

/-- Every feasible schedule with `0 < L` activates at least one group (`0 < ∑ g, y_g`). -/
theorem sum_boolIndicator_pos_of_isFeasibleSchedule {L G : ℕ} (hL : 0 < L) {T : ℝ}
    {x : Fin L → Fin G → Bool} {y : Fin G → Bool} {t : Fin G → ℝ}
    (hfeas : IsFeasibleSchedule T x y t) : 0 < ∑ g, boolIndicator (y g) := by
  obtain ⟨g₀, hg₀, _⟩ := hfeas.1 ⟨0, hL⟩
  have hyg₀ : y g₀ = true := hfeas.2.1 ⟨0, hL⟩ g₀ hg₀
  exact zero_lt_one.trans_le ((show (1 : ℝ) = boolIndicator (y g₀) by simp [hyg₀]).trans_le
    (Finset.single_le_sum (fun _ _ ↦ boolIndicator_nonneg _) (Finset.mem_univ g₀)))

/-- Every group `g` of a feasible schedule has a nonempty `modeVariationSet` when `pHat, ρ ≥ 0`. -/
theorem nonempty_modeVariationSet_of_isFeasibleSchedule {L G : ℕ} {T : ℝ}
    {x : Fin L → Fin G → Bool} {y : Fin G → Bool} {t : Fin G → ℝ}
    (hfeas : IsFeasibleSchedule T x y t) {pHat : Fin L → ℝ} (hpHat : ∀ l, 0 ≤ pHat l)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (g : Fin G) :
    (modeVariationSet pHat (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ).Nonempty := by
  refine nonempty_modeVariationSet_of_binary hpHat hρ (fun _ ↦ boolIndicator_eq_zero_or_one _) ?_
  cases hy : y g
  · refine Or.inl ⟨by simp, fun l ↦ ?_⟩
    cases hx : x l g <;> [simp; exact False.elim (Bool.false_ne_true (hy ▸ hfeas.2.1 l g hx))]
  · obtain ⟨l₀, hl₀⟩ := hfeas.2.2.1 g hy
    exact Or.inr ⟨by simp, l₀, by simp [hl₀]⟩

/-- Overall MMA-DRO objective function (Eq. 1a / Eq. 5). -/
noncomputable def mmaDroObjective {L G : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (c : Fin G → ℝ) (ρ b q : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool)
    (t : Fin G → ℝ) : ℝ :=
  (∑ g, c g * boolIndicator (y g)) +
    (1 / ∑ g, boolIndicator (y g)) *
      ∑ g, groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l g))
        (boolIndicator (y g)) ρ b q (t g)

lemma mmaDroObjective_def {L G : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ) (c : Fin G → ℝ)
    (ρ b q : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ) :
    mmaDroObjective Ξ m σ s pHat c ρ b q x y t =
      (∑ g, c g * boolIndicator (y g)) +
        (1 / ∑ g, boolIndicator (y g)) *
          ∑ g, groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l g))
            (boolIndicator (y g)) ρ b q (t g) := rfl

@[simp, grind =] lemma mmaDroObjective_apply {L G : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (c : Fin G → ℝ) (ρ b q : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ) :
    mmaDroObjective Ξ m σ s pHat c ρ b q x y t =
      (∑ g, c g * boolIndicator (y g)) +
        (1 / ∑ g, boolIndicator (y g)) *
          ∑ g, groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l g))
            (boolIndicator (y g)) ρ b q (t g) := rfl

/-- Equivalence between `mmaDroObjective` (Eq. 5) and the monolithic DRO objective over $\Theta_g$
(Eq. 1a). -/
theorem mmaDroObjective_eq_sum_sSup_multimodalAmbiguitySet {L G : ℕ} (Ξ : Set ℝ)
    (m σ s pHat : Fin L → ℝ) (c : Fin G → ℝ) (ρ : ℝ) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ)
    (hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty) :
    mmaDroObjective Ξ m σ s pHat c ρ b q x y t =
      (∑ g, c g * boolIndicator (y g)) +
        (1 / ∑ g, boolIndicator (y g)) *
          ∑ g, sSup ((fun P : Measure ℝ ↦ ∫ ξ, newsvendorCost b q (t g) ξ ∂P) ''
            multimodalAmbiguitySet Ξ m σ s pHat (fun l ↦ boolIndicator (x l g))
              (boolIndicator (y g)) ρ) := by
  rw [mmaDroObjective_def]; congr 2; refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact groupWorstCaseCost_eq_sSup_multimodalAmbiguitySet Ξ m σ s pHat
    (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ hb hq (t g) hU

end ScheduleAndObjective

/-! ### 7. Mayo Clinic Table 1 Real-Data Benchmark Non-Vacuity -/

section MayoClinicBenchmark

/-- Empirical mean treatment durations (minutes) across the 7 Mayo Clinic regimens (Table 1). -/
noncomputable def mayoMean : Fin 7 → ℝ := ![48.70, 73.24, 133.88, 182.87, 223.34, 258.78, 336.29]

lemma mayoMean_def : mayoMean = ![48.70, 73.24, 133.88, 182.87, 223.34, 258.78, 336.29] := rfl

@[simp, grind =] lemma mayoMean_apply (l : Fin 7) :
    mayoMean l = (![48.70, 73.24, 133.88, 182.87, 223.34, 258.78, 336.29] : Fin 7 → ℝ) l := rfl

/-- Empirical standard deviations (minutes) across the 7 Mayo Clinic regimens (Table 1). -/
noncomputable def mayoStd : Fin 7 → ℝ := ![31.15, 39.65, 42.98, 47.20, 57.07, 65.27, 66.66]

lemma mayoStd_def : mayoStd = ![31.15, 39.65, 42.98, 47.20, 57.07, 65.27, 66.66] := rfl

@[simp, grind =] lemma mayoStd_apply (l : Fin 7) :
    mayoStd l = (![31.15, 39.65, 42.98, 47.20, 57.07, 65.27, 66.66] : Fin 7 → ℝ) l := rfl

/-- Empirical normalized semivariances across the 7 Mayo Clinic regimens (Table 1). -/
noncomputable def mayoSemivar : Fin 7 → ℝ := ![0.59, 0.47, 0.33, 0.07, 0.07, -0.005, -0.25]

lemma mayoSemivar_def : mayoSemivar = ![0.59, 0.47, 0.33, 0.07, 0.07, -0.005, -0.25] := rfl

@[simp, grind =] lemma mayoSemivar_apply (l : Fin 7) :
    mayoSemivar l = (![0.59, 0.47, 0.33, 0.07, 0.07, -0.005, -0.25] : Fin 7 → ℝ) l := rfl

/-- Empirical patient-type proportions across the 7 Mayo Clinic regimens (Table 1). -/
noncomputable def mayoProportion : Fin 7 → ℝ :=
  ![0.1383, 0.1518, 0.1369, 0.2774, 0.1117, 0.0961, 0.0878]

lemma mayoProportion_def :
    mayoProportion = ![0.1383, 0.1518, 0.1369, 0.2774, 0.1117, 0.0961, 0.0878] := rfl

@[simp, grind =] lemma mayoProportion_apply (l : Fin 7) :
    mayoProportion l =
      (![0.1383, 0.1518, 0.1369, 0.2774, 0.1117, 0.0961, 0.0878] : Fin 7 → ℝ) l := rfl

/-- Concrete 3-group Mayo Clinic clustering assignment `{0, 1} | {2, 3} | {4, 5, 6}`. -/
def mayoAssign3 (l : Fin 7) (g : Fin 3) : Bool :=
  if l.val ≤ 1 then decide (g.val = 0)
  else if l.val ≤ 3 then decide (g.val = 1)
  else decide (g.val = 2)

lemma mayoAssign3_def (l : Fin 7) (g : Fin 3) :
    mayoAssign3 l g =
      if l.val ≤ 1 then decide (g.val = 0)
      else if l.val ≤ 3 then decide (g.val = 1)
      else decide (g.val = 2) := rfl

@[simp, grind =] lemma mayoAssign3_apply (l : Fin 7) (g : Fin 3) :
    mayoAssign3 l g =
      if l.val ≤ 1 then decide (g.val = 0)
      else if l.val ≤ 3 then decide (g.val = 1)
      else decide (g.val = 2) := rfl

/-- Activation vector activating all 3 groups in the Mayo Clinic template witness. -/
def mayoActive3 : Fin 3 → Bool := fun _ ↦ true

lemma mayoActive3_def : mayoActive3 = fun _ ↦ true := rfl

@[simp, grind =] lemma mayoActive3_apply (g : Fin 3) : mayoActive3 g = true := rfl

/-- Representative 3-group slot durations `[60, 160, 300]` within `[0, 360]`. -/
noncomputable def mayoSlot3 : Fin 3 → ℝ := ![60, 160, 300]

lemma mayoSlot3_def : mayoSlot3 = ![60, 160, 300] := rfl

@[simp, grind =] lemma mayoSlot3_apply (g : Fin 3) :
    mayoSlot3 g = (![60, 160, 300] : Fin 3 → ℝ) g := rfl

/-- **Mayo Clinic Table 1 non-vacuity check**: all 7 empirical patient types satisfy Assumption 1
(including negative semivariance types `s = -0.005` and `s = -0.25`), their nonnegative-support
moment ambiguity sets $U_l$ are nonempty, empirical proportions are positive and sum to `1`, and
`(mayoAssign3, mayoActive3, mayoSlot3)` is a feasible 3-group schedule with nonempty multimodal
ambiguity sets $\Theta_g$ for every `ρ ≥ 0`. -/
theorem mayoClinic_table1_feasible :
    (∀ l : Fin 7, 0 < mayoProportion l) ∧
    ∑ l : Fin 7, mayoProportion l = 1 ∧
    (∀ l : Fin 7, IsAsymmetricMomentFeasible (mayoMean l) (mayoStd l) (mayoSemivar l)) ∧
    (∀ l : Fin 7, (modeAmbiguitySet (Set.Ici 0) (mayoMean l) (mayoStd l)
      (mayoSemivar l)).Nonempty) ∧
    IsFeasibleSchedule 360 mayoAssign3 mayoActive3 mayoSlot3 ∧
    ∀ (g : Fin 3) {ρ : ℝ}, 0 ≤ ρ →
      (multimodalAmbiguitySet (Set.Ici 0) mayoMean mayoStd mayoSemivar mayoProportion
        (fun l ↦ boolIndicator (mayoAssign3 l g)) (boolIndicator (mayoActive3 g)) ρ).Nonempty := by
  have hprop_pos : ∀ l : Fin 7, 0 < mayoProportion l := fun l ↦ by
    fin_cases l <;> norm_num [mayoProportion_apply]
  have hprop_sum : ∑ l : Fin 7, mayoProportion l = 1 := by
    simp only [Fin.sum_univ_seven, mayoProportion_apply]; norm_num
  have hmom : ∀ l : Fin 7, IsAsymmetricMomentFeasible (mayoMean l) (mayoStd l) (mayoSemivar l) :=
    fun l ↦ by
      rw [isAsymmetricMomentFeasible_iff]
      fin_cases l <;> norm_num [mayoMean_apply, mayoStd_apply, mayoSemivar_apply]
  have hmode_ne : ∀ l : Fin 7,
      (modeAmbiguitySet (Set.Ici 0) (mayoMean l) (mayoStd l) (mayoSemivar l)).Nonempty :=
    fun l ↦ (nonempty_modeAmbiguitySet_Ici_iff (hmom l).1 (hmom l).2.1).mpr (hmom l)
  have hsched : IsFeasibleSchedule 360 mayoAssign3 mayoActive3 mayoSlot3 := by
    rw [isFeasibleSchedule_iff_real, isFeasibleRealSchedule_iff]
    refine ⟨fun _ _ ↦ boolIndicator_eq_zero_or_one _, fun _ ↦ boolIndicator_eq_zero_or_one _,
      fun l ↦ ?_, fun l g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
    · fin_cases l <;> simp only [Fin.sum_univ_three, boolIndicator_apply, mayoAssign3_apply] <;>
        norm_num
    · fin_cases l <;> fin_cases g <;> simp
    · fin_cases g <;> simp only [Fin.sum_univ_seven, boolIndicator_apply, mayoAssign3_apply,
        mayoActive3_apply] <;> norm_num
    · fin_cases g <;> norm_num [mayoSlot3_apply]
  refine ⟨hprop_pos, hprop_sum, hmom, hmode_ne, hsched, fun g ρ hρ ↦ ?_⟩
  obtain ⟨p, hp⟩ := nonempty_modeVariationSet_of_isFeasibleSchedule hsched
    (fun l ↦ (hprop_pos l).le) hρ g
  choose μ hμ using hmode_ne
  exact ⟨∑ l, ENNReal.ofReal (p l) • μ l, p, hp, μ, hμ, rfl⟩

end MayoClinicBenchmark


end Papers.arxiv_2510_10953
