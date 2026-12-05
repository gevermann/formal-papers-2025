module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Le Corre, Adrien Séguret, Ana Bušić, "Mean Field Control of Thermostatically Controlled
Loads as Piecewise Deterministic Markov Processes", arXiv:2511.01500 (2025-11-03),
https://arxiv.org/abs/2511.01500. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2511_01500.StateSpace
public import Papers.arxiv_2511_01500.CostConjugate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# HJB State Domain, Problem Data, and Mild Integral Operator

This module defines the compact state domain, problem regularity hypotheses, and repaired mild
Hamilton–Jacobi–Bellman (HJB) integral operator (`\eqref{e:PhiInt}`, lines 300–309) for the
mean-field PDMP control problem in `main.tex` (Lean with standard
axioms):

1. **Compact state domain and continuous extension**: `HJBStateDomain I T θ₀ θ₁`, `hjbStatePt`,
   and `extendHJBValue` clamping `(t, θ)` to `[0, T] × [θ₀, θ₁]`.
2. **HJB problem data**: `IsHJBData` bundling drift regularity and boundary invariance, strong
   convexity of the jump cost `l`, continuity of `(c, p, g)`, and admissibility of the baseline
   jump intensity `αHat`.
3. **Repaired HJB mild integral operator and truncated approximation**: `hjbIntegralOp`, local
   Lipschitz continuity of `jumpHamiltonian l` (`abs_jumpHamiltonian_sub_le`), $L^2([0, T])$
   integral estimates, and the globally Lipschitz-truncated operator `hjbTruncOp` with its
   characteristic semigroup identity `hjbTruncOp_char_seg`.

## Source correspondence

- `main.tex`, Section III.D (`\label{s:Prob}`, lines 298–309):
  repaired HJB mild integral equation `\eqref{e:PhiInt}`.

## Formalization Notes

- In `\eqref{e:PhiInt}` (line 306), the source writes `+\hat{\alpha}_i(\tau, i, \phi_{t,\theta})
  (\varphi_i - \varphi_j)`; for `\hat{\alpha} \in A` the diagonal entry `\hat{\alpha}_i` vanishes,
  while jumping from mode `i` to `j` with baseline rate `\hat{\alpha}_j(\tau, i, \cdot)` changes
  the value function by `\varphi_j - \varphi_i = -(\varphi_i - \varphi_j)`. The repaired operator
  `hjbIntegralOp` uses `-\hat{\alpha}_j(\tau, i, \phi_{t,\theta}(i, \tau))(\varphi_i - \varphi_j)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_01500.MeanFieldPDMP

/-! ### 1. HJB State Domain, Problem Data, and HJB Integral Operator -/

section HJBOperator

/-- Compact HJB state domain `[0, T] × DiscreteIdx I × [θ₀, θ₁]`. -/
abbrev HJBStateDomain (I : Type*) (T θ₀ θ₁ : ℝ) :=
  Set.Icc (0 : ℝ) T × DiscreteIdx I × Set.Icc θ₀ θ₁

/-- Construct a point in `HJBStateDomain I T θ₀ θ₁` from `(t, ht)`, `i : I`, and `(θ, hθ)`. -/
@[expose] def hjbStatePt {I : Type*} {T θ₀ θ₁ : ℝ} {t θ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (i : I) (hθ : θ ∈ Set.Icc θ₀ θ₁) : HJBStateDomain I T θ₀ θ₁ :=
  ⟨⟨t, ht⟩, equivDiscreteIdx I i, ⟨θ, hθ⟩⟩

/-- Defining formula for `hjbStatePt`. -/
theorem hjbStatePt_def {I : Type*} {T θ₀ θ₁ : ℝ} {t θ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (i : I) (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    hjbStatePt ht i hθ = ⟨⟨t, ht⟩, equivDiscreteIdx I i, ⟨θ, hθ⟩⟩ := rfl

/-- Continuous extension of `φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)` to `ℝ → I → ℝ → ℝ` by clamping
`t` to `[0, T]` and `θ` to `[θ₀, θ₁]`. -/
@[expose] def extendHJBValue {I : Type*} {T θ₀ θ₁ : ℝ} (hT : 0 ≤ T) (hθ₀₁ : θ₀ ≤ θ₁)
    (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) (t : ℝ) (i : I) (θ : ℝ) : ℝ :=
  φ ⟨Set.projIcc 0 T hT t, equivDiscreteIdx I i, Set.projIcc θ₀ θ₁ hθ₀₁ θ⟩

/-- Defining formula for `extendHJBValue`. -/
theorem extendHJBValue_def {I : Type*} {T θ₀ θ₁ : ℝ} (hT : 0 ≤ T) (hθ₀₁ : θ₀ ≤ θ₁)
    (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) (t : ℝ) (i : I) (θ : ℝ) :
    extendHJBValue hT hθ₀₁ φ t i θ =
      φ ⟨Set.projIcc 0 T hT t, equivDiscreteIdx I i, Set.projIcc θ₀ θ₁ hθ₀₁ θ⟩ := rfl

@[simp, grind =]
theorem extendHJBValue_eq_of_mem {I : Type*} {T θ₀ θ₁ : ℝ} (hT : 0 ≤ T) (hθ₀₁ : θ₀ ≤ θ₁)
    (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) {t θ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (i : I) (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    extendHJBValue hT hθ₀₁ φ t i θ = φ (hjbStatePt ht i hθ) := by
  simp only [extendHJBValue, hjbStatePt, Set.projIcc_of_mem hT ht, Set.projIcc_of_mem hθ₀₁ hθ]

theorem continuous_extendHJBValue {I : Type*} {T θ₀ θ₁ : ℝ} (hT : 0 ≤ T) (hθ₀₁ : θ₀ ≤ θ₁)
    (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) (i : I) :
    Continuous (fun q : ℝ × ℝ ↦ extendHJBValue hT hθ₀₁ φ q.1 i q.2) := by
  refine φ.continuous.comp (Continuous.prodMk ?_ (Continuous.prodMk continuous_const ?_))
  · exact continuous_projIcc.comp continuous_fst
  · exact continuous_projIcc.comp continuous_snd

/-- Bundled regularity and invariance hypotheses for the HJB integral equation on
`[0, T] × I × [θ₀, θ₁]`. -/
@[expose] def IsHJBData {I : Type*} [Fintype I] (T θ₀ θ₁ K_b μ_l C_l : ℝ)
    (b : ℝ → I → ℝ → ℝ) (c p : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (l : ℝ → ℝ) (αHat : ControlMap I T) : Prop :=
  0 ≤ T ∧ θ₀ ≤ θ₁ ∧
  IsDriftField b T K_b ∧
  (∀ t ∈ Set.Icc 0 T, ∀ i : I, 0 ≤ b t i θ₀ ∧ b t i θ₁ ≤ 0) ∧
  IsJumpCost μ_l C_l l ∧
  (∀ i : I, ContinuousOn (fun q : ℝ × ℝ ↦ c q.1 i q.2) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁)) ∧
  (∀ i : I, ContinuousOn (fun q : ℝ × ℝ ↦ p q.1 i q.2) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁)) ∧
  (∀ i : I, ContinuousOn (g i) (Set.Icc θ₀ θ₁)) ∧
  αHat ∈ admissibleControlSet I T

/-- Defining equivalence for `IsHJBData`. -/
theorem isHJBData_def {I : Type*} [Fintype I] (T θ₀ θ₁ K_b μ_l C_l : ℝ)
    (b : ℝ → I → ℝ → ℝ) (c p : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (l : ℝ → ℝ) (αHat : ControlMap I T) :
    IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat ↔
      0 ≤ T ∧ θ₀ ≤ θ₁ ∧
      IsDriftField b T K_b ∧
      (∀ t ∈ Set.Icc 0 T, ∀ i : I, 0 ≤ b t i θ₀ ∧ b t i θ₁ ≤ 0) ∧
      IsJumpCost μ_l C_l l ∧
      (∀ i : I, ContinuousOn (fun q : ℝ × ℝ ↦ c q.1 i q.2) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁)) ∧
      (∀ i : I, ContinuousOn (fun q : ℝ × ℝ ↦ p q.1 i q.2) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁)) ∧
      (∀ i : I, ContinuousOn (g i) (Set.Icc θ₀ θ₁)) ∧
      αHat ∈ admissibleControlSet I T := Iff.rfl

@[simp, grind =]
theorem isHJBData_iff {I : Type*} [Fintype I] {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T} :
    IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat ↔
      0 ≤ T ∧ θ₀ ≤ θ₁ ∧
      IsDriftField b T K_b ∧
      (∀ t ∈ Set.Icc 0 T, ∀ i : I, 0 ≤ b t i θ₀ ∧ b t i θ₁ ≤ 0) ∧
      IsJumpCost μ_l C_l l ∧
      (∀ i : I, ContinuousOn (fun q : ℝ × ℝ ↦ c q.1 i q.2) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁)) ∧
      (∀ i : I, ContinuousOn (fun q : ℝ × ℝ ↦ p q.1 i q.2) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁)) ∧
      (∀ i : I, ContinuousOn (g i) (Set.Icc θ₀ θ₁)) ∧
      αHat ∈ admissibleControlSet I T := Iff.rfl

namespace IsHJBData

variable {I : Type*} [Fintype I] {T θ₀ θ₁ K_b μ_l C_l : ℝ}
  {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
  {l : ℝ → ℝ} {αHat : ControlMap I T}

theorem nonneg_T (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) : 0 ≤ T := h.1
theorem theta_le (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) : θ₀ ≤ θ₁ := h.2.1
theorem driftField (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) :
    IsDriftField b T K_b := h.2.2.1
theorem bdry (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : I) : 0 ≤ b t i θ₀ ∧ b t i θ₁ ≤ 0 :=
  h.2.2.2.1 t ht i
theorem jumpCost (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) :
    IsJumpCost μ_l C_l l := h.2.2.2.2.1
theorem continuousOn_c (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (i : I) :
    ContinuousOn (fun q : ℝ × ℝ ↦ c q.1 i q.2) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁) :=
  h.2.2.2.2.2.1 i
theorem continuousOn_p (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (i : I) :
    ContinuousOn (fun q : ℝ × ℝ ↦ p q.1 i q.2) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁) :=
  h.2.2.2.2.2.2.1 i
theorem continuousOn_g (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (i : I) :
    ContinuousOn (g i) (Set.Icc θ₀ θ₁) := h.2.2.2.2.2.2.2.1 i
theorem alphaHat_mem (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) :
    αHat ∈ admissibleControlSet I T := h.2.2.2.2.2.2.2.2

end IsHJBData

/-- Uniform nonnegative bounds `M_c, M_p, M_g` for `(c, p, g)` on `[0, T] × I × [θ₀, θ₁]`. -/
theorem exists_hjb_bounds {I : Type*} [Fintype I] {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) :
    ∃ M_c M_p M_g : ℝ, 0 ≤ M_c ∧ 0 ≤ M_p ∧ 0 ≤ M_g ∧
      (∀ t ∈ Set.Icc 0 T, ∀ i : I, ∀ θ ∈ Set.Icc θ₀ θ₁, |c t i θ| ≤ M_c) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ i : I, ∀ θ ∈ Set.Icc θ₀ θ₁, |p t i θ| ≤ M_p) ∧
      (∀ i : I, ∀ θ ∈ Set.Icc θ₀ θ₁, |g i θ| ≤ M_g) := by
  have hcomp_prod : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc θ₀ θ₁) :=
    isCompact_Icc.prod isCompact_Icc
  have hbc : ∀ i : I, ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc θ₀ θ₁,
      |c q.1 i q.2| ≤ M := fun i ↦ by
    obtain ⟨M₀, hM₀⟩ := hcomp_prod.exists_bound_of_continuousOn (h.continuousOn_c i)
    refine ⟨max M₀ 0, le_max_right _ _, fun q hq ↦ ?_⟩
    have hq0 : |c q.1 i q.2| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ q hq
    exact hq0.trans (le_max_left _ _)
  have hbp : ∀ i : I, ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc θ₀ θ₁,
      |p q.1 i q.2| ≤ M := fun i ↦ by
    obtain ⟨M₀, hM₀⟩ := hcomp_prod.exists_bound_of_continuousOn (h.continuousOn_p i)
    refine ⟨max M₀ 0, le_max_right _ _, fun q hq ↦ ?_⟩
    have hq0 : |p q.1 i q.2| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ q hq
    exact hq0.trans (le_max_left _ _)
  have hbg : ∀ i : I, ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Set.Icc θ₀ θ₁, |g i θ| ≤ M := fun i ↦ by
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.continuousOn_g i)
    refine ⟨max M₀ 0, le_max_right _ _, fun θ hθ ↦ ?_⟩
    have hθ0 : |g i θ| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ θ hθ
    exact hθ0.trans (le_max_left _ _)
  choose Mc hMc0 hMc using hbc
  choose Mp hMp0 hMp using hbp
  choose Mg hMg0 hMg using hbg
  refine ⟨∑ i : I, Mc i, ∑ i : I, Mp i, ∑ i : I, Mg i,
    Finset.sum_nonneg fun i _ ↦ hMc0 i,
    Finset.sum_nonneg fun i _ ↦ hMp0 i,
    Finset.sum_nonneg fun i _ ↦ hMg0 i,
    fun t ht i θ hθ ↦ (hMc i (t, θ) ⟨ht, hθ⟩).trans
      (Finset.single_le_sum (fun j _ ↦ hMc0 j) (Finset.mem_univ i)),
    fun t ht i θ hθ ↦ (hMp i (t, θ) ⟨ht, hθ⟩).trans
      (Finset.single_le_sum (fun j _ ↦ hMp0 j) (Finset.mem_univ i)),
    fun i θ hθ ↦ (hMg i θ hθ).trans
      (Finset.single_le_sum (fun j _ ↦ hMg0 j) (Finset.mem_univ i))⟩

/-- Projection of the characteristic flow `charFlow b T i t θ τ` onto `[θ₀, θ₁]`. -/
@[expose] def projCharFlow {I : Type*} (T : ℝ) {θ₀ θ₁ : ℝ} (hθ₀₁ : θ₀ ≤ θ₁)
    (b : ℝ → I → ℝ → ℝ) (i : I) (t θ τ : ℝ) : Set.Icc θ₀ θ₁ :=
  Set.projIcc θ₀ θ₁ hθ₀₁ (charFlow b T i t θ τ)

/-- Defining formula for `projCharFlow`. -/
theorem projCharFlow_def {I : Type*} (T : ℝ) {θ₀ θ₁ : ℝ} (hθ₀₁ : θ₀ ≤ θ₁)
    (b : ℝ → I → ℝ → ℝ) (i : I) (t θ τ : ℝ) :
    projCharFlow T hθ₀₁ b i t θ τ = Set.projIcc θ₀ θ₁ hθ₀₁ (charFlow b T i t θ τ) := rfl

/-- Inside `[0, T]` with `t ≤ τ`, `projCharFlow` coincides with `charFlow`. -/
theorem projCharFlow_coe_eq {I : Type*} {T θ₀ θ₁ K_b : ℝ} (hθ₀₁ : θ₀ ≤ θ₁)
    {b : ℝ → I → ℝ → ℝ} (hb : IsDriftField b T K_b)
    (hbdry : ∀ s ∈ Set.Icc 0 T, ∀ j : I, 0 ≤ b s j θ₀ ∧ b s j θ₁ ≤ 0)
    (i : I) {t τ θ : ℝ} (ht : t ∈ Set.Icc 0 T) (hτ : τ ∈ Set.Icc 0 T)
    (htτ : t ≤ τ) (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    (projCharFlow T hθ₀₁ b i t θ τ : ℝ) = charFlow b T i t θ τ := by
  have hmem := charFlow_mem_Icc hb i (fun s hs ↦ hbdry s hs i) ht hτ htτ hθ
  exact congrArg Subtype.val (Set.projIcc_of_mem hθ₀₁ hmem)

/-- Joint continuity of `projCharFlow` in `(t, τ, θ)` on `[0, T] × [0, T] × ℝ`. -/
theorem continuousOn_projCharFlow {I : Type*} {T θ₀ θ₁ K_b : ℝ} (hθ₀₁ : θ₀ ≤ θ₁)
    {b : ℝ → I → ℝ → ℝ} (hb : IsDriftField b T K_b) (i : I) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ projCharFlow T hθ₀₁ b i q.1.1 q.2 q.1.2)
      ((Set.Icc 0 T ×ˢ Set.Icc 0 T) ×ˢ Set.univ) :=
  continuous_projIcc.comp_continuousOn (continuousOn_charFlow_triple hb i)

/-- Repaired jump-coupling integrand in the HJB mild equation `\eqref{e:PhiInt}`. -/
@[expose] def hjbJumpTerm {I : Type*} [Fintype I] [DecidableEq I] {T θ₀ θ₁ : ℝ}
    (H : ℝ → ℝ) (αHat : ControlMap I T) (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ))
    (τ : Set.Icc (0 : ℝ) T) (i : I) (x : Set.Icc θ₀ θ₁) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    (-H (φ ⟨τ, equivDiscreteIdx I i, x⟩ - φ ⟨τ, equivDiscreteIdx I j, x⟩) -
      αHat (τ, (x : ℝ)) i j *
        (φ ⟨τ, equivDiscreteIdx I i, x⟩ - φ ⟨τ, equivDiscreteIdx I j, x⟩))

/-- Defining formula for `hjbJumpTerm`. -/
theorem hjbJumpTerm_def {I : Type*} [Fintype I] [DecidableEq I] {T θ₀ θ₁ : ℝ}
    (H : ℝ → ℝ) (αHat : ControlMap I T) (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ))
    (τ : Set.Icc (0 : ℝ) T) (i : I) (x : Set.Icc θ₀ θ₁) :
    hjbJumpTerm H αHat φ τ i x =
      ∑ j ∈ Finset.univ.erase i,
        (-H (φ ⟨τ, equivDiscreteIdx I i, x⟩ - φ ⟨τ, equivDiscreteIdx I j, x⟩) -
          αHat (τ, (x : ℝ)) i j *
            (φ ⟨τ, equivDiscreteIdx I i, x⟩ - φ ⟨τ, equivDiscreteIdx I j, x⟩)) := rfl

/-- Pointwise mild HJB integral evaluation for a general Hamiltonian `H`. -/
@[expose] def hjbMildOpEval {I : Type*} [Fintype I] [DecidableEq I] {T θ₀ θ₁ : ℝ}
    (hT : 0 ≤ T) (hθ₀₁ : θ₀ ≤ θ₁)
    (b : ℝ → I → ℝ → ℝ) (c p : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (H : ℝ → ℝ) (αHat : ControlMap I T) (lam : L2Interval T)
    (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ))
    (q : HJBStateDomain I T θ₀ θ₁) : ℝ :=
  let i := (equivDiscreteIdx I).symm q.2.1
  (∫ τ in (q.1 : ℝ)..T,
    (c τ i (projCharFlow T hθ₀₁ b i q.1 q.2.2 τ : ℝ) +
      p τ i (projCharFlow T hθ₀₁ b i q.1 q.2.2 τ : ℝ) * lam τ +
      hjbJumpTerm H αHat φ (Set.projIcc 0 T hT τ) i
        (projCharFlow T hθ₀₁ b i q.1 q.2.2 τ))) +
    g i (projCharFlow T hθ₀₁ b i q.1 q.2.2 T : ℝ)

/-- Defining formula for `hjbMildOpEval`. -/
theorem hjbMildOpEval_def {I : Type*} [Fintype I] [DecidableEq I] {T θ₀ θ₁ : ℝ}
    (hT : 0 ≤ T) (hθ₀₁ : θ₀ ≤ θ₁)
    (b : ℝ → I → ℝ → ℝ) (c p : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (H : ℝ → ℝ) (αHat : ControlMap I T) (lam : L2Interval T)
    (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ))
    (q : HJBStateDomain I T θ₀ θ₁) :
    hjbMildOpEval hT hθ₀₁ b c p g H αHat lam φ q =
      let i := (equivDiscreteIdx I).symm q.2.1
      (∫ τ in (q.1 : ℝ)..T,
        (c τ i (projCharFlow T hθ₀₁ b i q.1 q.2.2 τ : ℝ) +
          p τ i (projCharFlow T hθ₀₁ b i q.1 q.2.2 τ : ℝ) * lam τ +
          hjbJumpTerm H αHat φ (Set.projIcc 0 T hT τ) i
            (projCharFlow T hθ₀₁ b i q.1 q.2.2 τ))) +
        g i (projCharFlow T hθ₀₁ b i q.1 q.2.2 T : ℝ) := rfl

private theorem integrableOn_lam_Icc {T : ℝ} (lam : L2Interval T) :
    IntegrableOn (fun τ : ℝ ↦ (lam : ℝ → ℝ) τ) (Set.Icc 0 T) volume := by
  have hmem2 : MemLp (fun τ : ℝ ↦ (lam : ℝ → ℝ) τ) 2 (volume.restrict (Set.Icc 0 T)) :=
    Lp.memLp lam
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  exact hmem2.integrable one_le_two

/-- Any `lam : L2Interval T` is interval integrable on `0..T`. -/
theorem intervalIntegrable_lam {T : ℝ} (hT : 0 ≤ T) (lam : L2Interval T) :
    IntervalIntegrable (fun τ : ℝ ↦ (lam : ℝ → ℝ) τ) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (integrableOn_lam_Icc lam).mono_set Ioc_subset_Icc_self

private theorem norm_abs_l2Interval_le {T : ℝ} (lam : L2Interval T) :
    ‖(|lam| : L2Interval T)‖ ≤ ‖lam‖ := by
  have hsq : ‖(|lam| : L2Interval T)‖ ^ 2 = ‖lam‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ) (|lam| : L2Interval T), RCLike.re_to_real, L2.inner_def,
      norm_sq_eq_re_inner (𝕜 := ℝ) lam, RCLike.re_to_real, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs lam] with τ hτ
    rw [hτ, Real.inner_apply, Real.inner_apply, abs_mul_abs_self]
  nlinarith [norm_nonneg (|lam| : L2Interval T), norm_nonneg lam]

/-- Cauchy–Schwarz bound for `|∫ τ in a..b, |lam τ||` on subintervals of `[0, T]`. -/
theorem intervalIntegral_abs_lam_sub_le {T : ℝ} (lam : L2Interval T)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    abs (∫ τ in a..b, |(lam : ℝ → ℝ) τ|) ≤ Real.sqrt |b - a| * ‖lam‖ := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm b a, abs_neg, abs_sub_comm b a]
    exact this hb ha (le_of_not_ge hab)
  have hsub : Set.Ioc a b ⊆ Set.Icc 0 T :=
    Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha.1 hb.2)
  let g : ℝ → ℝ := (Set.Ioc a b).indicator 1
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc 0 T)) :=
    (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
  have hg : MemLp g 2 (volume.restrict (Set.Icc 0 T)) :=
    memLp_two_Icc_of_bdd hg_meas (C := 1) fun τ _ ↦ by
      simp only [g, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> norm_num
  have hgnorm_sq : ‖hg.toLp g‖ ^ 2 ≤ b - a := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ) (hg.toLp g), RCLike.re_to_real, L2.inner_def]
    have heq : ∫ τ in Set.Icc 0 T, inner ℝ ((hg.toLp g : ℝ → ℝ) τ) ((hg.toLp g : ℝ → ℝ) τ) =
        ∫ τ in Set.Icc 0 T, (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) τ := by
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with τ hτ
      rw [hτ, Real.inner_apply]
      simp only [g, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> norm_num
    rw [heq, integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub,
      integral_const]
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  have hgnorm : ‖hg.toLp g‖ ≤ Real.sqrt |b - a| := by
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    exact Real.le_sqrt_of_sq_le hgnorm_sq
  have hinner : inner ℝ (hg.toLp g) |lam| = ∫ τ in a..b, |(lam : ℝ → ℝ) τ| := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hab]
    have heq : ∫ τ in Set.Icc 0 T, inner ℝ ((hg.toLp g : ℝ → ℝ) τ) ((|lam| : L2Interval T) τ) =
        ∫ τ in Set.Icc 0 T, (Set.Ioc a b).indicator (fun s ↦ |(lam : ℝ → ℝ) s|) τ := by
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp, Lp.coeFn_abs lam] with τ h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      simp only [g, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> ring
    rw [heq, integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub]
  have hnonneg : 0 ≤ ∫ τ in a..b, |(lam : ℝ → ℝ) τ| :=
    intervalIntegral.integral_nonneg_of_forall hab fun τ ↦ abs_nonneg _
  rw [abs_of_nonneg hnonneg, ← hinner]
  calc inner ℝ (hg.toLp g) |lam| ≤ ‖hg.toLp g‖ * ‖(|lam| : L2Interval T)‖ :=
        real_inner_le_norm _ _
    _ ≤ Real.sqrt |b - a| * ‖lam‖ :=
        mul_le_mul hgnorm (norm_abs_l2Interval_le lam) (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Full-interval `L¹([0, T])` bound from `L²([0, T])` norm. -/
theorem integral_abs_lam_le {T : ℝ} (hT : 0 ≤ T) (lam : L2Interval T) :
    ∫ τ in (0 : ℝ)..T, |(lam : ℝ → ℝ) τ| ≤ Real.sqrt (max T 0) * ‖lam‖ := by
  have h1 := intervalIntegral_abs_lam_sub_le lam (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
  have hnonneg : 0 ≤ ∫ τ in (0 : ℝ)..T, |(lam : ℝ → ℝ) τ| :=
    intervalIntegral.integral_nonneg_of_forall hT fun τ ↦ abs_nonneg _
  rw [abs_of_nonneg hnonneg, sub_zero, abs_of_nonneg hT] at h1
  simpa [max_eq_left hT] using h1

/-- Exponential kernel integral bound `∫_t^T e^{-γ(τ - t)} dτ ≤ 1 / γ` for `γ > 0`. -/
theorem integral_exp_neg_mul_le {γ t T : ℝ} (hγ : 0 < γ) :
    ∫ τ in t..T, Real.exp (-γ * (τ - t)) ≤ 1 / γ := by
  have hderiv : ∀ τ ∈ Set.uIcc t T,
      HasDerivAt (fun s ↦ -Real.exp (-γ * (s - t)) / γ) (Real.exp (-γ * (τ - t))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun s ↦ -γ * (s - t)) (-γ) τ := by
      simpa using ((hasDerivAt_id τ).sub_const t).const_mul (-γ)
    convert (h1.exp.neg.div_const γ) using 1
    field_simp [hγ.ne']
  have hint : IntervalIntegrable (fun τ ↦ Real.exp (-γ * (τ - t))) volume t T :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : 0 ≤ Real.exp (-γ * (T - t)) / γ := div_nonneg (Real.exp_pos _).le hγ.le
  simp only [sub_self, mul_zero, Real.exp_zero]
  have heq_sub : -Real.exp (-γ * (T - t)) / γ - -1 / γ = 1 / γ - Real.exp (-γ * (T - t)) / γ := by
    ring
  linarith

/-- Backward exponential kernel integral bound `∫_t^T e^{γ(T - τ)} dτ ≤ e^{γ(T - t)} / γ`. -/
theorem integral_exp_sub_mul_le {γ t T : ℝ} (hγ : 0 < γ) :
    ∫ τ in t..T, Real.exp (γ * (T - τ)) ≤ Real.exp (γ * (T - t)) / γ := by
  have heq : (fun τ : ℝ ↦ Real.exp (γ * (T - τ))) =
      fun τ ↦ Real.exp (γ * (T - t)) * Real.exp (-γ * (τ - t)) := by
    ext τ
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  calc Real.exp (γ * (T - t)) * ∫ τ in t..T, Real.exp (-γ * (τ - t))
      ≤ Real.exp (γ * (T - t)) * (1 / γ) :=
        mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le hγ) (Real.exp_pos _).le
    _ = Real.exp (γ * (T - t)) / γ := mul_one_div _ _

private theorem continuous_finset_sum_real {α β : Type*} [TopologicalSpace α]
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hf_insert : (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert ha
    rw [hf_insert]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_hjbJumpTerm {I : Type*} [Fintype I] [DecidableEq I] {T θ₀ θ₁ : ℝ}
    {H : ℝ → ℝ} (hH : Continuous H) (αHat : ControlMap I T)
    (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) (i : I) :
    Continuous (fun q : Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁ ↦ hjbJumpTerm H αHat φ q.1 i q.2) := by
  unfold hjbJumpTerm
  refine continuous_finset_sum_real (Finset.univ.erase i) fun j _ ↦ ?_
  refine Continuous.sub ?_ ?_
  · refine (hH.comp (Continuous.sub ?_ ?_)).neg
    · exact φ.continuous.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    · exact φ.continuous.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  · refine Continuous.mul ?_ (Continuous.sub ?_ ?_)
    · have hα : Continuous (fun q : Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁ ↦
          αHat (q.1, (q.2 : ℝ))) :=
        αHat.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      exact (continuous_apply j).comp ((continuous_apply i).comp hα)
    · exact φ.continuous.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    · exact φ.continuous.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

/-- Continuity of `hjbMildOpEval` on `HJBStateDomain I T θ₀ θ₁` for any continuous Hamiltonian
`H`. -/
theorem continuous_hjbMildOpEval {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {H : ℝ → ℝ} (hH : Continuous H) (lam : L2Interval T)
    (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) :
    Continuous (hjbMildOpEval h.nonneg_T h.theta_le b c p g H αHat lam φ) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  have hT : 0 ≤ T := h.nonneg_T
  let i : I := (equivDiscreteIdx I).symm q₀.2.1
  have hmode_ev : ∀ᶠ q in 𝓝 q₀, q.2.1 = q₀.2.1 :=
    ((isOpen_discrete ({q₀.2.1} : Set (DiscreteIdx I))).preimage
      (continuous_fst.comp continuous_snd)).mem_nhds rfl
  let X : (Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁) × Set.Icc (0 : ℝ) T → Set.Icc θ₀ θ₁ :=
    fun z ↦ projCharFlow T h.theta_le b i z.1.1 z.1.2 z.2
  have hX_cont : Continuous X := by
    have harg : Continuous
        (fun z : (Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁) × Set.Icc (0 : ℝ) T ↦
          (((z.1.1 : ℝ), (z.2 : ℝ)), (z.1.2 : ℝ))) := by
      fun_prop
    exact (continuousOn_projCharFlow h.theta_le h.driftField i).comp_continuous harg
      fun z ↦ ⟨⟨z.1.1.2, z.2.2⟩, mem_univ _⟩
  let G₁ : (Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁) × Set.Icc (0 : ℝ) T → ℝ :=
    fun z ↦ c z.2 i (X z : ℝ) + hjbJumpTerm H αHat φ z.2 i (X z)
  let G₂ : (Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁) × Set.Icc (0 : ℝ) T → ℝ :=
    fun z ↦ p z.2 i (X z : ℝ)
  have hG₁_cont : Continuous G₁ := by
    have harg : Continuous
        (fun z : (Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁) × Set.Icc (0 : ℝ) T ↦
          ((z.2 : ℝ), (X z : ℝ))) :=
      (continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp hX_cont)
    exact ((h.continuousOn_c i).comp_continuous harg fun z ↦ ⟨z.2.2, (X z).2⟩).add
      ((continuous_hjbJumpTerm hH αHat φ i).comp (continuous_snd.prodMk hX_cont))
  have hG₂_cont : Continuous G₂ := by
    have harg : Continuous
        (fun z : (Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁) × Set.Icc (0 : ℝ) T ↦
          ((z.2 : ℝ), (X z : ℝ))) :=
      (continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp hX_cont)
    exact (h.continuousOn_p i).comp_continuous harg fun z ↦ ⟨z.2.2, (X z).2⟩
  have hterm_cont : Continuous
      (fun u : Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁ ↦
        g i (projCharFlow T h.theta_le b i u.1 u.2 T : ℝ)) := by
    have harg : Continuous (fun u : Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁ ↦
        (((u.1 : ℝ), T), (u.2 : ℝ))) := by
      fun_prop
    have hp_cont : Continuous (fun u : Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁ ↦
        (projCharFlow T h.theta_le b i u.1 u.2 T : ℝ)) :=
      continuous_subtype_val.comp
        ((continuousOn_projCharFlow h.theta_le h.driftField i).comp_continuous harg
          fun u ↦ ⟨⟨u.1.2, right_mem_Icc.2 hT⟩, mem_univ _⟩)
    exact (h.continuousOn_g i).comp_continuous hp_cont fun u ↦
      (projCharFlow T h.theta_le b i u.1 u.2 T).2
  have hint_cont : Continuous
      (fun u : Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁ ↦
        ∫ τ in (u.1 : ℝ)..T,
          (c τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ) +
            p τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ) * lam τ +
            hjbJumpTerm H αHat φ (Set.projIcc 0 T hT τ) i
              (projCharFlow T h.theta_le b i u.1 u.2 τ))) := by
    obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hG₁_cont.continuousOn
    obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn hG₂_cont.continuousOn
    set B₁ : ℝ := max M₁ 0
    set B₂ : ℝ := max M₂ 0
    have hB₁ : 0 ≤ B₁ := le_max_right _ _
    have hB₂ : 0 ≤ B₂ := le_max_right _ _
    have hbound_int : IntervalIntegrable (fun τ : ℝ ↦ B₁ + B₂ * |(lam : ℝ → ℝ) τ|) volume 0 T :=
      intervalIntegrable_const.add ((intervalIntegrable_lam hT lam).norm.const_mul B₂)
    have hint_u : ∀ u : Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁,
        IntervalIntegrable (fun τ : ℝ ↦
          c τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ) +
            p τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ) * lam τ +
            hjbJumpTerm H αHat φ (Set.projIcc 0 T hT τ) i
              (projCharFlow T h.theta_le b i u.1 u.2 τ)) volume 0 T := by
      intro u
      have hG₁_u : ContinuousOn
          (fun τ : ℝ ↦ c τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ) +
            hjbJumpTerm H αHat φ (Set.projIcc 0 T hT τ) i
              (projCharFlow T h.theta_le b i u.1 u.2 τ)) (Set.Icc 0 T) := by
        intro τ hτ
        have heq : EqOn
            (fun s : ℝ ↦ c s i (projCharFlow T h.theta_le b i u.1 u.2 s : ℝ) +
              hjbJumpTerm H αHat φ (Set.projIcc 0 T hT s) i
                (projCharFlow T h.theta_le b i u.1 u.2 s))
            (fun s : ℝ ↦ G₁ (u, Set.projIcc 0 T hT s)) (Set.Icc 0 T) := by
          intro s hs
          simp only [G₁, X, Set.projIcc_of_mem hT hs]
        exact (hG₁_cont.comp (continuous_const.prodMk continuous_projIcc)).continuousWithinAt.congr
          heq (heq hτ)
      have hG₂_u : ContinuousOn
          (fun τ : ℝ ↦ p τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ)) (Set.Icc 0 T) := by
        intro τ hτ
        have heq : EqOn
            (fun s : ℝ ↦ p s i (projCharFlow T h.theta_le b i u.1 u.2 s : ℝ))
            (fun s : ℝ ↦ G₂ (u, Set.projIcc 0 T hT s)) (Set.Icc 0 T) := by
          intro s hs
          simp only [G₂, X, Set.projIcc_of_mem hT hs]
        exact (hG₂_cont.comp (continuous_const.prodMk continuous_projIcc)).continuousWithinAt.congr
          heq (heq hτ)
      have hi₁ := hG₁_u.intervalIntegrable_of_Icc (μ := volume) hT
      have hi₂ : IntervalIntegrable
          (fun τ : ℝ ↦ p τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ) * lam τ) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
        refine ((integrableOn_lam_Icc lam).mono_set Ioc_subset_Icc_self).bdd_mul (c := B₂)
          ((hG₂_u.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_)
        have hM2_u : |G₂ (u, ⟨τ, Ioc_subset_Icc_self hτ⟩)| ≤ M₂ := by
          simpa [Real.norm_eq_abs] using hM₂ (u, ⟨τ, Ioc_subset_Icc_self hτ⟩) (mem_univ _)
        rw [Real.norm_eq_abs]
        exact hM2_u.trans (le_max_left M₂ 0)
      exact (hi₁.add hi₂).congr (fun τ _ ↦ by ring)
    rw [Metric.continuous_iff]
    intro u₀ ε hε
    have hL1 : 0 ≤ ∫ τ in (0 : ℝ)..T, |(lam : ℝ → ℝ) τ| :=
      intervalIntegral.integral_nonneg_of_forall hT fun τ ↦ abs_nonneg _
    set δ₁ : ℝ := ε / (3 * (T + 1))
    set δ₂ : ℝ := ε / (3 * ((∫ τ in (0 : ℝ)..T, |(lam : ℝ → ℝ) τ|) + 1))
    set η₃ : ℝ := ε / (3 * (B₁ + B₂ * ‖lam‖ + 1))
    set r₃ : ℝ := min 1 (η₃ ^ 2)
    have hδ₁ : 0 < δ₁ := div_pos hε (by positivity)
    have hδ₂ : 0 < δ₂ := div_pos hε (by positivity)
    have hη₃ : 0 < η₃ := div_pos hε (by positivity)
    have hr₃_pos : 0 < r₃ := lt_min zero_lt_one (sq_pos_of_pos hη₃)
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hG₁_cont) δ₁ hδ₁
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hG₂_cont) δ₂ hδ₂
    refine ⟨min r₁ (min r₂ r₃), lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos), fun u hu ↦ ?_⟩
    have hu₁ : dist u u₀ < r₁ := hu.trans_le (min_le_left _ _)
    have hu₂ : dist u u₀ < r₂ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hu₃ : |(u.1 : ℝ) - (u₀.1 : ℝ)| < r₃ := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using
        (le_max_left _ _).trans_lt (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    let F_fn : (Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁) → ℝ → ℝ := fun v τ ↦
      c τ i (projCharFlow T h.theta_le b i v.1 v.2 τ : ℝ) +
        p τ i (projCharFlow T h.theta_le b i v.1 v.2 τ : ℝ) * lam τ +
        hjbJumpTerm H αHat φ (Set.projIcc 0 T hT τ) i
          (projCharFlow T h.theta_le b i v.1 v.2 τ)
    have h0T : (0 : ℝ) ∈ Set.Icc 0 T := left_mem_Icc.2 hT
    have hTT : T ∈ Set.Icc 0 T := right_mem_Icc.2 hT
    have huIcc : ∀ {a b : ℝ}, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T →
        Set.uIcc a b ⊆ Set.uIcc 0 T := fun ha hb ↦
      Set.uIcc_of_le hT ▸ Set.uIcc_subset_Icc ha hb
    have hsplit : (∫ τ in (u.1 : ℝ)..T, F_fn u τ) - (∫ τ in (u₀.1 : ℝ)..T, F_fn u₀ τ) =
        (∫ τ in (u.1 : ℝ)..T, (F_fn u τ - F_fn u₀ τ)) +
          ∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), F_fn u₀ τ := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((hint_u u₀).mono_set (huIcc u.1.2 u₀.1.2))
        ((hint_u u₀).mono_set (huIcc u₀.1.2 hTT))
      have h2 := intervalIntegral.integral_sub
        ((hint_u u).mono_set (huIcc u.1.2 hTT))
        ((hint_u u₀).mono_set (huIcc u.1.2 hTT))
      linarith
    have hterm1 : |∫ τ in (u.1 : ℝ)..T, (F_fn u τ - F_fn u₀ τ)| ≤ 2 * ε / 3 := by
      have hle_int : |∫ τ in (u.1 : ℝ)..T, (F_fn u τ - F_fn u₀ τ)| ≤
          ∫ τ in (u.1 : ℝ)..T, (δ₁ + δ₂ * |(lam : ℝ → ℝ) τ|) := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le
            (f := fun τ ↦ F_fn u τ - F_fn u₀ τ)
            (g := fun τ ↦ δ₁ + δ₂ * |(lam : ℝ → ℝ) τ|) u.1.2.2
            (ae_of_all _ fun τ hτ ↦ by
              have hτ0T : τ ∈ Set.Icc 0 T := ⟨u.1.2.1.trans hτ.1.le, hτ.2⟩
              let τ' : Set.Icc (0 : ℝ) T := ⟨τ, hτ0T⟩
              have hd_z : dist (u, τ') (u₀, τ') < r₁ := by
                simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hu₁
              have hd_z2 : dist (u, τ') (u₀, τ') < r₂ := by
                simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hu₂
              have hg1 : |G₁ (u, τ') - G₁ (u₀, τ')| ≤ δ₁ := by
                simpa only [Real.dist_eq] using (hr₁ hd_z).le
              have hg2 : |G₂ (u, τ') - G₂ (u₀, τ')| ≤ δ₂ := by
                simpa only [Real.dist_eq] using (hr₂ hd_z2).le
              have heq_diff : F_fn u τ - F_fn u₀ τ =
                  (G₁ (u, τ') - G₁ (u₀, τ')) + (G₂ (u, τ') - G₂ (u₀, τ')) * lam τ := by
                simp only [F_fn, G₁, G₂, X, τ', Set.projIcc_of_mem hT hτ0T]
                ring
              change |F_fn u τ - F_fn u₀ τ| ≤ _
              rw [heq_diff]
              calc |(G₁ (u, τ') - G₁ (u₀, τ')) + (G₂ (u, τ') - G₂ (u₀, τ')) * lam τ|
                  ≤ |G₁ (u, τ') - G₁ (u₀, τ')| + |(G₂ (u, τ') - G₂ (u₀, τ')) * lam τ| :=
                    abs_add_le _ _
                _ = |G₁ (u, τ') - G₁ (u₀, τ')| +
                      |G₂ (u, τ') - G₂ (u₀, τ')| * |(lam : ℝ → ℝ) τ| := by
                    rw [abs_mul]
                _ ≤ δ₁ + δ₂ * |(lam : ℝ → ℝ) τ| :=
                    add_le_add hg1 (mul_le_mul_of_nonneg_right hg2 (abs_nonneg _)))
            ((intervalIntegrable_const.add
              ((intervalIntegrable_lam hT lam).norm.const_mul δ₂)).mono_set
              (huIcc u.1.2 hTT))
      have hmono_int : ∫ τ in (u.1 : ℝ)..T, (δ₁ + δ₂ * |(lam : ℝ → ℝ) τ|) ≤
          ∫ τ in (0 : ℝ)..T, (δ₁ + δ₂ * |(lam : ℝ → ℝ) τ|) := by
        have hsub := intervalIntegral.integral_add_adjacent_intervals
          (((intervalIntegrable_const (c := δ₁)).add
            ((intervalIntegrable_lam hT lam).norm.const_mul δ₂)).mono_set
            (huIcc h0T u.1.2))
          (((intervalIntegrable_const (c := δ₁)).add
            ((intervalIntegrable_lam hT lam).norm.const_mul δ₂)).mono_set
            (huIcc u.1.2 hTT))
        have hnn : 0 ≤ ∫ τ in (0 : ℝ)..(u.1 : ℝ), (δ₁ + δ₂ * |(lam : ℝ → ℝ) τ|) :=
          intervalIntegral.integral_nonneg_of_forall u.1.2.1 fun τ ↦ by positivity
        simp only [Real.norm_eq_abs] at hsub
        linarith
      have hval_int : ∫ τ in (0 : ℝ)..T, (δ₁ + δ₂ * |(lam : ℝ → ℝ) τ|) =
          δ₁ * T + δ₂ * ∫ τ in (0 : ℝ)..T, |(lam : ℝ → ℝ) τ| := by
        have hi_abs : IntervalIntegrable (fun τ : ℝ ↦ δ₂ * |(lam : ℝ → ℝ) τ|) volume 0 T := by
          simpa only [Real.norm_eq_abs] using (intervalIntegrable_lam hT lam).norm.const_mul δ₂
        rw [intervalIntegral.integral_add intervalIntegrable_const hi_abs,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T δ₁,
          intervalIntegral.integral_const_mul δ₂ (fun τ ↦ |(lam : ℝ → ℝ) τ|)]
      have h1_le : δ₁ * T ≤ ε / 3 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      have h2_le : δ₂ * ∫ τ in (0 : ℝ)..T, |(lam : ℝ → ℝ) τ| ≤ ε / 3 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hterm2 : |∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), F_fn u₀ τ| < ε / 3 := by
      have hpt_le : ∀ τ ∈ Set.uIcc (u.1 : ℝ) (u₀.1 : ℝ),
          ‖F_fn u₀ τ‖ ≤ B₁ + B₂ * |(lam : ℝ → ℝ) τ| := fun τ hτ ↦ by
        have hτ0T : τ ∈ Set.Icc 0 T := Set.uIcc_subset_Icc u.1.2 u₀.1.2 hτ
        let τ' : Set.Icc (0 : ℝ) T := ⟨τ, hτ0T⟩
        have hb1 : |G₁ (u₀, τ')| ≤ B₁ := by
          have hm : |G₁ (u₀, τ')| ≤ M₁ := by
            simpa [Real.norm_eq_abs] using hM₁ (u₀, τ') (mem_univ _)
          exact hm.trans (le_max_left _ _)
        have hb2 : |G₂ (u₀, τ')| ≤ B₂ := by
          have hm : |G₂ (u₀, τ')| ≤ M₂ := by
            simpa [Real.norm_eq_abs] using hM₂ (u₀, τ') (mem_univ _)
          exact hm.trans (le_max_left _ _)
        have heq : F_fn u₀ τ = G₁ (u₀, τ') + G₂ (u₀, τ') * lam τ := by
          simp only [F_fn, G₁, G₂, X, τ', Set.projIcc_of_mem hT hτ0T]
          ring
        rw [Real.norm_eq_abs, heq]
        calc |G₁ (u₀, τ') + G₂ (u₀, τ') * lam τ|
            ≤ |G₁ (u₀, τ')| + |G₂ (u₀, τ')| * |(lam : ℝ → ℝ) τ| := by
              simpa [abs_mul] using abs_add_le (G₁ (u₀, τ')) (G₂ (u₀, τ') * lam τ)
          _ ≤ B₁ + B₂ * |(lam : ℝ → ℝ) τ| :=
              add_le_add hb1 (mul_le_mul_of_nonneg_right hb2 (abs_nonneg _))
      have habs_le : |∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), F_fn u₀ τ| ≤
          B₁ * |(u₀.1 : ℝ) - (u.1 : ℝ)| +
            B₂ * abs (∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), |(lam : ℝ → ℝ) τ|) := by
        have hb_sub := hbound_int.mono_set (huIcc u.1.2 u₀.1.2)
        have hi_abs : IntervalIntegrable (fun τ : ℝ ↦ |(lam : ℝ → ℝ) τ|) volume
            (u.1 : ℝ) (u₀.1 : ℝ) := by
          simpa only [Real.norm_eq_abs] using
            (intervalIntegrable_lam hT lam).norm.mono_set (huIcc u.1.2 u₀.1.2)
        have hdom : |∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), F_fn u₀ τ| ≤
            abs (∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), (B₁ + B₂ * |(lam : ℝ → ℝ) τ|)) := by
          rcases le_total (u.1 : ℝ) (u₀.1 : ℝ) with hle | hle
          · have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
              (ae_of_all _ fun τ hτ ↦ hpt_le τ (Set.uIcc_of_le hle ▸ Ioc_subset_Icc_self hτ))
              hb_sub
            rw [Real.norm_eq_abs] at h1
            exact h1.trans (le_abs_self _)
          · rw [intervalIntegral.integral_symm (u₀.1 : ℝ) (u.1 : ℝ), abs_neg,
              intervalIntegral.integral_symm (u₀.1 : ℝ) (u.1 : ℝ), abs_neg]
            have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
              (ae_of_all _ fun τ hτ ↦ hpt_le τ (Set.uIcc_of_ge hle ▸ Ioc_subset_Icc_self hτ))
              hb_sub.symm
            rw [Real.norm_eq_abs] at h1
            exact h1.trans (le_abs_self _)
        have heval : ∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), (B₁ + B₂ * |(lam : ℝ → ℝ) τ|) =
            B₁ * ((u₀.1 : ℝ) - (u.1 : ℝ)) +
              B₂ * ∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), |(lam : ℝ → ℝ) τ| := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (hi_abs.const_mul B₂),
            intervalIntegral.integral_const, smul_eq_mul, mul_comm ((u₀.1 : ℝ) - (u.1 : ℝ)) B₁,
            intervalIntegral.integral_const_mul B₂ (fun τ ↦ |(lam : ℝ → ℝ) τ|)]
        rw [heval] at hdom
        calc |∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), F_fn u₀ τ|
            ≤ abs (B₁ * ((u₀.1 : ℝ) - (u.1 : ℝ)) +
                B₂ * ∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), |(lam : ℝ → ℝ) τ|) := hdom
          _ ≤ |B₁ * ((u₀.1 : ℝ) - (u.1 : ℝ))| +
                abs (B₂ * ∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), |(lam : ℝ → ℝ) τ|) := abs_add_le _ _
          _ = B₁ * |(u₀.1 : ℝ) - (u.1 : ℝ)| +
                B₂ * abs (∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), |(lam : ℝ → ℝ) τ|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg hB₁, abs_of_nonneg hB₂]
      have hcs_sub := intervalIntegral_abs_lam_sub_le lam u.1.2 u₀.1.2
      have hdiff_lt : |(u₀.1 : ℝ) - (u.1 : ℝ)| < r₃ := by
        rwa [abs_sub_comm]
      have hsqrt_le : Real.sqrt |(u₀.1 : ℝ) - (u.1 : ℝ)| ≤ η₃ := by
        have hsq : |(u₀.1 : ℝ) - (u.1 : ℝ)| ≤ η₃ ^ 2 := hdiff_lt.le.trans (min_le_right _ _)
        simpa [Real.sqrt_sq hη₃.le] using Real.sqrt_le_sqrt hsq
      have hlin_le : |(u₀.1 : ℝ) - (u.1 : ℝ)| ≤ η₃ := by
        have hle1 : |(u₀.1 : ℝ) - (u.1 : ℝ)| ≤ 1 := hdiff_lt.le.trans (min_le_left _ _)
        have hsq_le : |(u₀.1 : ℝ) - (u.1 : ℝ)| ≤ Real.sqrt |(u₀.1 : ℝ) - (u.1 : ℝ)| := by
          have := Real.mul_self_sqrt (abs_nonneg ((u₀.1 : ℝ) - (u.1 : ℝ)))
          nlinarith [Real.sqrt_nonneg |(u₀.1 : ℝ) - (u.1 : ℝ)|]
        exact hsq_le.trans hsqrt_le
      have htot_le : B₁ * |(u₀.1 : ℝ) - (u.1 : ℝ)| +
          B₂ * (Real.sqrt |(u₀.1 : ℝ) - (u.1 : ℝ)| * ‖lam‖) < ε / 3 := by
        have hmul1 : B₁ * |(u₀.1 : ℝ) - (u.1 : ℝ)| ≤ B₁ * η₃ :=
          mul_le_mul_of_nonneg_left hlin_le hB₁
        have hmul2 : B₂ * (Real.sqrt |(u₀.1 : ℝ) - (u.1 : ℝ)| * ‖lam‖) ≤ B₂ * (η₃ * ‖lam‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg lam)) hB₂
        have hsum : (B₁ + B₂ * ‖lam‖) * η₃ < ε / 3 := by
          rw [show (B₁ + B₂ * ‖lam‖) * η₃ = ((B₁ + B₂ * ‖lam‖) * ε) /
              (3 * (B₁ + B₂ * ‖lam‖ + 1)) by simp only [η₃]; ring]
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [norm_nonneg lam]
        linarith
      exact habs_le.trans_lt
        ((add_le_add_right (mul_le_mul_of_nonneg_left hcs_sub hB₂) _).trans_lt htot_le)
    rw [Real.dist_eq, hsplit]
    calc |(∫ τ in (u.1 : ℝ)..T, (F_fn u τ - F_fn u₀ τ)) + ∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), F_fn u₀ τ|
        ≤ |∫ τ in (u.1 : ℝ)..T, (F_fn u τ - F_fn u₀ τ)| +
            |∫ τ in (u.1 : ℝ)..(u₀.1 : ℝ), F_fn u₀ τ| := abs_add_le _ _
      _ < 2 * ε / 3 + ε / 3 := add_lt_add_of_le_of_lt hterm1 hterm2
      _ = ε := by ring
  have hcomb : Continuous (fun u : Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁ ↦
      (∫ τ in (u.1 : ℝ)..T,
        (c τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ) +
          p τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ) * lam τ +
          hjbJumpTerm H αHat φ (Set.projIcc 0 T hT τ) i
            (projCharFlow T h.theta_le b i u.1 u.2 τ))) +
        g i (projCharFlow T h.theta_le b i u.1 u.2 T : ℝ)) :=
    hint_cont.add hterm_cont
  have hproj_cont : Continuous (fun q : HJBStateDomain I T θ₀ θ₁ ↦ (q.1, q.2.2)) := by
    fun_prop
  have hcomb_at : ContinuousAt (fun q : HJBStateDomain I T θ₀ θ₁ ↦
      (∫ τ in (q.1 : ℝ)..T,
        (c τ i (projCharFlow T h.theta_le b i q.1 q.2.2 τ : ℝ) +
          p τ i (projCharFlow T h.theta_le b i q.1 q.2.2 τ : ℝ) * lam τ +
          hjbJumpTerm H αHat φ (Set.projIcc 0 T hT τ) i
            (projCharFlow T h.theta_le b i q.1 q.2.2 τ))) +
        g i (projCharFlow T h.theta_le b i q.1 q.2.2 T : ℝ)) q₀ :=
    (hcomb.comp hproj_cont).continuousAt
  refine hcomb_at.congr ?_
  filter_upwards [hmode_ev] with q hq
  simp [hjbMildOpEval, i, hq]

/-- Repaired mild HJB integral operator (`\eqref{e:PhiInt}`, lines 300–309) mapping
`C(HJBStateDomain I T θ₀ θ₁, ℝ)` to itself. -/
@[expose] def hjbIntegralOp {I : Type*} [Fintype I] [DecidableEq I] {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (lam : L2Interval T) (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) :
    C(HJBStateDomain I T θ₀ θ₁, ℝ) :=
  ⟨hjbMildOpEval h.nonneg_T h.theta_le b c p g (jumpHamiltonian l) αHat lam φ,
    continuous_hjbMildOpEval h
      (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_jumpHamiltonian h.jumpCost x).continuousAt)
      lam φ⟩

/-- Defining formula for `hjbIntegralOp` evaluated at any state point `(t, i, θ)`. -/
theorem hjbIntegralOp_def {I : Type*} [Fintype I] [DecidableEq I] {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (lam : L2Interval T) (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ))
    {t θ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (i : I) (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    hjbIntegralOp h lam φ (hjbStatePt ht i hθ) =
      (∫ τ in t..T,
        (c τ i (charFlow b T i t θ τ) + p τ i (charFlow b T i t θ τ) * lam τ +
          ∑ j ∈ Finset.univ.erase i,
            (-jumpHamiltonian l
              (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)) -
              αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i t θ τ) i j *
                (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                  extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ))))) +
        g i (charFlow b T i t θ T) := by
  have hT_eq : (projCharFlow T h.theta_le b i t θ T : ℝ) = charFlow b T i t θ T :=
    projCharFlow_coe_eq h.theta_le h.driftField (fun s hs j ↦ h.bdry hs j) i
      ht (right_mem_Icc.2 h.nonneg_T) ht.2 hθ
  have hint_eq :
      (∫ τ in t..T,
        (c τ i (projCharFlow T h.theta_le b i t θ τ : ℝ) +
          p τ i (projCharFlow T h.theta_le b i t θ τ : ℝ) * lam τ +
          hjbJumpTerm (jumpHamiltonian l) αHat φ (Set.projIcc 0 T h.nonneg_T τ) i
            (projCharFlow T h.theta_le b i t θ τ))) =
      (∫ τ in t..T,
        (c τ i (charFlow b T i t θ τ) + p τ i (charFlow b T i t θ τ) * lam τ +
          ∑ j ∈ Finset.univ.erase i,
            (-jumpHamiltonian l
              (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)) -
              αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i t θ τ) i j *
                (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                  extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ))))) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.2] at hτ
    have hτ0T : τ ∈ Set.Icc 0 T := ⟨ht.1.trans hτ.1, hτ.2⟩
    have hx_eq : (projCharFlow T h.theta_le b i t θ τ : ℝ) = charFlow b T i t θ τ :=
      projCharFlow_coe_eq h.theta_le h.driftField (fun s hs j ↦ h.bdry hs j) i
        ht hτ0T hτ.1 hθ
    have hx_mem : charFlow b T i t θ τ ∈ Set.Icc θ₀ θ₁ :=
      charFlow_mem_Icc h.driftField i (fun s hs ↦ h.bdry hs i) ht hτ0T hτ.1 hθ
    have hx_sub : projCharFlow T h.theta_le b i t θ τ = ⟨charFlow b T i t θ τ, hx_mem⟩ :=
      Subtype.ext hx_eq
    simp only [hjbJumpTerm, extendHJBValue, hx_sub, Set.projIcc_of_mem h.theta_le hx_mem]
  change hjbMildOpEval h.nonneg_T h.theta_le b c p g (jumpHamiltonian l) αHat lam φ
    (hjbStatePt ht i hθ) = _
  simp only [hjbMildOpEval, hjbStatePt, Equiv.symm_apply_apply]
  rw [hint_eq, hT_eq]

@[simp, grind =]
theorem hjbIntegralOp_apply {I : Type*} [Fintype I] [DecidableEq I] {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (lam : L2Interval T) (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ))
    {t θ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (i : I) (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    hjbIntegralOp h lam φ (hjbStatePt ht i hθ) =
      (∫ τ in t..T,
        (c τ i (charFlow b T i t θ τ) + p τ i (charFlow b T i t θ τ) * lam τ +
          ∑ j ∈ Finset.univ.erase i,
            (-jumpHamiltonian l
              (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)) -
              αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i t θ τ) i j *
                (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                  extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ))))) +
        g i (charFlow b T i t θ T) :=
  hjbIntegralOp_def h lam φ ht i hθ

/-- Local Lipschitz bound for `jumpHamiltonian l` on `(-∞, R]`:
`|H(x) - H(y)| ≤ jumpOptRate l R * |x - y|` for all `x, y ≤ R`. -/
theorem abs_jumpHamiltonian_sub_le {μ_l C_l : ℝ} {l : ℝ → ℝ} (hl : IsJumpCost μ_l C_l l)
    {R x y : ℝ} (hx : x ≤ R) (hy : y ≤ R) :
    |jumpHamiltonian l x - jumpHamiltonian l y| ≤ jumpOptRate l R * |x - y| := by
  have h1 := convex_Iic R |>.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := jumpHamiltonian l) (f' := jumpOptRate l)
    (fun z _ ↦ (hasDerivAt_jumpHamiltonian hl z).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (jumpOptRate_nonneg hl z)]
      exact monotone_jumpOptRate hl hz)
    hy hx
  simpa only [Real.norm_eq_abs] using h1

/-- Interval integrability of the mild HJB integrand on `0..T` for any continuous Hamiltonian
`H`. -/
theorem intervalIntegrable_hjbMildOp {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {H : ℝ → ℝ} (hH : Continuous H) (lam : L2Interval T)
    (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ))
    (i : I) (u : Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁) :
    IntervalIntegrable (fun τ : ℝ ↦
      c τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ) +
        p τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ) * lam τ +
        hjbJumpTerm H αHat φ (Set.projIcc 0 T h.nonneg_T τ) i
          (projCharFlow T h.theta_le b i u.1 u.2 τ)) volume 0 T := by
  have hT : 0 ≤ T := h.nonneg_T
  let X : Set.Icc (0 : ℝ) T → Set.Icc θ₀ θ₁ :=
    fun s ↦ projCharFlow T h.theta_le b i u.1 u.2 s
  have hX_cont : Continuous X := by
    have harg : Continuous (fun s : Set.Icc (0 : ℝ) T ↦ (((u.1 : ℝ), (s : ℝ)), (u.2 : ℝ))) := by
      fun_prop
    exact (continuousOn_projCharFlow h.theta_le h.driftField i).comp_continuous harg
      fun s ↦ ⟨⟨u.1.2, s.2⟩, mem_univ _⟩
  have hG₁_u : ContinuousOn
      (fun τ : ℝ ↦ c τ i (X (Set.projIcc 0 T hT τ) : ℝ) +
        hjbJumpTerm H αHat φ (Set.projIcc 0 T hT τ) i (X (Set.projIcc 0 T hT τ)))
      (Set.Icc 0 T) := by
    have hc_cont : Continuous (fun s : Set.Icc (0 : ℝ) T ↦ c s i (X s : ℝ)) :=
      (h.continuousOn_c i).comp_continuous
        ((continuous_subtype_val).prodMk (continuous_subtype_val.comp hX_cont))
        fun s ↦ ⟨s.2, (X s).2⟩
    have hj_cont : Continuous (fun s : Set.Icc (0 : ℝ) T ↦ hjbJumpTerm H αHat φ s i (X s)) :=
      (continuous_hjbJumpTerm hH αHat φ i).comp (continuous_id.prodMk hX_cont)
    exact ((hc_cont.add hj_cont).comp (continuous_projIcc (h := hT))).continuousOn.congr
      fun τ hτ ↦ by simp [Set.projIcc_of_mem hT hτ]
  have hG₂_u : ContinuousOn
      (fun τ : ℝ ↦ p τ i (X (Set.projIcc 0 T hT τ) : ℝ)) (Set.Icc 0 T) := by
    have hp_cont : Continuous (fun s : Set.Icc (0 : ℝ) T ↦ p s i (X s : ℝ)) :=
      (h.continuousOn_p i).comp_continuous
        ((continuous_subtype_val).prodMk (continuous_subtype_val.comp hX_cont))
        fun s ↦ ⟨s.2, (X s).2⟩
    exact (hp_cont.comp (continuous_projIcc (h := hT))).continuousOn.congr
      fun τ hτ ↦ by simp [Set.projIcc_of_mem hT hτ]
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hG₂_u
  have hi₁ : IntervalIntegrable
      (fun τ : ℝ ↦ c τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ) +
        hjbJumpTerm H αHat φ (Set.projIcc 0 T hT τ) i
          (projCharFlow T h.theta_le b i u.1 u.2 τ)) volume 0 T := by
    refine (hG₁_u.intervalIntegrable_of_Icc (μ := volume) hT).congr fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le hT] at hτ
    simp only [X, Set.projIcc_of_mem hT (Ioc_subset_Icc_self hτ)]
  have hi₂ : IntervalIntegrable
      (fun τ : ℝ ↦ p τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ) * lam τ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hp_meas : AEStronglyMeasurable
        (fun τ : ℝ ↦ p τ i (projCharFlow T h.theta_le b i u.1 u.2 τ : ℝ))
        (volume.restrict (Set.Ioc 0 T)) := by
      refine ((hG₂_u.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).congr ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
      simp only [X, Set.projIcc_of_mem hT (Ioc_subset_Icc_self hτ)]
    refine ((integrableOn_lam_Icc lam).mono_set Ioc_subset_Icc_self).bdd_mul (c := max M₂ 0)
      hp_meas (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_)
    have hτIcc : τ ∈ Set.Icc 0 T := Ioc_subset_Icc_self hτ
    have hm : |p τ i (X (Set.projIcc 0 T hT τ) : ℝ)| ≤ M₂ := by
      simpa [Real.norm_eq_abs] using hM₂ τ hτIcc
    simp only [X, Set.projIcc_of_mem hT hτIcc, Real.norm_eq_abs] at hm ⊢
    exact hm.trans (le_max_left M₂ 0)
  exact (hi₁.add hi₂).congr (fun τ _ ↦ by ring)

/-- Globally Lipschitz truncation of `jumpHamiltonian l` clamping its argument to `[-2R, 2R]`. -/
@[expose] def truncJumpHamiltonian (l : ℝ → ℝ) (R x : ℝ) : ℝ :=
  jumpHamiltonian l (max (-2 * R) (min (2 * R) x))

theorem truncJumpHamiltonian_nonneg {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) (R x : ℝ) :
    0 ≤ truncJumpHamiltonian l R x :=
  jumpHamiltonian_nonneg hl _

theorem truncJumpHamiltonian_of_nonpos {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) {R x : ℝ} (hR : 0 ≤ R) (hx : x ≤ 0) :
    truncJumpHamiltonian l R x = 0 := by
  refine jumpHamiltonian_of_le hl ?_
  have hmin : min (2 * R) x ≤ 0 := (min_le_right _ _).trans hx
  have hmax : max (-2 * R) (min (2 * R) x) ≤ 0 := max_le (by linarith) hmin
  exact hmax.trans hl.deriv_zero_nonneg

theorem truncJumpHamiltonian_eq_of_abs_le (l : ℝ → ℝ) {R x : ℝ} (hx : |x| ≤ 2 * R) :
    truncJumpHamiltonian l R x = jumpHamiltonian l x := by
  rw [abs_le] at hx
  simp [truncJumpHamiltonian, min_eq_right hx.2, max_eq_right hx.1]

theorem lipschitz_truncJumpHamiltonian {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) {R : ℝ} (hR : 0 ≤ R) (x y : ℝ) :
    |truncJumpHamiltonian l R x - truncJumpHamiltonian l R y| ≤
      jumpOptRate l (2 * R) * |x - y| := by
  set cx : ℝ := max (-2 * R) (min (2 * R) x)
  set cy : ℝ := max (-2 * R) (min (2 * R) y)
  have hcx : cx ≤ 2 * R := max_le (by linarith) (min_le_left _ _)
  have hcy : cy ≤ 2 * R := max_le (by linarith) (min_le_left _ _)
  have hclamp : |cx - cy| ≤ |x - y| := by
    have hmin_le : |min (2 * R) x - min (2 * R) y| ≤ |x - y| := by
      rcases le_total (2 * R) x with hx1 | hx1 <;> rcases le_total (2 * R) y with hy1 | hy1
      · simp [min_eq_left hx1, min_eq_left hy1]
      · rw [min_eq_left hx1, min_eq_right hy1, abs_of_nonneg (sub_nonneg.2 hy1),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right hx1, min_eq_left hy1, abs_of_nonpos (sub_nonpos.2 hx1),
          abs_of_nonpos (by linarith)]
        linarith
      · simp [min_eq_right hx1, min_eq_right hy1]
    rcases le_total (-2 * R) (min (2 * R) x) with hx2 | hx2 <;>
      rcases le_total (-2 * R) (min (2 * R) y) with hy2 | hy2
    · simpa [cx, cy, max_eq_right hx2, max_eq_right hy2] using hmin_le
    · rw [show cx = min (2 * R) x from max_eq_right hx2,
        show cy = -2 * R from max_eq_left hy2,
        abs_of_nonneg (sub_nonneg.2 hx2)]
      have habs : |min (2 * R) x - min (2 * R) y| = min (2 * R) x - min (2 * R) y :=
        abs_of_nonneg (by linarith)
      linarith
    · rw [show cx = -2 * R from max_eq_left hx2,
        show cy = min (2 * R) y from max_eq_right hy2,
        abs_of_nonpos (sub_nonpos.2 hy2)]
      have habs : |min (2 * R) x - min (2 * R) y| = -(min (2 * R) x - min (2 * R) y) :=
        abs_of_nonpos (by linarith)
      linarith
    · simp [cx, cy, max_eq_left hx2, max_eq_left hy2]
  exact (abs_jumpHamiltonian_sub_le hl hcx hcy).trans
    (mul_le_mul_of_nonneg_left hclamp (jumpOptRate_nonneg hl _))

theorem continuous_truncJumpHamiltonian {I : Type*} [Fintype I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) {R : ℝ} (hR : 0 ≤ R) :
    Continuous (truncJumpHamiltonian l R) :=
  Metric.continuous_iff.2 fun x ε hε ↦ by
    set L := jumpOptRate l (2 * R)
    refine ⟨ε / (L + 1), div_pos hε (by linarith [jumpOptRate_nonneg h.jumpCost (2 * R)]),
      fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hL_nn : 0 ≤ L := jumpOptRate_nonneg h.jumpCost (2 * R)
    calc |truncJumpHamiltonian l R y - truncJumpHamiltonian l R x|
        ≤ L * |y - x| := lipschitz_truncJumpHamiltonian h.jumpCost hR y x
      _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := by field_simp [(by linarith : L + 1 ≠ 0)]

/-- Truncated mild HJB integral operator using `truncJumpHamiltonian l R`. -/
@[expose] def hjbTruncOp {I : Type*} [Fintype I] [DecidableEq I] {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (R : ℝ) (lam : L2Interval T) (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) :
    C(HJBStateDomain I T θ₀ θ₁, ℝ) :=
  ⟨hjbMildOpEval h.nonneg_T h.theta_le b c p g (truncJumpHamiltonian l R) αHat lam φ,
    continuous_hjbMildOpEval h
      (Metric.continuous_iff.2 fun x ε hε ↦ by
        rcases le_or_gt R 0 with hR | hR
        · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
          have hc : ∀ z : ℝ, max (-2 * R) (min (2 * R) z) = -2 * R := fun z ↦
            max_eq_left ((min_le_left _ _).trans (by linarith))
          have h1 : truncJumpHamiltonian l R y = jumpHamiltonian l (-2 * R) := by
            simp only [truncJumpHamiltonian, hc y]
          have h2 : truncJumpHamiltonian l R x = jumpHamiltonian l (-2 * R) := by
            simp only [truncJumpHamiltonian, hc x]
          simpa [Real.dist_eq, h1, h2] using hε
        · exact Metric.continuous_iff.1 (continuous_truncJumpHamiltonian h hR.le) x ε hε)
      lam φ⟩

/-- Characteristic semigroup segment identity for any fixed point of `hjbTruncOp h R lam`. -/
theorem hjbTruncOp_char_seg {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {R : ℝ} (hR : 0 ≤ R) (lam : L2Interval T)
    {φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)} (hφ : hjbTruncOp h R lam φ = φ)
    {t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) (hts : t ≤ s)
    (i : I) {θ : ℝ} (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    φ (hjbStatePt ht i hθ) =
      (∫ τ in t..s,
        (c τ i (charFlow b T i t θ τ) + p τ i (charFlow b T i t θ τ) * lam τ +
          ∑ j ∈ Finset.univ.erase i,
            (-truncJumpHamiltonian l R
              (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)) -
              αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i t θ τ) i j *
                (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                  extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ))))) +
        φ (hjbStatePt hs i
          (charFlow_mem_Icc h.driftField i (fun _ hr ↦ h.bdry hr i) ht hs hts hθ)) := by
  set θ_s := charFlow b T i t θ s
  have hθ_s : θ_s ∈ Set.Icc θ₀ θ₁ :=
    charFlow_mem_Icc h.driftField i (fun r hr ↦ h.bdry hr i) ht hs hts hθ
  have heval_pt : ∀ {r x : ℝ} (hr : r ∈ Set.Icc 0 T) (hx : x ∈ Set.Icc θ₀ θ₁),
      φ (hjbStatePt hr i hx) =
        (∫ τ in r..T,
          (c τ i (charFlow b T i r x τ) + p τ i (charFlow b T i r x τ) * lam τ +
            ∑ j ∈ Finset.univ.erase i,
              (-truncJumpHamiltonian l R
                (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i r x τ) -
                  extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i r x τ)) -
                αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i r x τ) i j *
                  (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i r x τ) -
                    extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i r x τ))))) +
          g i (charFlow b T i r x T) := by
    intro r x hr hx
    conv_lhs => rw [← hφ]
    change hjbMildOpEval h.nonneg_T h.theta_le b c p g (truncJumpHamiltonian l R) αHat lam φ
      (hjbStatePt hr i hx) = _
    have hT_eq : (projCharFlow T h.theta_le b i r x T : ℝ) = charFlow b T i r x T :=
      projCharFlow_coe_eq h.theta_le h.driftField (fun u hu j ↦ h.bdry hu j) i
        hr (right_mem_Icc.2 h.nonneg_T) hr.2 hx
    simp only [hjbMildOpEval, hjbStatePt, Equiv.symm_apply_apply, hT_eq, add_left_inj]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr.2] at hτ
    have hτ0T : τ ∈ Set.Icc 0 T := ⟨hr.1.trans hτ.1, hτ.2⟩
    have hx_eq : (projCharFlow T h.theta_le b i r x τ : ℝ) = charFlow b T i r x τ :=
      projCharFlow_coe_eq h.theta_le h.driftField (fun u hu j ↦ h.bdry hu j) i
        hr hτ0T hτ.1 hx
    have hx_mem : charFlow b T i r x τ ∈ Set.Icc θ₀ θ₁ :=
      charFlow_mem_Icc h.driftField i (fun u hu ↦ h.bdry hu i) hr hτ0T hτ.1 hx
    have hx_sub : projCharFlow T h.theta_le b i r x τ = ⟨charFlow b T i r x τ, hx_mem⟩ :=
      Subtype.ext hx_eq
    simp only [hjbJumpTerm, extendHJBValue, hx_sub, Set.projIcc_of_mem h.theta_le hx_mem]
  rw [heval_pt ht hθ, heval_pt hs hθ_s]
  have hg_eq : g i (charFlow b T i s θ_s T) = g i (charFlow b T i t θ T) := by
    rw [charFlow_comp h.driftField i ht hs (right_mem_Icc.2 h.nonneg_T) θ]
  have hint_sT :
      (∫ τ in s..T,
        (c τ i (charFlow b T i s θ_s τ) + p τ i (charFlow b T i s θ_s τ) * lam τ +
          ∑ j ∈ Finset.univ.erase i,
            (-truncJumpHamiltonian l R
              (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i s θ_s τ) -
                extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i s θ_s τ)) -
              αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i s θ_s τ) i j *
                (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i s θ_s τ) -
                  extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i s θ_s τ))))) =
      (∫ τ in s..T,
        (c τ i (charFlow b T i t θ τ) + p τ i (charFlow b T i t θ τ) * lam τ +
          ∑ j ∈ Finset.univ.erase i,
            (-truncJumpHamiltonian l R
              (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)) -
              αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i t θ τ) i j *
                (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                  extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ))))) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hs.2] at hτ
    have hτ0T : τ ∈ Set.Icc 0 T := ⟨hs.1.trans hτ.1, hτ.2⟩
    rw [charFlow_comp h.driftField i ht hs hτ0T θ]
  have hint_base : IntervalIntegrable (fun τ : ℝ ↦
      c τ i (charFlow b T i t θ τ) + p τ i (charFlow b T i t θ τ) * lam τ +
        ∑ j ∈ Finset.univ.erase i,
          (-truncJumpHamiltonian l R
            (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
              extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)) -
            αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i t θ τ) i j *
              (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ))))
      volume t T := by
    have hsub : Set.uIcc t T ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le h.nonneg_T]; exact Set.uIcc_subset_Icc ht (right_mem_Icc.2 h.nonneg_T)
    refine ((intervalIntegrable_hjbMildOp h (continuous_truncJumpHamiltonian h hR)
      lam φ i (⟨t, ht⟩, ⟨θ, hθ⟩)).mono_set hsub).congr fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le ht.2] at hτ
    have hτ0T : τ ∈ Set.Icc 0 T := ⟨ht.1.trans hτ.1.le, hτ.2⟩
    have hx_eq : (projCharFlow T h.theta_le b i t θ τ : ℝ) = charFlow b T i t θ τ :=
      projCharFlow_coe_eq h.theta_le h.driftField (fun u hu j ↦ h.bdry hu j) i
        ht hτ0T hτ.1.le hθ
    have hx_mem : charFlow b T i t θ τ ∈ Set.Icc θ₀ θ₁ :=
      charFlow_mem_Icc h.driftField i (fun u hu ↦ h.bdry hu i) ht hτ0T hτ.1.le hθ
    have hx_sub : projCharFlow T h.theta_le b i t θ τ = ⟨charFlow b T i t θ τ, hx_mem⟩ :=
      Subtype.ext hx_eq
    simp only [hjbJumpTerm, extendHJBValue, hx_sub, Set.projIcc_of_mem h.theta_le hx_mem]
  have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
    (hint_base.mono_set (by
      rw [Set.uIcc_of_le hts, Set.uIcc_of_le ht.2]
      exact Set.Icc_subset_Icc_right hs.2))
    (hint_base.mono_set (by
      rw [Set.uIcc_of_le hs.2, Set.uIcc_of_le ht.2]
      exact Set.Icc_subset_Icc_left hts))
  rw [hint_sT, hg_eq, ← hsplit_int]
  ring

/-- Whenever `‖φ‖ ≤ R`, `hjbTruncOp h R lam φ` agrees identically with `hjbIntegralOp h lam φ`. -/
theorem hjbTruncOp_eq_hjbIntegralOp_of_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (lam : L2Interval T) {R : ℝ} {φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)} (hφ : ‖φ‖ ≤ R) :
    hjbTruncOp h R lam φ = hjbIntegralOp h lam φ := by
  ext q
  change hjbMildOpEval h.nonneg_T h.theta_le b c p g (truncJumpHamiltonian l R) αHat lam φ q =
    hjbMildOpEval h.nonneg_T h.theta_le b c p g (jumpHamiltonian l) αHat lam φ q
  let i : I := (equivDiscreteIdx I).symm q.2.1
  simp only [hjbMildOpEval, add_left_inj]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  congr 1
  simp only [hjbJumpTerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  refine truncJumpHamiltonian_eq_of_abs_le l ?_
  have h1 : |φ ⟨Set.projIcc 0 T h.nonneg_T τ, equivDiscreteIdx I i,
      projCharFlow T h.theta_le b i q.1 q.2.2 τ⟩| ≤ ‖φ‖ :=
    ContinuousMap.norm_coe_le_norm φ _
  have h2 : |φ ⟨Set.projIcc 0 T h.nonneg_T τ, equivDiscreteIdx I j,
      projCharFlow T h.theta_le b i q.1 q.2.2 τ⟩| ≤ ‖φ‖ :=
    ContinuousMap.norm_coe_le_norm φ _
  have htri := abs_sub_le
    (φ ⟨Set.projIcc 0 T h.nonneg_T τ, equivDiscreteIdx I i,
      projCharFlow T h.theta_le b i q.1 q.2.2 τ⟩) 0
    (φ ⟨Set.projIcc 0 T h.nonneg_T τ, equivDiscreteIdx I j,
      projCharFlow T h.theta_le b i q.1 q.2.2 τ⟩)
  simp only [sub_zero, zero_sub, abs_neg] at htri
  linarith

end HJBOperator

end Papers.arxiv_2511_01500.MeanFieldPDMP
