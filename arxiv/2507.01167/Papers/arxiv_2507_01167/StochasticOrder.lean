/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar JordÃ, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Topology.Instances.Matrix

/-!
# Stochastic Order Calculus and CUE First-Order Condition

Formalizes stochastic boundedness (`IsBigOInProb`, `IsLittleOInProb`), matrix square-root
inversion (`inv_cfc_sqrt_mul_self_real`), and the CUE criterion Fréchet derivative
(`cueCriterion_hasFDerivAt`, `cueCriterion_fderiv_at_null`, `subsetARStat_le_cueCriterion`) for
`arXiv:2507.01167v1` under standard Lean axioms.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Appendix B.5, `subsec:Derivation-of-CUE` (L2077–2137): `cueCriterion_hasFDerivAt`,
    `cueCriterion_fderiv_at_null`.
  * Section 3, `eq:CUAR` (L352, L1611): `subsetARStat_le_cueCriterion`.

## Formalization notes

* `eq:Lambda_hat` (L618) vs `L2118–2135`: the Fréchet derivative contracts with `lambdaHatTwo` via
  even kernel symmetry (`k(x) = k(-x)`).
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

/-! ### 1. Stochastic Order Definitions (`O_p`, `o_p`), Matrix Continuity, and CLT Rate Bridges -/

section StochasticOrder

variable {Ω : Type*} [MeasurableSpace Ω] {E E₁ E₂ F : Type*} {P : ℕ → Measure Ω}

/-- Stochastic boundedness `X_n = O_p(r_n)` along `atTop`: for every `η > 0`, there exists `M > 0`
such that eventually `(P n).real {ω | M * |r n| ≤ ‖X n ω‖} ≤ η`. -/
def IsBigOInProb [NormedAddCommGroup E] (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (r : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, (P n).real {ω | M * |r n| ≤ ‖X n ω‖} ≤ η

/-- Stochastic asymptotic negligibility `X_n = o_p(r_n)` along `atTop`: for every `ε > 0`,
`(P n).real {ω | ε * |r n| ≤ ‖X n ω‖} → 0`. -/
def IsLittleOInProb [NormedAddCommGroup E]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε * |r n| ≤ ‖X n ω‖}) atTop (𝓝 0)

theorem isBigOInProb_def [NormedAddCommGroup E] (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (r : ℕ → ℝ) :
    IsBigOInProb P X r = (∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, (P n).real {ω | M * |r n| ≤ ‖X n ω‖} ≤ η) := rfl

theorem isLittleOInProb_def [NormedAddCommGroup E]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (r : ℕ → ℝ) :
    IsLittleOInProb P X r =
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε * |r n| ≤ ‖X n ω‖}) atTop (𝓝 0)) := rfl

/-- Equivalence between `IsLittleOInProb P X 1` and tail-probability convergence to zero. -/
theorem isLittleOInProb_one_iff [NormedAddCommGroup E] (P : ℕ → Measure Ω) (X : ℕ → Ω → E) :
    IsLittleOInProb P X 1 ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖X n ω‖}) atTop (𝓝 0) := by
  simp [IsLittleOInProb]

/-- Pointwise congruence in function argument for `IsBigOInProb`. -/
theorem IsBigOInProb.congr_fun [NormedAddCommGroup E] {X Y : ℕ → Ω → E} {r : ℕ → ℝ}
    (h : IsBigOInProb P X r) (heq : ∀ n ω, X n ω = Y n ω) : IsBigOInProb P Y r := by
  simpa only [show X = Y from funext fun n ↦ funext fun ω ↦ heq n ω] using h

/-- Pointwise congruence in function argument for `IsLittleOInProb`. -/
theorem IsLittleOInProb.congr_fun [NormedAddCommGroup E] {X Y : ℕ → Ω → E} {r : ℕ → ℝ}
    (h : IsLittleOInProb P X r) (heq : ∀ n ω, X n ω = Y n ω) : IsLittleOInProb P Y r := by
  simpa only [show X = Y from funext fun n ↦ funext fun ω ↦ heq n ω] using h

/-- Rate-sequence congruence for `IsBigOInProb`. -/
theorem IsBigOInProb.congr_rate [NormedAddCommGroup E] {X : ℕ → Ω → E} {r r' : ℕ → ℝ}
    (h : IsBigOInProb P X r) (heq : r = r') : IsBigOInProb P X r' := heq ▸ h

/-- Rate-sequence congruence for `IsLittleOInProb`. -/
theorem IsLittleOInProb.congr_rate [NormedAddCommGroup E] {X : ℕ → Ω → E} {r r' : ℕ → ℝ}
    (h : IsLittleOInProb P X r) (heq : r = r') : IsLittleOInProb P X r' := heq ▸ h

/-- Every `o_p(r_n)` sequence is `O_p(r_n)`. -/
theorem IsLittleOInProb.isBigOInProb [NormedAddCommGroup E] {X : ℕ → Ω → E} {r : ℕ → ℝ}
    (h : IsLittleOInProb P X r) : IsBigOInProb P X r := fun η hη ↦
  ⟨1, zero_lt_one, ((tendsto_order.mp (h 1 zero_lt_one)).2 η hη).mono fun _ ↦ le_of_lt⟩

/-- Convergence in probability to a constant `c` (`X_n - c = o_p(1)`) implies `X_n = O_p(1)`. -/
theorem isBigOInProb_one_of_tendsto [NormedAddCommGroup E] [∀ n, IsFiniteMeasure (P n)]
    {X : ℕ → Ω → E} {c : E} (h : IsLittleOInProb P (fun n ω ↦ X n ω - c) 1) :
    IsBigOInProb P X 1 := fun η hη ↦ by
  obtain ⟨M, _, hev⟩ := h.isBigOInProb η hη
  refine ⟨M + ‖c‖ + 1, by positivity, hev.mono fun n hn ↦
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans hn⟩
  simp only [Pi.one_apply, abs_one, mul_one, Set.mem_ofPred_eq] at hω ⊢
  linarith [norm_le_norm_sub_add (X n ω) c]

/-- Any sequence whose norm is eventually uniformly bounded by a constant is `O_p(1)`. -/
theorem isBigOInProb_one_of_eventually_le [NormedAddCommGroup E] (P : ℕ → Measure Ω)
    {X : ℕ → Ω → E} {C : ℝ} (hC : 0 ≤ C) (hle : ∀ᶠ n in atTop, ∀ ω, ‖X n ω‖ ≤ C) :
    IsBigOInProb P X 1 := fun _ hη ↦ ⟨C + 1, by positivity, hle.mono fun n hn ↦ by
  rw [show {ω | (C + 1) * |(1 : ℕ → ℝ) n| ≤ ‖X n ω‖} = ∅ by
    ext ω; simp [not_le.mpr (lt_of_le_of_lt (hn ω) (lt_add_one C))], measureReal_empty]
  exact hη.le⟩

/-- Sum of two `O_p(r_n)` sequences is `O_p(r_n)`. -/
theorem IsBigOInProb.add [NormedAddCommGroup E] [∀ n, IsFiniteMeasure (P n)]
    {X Y : ℕ → Ω → E} {r : ℕ → ℝ} (hX : IsBigOInProb P X r) (hY : IsBigOInProb P Y r) :
    IsBigOInProb P (fun n ω ↦ X n ω + Y n ω) r := fun η hη ↦ by
  obtain ⟨M₁, hM₁, hev₁⟩ := hX (η / 2) (half_pos hη)
  obtain ⟨M₂, hM₂, hev₂⟩ := hY (η / 2) (half_pos hη)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, (hev₁.and hev₂).mono fun n ⟨hn₁, hn₂⟩ ↦
    ((measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)).trans ((add_le_add hn₁ hn₂).trans_eq (add_halves η))⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hnot; linarith [norm_add_le (X n ω) (Y n ω), add_mul M₁ M₂ |r n|]

/-- Negation preserves `IsBigOInProb`. -/
theorem IsBigOInProb.neg [NormedAddCommGroup E] {X : ℕ → Ω → E} {r : ℕ → ℝ}
    (hX : IsBigOInProb P X r) : IsBigOInProb P (fun n ω ↦ -X n ω) r := by
  simpa only [IsBigOInProb, norm_neg] using hX

/-- Sum of two `o_p(r_n)` sequences is `o_p(r_n)`. -/
theorem IsLittleOInProb.add [NormedAddCommGroup E] [∀ n, IsFiniteMeasure (P n)]
    {X Y : ℕ → Ω → E} {r : ℕ → ℝ} (hX : IsLittleOInProb P X r) (hY : IsLittleOInProb P Y r) :
    IsLittleOInProb P (fun n ω ↦ X n ω + Y n ω) r := fun ε hε ↦ by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _))
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hnot; linarith [norm_add_le (X n ω) (Y n ω)]

/-- Negation preserves `IsLittleOInProb`. -/
theorem IsLittleOInProb.neg [NormedAddCommGroup E] {X : ℕ → Ω → E} {r : ℕ → ℝ}
    (hX : IsLittleOInProb P X r) : IsLittleOInProb P (fun n ω ↦ -X n ω) r := by
  simpa only [IsLittleOInProb, norm_neg] using hX

/-- Difference of two `o_p(r_n)` sequences is `o_p(r_n)`. -/
theorem IsLittleOInProb.sub [NormedAddCommGroup E] [∀ n, IsFiniteMeasure (P n)]
    {X Y : ℕ → Ω → E} {r : ℕ → ℝ} (hX : IsLittleOInProb P X r) (hY : IsLittleOInProb P Y r) :
    IsLittleOInProb P (fun n ω ↦ X n ω - Y n ω) r := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Dominance transfer for `IsBigOInProb` on an event whose complement probability tends to `0`. -/
theorem IsBigOInProb.of_norm_le_prob [NormedAddCommGroup E] [NormedAddCommGroup F]
    [∀ n, IsFiniteMeasure (P n)] {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {r : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (hX : IsBigOInProb P X r)
    (hdom : ∃ S : ℕ → Set Ω, Tendsto (fun n ↦ (P n).real (S n)ᶜ) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ ω ∈ S n, ‖Y n ω‖ ≤ C * ‖X n ω‖) :
    IsBigOInProb P Y r := by
  obtain ⟨S, hS_compl, hS_le⟩ := hdom; intro η hη
  obtain ⟨M, hM, hevX⟩ := hX (η / 2) (half_pos hη)
  have hevS := ((tendsto_order.mp hS_compl).2 (η / 2) (half_pos hη)).mono fun _ ↦ le_of_lt
  refine ⟨C * M, mul_pos hC hM, (hevX.and (hevS.and hS_le)).mono fun n ⟨hnX, hnS, hle⟩ ↦
    ((measureReal_mono (fun ω hω ↦ (em (ω ∈ S n)).imp (fun hm ↦ le_of_mul_le_mul_left
      ((mul_assoc C M |r n|).symm ▸ hω.trans (hle ω hm)) hC) id)
      (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
      ((add_le_add hnX hnS).trans_eq (add_halves η))⟩

/-- Dominance transfer for `IsLittleOInProb` on an event whose complement probability tends to
`0`. -/
theorem IsLittleOInProb.of_norm_le_prob [NormedAddCommGroup E] [NormedAddCommGroup F]
    [∀ n, IsFiniteMeasure (P n)] {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {r : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (hX : IsLittleOInProb P X r)
    (hdom : ∃ S : ℕ → Set Ω, Tendsto (fun n ↦ (P n).real (S n)ᶜ) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ ω ∈ S n, ‖Y n ω‖ ≤ C * ‖X n ω‖) :
    IsLittleOInProb P Y r := by
  obtain ⟨S, hS_compl, hS_le⟩ := hdom; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hX (ε / C) (div_pos hε hC)).add hS_compl)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (hS_le.mono fun n hle ↦
      (measureReal_mono (fun ω hω ↦ (em (ω ∈ S n)).imp (fun hm ↦ le_of_mul_le_mul_left
        (by have h1 : C * (ε / C * |r n|) ≤ C * ‖X n ω‖ := by
              rw [← mul_assoc, mul_div_cancel₀ _ hC.ne']; exact hω.trans (hle ω hm)
            exact h1) hC) id)
        (measure_ne_top _ _)).trans (measureReal_union_le _ _))

/-- Product rule `O_p(r₁) * O_p(r₂) = O_p(r₁ * r₂)`. -/
theorem isBigOInProb_of_norm_le_mul_bigO_bigO [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [NormedAddCommGroup F] [∀ n, IsFiniteMeasure (P n)]
    {X : ℕ → Ω → E₁} {Y : ℕ → Ω → E₂} {Z : ℕ → Ω → F} {r₁ r₂ : ℕ → ℝ}
    (hX : IsBigOInProb P X r₁) (hY : IsBigOInProb P Y r₂)
    (hle : ∀ᶠ n in atTop, ∀ ω, ‖Z n ω‖ ≤ ‖X n ω‖ * ‖Y n ω‖) :
    IsBigOInProb P Z (fun n ↦ r₁ n * r₂ n) := fun η hη ↦ by
  obtain ⟨M₁, hM₁, hev₁⟩ := hX (η / 2) (half_pos hη)
  obtain ⟨M₂, hM₂, hev₂⟩ := hY (η / 2) (half_pos hη)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, (hev₁.and (hev₂.and hle)).mono fun n ⟨hn₁, hn₂, hZn⟩ ↦
    ((measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)).trans ((add_le_add hn₁ hn₂).trans_eq (add_halves η))⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hnot
  have hmul := mul_lt_mul'' hnot.1 hnot.2 (norm_nonneg _) (norm_nonneg _)
  have heq : (M₁ * M₂) * |r₁ n * r₂ n| = (M₁ * |r₁ n|) * (M₂ * |r₂ n|) := by rw [abs_mul]; ring
  linarith [hZn ω]

/-- Product rule `o_p(r₁) * O_p(r₂) = o_p(r₁ * r₂)`. -/
theorem isLittleOInProb_of_norm_le_mul_littleO_bigO [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [NormedAddCommGroup F] [∀ n, IsFiniteMeasure (P n)]
    {X : ℕ → Ω → E₁} {Y : ℕ → Ω → E₂} {Z : ℕ → Ω → F} {r₁ r₂ : ℕ → ℝ}
    (hX : IsLittleOInProb P X r₁) (hY : IsBigOInProb P Y r₂)
    (hle : ∀ᶠ n in atTop, ∀ ω, ‖Z n ω‖ ≤ ‖X n ω‖ * ‖Y n ω‖) :
    IsLittleOInProb P Z (fun n ↦ r₁ n * r₂ n) := fun ε hε ↦ Metric.tendsto_nhds.mpr fun η hη ↦ by
  obtain ⟨M, hM, hevY⟩ := hY (η / 2) (half_pos hη)
  filter_upwards [(tendsto_order.mp (hX (ε / M) (div_pos hε hM))).2 (η / 2) (half_pos hη),
    hevY, hle] with n hnX hnY hZn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine (((measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)).trans_lt (add_lt_add_of_lt_of_le hnX hnY)).trans_eq (add_halves η)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hnot
  have hmul := mul_lt_mul'' hnot.1 hnot.2 (norm_nonneg _) (norm_nonneg _)
  have heq : ((ε / M) * |r₁ n|) * (M * |r₂ n|) = ε * |r₁ n * r₂ n| := by
    rw [abs_mul]; field_simp [hM.ne']
  linarith [hZn ω]

/-- Continuous mapping at a deterministic limit `x₀` for `o_p(1)` convergence. -/
theorem IsLittleOInProb.continuousAt_comp [NormedAddCommGroup E] [NormedAddCommGroup F]
    [∀ n, IsFiniteMeasure (P n)] {X : ℕ → Ω → E} {x₀ : E} {f : E → F}
    (hf : ContinuousAt f x₀) (hX : IsLittleOInProb P (fun n ω ↦ X n ω - x₀) 1) :
    IsLittleOInProb P (fun n ω ↦ f (X n ω) - f x₀) 1 := by
  rw [isLittleOInProb_one_iff] at hX ⊢; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (fun ω hω ↦ ?_)
    (measure_ne_top _ _)) (hX δ hδ_pos)
  simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
  have hdist := hδ (by simpa [dist_eq_norm] using hlt); rw [dist_eq_norm] at hdist; linarith

/-- Principal matrix square root of a positive-definite real matrix is positive definite. -/
theorem posDef_cfc_sqrt {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).PosDef := by
  refine (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).posDef_iff_det_ne_zero.mpr
    fun h0 ↦ lt_irrefl (0 : ℝ) ?_
  have hpos := hM.det_pos
  rwa [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, Matrix.det_mul, h0, mul_zero] at hpos

/-- Inverse of a real Hermitian matrix is Hermitian. -/
theorem matrix_inv_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : (M⁻¹).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hM.eq]

/-- Inverse square root of a positive-definite real matrix is symmetric (`ᵀ = id`). -/
theorem inv_cfc_sqrt_transpose_real {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ᵀ = (CFC.sqrt M)⁻¹ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (matrix_inv_isHermitian (posDef_cfc_sqrt hM).isHermitian).eq]

/-- For a positive-definite real matrix `M`, `(CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹`. -/
theorem inv_cfc_sqrt_mul_self_real {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
  rw [hM.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self M⁻¹ hM.inv.posSemidef.nonneg]

private lemma continuousAt_matrix_inv_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) : ContinuousAt Inv.inv M := by
  apply continuousAt_matrix_inv M; rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hM.det_pos.ne'

/-- For any even kernel `k(x) = k(-x)`, `hacLongRunVar k a g n β γ ω` is Hermitian. -/
theorem hacLongRunVar_isHermitian_of_even {Ω₀ : Type*} {d d_β d_γ : ℕ} {k : ℝ → ℝ}
    (hk_even : ∀ x : ℝ, k x = k (-x)) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω₀ → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω₀) :
    (hacLongRunVar k a g n β γ ω).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext i j
  simp only [Matrix.transpose_apply, hacLongRunVar_apply]; rw [Finset.sum_comm]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [hk_even (((t : ℝ) - s) / a n), show -(((t : ℝ) - s) / a n) = (s - t) / a n by ring]; ring

/-- Convergence in probability of Hermitian matrices to a positive-definite limit transfers to
their inverse square roots. -/
theorem inv_cfc_sqrt_sub_o_p_of_isHermitian {d : ℕ} [NeZero d] [∀ m, IsFiniteMeasure (P m)]
    {M : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {M₀ : Matrix (Fin d) (Fin d) ℝ}
    (hM₀ : M₀.PosDef) (hherm : ∀ m ω, (M m ω).IsHermitian)
    (hconv : IsLittleOInProb P (fun m ω ↦ M m ω - M₀) 1) :
    IsLittleOInProb P (fun m ω ↦ (CFC.sqrt (M m ω))⁻¹ - (CFC.sqrt M₀)⁻¹) 1 := by
  rw [isLittleOInProb_one_iff] at hconv ⊢; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp
    ((continuousAt_matrix_inv_posDef (posDef_cfc_sqrt hM₀)).comp_continuousWithinAt
      (Matrix.continuousOn_cfc_sqrt M₀ hM₀.posSemidef)) ε hε
  have hlam : 0 < hM₀.isHermitian.minEigenvalue := hM₀.minEigenvalue_pos
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono (fun ω hω ↦ ?_)
    (measure_ne_top _ _)) (hconv (min (δ₁ / 2) ((1 / 2) * hM₀.isHermitian.minEigenvalue))
      (lt_min (half_pos hδ₁_pos) (by positivity)))
  simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
  have hpsd := (hM₀.posDef_of_l2_opNorm_sub_le (hherm m ω) (by norm_num : (1 / 2 : ℝ) < 1)
    (by rw [norm_sub_rev]; exact hlt.le.trans (min_le_right _ _))).posSemidef
  have hclose := hδ₁ hpsd (by
    rw [dist_eq_norm]; exact hlt.trans_le ((min_le_left _ _).trans (half_le_self hδ₁_pos.le)))
  rw [dist_eq_norm] at hclose; exact hω.not_gt hclose

/-- Hermitian matrices converging in probability to a positive-definite limit are positive definite
with probability tending to one. -/
theorem prob_not_posDef_tendsto_zero {d : ℕ} [NeZero d] [∀ m, IsFiniteMeasure (P m)]
    {M : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {M₀ : Matrix (Fin d) (Fin d) ℝ}
    (hM₀ : M₀.PosDef) (hherm : ∀ m ω, (M m ω).IsHermitian)
    (hconv : IsLittleOInProb P (fun m ω ↦ M m ω - M₀) 1) :
    Tendsto (fun m ↦ (P m).real {ω | ¬ (M m ω).PosDef}) atTop (𝓝 0) := by
  have hlam : 0 < hM₀.isHermitian.minEigenvalue := hM₀.minEigenvalue_pos
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono (fun ω hω ↦ ?_)
    (measure_ne_top _ _)) ((isLittleOInProb_one_iff _ _).mp hconv
      ((1 / 2 : ℝ) * hM₀.isHermitian.minEigenvalue) (by positivity))
  simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
  exact hω (hM₀.posDef_of_l2_opNorm_sub_le (hherm m ω) (by norm_num : (1 / 2 : ℝ) < 1)
    (by rw [norm_sub_rev]; exact hlt.le))

/-- Sup-norm bound on matrix-vector multiplication `‖A *ᵥ v‖ ≤ √n * ‖A‖ * ‖v‖`. -/
theorem norm_mulVec_fin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖A *ᵥ v‖ ≤ Real.sqrt n * ‖A‖ * ‖v‖ := by
  have hlp : ‖WithLp.toLp 2 v‖ ≤ Real.sqrt n * ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact (Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2).trans_eq (by simp)
  calc ‖A *ᵥ v‖ ≤ ‖A.toEuclideanLin (WithLp.toLp 2 v)‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
          simpa using PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ v)) i
    _ ≤ ‖A‖ * (Real.sqrt n * ‖v‖) :=
        (A.l2_opNorm_mulVec _).trans (mul_le_mul_of_nonneg_left hlp (norm_nonneg A))
    _ = Real.sqrt n * ‖A‖ * ‖v‖ := by ring

/-- Operator-norm bound on `kronRowContract u Λ`: `‖kronRowContract u Λ‖ ≤ √d * ‖u‖ * ‖Λ‖`. -/
theorem norm_kronRowContract_le {d d_γ : ℕ} (u : Fin d → ℝ)
    (Λ : Matrix (Fin d × Fin d) (Fin d_γ) ℝ) :
    ‖kronRowContract u Λ‖ ≤ Real.sqrt d * ‖u‖ * ‖Λ‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  change ‖(kronRowContract u Λ).toEuclideanLin x‖ ^ 2 ≤ _; rw [EuclideanSpace.norm_sq_eq]
  have hu2 : ∑ q : Fin d, (u q) ^ 2 ≤ (d : ℝ) * ‖u‖ ^ 2 :=
    (Finset.sum_le_sum fun q _ ↦ by
      have hq : |u q| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u q
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (u q)) hq 2).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  have hrow : ∀ i : Fin d, ‖((kronRowContract u Λ).toEuclideanLin x).ofLp i‖ ^ 2 ≤
      ((d : ℝ) * ‖u‖ ^ 2) * ∑ q : Fin d, ((Λ.toEuclideanLin x).ofLp (i, q)) ^ 2 := fun i ↦ by
    have happly : ((kronRowContract u Λ).toEuclideanLin x).ofLp i =
        ∑ q : Fin d, u q * ((Λ.toEuclideanLin x).ofLp (i, q)) := by
      change (kronRowContract u Λ *ᵥ x.ofLp) i = ∑ q : Fin d, u q * (Λ *ᵥ x.ofLp) (i, q)
      simp only [Matrix.mulVec, dotProduct, kronRowContract_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [happly, Real.norm_eq_abs, sq_abs]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
      (mul_le_mul_of_nonneg_right hu2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have htot : ∑ i : Fin d, ∑ q : Fin d, ((Λ.toEuclideanLin x).ofLp (i, q)) ^ 2 =
      ‖Λ.toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp [Real.norm_eq_abs, sq_abs]
  calc ∑ i : Fin d, ‖((kronRowContract u Λ).toEuclideanLin x).ofLp i‖ ^ 2
      ≤ ((d : ℝ) * ‖u‖ ^ 2) * ‖Λ.toEuclideanLin x‖ ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by rw [← Finset.mul_sum, htot])
    _ ≤ ((d : ℝ) * ‖u‖ ^ 2) * (‖Λ‖ * ‖x‖) ^ 2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (Λ.l2_opNorm_mulVec x)) (by positivity)
    _ = (Real.sqrt d * ‖u‖ * ‖Λ‖ * ‖x‖) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring

/-- Under `HoldsJointCLT` along a strictly monotone subsequence `subseq`, the empirical moment
vector at `(β₀ (subseq m), γ₀ (subseq m))` satisfies `ĝ_{n_k, 0} = O_p(n_k^{-1/2})`. -/
theorem empiricalMoment_bigO_of_holdsJointCLT {d d_β d_γ : ℕ} [NeZero d]
    [∀ n, IsProbabilityMeasure (P n)]
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {γ₀ : ℕ → Fin d_γ → ℝ} {subseq : ℕ → ℕ}
    {SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ}
    {SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ}
    (hsub : StrictMono subseq)
    (hclt : HoldsJointCLT P g gJac β₀ γ₀ subseq SigmaSeq SigmaLim) :
    IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨_, _, hS_seq, _, hS_conv, htd⟩ := hclt
  let E := EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d))
  let W : ℕ → Ω → E := fun m ω ↦ (CFC.sqrt (SigmaSeq (subseq m)))⁻¹.toEuclideanLin
    (stackedScoreSum P g gJac β₀ γ₀ (subseq m) ω)
  let μs : ℕ → ProbabilityMeasure E := fun m ↦ ⟨(P (subseq m)).map (W m),
    (Measure.isProbabilityMeasure_map_iff (htd.forall_aemeasurable m)).mpr inferInstance⟩
  let μ₀ : ProbabilityMeasure E := ⟨(stdGaussian E).map id,
    (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩
  have hcomp : IsCompact (insert μ₀ (Set.range μs)) := by
    simpa only [μ₀, μs, W] using htd.tendsto.isCompact_insert_range
  have htight : IsTightMeasureSet (Set.range fun m ↦ (P (subseq m)).map (W m)) :=
    (MeasureTheory.isTightMeasureSet_of_isCompact_closure (S := insert μ₀ (Set.range μs))
      (by rwa [hcomp.isClosed.closure_eq])).subset
      fun _ ⟨m, hm⟩ ↦ hm ▸ ⟨μs m, Set.mem_insert_of_mem _ (Set.mem_range_self m), rfl⟩
  let C_root : ℝ := Real.sqrt (‖SigmaLim‖ + 1)
  have hC_pos : 0 < C_root := Real.sqrt_pos.mpr (by positivity)
  have hS_ev := ((tendsto_order.mp hS_conv.norm).2 (‖SigmaLim‖ + 1) (by linarith)).mono
    fun _ ↦ le_of_lt
  intro η hη
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp
    (MeasureTheory.tendsto_measure_norm_gt_of_isTightMeasureSet htight))
    _ (ENNReal.ofReal_pos.mpr hη))
  let R₀ := max R 1; refine ⟨C_root * R₀ + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hS_ev] with m hm1 hS_norm
  have hn_pos : (0 : ℝ) < (subseq m : ℝ) := by exact_mod_cast (hm1.trans (hsub.id_le m))
  have hS_pd : (SigmaSeq (subseq m)).PosDef :=
    (hS_seq _ (hm1.trans (hsub.id_le m))).1.posDef_iff_minEigenvalue_pos.mpr
      (by linarith [(hS_seq _ (hm1.trans (hsub.id_le m))).2.1])
  have hsqrt_le : ‖CFC.sqrt (SigmaSeq (subseq m))‖ ≤ C_root := by
    have h1 := Matrix.opNorm_toEuclideanCLM_cfc_sqrt hS_pd.posSemidef
    rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM] at h1
    exact h1 ▸ Real.sqrt_le_sqrt hS_norm
  have hW_tail : (P (subseq m)).real {ω | R₀ < ‖W m ω‖} ≤ η := by
    have hmap : ((P (subseq m)).map (W m)) {x : E | R₀ < ‖x‖} =
        (P (subseq m)) {ω | R₀ < ‖W m ω‖} :=
      Measure.map_apply_of_aemeasurable (htd.forall_aemeasurable m)
        (isOpen_lt continuous_const continuous_norm).measurableSet
    have hm : (P (subseq m)) {ω | R₀ < ‖W m ω‖} ≤ ENNReal.ofReal η := by
      rw [← hmap]
      exact (le_iSup (fun k ↦ ((P (subseq k)).map (W k)) {x | R₀ < ‖x‖}) m).trans
        (by simpa only [iSup_range] using hR R₀ (le_max_left R 1))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hη.le)
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans hW_tail
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hr_pos : 0 < (subseq m : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  rw [abs_of_pos hr_pos] at hω; let S_ω := stackedScoreSum P g gJac β₀ γ₀ (subseq m) ω
  have hS_le : ‖S_ω‖ ≤ C_root * ‖W m ω‖ := by
    have hrec : S_ω = (CFC.sqrt (SigmaSeq (subseq m))).toEuclideanLin (W m ω) := by
      dsimp only [W, S_ω]
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      have hsqrt_det : (CFC.sqrt (SigmaSeq (subseq m))).det ≠ 0 := by
        intro h0; have hpos := hS_pd.det_pos
        rw [← CFC.sqrt_mul_sqrt_self (SigmaSeq (subseq m)) hS_pd.posSemidef.nonneg,
          Matrix.det_mul, h0, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hsqrt_det),
        Matrix.toLpLin_one, LinearMap.id_apply]
    exact hrec ▸ ((CFC.sqrt (SigmaSeq (subseq m))).l2_opNorm_mulVec (W m ω)).trans
      (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _))
  have hghat_le : ‖empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω‖ ≤
      (subseq m : ℝ) ^ (-(1 / 2 : ℝ)) * ‖S_ω‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      have hr_sq : (subseq m : ℝ) ^ (-(1 / 2 : ℝ)) * (subseq m : ℝ) ^ (-(1 / 2 : ℝ)) =
          (subseq m : ℝ)⁻¹ := by rw [← Real.rpow_add hn_pos]; norm_num; exact Real.rpow_neg_one _
      have hcoord : empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω i =
          (subseq m : ℝ) ^ (-(1 / 2 : ℝ)) * S_ω (Sum.inl i) := by
        rw [empiricalMoment_apply, ← hr_sq]
        simp only [S_ω, stackedScoreSum_apply_inl, pseudoResidual_def]; ring
      rw [hcoord, Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le S_ω (Sum.inl i)) hr_pos.le
  have hcancel : C_root * R₀ + 1 ≤ C_root * ‖W m ω‖ := le_of_mul_le_mul_left
    (by linarith [hω.trans (hghat_le.trans (mul_le_mul_of_nonneg_left hS_le hr_pos.le))]) hr_pos
  by_contra! hle_R₀; nlinarith [mul_le_mul_of_nonneg_left hle_R₀ hC_pos.le]

/-- Dominance transfer from a product norm bound for `IsBigOInProb`. -/
theorem isBigOInProb_of_norm_le_const_mul [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [NormedAddCommGroup F] [∀ n, IsFiniteMeasure (P n)] {X : ℕ → Ω → E₁} {Y : ℕ → Ω → E₂}
    {Z : ℕ → Ω → F} {r₁ r₂ : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (hX : IsBigOInProb P X r₁)
    (hY : IsBigOInProb P Y r₂) (hle : ∀ n ω, ‖Z n ω‖ ≤ C * ‖X n ω‖ * ‖Y n ω‖) :
    IsBigOInProb P Z (fun n ↦ r₁ n * r₂ n) :=
  have hnn : ∀ n ω, 0 ≤ ‖X n ω‖ * ‖Y n ω‖ := fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  (isBigOInProb_of_norm_le_mul_bigO_bigO (Z := fun n ω ↦ ‖X n ω‖ * ‖Y n ω‖) hX hY
    (Eventually.of_forall fun n ω ↦ (Real.norm_of_nonneg (hnn n ω)).le)).of_norm_le_prob hC
    ⟨fun _ ↦ Set.univ, by simp, Eventually.of_forall fun n ω _ ↦ by
      rw [Real.norm_of_nonneg (hnn n ω), ← mul_assoc]; exact hle n ω⟩

/-- Dominance transfer from a product norm bound for `IsLittleOInProb` (`o_p(r₁) * O_p(r₂)`). -/
theorem isLittleOInProb_of_norm_le_const_mul [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [NormedAddCommGroup F] [∀ n, IsFiniteMeasure (P n)] {X : ℕ → Ω → E₁} {Y : ℕ → Ω → E₂}
    {Z : ℕ → Ω → F} {r₁ r₂ : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (hX : IsLittleOInProb P X r₁)
    (hY : IsBigOInProb P Y r₂) (hle : ∀ n ω, ‖Z n ω‖ ≤ C * ‖X n ω‖ * ‖Y n ω‖) :
    IsLittleOInProb P Z (fun n ↦ r₁ n * r₂ n) :=
  have hnn : ∀ n ω, 0 ≤ ‖X n ω‖ * ‖Y n ω‖ := fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  (isLittleOInProb_of_norm_le_mul_littleO_bigO (Z := fun n ω ↦ ‖X n ω‖ * ‖Y n ω‖) hX hY
    (Eventually.of_forall fun n ω ↦ (Real.norm_of_nonneg (hnn n ω)).le)).of_norm_le_prob hC
    ⟨fun _ ↦ Set.univ, by simp, Eventually.of_forall fun n ω _ ↦ by
      rw [Real.norm_of_nonneg (hnn n ω), ← mul_assoc]; exact hle n ω⟩

/-- Matrix-vector product of an `O_p(1)` matrix with an `O_p(r)` vector is `O_p(r)`. -/
theorem isBigOInProb_mulVec_one {m n : ℕ} [∀ k, IsFiniteMeasure (P k)]
    {A : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℕ → Ω → Fin n → ℝ} {r : ℕ → ℝ}
    (hA : IsBigOInProb P A 1) (hv : IsBigOInProb P v r) :
    IsBigOInProb P (fun k ω ↦ A k ω *ᵥ v k ω) r :=
  (isBigOInProb_of_norm_le_const_mul (by positivity : 0 < Real.sqrt n + 1) hA hv
    fun k ω ↦ (norm_mulVec_fin_le _ _).trans (by
      nlinarith [norm_nonneg (A k ω), norm_nonneg (v k ω)])).congr_rate (funext fun _ ↦ one_mul _)

/-- Matrix-vector product of an `o_p(1)` matrix with an `O_p(r)` vector is `o_p(r)`. -/
theorem isLittleOInProb_mulVec_left {m n : ℕ} [∀ k, IsFiniteMeasure (P k)]
    {A : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℕ → Ω → Fin n → ℝ} {r : ℕ → ℝ}
    (hA : IsLittleOInProb P A 1) (hv : IsBigOInProb P v r) :
    IsLittleOInProb P (fun k ω ↦ A k ω *ᵥ v k ω) r :=
  (isLittleOInProb_of_norm_le_const_mul (by positivity : 0 < Real.sqrt n + 1) hA hv
    fun k ω ↦ (norm_mulVec_fin_le _ _).trans (by
      nlinarith [norm_nonneg (A k ω), norm_nonneg (v k ω)])).congr_rate (funext fun _ ↦ one_mul _)

/-- Matrix-vector product of an `O_p(1)` matrix with an `o_p(r)` vector is `o_p(r)`. -/
theorem isLittleOInProb_mulVec_right {m n : ℕ} [∀ k, IsFiniteMeasure (P k)]
    {A : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℕ → Ω → Fin n → ℝ} {r : ℕ → ℝ}
    (hA : IsBigOInProb P A 1) (hv : IsLittleOInProb P v r) :
    IsLittleOInProb P (fun k ω ↦ A k ω *ᵥ v k ω) r :=
  (isLittleOInProb_of_norm_le_const_mul (by positivity : 0 < Real.sqrt n + 1) hv hA
    fun k ω ↦ (norm_mulVec_fin_le _ _).trans (by
      nlinarith [norm_nonneg (A k ω), norm_nonneg (v k ω)])).congr_rate (funext fun _ ↦ mul_one _)

/-- Any `O_p(n_k^{-1/2})` sequence along a strictly increasing subsequence is `o_p(1)`. -/
theorem isLittleOInProb_one_of_bigO_rpow_neg_half [NormedAddCommGroup E]
    [∀ n, IsFiniteMeasure (P n)] {subseq : ℕ → ℕ} (hsub : StrictMono subseq) {X : ℕ → Ω → E}
    (hX : IsBigOInProb (fun m ↦ P (subseq m)) X (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m)) X 1 := by
  have hrate : Tendsto (fun m : ℕ ↦ |(subseq m : ℝ) ^ (-(1 / 2 : ℝ))|) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp hsub.tendsto_atTop)).abs
    simpa only [Function.comp_apply, abs_zero] using h0
  rw [isLittleOInProb_one_iff]; intro ε hε; refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  obtain ⟨M, hM, hev⟩ := hX (η / 2) (half_pos hη)
  filter_upwards [hev, (tendsto_order.mp hrate).2 (ε / M) (div_pos hε hM)] with m hm hrm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono (fun _ hω ↦ ((lt_div_iff₀' hM).mp hrm).le.trans hω)
    (measure_ne_top _ _)).trans hm).trans_lt (half_lt_self hη)

end StochasticOrder

/-! ### 2. Appendix B.5: CUE First-Order Condition and Slice Infimum Bound -/

section CUEFirstOrder

private lemma hasFDerivAt_pi_of_partial {d_γ : ℕ} {f : (Fin d_γ → ℝ) → ℝ} {γ v : Fin d_γ → ℝ}
    (hdiff : DifferentiableAt ℝ f γ)
    (hpart : ∀ j : Fin d_γ, fderiv ℝ f γ (Pi.single j 1) = v j) :
    HasFDerivAt f
      (∑ j : Fin d_γ, v j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) γ := by
  have hfd : fderiv ℝ f γ =
      ∑ j : Fin d_γ, v j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j := by
    ext h; conv_lhs => rw [show h = ∑ j : Fin d_γ, h j • Pi.single j (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, hpart]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact hfd ▸ hdiff.hasFDerivAt

private lemma sum_proj_single_dot {d d_γ : ℕ} (u : Fin d → ℝ) (M : Matrix (Fin d) (Fin d_γ) ℝ)
    (h : Fin d_γ → ℝ) : (∑ j : Fin d_γ, (u ⬝ᵥ (M *ᵥ Pi.single j 1)) * h j) = u ⬝ᵥ (M *ᵥ h) := by
  conv_rhs => rw [show h = ∑ j : Fin d_γ, h j • Pi.single j (1 : ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact Fréchet derivative of `γ' ↦ cueCriterion k a g n β γ' ω` (`subsec:Derivation-of-CUE`,
L2077–2137): under even kernel symmetry `k x = k (-x)`, differentiability of `g n t β · ω` at `γ`
with Jacobian `gJac n t β γ ω`, and invertibility of `Ω = hacLongRunVar k a g n β γ ω`, the
differential in direction `h` equals `2 n ĝ_n' Ω⁻¹ (dĝ_n - (I_d ⊗ ĝ_n' Ω⁻¹) Λ̂_n^2 h)`. -/
theorem cueCriterion_hasFDerivAt {Ω : Type*} {d d_β d_γ : ℕ} {k : ℝ → ℝ}
    (hk_even : ∀ x : ℝ, k x = k (-x)) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω)
    (hdiff : ∀ t ∈ Finset.Icc 1 n, ∀ i : Fin d, DifferentiableAt ℝ (fun γ' ↦ g n t β γ' ω i) γ)
    (hjac : ∀ t ∈ Finset.Icc 1 n, ∀ i : Fin d, ∀ j : Fin d_γ,
      fderiv ℝ (fun γ' ↦ g n t β γ' ω i) γ (Pi.single j 1) = gJac n t β γ ω i j)
    (hΩ_unit : IsUnit (hacLongRunVar k a g n β γ ω)) :
    HasFDerivAt (fun γ' ↦ cueCriterion k a g n β γ' ω)
      ((2 * (n : ℝ)) • ∑ j : Fin d_γ,
        (empiricalMoment g n β γ ω ⬝ᵥ
          ((hacLongRunVar k a g n β γ ω)⁻¹ *ᵥ
            (((n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, gJac n t β γ ω) *ᵥ Pi.single j 1 -
              kronRowContract ((hacLongRunVar k a g n β γ ω)⁻¹ *ᵥ empiricalMoment g n β γ ω)
                (Matrix.of fun (pq : Fin d × Fin d) (l : Fin d_γ) ↦
                  (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
                    k (((t : ℝ) - (s : ℝ)) / a n) *
                      gJac n s β γ ω pq.1 l * g n t β γ ω pq.2) *ᵥ Pi.single j 1))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d_γ ↦ ℝ) j) γ := by
  let L_gt : ℕ → Fin d → (Fin d_γ → ℝ) →L[ℝ] ℝ := fun t i ↦
    ∑ j : Fin d_γ, gJac n t β γ ω i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  have hgt : ∀ t ∈ Finset.Icc 1 n, ∀ i : Fin d,
      HasFDerivAt (fun γ' ↦ g n t β γ' ω i) (L_gt t i) γ :=
    fun t ht i ↦ hasFDerivAt_pi_of_partial (hdiff t ht i) (hjac t ht i)
  let L_ghat : Fin d → (Fin d_γ → ℝ) →L[ℝ] ℝ := fun i ↦ (n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, L_gt t i
  have hghat : ∀ i : Fin d, HasFDerivAt (fun γ' ↦ empiricalMoment g n β γ' ω i) (L_ghat i) γ :=
    fun i ↦ ((HasFDerivAt.sum fun t ht ↦ hgt t ht i).const_smul (n : ℝ)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [empiricalMoment_apply, Finset.sum_apply])
  let L_Ω_entry : Fin d → Fin d → (Fin d_γ → ℝ) →L[ℝ] ℝ := fun p q ↦
    (n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
      k (((t : ℝ) - (s : ℝ)) / a n) • (g n t β γ ω p • L_gt s q + g n s β γ ω q • L_gt t p)
  have hΩ_entry : ∀ p q : Fin d,
      HasFDerivAt (fun γ' ↦ hacLongRunVar k a g n β γ' ω p q) (L_Ω_entry p q) γ := fun p q ↦
    ((HasFDerivAt.sum fun t ht ↦ HasFDerivAt.sum fun s hs ↦
      ((hgt t ht p).mul (hgt s hs q)).const_smul (k (((t : ℝ) - (s : ℝ)) / a n))).const_smul
        (n : ℝ)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp only [hacLongRunVar_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  let L_Ω : (Fin d_γ → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    ContinuousLinearMap.pi fun p ↦ ContinuousLinearMap.pi fun q ↦ L_Ω_entry p q
  obtain ⟨uΩ, huΩ⟩ := hΩ_unit
  let om := hacLongRunVar k a g n β γ ω; let g0 := empiricalMoment g n β γ ω
  let L_Ω_inv := (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin d) (Fin d) ℝ) om⁻¹ om⁻¹).comp L_Ω
  have hΩ_inv_fderiv : HasFDerivAt (fun γ' ↦ (hacLongRunVar k a g n β γ' ω)⁻¹) L_Ω_inv γ := by
    have huΩ_inv : (↑uΩ⁻¹ : Matrix (Fin d) (Fin d) ℝ) = om⁻¹ := by
      dsimp only [om]; rw [Matrix.nonsing_inv_eq_ringInverse, ← huΩ, Ring.inverse_unit]
    exact ((huΩ_inv ▸ huΩ ▸ hasFDerivAt_ringInverse uΩ).comp γ (hasFDerivAt_pi.mpr fun p ↦
      hasFDerivAt_pi.mpr fun q ↦ hΩ_entry p q)).congr_of_eventuallyEq
      (Eventually.of_forall fun γ' ↦ by simp [Matrix.nonsing_inv_eq_ringInverse]; rfl)
  refine (((HasFDerivAt.sum (u := Finset.univ) fun p _ ↦ HasFDerivAt.sum (u := Finset.univ)
    fun q _ ↦ (hghat p).mul (((hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hΩ_inv_fderiv p)) q).mul
      (hghat q))).const_smul (n : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun γ' ↦ by
    simp only [cueCriterion_def, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.smul_apply,
      Finset.sum_apply, Pi.mul_apply, smul_eq_mul])).congr_fderiv ?_
  ext h; let u := om⁻¹ *ᵥ g0; let dgh : Fin d → ℝ := fun i ↦ L_ghat i h
  let dΩtilde : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i q ↦ (n : ℝ)⁻¹ *
    ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n, k (((t : ℝ) - s) / a n) * L_gt s i h * g n t β γ ω q
  have hdgh_eq : dgh = ((n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, gJac n t β γ ω) *ᵥ h := by
    ext i; simp only [dgh, L_ghat, L_gt, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Matrix.smul_apply, Matrix.sum_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdΩ_split : ∀ r₁ r₂ : Fin d, L_Ω h r₁ r₂ = dΩtilde r₁ r₂ + dΩtilde r₂ r₁ := fun r₁ r₂ ↦ by
    change L_Ω_entry r₁ r₂ h = dΩtilde r₁ r₂ + dΩtilde r₂ r₁
    simp only [L_Ω_entry, dΩtilde, smul_apply, sum_apply, add_apply, Matrix.of_apply, smul_eq_mul]
    rw [← mul_add]; congr 1
    have hswap : (∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        k (((t : ℝ) - (s : ℝ)) / a n) * L_gt s r₁ h * g n t β γ ω r₂) =
        ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
          k (((t : ℝ) - (s : ℝ)) / a n) * (g n s β γ ω r₂ * L_gt t r₁ h) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hk_even (((t : ℝ) - (s : ℝ)) / a n), show -(((t : ℝ) - s) / a n) = (s - t) / a n by ring]
      ring
    rw [hswap, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hkron_eq : (kronRowContract u (Matrix.of fun (pq : Fin d × Fin d) (l : Fin d_γ) ↦
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
          k (((t : ℝ) - (s : ℝ)) / a n) * gJac n s β γ ω pq.1 l * g n t β γ ω pq.2) *ᵥ h) =
      dΩtilde *ᵥ u := by
    ext i; simp only [Matrix.mulVec, dotProduct, kronRowContract_apply, Matrix.of_apply, dΩtilde,
      L_gt, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun l _ ↦ Finset.sum_mul _ _ (h l), Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have htr : om⁻¹ᵀ = om⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (matrix_inv_isHermitian (hacLongRunVar_isHermitian_of_even hk_even a g n β γ ω)).eq]
  have hsym_dot : ∀ v : Fin d → ℝ, g0 ⬝ᵥ (om⁻¹ *ᵥ v) = u ⬝ᵥ v := fun v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htr]
  have hinv_eval (p q : Fin d) :
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) q).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) p).comp L_Ω_inv)) h =
      -((om⁻¹ * L_Ω h * om⁻¹) p q) := by
    change ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin d) (Fin d) ℝ) om⁻¹ om⁻¹)
      (L_Ω h)) p q = _
    rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply, Matrix.neg_apply]
  have hsum1 : ∑ p : Fin d, ∑ q : Fin d, g0 p * (om⁻¹ p q * dgh q) = u ⬝ᵥ dgh := by
    rw [← hsym_dot dgh]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hsum2 : ∑ p : Fin d, ∑ q : Fin d, om⁻¹ p q * g0 q * dgh p = u ⬝ᵥ dgh := by
    simp only [u, dotProduct, Matrix.mulVec, Finset.sum_mul]
  have hsum3 : ∑ p : Fin d, ∑ q : Fin d, g0 p * (g0 q * -((om⁻¹ * L_Ω h * om⁻¹) p q)) =
      -(2 * (u ⬝ᵥ (dΩtilde *ᵥ u))) := by
    have hneg : ∑ p : Fin d, ∑ q : Fin d, g0 p * (g0 q * -((om⁻¹ * L_Ω h * om⁻¹) p q)) =
        -(g0 ⬝ᵥ ((om⁻¹ * L_Ω h * om⁻¹) *ᵥ g0)) := by
      simp only [dotProduct, Matrix.mulVec, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hquad : u ⬝ᵥ (L_Ω h *ᵥ u) = 2 * (u ⬝ᵥ (dΩtilde *ᵥ u)) := by
      rw [show L_Ω h = dΩtilde + dΩtildeᵀ from by ext r₁ r₂; exact hdΩ_split r₁ r₂,
        Matrix.add_mulVec, dotProduct_add]
      rw [show u ⬝ᵥ (dΩtildeᵀ *ᵥ u) = u ⬝ᵥ (dΩtilde *ᵥ u) by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]]; ring
    rw [hneg, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsym_dot, hquad]
  have hrhs : (2 * (n : ℝ)) * (u ⬝ᵥ dgh - u ⬝ᵥ (dΩtilde *ᵥ u)) =
      ((2 * (n : ℝ)) • ∑ j : Fin d_γ,
        (g0 ⬝ᵥ (om⁻¹ *ᵥ (((n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, gJac n t β γ ω) *ᵥ Pi.single j 1 -
          kronRowContract (om⁻¹ *ᵥ g0) (Matrix.of fun (pq : Fin d × Fin d) (l : Fin d_γ) ↦
            (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
              k (((t : ℝ) - (s : ℝ)) / a n) * gJac n s β γ ω pq.1 l * g n t β γ ω pq.2) *ᵥ
            Pi.single j 1))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d_γ ↦ ℝ) j) h := by
    simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    let M₁ := (n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, gJac n t β γ ω
    let M₂ := kronRowContract (om⁻¹ *ᵥ g0) (Matrix.of fun (pq : Fin d × Fin d) (l : Fin d_γ) ↦
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        k (((t : ℝ) - (s : ℝ)) / a n) * gJac n s β γ ω pq.1 l * g n t β γ ω pq.2)
    change _ = 2 * (n : ℝ) * ∑ j : Fin d_γ, (g0 ⬝ᵥ (om⁻¹ *ᵥ (M₁ *ᵥ Pi.single j 1 -
      M₂ *ᵥ Pi.single j 1))) * h j
    have hpull : ∀ j : Fin d_γ,
        om⁻¹ *ᵥ (M₁ *ᵥ Pi.single j 1 - M₂ *ᵥ Pi.single j 1) = (om⁻¹ * (M₁ - M₂)) *ᵥ Pi.single j 1 :=
      fun j ↦ by rw [← Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    simp_rw [hpull]
    rw [sum_proj_single_dot, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub,
      show M₁ *ᵥ h = dgh from hdgh_eq.symm, show M₂ *ᵥ h = dΩtilde *ᵥ u from hkron_eq,
      dotProduct_sub, hsym_dot, hsym_dot]
  rw [← hrhs]; simp only [smul_apply, sum_apply, add_apply, Pi.mul_apply, smul_eq_mul, hinv_eval]
  dsimp only [g0, om, dgh] at hsum1 hsum2 hsum3 ⊢
  simp only [mul_add, Finset.sum_add_distrib]; rw [hsum1, hsum2, hsum3]; ring

/-- Specialization of `cueCriterion_hasFDerivAt` at `(β₀ n, γ₀ n)` (`L756–760`, `L2135`): when
`hacLongRunVar k a g n (β₀ n) (γ₀ n) ω` is positive definite, the Fréchet derivative of
`γ' ↦ cueCriterion k a g n (β₀ n) γ' ω` at `γ₀ n` in direction `h` equals
`2 n ((orthJacMatrix ...)ᵀ *ᵥ (Ω̂_{n,0}^{-1/2} *ᵥ ĝ_{n,0})) ⬝ᵥ h`. -/
theorem cueCriterion_fderiv_at_null {Ω : Type*} {d d_β d_γ : ℕ} {k : ℝ → ℝ}
    (hk_even : ∀ x : ℝ, k x = k (-x)) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) (ω : Ω)
    (hdiff : ∀ t ∈ Finset.Icc 1 n, ∀ i : Fin d,
      DifferentiableAt ℝ (fun γ' ↦ g n t (β₀ n) γ' ω i) (γ₀ n))
    (hjac : ∀ t ∈ Finset.Icc 1 n, ∀ i : Fin d, ∀ j : Fin d_γ,
      fderiv ℝ (fun γ' ↦ g n t (β₀ n) γ' ω i) (γ₀ n) (Pi.single j 1) =
        gJac n t (β₀ n) (γ₀ n) ω i j)
    (hΩ_pd : (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω).PosDef) (h : Fin d_γ → ℝ) :
    fderiv ℝ (fun γ' ↦ cueCriterion k a g n (β₀ n) γ' ω) (γ₀ n) h =
      2 * (n : ℝ) * (((orthJacMatrix k a g gJac β₀ γ₀ n ω)ᵀ *ᵥ
        ((CFC.sqrt (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω))⁻¹ *ᵥ
          empiricalMoment g n (β₀ n) (γ₀ n) ω)) ⬝ᵥ h) := by
  have hunit : IsUnit (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hΩ_pd.det_pos.ne')
  rw [(cueCriterion_hasFDerivAt hk_even a g gJac n (β₀ n) (γ₀ n) ω hdiff hjac hunit).fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ← empiricalMomentJac_def, ← lambdaHatTwo_def]
  let om0 := hacLongRunVar k a g n (β₀ n) (γ₀ n) ω
  let g0 := empiricalMoment g n (β₀ n) (γ₀ n) ω
  let J := empiricalMomentJac gJac β₀ n (γ₀ n) ω
  let K := kronRowContract (om0⁻¹ *ᵥ g0) (lambdaHatTwo k a g gJac β₀ n (γ₀ n) ω)
  have hpull : ∀ j : Fin d_γ, om0⁻¹ *ᵥ (J *ᵥ Pi.single j 1 - K *ᵥ Pi.single j 1) =
      (om0⁻¹ * (J - K)) *ᵥ Pi.single j 1 := fun j ↦ by
    rw [← Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  change 2 * (n : ℝ) * ∑ j : Fin d_γ, (g0 ⬝ᵥ (om0⁻¹ *ᵥ (J *ᵥ Pi.single j 1 -
    K *ᵥ Pi.single j 1))) * h j = _
  simp_rw [hpull]; rw [sum_proj_single_dot, orthJacMatrix_def]; congr 1
  dsimp only [J, K, g0, om0]
  rw [← inv_cfc_sqrt_mul_self_real hΩ_pd, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [Matrix.transpose_mul, inv_cfc_sqrt_transpose_real hΩ_pd, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec]

/-- Slice infimum upper bound (`eq:CUAR`, L352, L1611): for any `γ` with `(β, γ) ∈ Θ`, whenever the
CUE criterion is nonnegative along the `β`-slice `{γ' | (β, γ') ∈ Θ}`, `subsetARStat Θ k a g n β ω`
is bounded above by `cueCriterion k a g n β γ ω`. -/
theorem subsetARStat_le_cueCriterion {Ω : Type*} {d d_β d_γ : ℕ}
    {Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))} {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {n : ℕ} {β : Fin d_β → ℝ} {γ : Fin d_γ → ℝ} {ω : Ω} (hmem : (β, γ) ∈ Θ)
    (hnonneg : ∀ γ' : Fin d_γ → ℝ, (β, γ') ∈ Θ → 0 ≤ cueCriterion k a g n β γ' ω) :
    subsetARStat Θ k a g n β ω ≤ cueCriterion k a g n β γ ω := by
  rw [subsetARStat_def]
  exact csInf_le ⟨0, fun _ ⟨γ', hγ', heq⟩ ↦ heq ▸ hnonneg γ' hγ'⟩ ⟨γ, hmem, rfl⟩

/-- Decomposition `\hat{\Lambda}_n^2(\gamma_{n,0}) = \hat{\Lambda}_{z,n,0} \Pi_{n,\gamma} +
\hat{\Lambda}_{V,n,0}` (`eq:Lambda_decomp`). -/
theorem lambdaHatTwo_eq_lambdaHatZ_mul_piGamma_add_lambdaHatV {Ω : Type*} [MeasurableSpace Ω]
    {d d_β d_γ : ℕ} (P : ℕ → Measure Ω) (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) (ω : Ω) :
    lambdaHatTwo k a g gJac β₀ n (γ₀ n) ω =
      lambdaHatZ k a g β₀ γ₀ n ω * piGamma (P n) gJac β₀ γ₀ n +
        lambdaHatV (P n) k a g gJac β₀ γ₀ n ω := by
  ext ⟨p, q⟩ j
  rw [lambdaHatTwo_def, Matrix.add_apply, lambdaHatV_def, lambdaHatZ_def]
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => arg 1; rw [Finset.sum_comm]
  conv_rhs =>
    arg 1; arg 2; ext t; rw [Finset.sum_comm]; arg 2; ext s
    rw [Finset.sum_eq_single p (fun x _ hxp ↦ by simp [Ne.symm hxp])
      (fun habs ↦ absurd (Finset.mem_univ p) habs)]
  simp only [↓reduceIte]
  conv_rhs => rw [← Finset.sum_add_distrib]; arg 2; ext t; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [jacResidual_def, pseudoResidual_def, Matrix.sub_apply]; ring

end CUEFirstOrder

end Papers.arxiv_2507_01167
