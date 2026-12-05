module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolas Hauschka, Peter Balazs, Lukas
   Köhldorfer, "Details on the distribution co-orbit space $\mathcal{H}^{\infty}_w$",
   arXiv:2502.07378, https://arxiv.org/abs/2502.07378. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Frames, Frame Operators, Canonical Dual Frames, and Cross Gram Operators

Formalizes Section 2.2 (`SAMPTA.tex`, lines 201–224) of Hauschka, Balazs, and Köhldorfer,
*Details on the distribution co-orbit space $\mathcal{H}^{\infty}_w$* (`arXiv:2502.07378`):

- **Frames (`IsFrame`)**: Countable families $\psi = (\psi_k)_{k \in X}$ in a complex Hilbert
  space $\mathcal{H}$ satisfying $A \|f\|^2 \le \sum_{k \in X} |\langle f, \psi_k \rangle|^2 \le
  B \|f\|^2$ for positive frame bounds $0 < A \le B$. (In Mathlib's inner product convention,
  $\langle f, \psi_k \rangle_{\mathrm{paper}} = \langle \psi_k, f \rangle_{\mathbb{C}}$.)
- **Analysis and synthesis operators (`analysisOp`, `synthesisOp`)**: The bounded analysis
  operator $C_\psi : \mathcal{H} \to \ell^2(X)$ and its Hilbert-space adjoint
  $D_\psi = C_\psi^\dagger : \ell^2(X) \to \mathcal{H}$, unconditional series representation
  $D_\psi c = \sum_{k \in X} c_k \psi_k$, and surjectivity of $D_\psi$.
- **Frame operator and canonical dual frame (`frameOp`, `frameOpEquiv`, `canonicalDualFrame`)**:
  Self-adjointness, positivity, coercivity, bounded invertibility of $S_\psi = D_\psi C_\psi$,
  frame property of $\tilde{\psi}_k = S_\psi^{-1} \psi_k$, and the frame reconstruction identities
  (\ref{framerec}).
- **Dual frames and cross Gram matrix (`IsDualFrame`, `crossGramL2`)**: General dual frame pairs
  $(\psi, \tilde{\psi})$ and the bounded cross Gram operator
  $G_{\tilde{\psi}, \psi} = C_{\tilde{\psi}} D_\psi$ on $\ell^2(X)$.

## Main declarations

- `IsFrame`, `analysisOp`, `synthesisOp`, `synthesisOp_hasSum`, `synthesisOp_apply`,
  `synthesisOp_surjective`
- `frameOp`, `frameOp_apply`, `isSelfAdjoint_frameOp`, `isPositive_frameOp`, `frameOpEquiv`
- `canonicalDualFrame`, `isFrame_canonicalDualFrame`, `frame_reconstruction_left`,
  `frame_reconstruction_right`
- `IsDualFrame`, `isDualFrame_canonicalDualFrame`, `crossGramEntry`, `crossGramL2`,
  `crossGramL2_apply`

## Source correspondence

- `SAMPTA.tex` (Section 2.2, lines 201–224, equation
  `\label{framerec}`): all declarations above.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 3 line 258).
-/

@[expose] public section

open Filter Set Topology InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProduct ComplexConjugate

noncomputable section

namespace Papers.arxiv_2502_07378

section FrameAnalysis

variable {X ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- A countable family `ψ : X → ℋ` in a complex Hilbert space `ℋ` is a **frame** if there exist
positive frame bounds `0 < A ≤ B` such that
`A * ‖f‖ ^ 2 ≤ ∑' k, ‖⟪ψ k, f⟫_ℂ‖ ^ 2 ≤ B * ‖f‖ ^ 2` for every `f : ℋ`
(`SAMPTA.tex`, line 204). -/
def IsFrame (ψ : X → ℋ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
    ∀ f : ℋ, Summable (fun k : X ↦ ‖⟪ψ k, f⟫_ℂ‖ ^ 2) ∧
      A * ‖f‖ ^ 2 ≤ ∑' k : X, ‖⟪ψ k, f⟫_ℂ‖ ^ 2 ∧
      ∑' k : X, ‖⟪ψ k, f⟫_ℂ‖ ^ 2 ≤ B * ‖f‖ ^ 2

theorem IsFrame.summable {ψ : X → ℋ} (hψ : IsFrame ψ) (f : ℋ) :
    Summable (fun k : X ↦ ‖⟪ψ k, f⟫_ℂ‖ ^ 2) := by
  obtain ⟨_, _, _, _, hf⟩ := hψ
  exact (hf f).1

theorem IsFrame.exists_bounds {ψ : X → ℋ} (hψ : IsFrame ψ) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
      ∀ f : ℋ, A * ‖f‖ ^ 2 ≤ ∑' k : X, ‖⟪ψ k, f⟫_ℂ‖ ^ 2 ∧
        ∑' k : X, ‖⟪ψ k, f⟫_ℂ‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
  obtain ⟨A, B, hA, hAB, hf⟩ := hψ
  exact ⟨A, B, hA, hAB, fun f ↦ ⟨(hf f).2.1, (hf f).2.2⟩⟩

/-- Membership of the analysis coefficient sequence `(⟪ψ k, f⟫_ℂ)_{k ∈ X}` in `ℓ^2(X; ℂ)`. -/
theorem IsFrame.memℓp_two {ψ : X → ℋ} (hψ : IsFrame ψ) (f : ℋ) :
    Memℓp (fun k : X ↦ ⟪ψ k, f⟫_ℂ) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hs := hψ.summable f
  convert hs using 1
  ext k
  simp

/-- The **analysis (coefficient) operator** $C_\psi : \mathcal{H} \to \ell^2(X)$ defined by
$C_\psi f = (\langle f, \psi_k \rangle)_{k \in X} =
(\langle \psi_k, f \rangle_{\mathbb{C}})_{k \in X}$ (`SAMPTA.tex`, line 206). -/
def analysisOp {ψ : X → ℋ} (hψ : IsFrame ψ) :
    ℋ →L[ℂ] lp (fun _ : X ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ ⟪ψ k, f⟫_ℂ, hψ.memℓp_two f⟩
      map_add' := fun f g ↦ by
        ext k
        exact inner_add_right (ψ k) f g
      map_smul' := fun c f ↦ by
        ext k
        exact inner_smul_right (ψ k) f c }
    (Real.sqrt hψ.exists_bounds.choose_spec.choose)
    (fun f ↦ by
      set A := hψ.exists_bounds.choose
      set B := hψ.exists_bounds.choose_spec.choose
      have hB_pos : 0 < B := lt_of_lt_of_le hψ.exists_bounds.choose_spec.choose_spec.1
        hψ.exists_bounds.choose_spec.choose_spec.2.1
      have hupper : ∑' k : X, ‖⟪ψ k, f⟫_ℂ‖ ^ 2 ≤ B * ‖f‖ ^ 2 :=
        (hψ.exists_bounds.choose_spec.choose_spec.2.2 f).2
      let y : lp (fun _ : X ↦ ℂ) 2 := ⟨fun k ↦ ⟪ψ k, f⟫_ℂ, hψ.memℓp_two f⟩
      change ‖y‖ ≤ Real.sqrt B * ‖f‖
      have hnorm_sq : ‖y‖ ^ 2 = ∑' k : X, ‖⟪ψ k, f⟫_ℂ‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
        exact h
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hnorm_sq, mul_pow,
        Real.sq_sqrt hB_pos.le]
      exact hupper)

@[simp]
theorem analysisOp_apply {ψ : X → ℋ} (hψ : IsFrame ψ) (f : ℋ) (k : X) :
    (analysisOp hψ f).1 k = ⟪ψ k, f⟫_ℂ := rfl

theorem norm_analysisOp_sq {ψ : X → ℋ} (hψ : IsFrame ψ) (f : ℋ) :
    ‖analysisOp hψ f‖ ^ 2 = ∑' k : X, ‖⟪ψ k, f⟫_ℂ‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (analysisOp hψ f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, analysisOp_apply] at h
  exact h

theorem frame_bounds_analysisOp {ψ : X → ℋ} (hψ : IsFrame ψ) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
      ∀ f : ℋ, A * ‖f‖ ^ 2 ≤ ‖analysisOp hψ f‖ ^ 2 ∧ ‖analysisOp hψ f‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
  obtain ⟨A, B, hA, hAB, hf⟩ := hψ.exists_bounds
  refine ⟨A, B, hA, hAB, fun f ↦ ?_⟩
  rw [norm_analysisOp_sq]
  exact hf f

end FrameAnalysis

section FrameSynthesis

variable {X ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- The **synthesis operator** $D_\psi : \ell^2(X) \to \mathcal{H}$, defined as the Hilbert-space
adjoint $C_\psi^\dagger$ (`SAMPTA.tex`, line 209). -/
def synthesisOp {ψ : X → ℋ} (hψ : IsFrame ψ) :
    lp (fun _ : X ↦ ℂ) 2 →L[ℂ] ℋ :=
  (analysisOp hψ)†

/-- Adjointness relation
$\langle D_\psi c, f \rangle_{\mathbb{C}} = \langle c, C_\psi f \rangle_{\ell^2}$. -/
theorem synthesisOp_inner_left {ψ : X → ℋ} (hψ : IsFrame ψ)
    (c : lp (fun _ : X ↦ ℂ) 2) (f : ℋ) :
    ⟪synthesisOp hψ c, f⟫_ℂ = ⟪c, analysisOp hψ f⟫_ℂ :=
  adjoint_inner_left (analysisOp hψ) f c

/-- Evaluation of `synthesisOp` on a finitely supported sequence `lp.single 2 k a`. -/
theorem synthesisOp_single [DecidableEq X] {ψ : X → ℋ} (hψ : IsFrame ψ) (k : X) (a : ℂ) :
    synthesisOp hψ (lp.single (E := fun _ : X ↦ ℂ) 2 k a) = a • ψ k := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [synthesisOp_inner_left, lp.inner_single_left, inner_smul_left, analysisOp_apply,
    RCLike.inner_apply, mul_comm]

private lemma synthesisOp_sub_finset_norm_le {ψ : X → ℋ} (hψ : IsFrame ψ)
    (c : lp (fun _ : X ↦ ℂ) 2) {B : ℝ} (hB_pos : 0 < B)
    (hB : ∀ f : ℋ, ‖analysisOp hψ f‖ ^ 2 ≤ B * ‖f‖ ^ 2) (s : Finset X) :
    ‖synthesisOp hψ c - s.sum fun k ↦ c.1 k • ψ k‖ ≤
      Real.sqrt B * Real.sqrt (∑' k : {k : X // k ∉ s}, ‖c.1 k.1‖ ^ 2) := by
  let u : ℋ := synthesisOp hψ c - s.sum fun k ↦ c.1 k • ψ k
  have hc_sum : Summable (fun k : X ↦ ‖c.1 k‖ ^ 2) := by
    have h := (lp.memℓp c).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h
  have hinner_sum : Summable (fun k : X ↦ ⟪c.1 k, (analysisOp hψ u).1 k⟫_ℂ) :=
    lp.summable_inner c (analysisOp hψ u)
  have hu_inner : ⟪u, u⟫_ℂ =
      ∑' k : {k : X // k ∉ s}, ⟪c.1 k.1, (analysisOp hψ u).1 k.1⟫_ℂ := by
    have h1 : ⟪u, u⟫_ℂ =
        ⟪synthesisOp hψ c, u⟫_ℂ - ⟪s.sum fun k ↦ c.1 k • ψ k, u⟫_ℂ :=
      inner_sub_left _ _ _
    have h2 : ⟪synthesisOp hψ c, u⟫_ℂ =
        ∑' k : X, ⟪c.1 k, (analysisOp hψ u).1 k⟫_ℂ :=
      synthesisOp_inner_left hψ c u
    have h3 : ⟪s.sum fun k ↦ c.1 k • ψ k, u⟫_ℂ =
        s.sum fun k ↦ ⟪c.1 k, (analysisOp hψ u).1 k⟫_ℂ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, RCLike.inner_apply, analysisOp_apply, mul_comm]
    have hsplit := hinner_sum.sum_add_tsum_compl (s := s)
    change (s.sum fun x ↦ ⟪c.1 x, (analysisOp hψ u).1 x⟫_ℂ) +
      ∑' x : {k : X // k ∉ s}, ⟪c.1 x.1, (analysisOp hψ u).1 x.1⟫_ℂ =
      ∑' x : X, ⟪c.1 x, (analysisOp hψ u).1 x⟫_ℂ at hsplit
    rw [h1, h2, h3, ← hsplit, add_sub_cancel_left]
  let cTail : lp (fun _ : {k : X // k ∉ s} ↦ ℂ) 2 :=
    ⟨fun k ↦ c.1 k.1, by
      change Memℓp (fun k : {k : X // k ∉ s} ↦ c.1 k.1) 2
      rw [memℓp_gen_iff (by norm_num)]
      have hsub : Summable fun k : {k : X // k ∉ s} ↦ ‖c.1 k.1‖ ^ 2 :=
        hc_sum.subtype (fun k : X ↦ k ∉ s)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      exact hsub⟩
  let yTail : lp (fun _ : {k : X // k ∉ s} ↦ ℂ) 2 :=
    ⟨fun k ↦ (analysisOp hψ u).1 k.1, by
      change Memℓp (fun k : {k : X // k ∉ s} ↦ (analysisOp hψ u).1 k.1) 2
      rw [memℓp_gen_iff (by norm_num)]
      have hsub : Summable fun k : {k : X // k ∉ s} ↦ ‖⟪ψ k.1, u⟫_ℂ‖ ^ 2 :=
        (hψ.summable u).subtype (fun k : X ↦ k ∉ s)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, analysisOp_apply]
      exact hsub⟩
  have htail_eq : ⟪u, u⟫_ℂ = ⟪cTail, yTail⟫_ℂ := hu_inner
  have hcTail_norm : ‖cTail‖ = Real.sqrt (∑' k : {k : X // k ∉ s}, ‖c.1 k.1‖ ^ 2) := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) cTail
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← Real.sqrt_sq (norm_nonneg cTail), h]
  have hyTail_norm_le : ‖yTail‖ ≤ Real.sqrt B * ‖u‖ := by
    have hy_sq : ‖yTail‖ ^ 2 = ∑' k : {k : X // k ∉ s}, ‖⟪ψ k.1, u⟫_ℂ‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) yTail
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      exact h
    have hy_le : ‖yTail‖ ^ 2 ≤ B * ‖u‖ ^ 2 := by
      rw [hy_sq]
      have hsplit :=
        (hψ.summable u).tsum_subtype_add_tsum_subtype_compl ({k : X | k ∉ s} : Set X)
      have hnonneg :
          0 ≤ ∑' k : ↑({k : X | k ∉ s}ᶜ : Set X), ‖⟪ψ k.1, u⟫_ℂ‖ ^ 2 :=
        tsum_nonneg fun _ ↦ sq_nonneg _
      have hsub_le :
          ∑' k : {k : X // k ∉ s}, ‖⟪ψ k.1, u⟫_ℂ‖ ^ 2 ≤ ∑' k : X, ‖⟪ψ k, u⟫_ℂ‖ ^ 2 := by
        change ∑' k : ({k : X | k ∉ s} : Set X), ‖⟪ψ k.1, u⟫_ℂ‖ ^ 2 ≤ _
        linarith
      calc
        ∑' k : {k : X // k ∉ s}, ‖⟪ψ k.1, u⟫_ℂ‖ ^ 2
            ≤ ∑' k : X, ‖⟪ψ k, u⟫_ℂ‖ ^ 2 := hsub_le
        _ = ‖analysisOp hψ u‖ ^ 2 := (norm_analysisOp_sq hψ u).symm
        _ ≤ B * ‖u‖ ^ 2 := hB u
    rw [← sq_le_sq₀ (norm_nonneg yTail) (by positivity), mul_pow, Real.sq_sqrt hB_pos.le]
    exact hy_le
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt B * ‖cTail‖) * ‖u‖ := by
    calc
      ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := norm_sq_eq_re_inner u
      _ ≤ ‖⟪u, u⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖⟪cTail, yTail⟫_ℂ‖ := by rw [htail_eq]
      _ ≤ ‖cTail‖ * ‖yTail‖ := norm_inner_le_norm cTail yTail
      _ ≤ ‖cTail‖ * (Real.sqrt B * ‖u‖) :=
        mul_le_mul_of_nonneg_left hyTail_norm_le (norm_nonneg cTail)
      _ = (Real.sqrt B * ‖cTail‖) * ‖u‖ := by ring
  rw [← hcTail_norm]
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]
    positivity
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    nlinarith

/-- Unconditional convergence of the synthesis series $D_\psi c = \sum_{k \in X} c_k \psi_k$ in
$\mathcal{H}$ (`SAMPTA.tex`, line 209). -/
theorem synthesisOp_hasSum {ψ : X → ℋ} (hψ : IsFrame ψ) (c : lp (fun _ : X ↦ ℂ) 2) :
    HasSum (fun k : X ↦ c.1 k • ψ k) (synthesisOp hψ c) := by
  obtain ⟨A, B, hA, hAB, hbounds⟩ := frame_bounds_analysisOp hψ
  have hB_pos : 0 < B := lt_of_lt_of_le hA hAB
  have htail_zero :
      Tendsto (fun s : Finset X ↦ Real.sqrt B * Real.sqrt (∑' k : {k : X // k ∉ s}, ‖c.1 k.1‖ ^ 2))
        atTop (𝓝 0) := by
    have h1 := tendsto_tsum_compl_atTop_zero (fun k : X ↦ ‖c.1 k‖ ^ 2)
    have h2 : Tendsto (fun s : Finset X ↦ Real.sqrt (∑' k : {k : X // k ∉ s}, ‖c.1 k.1‖ ^ 2))
        atTop (𝓝 0) := by
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    have hmul := h2.const_mul (Real.sqrt B)
    rw [mul_zero] at hmul
    exact hmul
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp htail_zero) ε hε] with s hs
  rw [dist_eq_norm, norm_sub_rev]
  have hle := synthesisOp_sub_finset_norm_le hψ c hB_pos (fun f ↦ (hbounds f).2) s
  have hnonneg : 0 ≤ Real.sqrt B * Real.sqrt (∑' k : {k : X // k ∉ s}, ‖c.1 k.1‖ ^ 2) :=
    by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hs
  exact lt_of_le_of_lt hle hs

/-- Series formula $D_\psi c = \sum_{k \in X} c_k \psi_k$ (`SAMPTA.tex`, line 209). -/
theorem synthesisOp_apply {ψ : X → ℋ} (hψ : IsFrame ψ) (c : lp (fun _ : X ↦ ℂ) 2) :
    synthesisOp hψ c = ∑' k : X, c.1 k • ψ k :=
  (synthesisOp_hasSum hψ c).tsum_eq.symm

/-- The **frame operator** $S_\psi = D_\psi C_\psi : \mathcal{H} \to \mathcal{H}$
(`SAMPTA.tex`, line 213). -/
def frameOp {ψ : X → ℋ} (hψ : IsFrame ψ) : ℋ →L[ℂ] ℋ :=
  (synthesisOp hψ).comp (analysisOp hψ)

/-- Series representation $S_\psi f = \sum_{k \in X} \langle f, \psi_k \rangle \psi_k$
(`SAMPTA.tex`, line 213). -/
theorem frameOp_apply {ψ : X → ℋ} (hψ : IsFrame ψ) (f : ℋ) :
    frameOp hψ f = ∑' k : X, ⟪ψ k, f⟫_ℂ • ψ k :=
  synthesisOp_apply hψ (analysisOp hψ f)

/-- The frame operator $S_\psi$ is self-adjoint (`SAMPTA.tex`, line 214). -/
theorem isSelfAdjoint_frameOp {ψ : X → ℋ} (hψ : IsFrame ψ) :
    IsSelfAdjoint (frameOp hψ) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, frameOp, adjoint_comp,
    synthesisOp, adjoint_adjoint]

/-- Adjoint-operator equation `(frameOp hψ)† = frameOp hψ`. -/
theorem adjoint_frameOp {ψ : X → ℋ} (hψ : IsFrame ψ) :
    (frameOp hψ)† = frameOp hψ := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact isSelfAdjoint_frameOp hψ

/-- Inner product identity $\langle S_\psi x, y \rangle_{\mathbb{C}} =
\langle C_\psi x, C_\psi y \rangle_{\ell^2}$. -/
theorem frameOp_inner {ψ : X → ℋ} (hψ : IsFrame ψ) (x y : ℋ) :
    ⟪frameOp hψ x, y⟫_ℂ = ⟪analysisOp hψ x, analysisOp hψ y⟫_ℂ :=
  synthesisOp_inner_left hψ (analysisOp hψ x) y

/-- The frame operator $S_\psi$ is positive (`SAMPTA.tex`, line 214). -/
theorem isPositive_frameOp {ψ : X → ℋ} (hψ : IsFrame ψ) :
    (frameOp hψ).IsPositive := by
  refine ⟨?_, fun f ↦ ?_⟩
  · intro x y
    have hadj := adjoint_inner_left (frameOp hψ) y x
    rw [adjoint_frameOp hψ] at hadj
    exact hadj
  · change 0 ≤ RCLike.re ⟪frameOp hψ f, f⟫_ℂ
    rw [frameOp_inner, ← norm_sq_eq_re_inner]
    positivity

/-- Coercivity and lower bound $A \|f\| \le \|S_\psi f\|$ for the frame operator
(`SAMPTA.tex`, line 214). -/
theorem frameOp_bounded_below {ψ : X → ℋ} (hψ : IsFrame ψ) :
    ∃ A : ℝ, 0 < A ∧ ∀ f : ℋ, A * ‖f‖ ≤ ‖frameOp hψ f‖ := by
  obtain ⟨A, B, hA, _, hbounds⟩ := frame_bounds_analysisOp hψ
  refine ⟨A, hA, fun f ↦ ?_⟩
  by_cases hf : 0 < ‖f‖
  · refine (mul_le_mul_iff_left₀ hf).mp ?_
    calc
      A * ‖f‖ * ‖f‖ = A * ‖f‖ ^ 2 := by ring
      _ ≤ ‖analysisOp hψ f‖ ^ 2 := (hbounds f).1
      _ = RCLike.re ⟪analysisOp hψ f, analysisOp hψ f⟫_ℂ := norm_sq_eq_re_inner _
      _ = RCLike.re ⟪frameOp hψ f, f⟫_ℂ := by rw [frameOp_inner]
      _ ≤ ‖⟪frameOp hψ f, f⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖frameOp hψ f‖ * ‖f‖ := norm_inner_le_norm _ _
  · have hf0 : f = 0 := by simpa using hf
    simp [hf0]

theorem frameOp_ker_eq_bot {ψ : X → ℋ} (hψ : IsFrame ψ) :
    LinearMap.ker (frameOp hψ).toLinearMap = ⊥ := by
  obtain ⟨A, hA, hA_bound⟩ := frameOp_bounded_below hψ
  refine LinearMap.ker_eq_bot_of_injective fun x y hxy ↦ ?_
  have hsub : frameOp hψ (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hxy
  have hle := hA_bound (x - y)
  rw [hsub, norm_zero] at hle
  have hnorm0 : ‖x - y‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hA) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

theorem frameOp_range_eq_top {ψ : X → ℋ} (hψ : IsFrame ψ) :
    LinearMap.range (frameOp hψ).toLinearMap = ⊤ := by
  obtain ⟨A, hA, hA_bound⟩ := frameOp_bounded_below hψ
  have hanti : AntilipschitzWith A⁻¹.toNNReal (frameOp hψ) := by
    refine ContinuousLinearMap.antilipschitz_of_bound (frameOp hψ) ?_
    simp_rw [Real.coe_toNNReal', max_eq_left_of_lt (inv_pos.mpr hA),
      ← inv_mul_le_iff₀ (inv_pos.mpr hA)]
    simpa using hA_bound
  have hclosed : IsClosed (LinearMap.range (frameOp hψ).toLinearMap : Set ℋ) :=
    hanti.isClosed_range (frameOp hψ).uniformContinuous
  have : CompleteSpace (LinearMap.range (frameOp hψ).toLinearMap) := hclosed.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal (𝕜 := ℂ) (LinearMap.range (frameOp hψ).toLinearMap),
    ContinuousLinearMap.orthogonal_range (𝕜 := ℂ) (frameOp hψ),
    adjoint_frameOp hψ, frameOp_ker_eq_bot hψ, Submodule.bot_orthogonal_eq_top]

/-- Bounded invertibility of the frame operator $S_\psi : \mathcal{H} \simeq_L \mathcal{H}$
(`SAMPTA.tex`, line 214). -/
def frameOpEquiv {ψ : X → ℋ} (hψ : IsFrame ψ) : ℋ ≃L[ℂ] ℋ :=
  ContinuousLinearEquiv.ofBijective (frameOp hψ) (frameOp_ker_eq_bot hψ) (frameOp_range_eq_top hψ)

@[simp]
theorem frameOpEquiv_apply {ψ : X → ℋ} (hψ : IsFrame ψ) (f : ℋ) :
    frameOpEquiv hψ f = frameOp hψ f := by
  simp [frameOpEquiv]

/-- The inverse frame operator $S_\psi^{-1}$ is self-adjoint. -/
theorem frameOpEquiv_symm_inner {ψ : X → ℋ} (hψ : IsFrame ψ) (x y : ℋ) :
    ⟪(frameOpEquiv hψ).symm x, y⟫_ℂ = ⟪x, (frameOpEquiv hψ).symm y⟫_ℂ := by
  have hadj := adjoint_inner_left (frameOp hψ) ((frameOpEquiv hψ).symm y) ((frameOpEquiv hψ).symm x)
  rw [adjoint_frameOp hψ] at hadj
  have h1 : frameOp hψ ((frameOpEquiv hψ).symm x) = x := by
    rw [← frameOpEquiv_apply hψ, (frameOpEquiv hψ).apply_symm_apply]
  have h2 : frameOp hψ ((frameOpEquiv hψ).symm y) = y := by
    rw [← frameOpEquiv_apply hψ, (frameOpEquiv hψ).apply_symm_apply]
  rw [h1, h2] at hadj
  rw [← inner_conj_symm, hadj, inner_conj_symm]

/-- Surjectivity of the synthesis operator $D_\psi : \ell^2(X) \to \mathcal{H}$
(`SAMPTA.tex`, line 212). -/
theorem synthesisOp_surjective {ψ : X → ℋ} (hψ : IsFrame ψ) :
    Function.Surjective (synthesisOp hψ) := fun f ↦
  ⟨analysisOp hψ ((frameOpEquiv hψ).symm f), by
    change frameOp hψ ((frameOpEquiv hψ).symm f) = f
    rw [← frameOpEquiv_apply hψ, (frameOpEquiv hψ).apply_symm_apply]⟩

/-- The **canonical dual frame** $\tilde{\psi}_k = S_\psi^{-1} \psi_k$ (`SAMPTA.tex`, line 218). -/
def canonicalDualFrame {ψ : X → ℋ} (hψ : IsFrame ψ) (k : X) : ℋ :=
  (frameOpEquiv hψ).symm (ψ k)

/-- First frame reconstruction formula $f = \sum_{k \in X} \langle f, \tilde{\psi}_k \rangle \psi_k$
(`SAMPTA.tex`, equation `\label{framerec}`, line 216). -/
theorem frame_reconstruction_left {ψ : X → ℋ} (hψ : IsFrame ψ) (f : ℋ) :
    ∑' k : X, ⟪canonicalDualFrame hψ k, f⟫_ℂ • ψ k = f := by
  have hcoeff : ∀ k : X, ⟪canonicalDualFrame hψ k, f⟫_ℂ = ⟪ψ k, (frameOpEquiv hψ).symm f⟫_ℂ :=
    fun k ↦ frameOpEquiv_symm_inner hψ (ψ k) f
  simp_rw [hcoeff]
  rw [← frameOp_apply hψ ((frameOpEquiv hψ).symm f), ← frameOpEquiv_apply hψ]
  exact (frameOpEquiv hψ).apply_symm_apply f

/-- Second frame reconstruction formula
$f = \sum_{k \in X} \langle f, \psi_k \rangle \tilde{\psi}_k$
(`SAMPTA.tex`, equation `\label{framerec}`, line 216). -/
theorem frame_reconstruction_right {ψ : X → ℋ} (hψ : IsFrame ψ) (f : ℋ) :
    ∑' k : X, ⟪ψ k, f⟫_ℂ • canonicalDualFrame hψ k = f := by
  have hterm : ∀ k : X, ⟪ψ k, f⟫_ℂ • canonicalDualFrame hψ k =
      (frameOpEquiv hψ).symm (⟪ψ k, f⟫_ℂ • ψ k) := fun k ↦ by
    simp [canonicalDualFrame]
  simp_rw [hterm]
  have hsum : Summable (fun k : X ↦ ⟪ψ k, f⟫_ℂ • ψ k) :=
    (synthesisOp_hasSum hψ (analysisOp hψ f)).summable
  have hmap := hsum.hasSum.map (frameOpEquiv hψ).symm.toContinuousLinearMap
    (frameOpEquiv hψ).symm.continuous
  have htsum := hmap.tsum_eq
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe] at htsum
  rw [htsum, ← frameOp_apply hψ f, ← frameOpEquiv_apply hψ]
  exact (frameOpEquiv hψ).symm_apply_apply f

/-- The canonical dual family $\tilde{\psi} = (S_\psi^{-1} \psi_k)_{k \in X}$ is a frame
(`SAMPTA.tex`, line 218). -/
theorem isFrame_canonicalDualFrame {ψ : X → ℋ} (hψ : IsFrame ψ) :
    IsFrame (canonicalDualFrame hψ) := by
  obtain ⟨A, B, hA, hAB, hbounds⟩ := hψ.exists_bounds
  have hB_pos : 0 < B := lt_of_lt_of_le hA hAB
  let Sinv : ℋ →L[ℂ] ℋ := (frameOpEquiv hψ).symm.toContinuousLinearMap
  have hcoeff : ∀ (f : ℋ) (k : X), ⟪canonicalDualFrame hψ k, f⟫_ℂ = ⟪ψ k, Sinv f⟫_ℂ :=
    fun f k ↦ frameOpEquiv_symm_inner hψ (ψ k) f
  have hSf_eq : ∀ f : ℋ, frameOp hψ (Sinv f) = f := fun f ↦ by
    change frameOp hψ ((frameOpEquiv hψ).symm f) = f
    rw [← frameOpEquiv_apply hψ, (frameOpEquiv hψ).apply_symm_apply]
  have hSinv_norm : ‖Sinv‖ ≤ A⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hA.le) fun f ↦ ?_
    have hA_below : A * ‖Sinv f‖ ≤ ‖frameOp hψ (Sinv f)‖ := by
      by_cases hg : 0 < ‖Sinv f‖
      · refine (mul_le_mul_iff_left₀ hg).mp ?_
        calc
          A * ‖Sinv f‖ * ‖Sinv f‖ = A * ‖Sinv f‖ ^ 2 := by ring
          _ ≤ ∑' k : X, ‖⟪ψ k, Sinv f⟫_ℂ‖ ^ 2 := (hbounds (Sinv f)).1
          _ = ‖analysisOp hψ (Sinv f)‖ ^ 2 := (norm_analysisOp_sq hψ (Sinv f)).symm
          _ = RCLike.re ⟪analysisOp hψ (Sinv f), analysisOp hψ (Sinv f)⟫_ℂ :=
            norm_sq_eq_re_inner (𝕜 := ℂ) _
          _ = RCLike.re ⟪frameOp hψ (Sinv f), Sinv f⟫_ℂ := by rw [frameOp_inner]
          _ ≤ ‖⟪frameOp hψ (Sinv f), Sinv f⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖frameOp hψ (Sinv f)‖ * ‖Sinv f‖ := norm_inner_le_norm _ _
      · have hg0 : Sinv f = 0 := by simpa using hg
        simp [hg0]
    rw [hSf_eq f] at hA_below
    rw [inv_mul_eq_div, le_div_iff₀' hA]
    exact hA_below
  refine ⟨B⁻¹, A⁻¹, inv_pos.mpr hB_pos, inv_anti₀ hA hAB, fun f ↦ ?_⟩
  simp_rw [hcoeff f]
  refine ⟨hψ.summable (Sinv f), ?_, ?_⟩
  · have h4 : ‖f‖ ^ 2 ≤ ‖analysisOp hψ (Sinv f)‖ * (Real.sqrt B * ‖f‖) := by
      calc
        ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) f
        _ = RCLike.re ⟪frameOp hψ (Sinv f), f⟫_ℂ := by rw [hSf_eq f]
        _ = RCLike.re ⟪analysisOp hψ (Sinv f), analysisOp hψ f⟫_ℂ := by rw [frameOp_inner]
        _ ≤ ‖⟪analysisOp hψ (Sinv f), analysisOp hψ f⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖analysisOp hψ (Sinv f)‖ * ‖analysisOp hψ f‖ := norm_inner_le_norm _ _
        _ ≤ ‖analysisOp hψ (Sinv f)‖ * (Real.sqrt B * ‖f‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_analysisOp_sq, mul_pow,
            Real.sq_sqrt hB_pos.le]
          exact (hbounds f).2
    have h5 : ‖f‖ ≤ Real.sqrt B * ‖analysisOp hψ (Sinv f)‖ := by
      by_cases hf0 : ‖f‖ = 0
      · rw [hf0]; positivity
      · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
        nlinarith
    have h6 : ‖f‖ ^ 2 ≤ B * ∑' k : X, ‖⟪ψ k, Sinv f⟫_ℂ‖ ^ 2 := by
      calc
        ‖f‖ ^ 2 ≤ (Real.sqrt B * ‖analysisOp hψ (Sinv f)‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h5
        _ = B * ‖analysisOp hψ (Sinv f)‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB_pos.le]
        _ = B * ∑' k : X, ‖⟪ψ k, Sinv f⟫_ℂ‖ ^ 2 := by rw [norm_analysisOp_sq]
    rw [inv_mul_eq_div, div_le_iff₀' hB_pos]
    exact h6
  · have hsum_inner : ∑' k : X, ‖⟪ψ k, Sinv f⟫_ℂ‖ ^ 2 = RCLike.re ⟪f, Sinv f⟫_ℂ := by
      calc
        ∑' k : X, ‖⟪ψ k, Sinv f⟫_ℂ‖ ^ 2 = ‖analysisOp hψ (Sinv f)‖ ^ 2 :=
          (norm_analysisOp_sq hψ (Sinv f)).symm
        _ = RCLike.re ⟪analysisOp hψ (Sinv f), analysisOp hψ (Sinv f)⟫_ℂ :=
          norm_sq_eq_re_inner (𝕜 := ℂ) _
        _ = RCLike.re ⟪frameOp hψ (Sinv f), Sinv f⟫_ℂ := by rw [frameOp_inner]
        _ = RCLike.re ⟪f, Sinv f⟫_ℂ := by rw [hSf_eq f]
    calc
      ∑' k : X, ‖⟪ψ k, Sinv f⟫_ℂ‖ ^ 2 = RCLike.re ⟪f, Sinv f⟫_ℂ := hsum_inner
      _ ≤ ‖⟪f, Sinv f⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖f‖ * ‖Sinv f‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (‖Sinv‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm Sinv f) (norm_nonneg f)
      _ ≤ ‖f‖ * (A⁻¹ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSinv_norm (norm_nonneg f))
          (norm_nonneg f)
      _ = A⁻¹ * ‖f‖ ^ 2 := by ring

/-- Two countable families `ψ dual : X → ℋ` form a **dual frame pair** if both are frames in `ℋ`
and satisfy the frame reconstruction identities (`SAMPTA.tex`, line 218). -/
def IsDualFrame (ψ dual : X → ℋ) : Prop :=
  IsFrame ψ ∧ IsFrame dual ∧
    ∀ f : ℋ, (∑' k : X, ⟪dual k, f⟫_ℂ • ψ k = f) ∧ (∑' k : X, ⟪ψ k, f⟫_ℂ • dual k = f)

/-- The canonical dual frame `canonicalDualFrame hψ` forms a dual frame pair with `ψ`. -/
theorem isDualFrame_canonicalDualFrame {ψ : X → ℋ} (hψ : IsFrame ψ) :
    IsDualFrame ψ (canonicalDualFrame hψ) :=
  ⟨hψ, isFrame_canonicalDualFrame hψ, fun f ↦
    ⟨frame_reconstruction_left hψ f, frame_reconstruction_right hψ f⟩⟩

/-- Entry $(G_{\tilde{\psi}, \psi})_{k, l} = \langle \psi_l, \tilde{\psi}_k \rangle =
\langle \tilde{\psi}_k, \psi_l \rangle_{\mathbb{C}}$ of the cross Gram matrix
(`SAMPTA.tex`, line 219). -/
def crossGramEntry (dual ψ : X → ℋ) (k l : X) : ℂ :=
  ⟪dual k, ψ l⟫_ℂ

omit [CompleteSpace ℋ] in
@[simp]
theorem crossGramEntry_apply (dual ψ : X → ℋ) (k l : X) :
    crossGramEntry dual ψ k l = ⟪dual k, ψ l⟫_ℂ := rfl

/-- The **cross Gram operator**
$G_{\tilde{\psi}, \psi} = C_{\tilde{\psi}} D_\psi : \ell^2(X) \to \ell^2(X)$
associated with two frames $\psi$ and $\tilde{\psi}$ (`SAMPTA.tex`, lines 220–221). -/
def crossGramL2 {ψ dual : X → ℋ} (hψ : IsFrame ψ) (hdual : IsFrame dual) :
    lp (fun _ : X ↦ ℂ) 2 →L[ℂ] lp (fun _ : X ↦ ℂ) 2 :=
  (analysisOp hdual).comp (synthesisOp hψ)

/-- Matrix-vector action $(G_{\tilde{\psi}, \psi} \alpha)_k =
\sum_{l \in X} \langle \psi_l, \tilde{\psi}_k \rangle \alpha_l$ on $\ell^2(X)$. -/
theorem crossGramL2_apply {ψ dual : X → ℋ} (hψ : IsFrame ψ) (hdual : IsFrame dual)
    (α : lp (fun _ : X ↦ ℂ) 2) (k : X) :
    (crossGramL2 hψ hdual α).1 k = ∑' l : X, crossGramEntry dual ψ k l * α.1 l := by
  change ⟪dual k, synthesisOp hψ α⟫_ℂ = ∑' l : X, ⟪dual k, ψ l⟫_ℂ * α.1 l
  rw [synthesisOp_apply hψ α]
  have hsum : Summable (fun l : X ↦ α.1 l • ψ l) := (synthesisOp_hasSum hψ α).summable
  have hcont : Continuous fun u : ℋ ↦ ⟪dual k, u⟫_ℂ := continuous_const.inner continuous_id
  have htsum : ⟪dual k, ∑' l : X, α.1 l • ψ l⟫_ℂ = ∑' l : X, ⟪dual k, α.1 l • ψ l⟫_ℂ := by
    have hmap := hsum.hasSum.map (innerSL ℂ (dual k)) hcont
    exact hmap.tsum_eq.symm
  rw [htsum]
  refine tsum_congr fun l ↦ ?_
  rw [inner_smul_right, mul_comm]

end FrameSynthesis

end Papers.arxiv_2502_07378

end
