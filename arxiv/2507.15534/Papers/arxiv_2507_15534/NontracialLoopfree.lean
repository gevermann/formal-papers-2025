module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Kiefer, Björn Schäfer, "Complete
   Classification of Directed Quantum Graphs on M2", arXiv:2507.15534 (v2),
   https://arxiv.org/abs/2507.15534v2, DOI: https://doi.org/10.1007/s11005-026-02052-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15534.NontracialOneEdge

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Nontracial Loopfree Undirected Remarks, Matsuda Comparison, and Loopfree Classification on $M_2$

Explicit simplified Kronecker quantum adjacency matrix and source-erratum witnesses for the
loopfree KMS-undirected family $\mathcal{G}^{(q,1C)}_{0,0,\gamma}$ ($\gamma \ge 0$), Matsuda's
uniqueness theorem and $\delta$-form framework equivalence between $(M_2(\mathbb{C}), \psi_q)$ and
$(M_2(\mathbb{C}), \omega_q)$, and the complete classification of loopfree quantum graphs on
$(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$) under standard Lean axioms (`arXiv:2507.15534v2`,
Sections 1.2 and 7).

## Main declarations
* `isLoopfree_and_isKMSUndirected_edgeSpaceQ1C_iff`, `normConstQ1C_zero_zero`,
  `adjKroneckerMatrix_edgeSpaceQ1C_zero_zero`,
  `adjKroneckerMatrix_edgeSpaceQ1C_zero_zero_ne_remark`: loopfree KMS-undirected slice
  $\gamma \ge 0$, simplified $4 \times 4$ matrix formula $A^{(q,1)}_{0,0,\gamma}$, and concrete
  disproofs of the prefactor and row-4 exponent typos in Remark 7.5.
* `eq_edgeSpaceQ1B_zero_iff_loopfree_gnsUndirected_one_edge`,
  `isIsomorphic_edgeSpaceQ1B_zero_iff_loopfree_gnsUndirected_one_edge`, `comul_smul_real`,
  `IsDeltaFormAdjMatrix`, `isQuantumAdjMatrix_smul_real_iff`,
  `isQuantumAdjMatrix_psiQ_iff_powersState`, `isGNSUndirectedAdjMatrix_psiQ_iff_powersState`,
  `isReflexiveAdjMatrix_psiQ_iff_powersState`, `isLoopfreeAdjMatrix_psiQ_iff_powersState`:
  Matsuda's uniqueness theorem and full $\delta$-form framework equivalence with the Powers state
  $\omega_q$ (`Remark 7.6`).
* `inIndexSetQ1C_zero_iff`, `iso_edgeSpaceQ1C_zero_one_one_I`,
  `not_exists_nonneg_iso_edgeSpaceQ1C_zero_zero_I`, `adjMatQ1CExplicit_zero_apply_two_zero`,
  `adjKroneckerMatrix_span_genMatQ1C_zero_entry_two_zero_ne`,
  `classification_loopfree_nontracial_M2`: complete loopfree nontracial classification on $M_2$
  (`Theorem 1.2`) and counterexamples to both typographical errors in the introduction statement.

## Source correspondence
* `\label{ntg::rmk:KMS-undirected_qgraphs_with_one_edge_on_(M2,psi_q)}`
  (`Chapter/7_nontracial_1edge.tex`, lines 392–409):
  `isLoopfree_and_isKMSUndirected_edgeSpaceQ1C_iff`, `normConstQ1C_zero_zero`,
  `adjKroneckerMatrix_edgeSpaceQ1C_zero_zero`,
  `adjKroneckerMatrix_edgeSpaceQ1C_zero_zero_ne_remark`.
* Matsuda $\omega_q$ comparison remark (`Chapter/7_nontracial_1edge.tex`, lines 417–438):
  `eq_edgeSpaceQ1B_zero_iff_loopfree_gnsUndirected_one_edge`,
  `isIsomorphic_edgeSpaceQ1B_zero_iff_loopfree_gnsUndirected_one_edge`, `IsDeltaFormAdjMatrix`,
  `isQuantumAdjMatrix_psiQ_iff_powersState`, `isGNSUndirectedAdjMatrix_psiQ_iff_powersState`.
* Introduction nontracial loopfree classification (`Chapter/1_introduction.tex`, lines 63–101):
  `classification_loopfree_nontracial_M2`, `iso_edgeSpaceQ1C_zero_one_one_I`,
  `not_exists_nonneg_iso_edgeSpaceQ1C_zero_zero_I`,
  `adjKroneckerMatrix_span_genMatQ1C_zero_entry_two_zero_ne`.

## Formalization Notes
* In `arXiv:2507.15534v2`, `\label{ntg::rmk:KMS-undirected_qgraphs_with_one_edge_on_(M2,psi_q)}`
  (`Chapter/7_nontracial_1edge.tex`, lines 396 and 406), two typographical errors appear: line 396
  prints prefactor $c$ instead of $c^{-1}$, and line 406 prints $-q^{1/2}\gamma$ instead of
  $-q^{-1/2}\gamma$ in entries $(4, 2)$ and $(4, 3)$ (0-indexed `(3, 1)` and `(3, 2)`). Both are
  witnessed at $q = 1/4, \gamma = 1$ in `adjKroneckerMatrix_edgeSpaceQ1C_zero_zero_ne_remark`, and
  the exact matrix is proved in `adjKroneckerMatrix_edgeSpaceQ1C_zero_zero`.
* In `arXiv:2507.15534v2`, `Chapter/1_introduction.tex`, lines 80–81 and line 88, two transcription
  discrepancies occur relative to Section 7: (a) lines 80–81 swap the $|\beta| < 1$ and
  $|\beta| = 1$ phase-normalization conditions from `\label{tra::eq:J^(1,qC)}`
  (`Chapter/7_nontracial_1edge.tex`, lines 43 and 45), printing $|\beta| < 1 \implies \gamma \ge 0$
  and $|\beta| = 1 \implies \arg(\gamma) \in [0, \pi)$ instead of
  $|\beta| = 1 \implies \gamma \ge 0$ and $|\beta| < 1 \implies \arg(\gamma) \in [0, \pi)$
  (witnessed by `iso_edgeSpaceQ1C_zero_one_one_I` and
  `not_exists_nonneg_iso_edgeSpaceQ1C_zero_zero_I`); and (b) line 88 prints
  $q^{3/2} \beta_- \overline{\gamma}$ instead of $q^{-5/2} \beta_- \overline{\gamma}$ in entry
  $(3, 1)$ (0-indexed $(2, 0)$) of $A_{0,\beta,\gamma}^{(q,1C)}$ (cf. lines 258 and 405 of
  `Chapter/7_nontracial_1edge.tex`, witnessed by
  `adjKroneckerMatrix_span_genMatQ1C_zero_entry_two_zero_ne`).
-/

public section
noncomputable section

open Matrix Complex
open scoped InnerProductSpace ComplexOrder MatrixOrder TensorProduct

namespace Papers.arxiv_2507_15534

local notation:max "Mat " n:max => Matrix (Fin n) (Fin n) ℂ

/-! ### 1. Loopfree KMS-Undirected Family (Remark 7.5) -/

section Remark75

/-- For canonical parameters $(\alpha, \beta, \gamma) \in J^{(q,1C)}$, `edgeSpaceQ1C hq0 α β γ` is
both loopfree and KMS-undirected if and only if $\alpha = 0$, $\beta = 0$, and
$\gamma \in [0, \infty)$. -/
theorem isLoopfree_and_isKMSUndirected_edgeSpaceQ1C_iff {q : ℝ} (hq0 : 0 < q)
    {α : ℂ} {β : ℝ} {γ : ℂ} (hJ : InIndexSetQ1C α β γ) :
    IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (edgeSpaceQ1C hq0 α β γ) ∧
        IsKMSUndirectedEdgeSpace (edgeSpaceQ1C hq0 α β γ) ↔
      α = 0 ∧ β = 0 ∧ IsNonnegRealComplex γ := by
  rw [isLoopfree_edgeSpaceQ1C_iff, isKMSUndirected_edgeSpaceQ1C_iff, isNonnegRealComplex_iff]
  refine ⟨fun ⟨hα, hβ, _, hγim⟩ ↦ ⟨hα, hβ, ?_⟩,
    fun ⟨hα, hβ, hγ⟩ ↦ by subst hα hβ; exact ⟨rfl, rfl, Complex.zero_im, hγ.1⟩⟩
  subst hα hβ
  rcases (inArgHalfPlane_iff γ).mp (((inIndexSetQ1C_def 0 0 γ).mp hJ).2.2.2.2 ⟨by simp, rfl⟩) with
    him_pos | ⟨_, hre⟩
  · linarith
  · exact ⟨hγim, hre⟩

/-- Simplified normalization constant `normConstQ1C q 0 0 γ` for real $\gamma$ ($q > 0$). -/
theorem normConstQ1C_zero_zero {q : ℝ} (hq0 : 0 < q) (γ : ℝ) :
    normConstQ1C q 0 0 (γ : ℂ) = ((q⁻¹ ^ 2 + 1) * γ ^ 2 + 2 * q) / (1 + q ^ 2) := by
  rw [normConstQ1C_apply, zero_add, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  have hnorm : ‖((q⁻¹ ^ 2 : ℝ) : ℂ) * (γ : ℂ)‖ ^ 2 = q⁻¹ ^ 4 * γ ^ 2 := by
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    congr 1; ring
  rw [hnorm]
  have h1q : 1 + q ^ 2 ≠ 0 := by positivity
  field_simp [hq0.ne', h1q]; ring

private lemma rpow_half_mul_inv_sq {q : ℝ} (hq0 : 0 < q) :
    q ^ (1 / 2 : ℝ) * q⁻¹ ^ 2 = q ^ (-(3 / 2 : ℝ)) := by
  rw [← Real.rpow_natCast q⁻¹ 2, Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le,
    ← Real.rpow_add hq0]
  congr 1; norm_num

private lemma rpow_neg_half_mul_inv_sq {q : ℝ} (hq0 : 0 < q) :
    q ^ (-(1 / 2 : ℝ)) * q⁻¹ ^ 2 = q ^ (-(5 / 2 : ℝ)) := by
  rw [← Real.rpow_natCast q⁻¹ 2, Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le,
    ← Real.rpow_add hq0]
  congr 1; norm_num

/-- Explicit $4 \times 4$ Kronecker quantum adjacency matrix $A^{(q,1)}_{0,0,\gamma}$ for real
$\gamma$ ($q > 0$) with prefactor $c^{-1} = (1 + q^2) / ((q^{-2} + 1)\gamma^2 + 2q)$ and
exponent $-1 / 2$ in entries `(3, 1)` and `(3, 2)`. -/
theorem adjKroneckerMatrix_edgeSpaceQ1C_zero_zero {q : ℝ} (hq0 : 0 < q) (γ : ℝ) :
    adjKroneckerMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
        (edgeSpaceQ1C hq0 0 0 (γ : ℂ)) =
      (((1 + q ^ 2) / ((q⁻¹ ^ 2 + 1) * γ ^ 2 + 2 * q) : ℝ) : ℂ) •
        Matrix.of
          ![![((q⁻¹ ^ 4 * γ ^ 2 : ℝ) : ℂ), ((q ^ (-(3 / 2 : ℝ)) * γ : ℝ) : ℂ),
              ((q ^ (-(3 / 2 : ℝ)) * γ : ℝ) : ℂ), (q : ℂ)],
            ![((q ^ (-(5 / 2 : ℝ)) * γ : ℝ) : ℂ), ((-q⁻¹ ^ 2 * γ ^ 2 : ℝ) : ℂ), 1,
              ((-q ^ (1 / 2 : ℝ) * γ : ℝ) : ℂ)],
            ![((q ^ (-(5 / 2 : ℝ)) * γ : ℝ) : ℂ), 1, ((-q⁻¹ ^ 2 * γ ^ 2 : ℝ) : ℂ),
              ((-q ^ (1 / 2 : ℝ) * γ : ℝ) : ℂ)],
            ![((q⁻¹ : ℝ) : ℂ), ((-q ^ (-(1 / 2 : ℝ)) * γ : ℝ) : ℂ),
              ((-q ^ (-(1 / 2 : ℝ)) * γ : ℝ) : ℂ), ((γ ^ 2 : ℝ) : ℂ)]] := by
  rw [adjKroneckerMatrix_edgeSpaceQ1C hq0 0 0 (γ : ℂ), adjMatQ1CExplicit_def]
  dsimp only
  rw [normConstQ1C_zero_zero hq0 γ, inv_div]
  congr 1
  have hnorm1 : ‖(0 : ℂ) + ((q⁻¹ ^ 2 : ℝ) : ℂ) * (γ : ℂ)‖ ^ 2 = q⁻¹ ^ 4 * γ ^ 2 := by
    rw [zero_add, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    congr 1; ring
  have hnorm2 : ‖(0 : ℂ) - (γ : ℂ)‖ ^ 2 = γ ^ 2 := by
    rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hstar_p : star ((0 : ℂ) + ((q⁻¹ ^ 2 : ℝ) : ℂ) * (γ : ℂ)) =
      (0 : ℂ) + ((q⁻¹ ^ 2 : ℝ) : ℂ) * (γ : ℂ) := by
    rw [zero_add, ← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]
  have hstar_m : star ((0 : ℂ) - (γ : ℂ)) = (0 : ℂ) - (γ : ℂ) := by
    rw [zero_sub, ← Complex.ofReal_neg, Complex.star_def, Complex.conj_ofReal]
  have hp1 : ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((1 + (0 : ℝ) : ℝ) : ℂ) *
      ((0 : ℂ) + ((q⁻¹ ^ 2 : ℝ) : ℂ) * (γ : ℂ)) = ((q ^ (-(3 / 2 : ℝ)) * γ : ℝ) : ℂ) := by
    rw [add_zero, Complex.ofReal_one, mul_one, zero_add, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← mul_assoc, rpow_half_mul_inv_sq hq0]
  have hp2 : ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((1 - (0 : ℝ) : ℝ) : ℂ) *
      ((0 : ℂ) + ((q⁻¹ ^ 2 : ℝ) : ℂ) * (γ : ℂ)) = ((q ^ (-(5 / 2 : ℝ)) * γ : ℝ) : ℂ) := by
    rw [sub_zero, Complex.ofReal_one, mul_one, zero_add, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← mul_assoc, rpow_neg_half_mul_inv_sq hq0]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, hnorm1, hnorm2, hstar_p, hstar_m, hp1, hp2] <;>
    (push_cast; ring)

/-- Concrete counterexample at $q = 1 / 4 \in (0, 1)$ and $\gamma = 1$ witnessing that in
`adjKroneckerMatrix` for `edgeSpaceQ1C hq0 0 0 1`, entry `(0, 3)` carries prefactor $c^{-1}$ rather
than $c$ and entries `(3, 1)` and `(3, 2)` carry exponent $-1 / 2$ rather than $1 / 2$. -/
theorem adjKroneckerMatrix_edgeSpaceQ1C_zero_zero_ne_remark :
    let hq0 : (0 : ℝ) < 1 / 4 := by norm_num
    adjKroneckerMatrix (psiQ (1 / 4)) (psiQ_isFaithfulPosFunctional hq0)
        (edgeSpaceQ1C hq0 0 0 1) 0 3 ≠
      ((normConstQ1C (1 / 4) 0 0 1 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) ∧
    adjKroneckerMatrix (psiQ (1 / 4)) (psiQ_isFaithfulPosFunctional hq0)
        (edgeSpaceQ1C hq0 0 0 1) 3 1 ≠
      (((normConstQ1C (1 / 4) 0 0 1)⁻¹ : ℝ) : ℂ) *
        (-(((1 / 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * 1) ∧
    adjKroneckerMatrix (psiQ (1 / 4)) (psiQ_isFaithfulPosFunctional hq0)
        (edgeSpaceQ1C hq0 0 0 1) 3 2 ≠
      (((normConstQ1C (1 / 4) 0 0 1)⁻¹ : ℝ) : ℂ) *
        (-(((1 / 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * 1) := by
  intro hq0
  have hnormc : normConstQ1C (1 / 4) 0 0 1 = 280 / 17 := by
    simpa [Complex.ofReal_one] using (normConstQ1C_zero_zero hq0 1).trans (by norm_num)
  have hmat := adjKroneckerMatrix_edgeSpaceQ1C_zero_zero hq0 1
  rw [Complex.ofReal_one] at hmat
  have h03 : adjKroneckerMatrix (psiQ (1 / 4)) (psiQ_isFaithfulPosFunctional hq0)
      (edgeSpaceQ1C hq0 0 0 1) 0 3 = ((17 / 1120 : ℝ) : ℂ) := by
    have h := congrFun (congrFun hmat 0) 3
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, smul_eq_mul] at h
    rw [h]; norm_num
  have hrpow_pos : ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrpow_neg : ((1 / 4 : ℝ) ^ (-(1 / 2 : ℝ))) = 2 := by
    rw [Real.rpow_neg (by norm_num), hrpow_pos]; norm_num
  have h31 : adjKroneckerMatrix (psiQ (1 / 4)) (psiQ_isFaithfulPosFunctional hq0)
      (edgeSpaceQ1C hq0 0 0 1) 3 1 = ((-17 / 140 : ℝ) : ℂ) := by
    have h := congrFun (congrFun hmat 3) 1
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_three, Matrix.cons_val_one,
      Matrix.tail_cons, Matrix.head_cons, smul_eq_mul] at h
    rw [h, hrpow_neg]; norm_num
  have h32 : adjKroneckerMatrix (psiQ (1 / 4)) (psiQ_isFaithfulPosFunctional hq0)
      (edgeSpaceQ1C hq0 0 0 1) 3 2 = ((-17 / 140 : ℝ) : ℂ) := by
    have h := congrFun (congrFun hmat 3) 2
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_three, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, smul_eq_mul] at h
    rw [h, hrpow_neg]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [h03, hnormc]; intro heq; have hre := congrArg Complex.re heq; norm_num at hre
  · rw [h31, hnormc, hrpow_pos]; intro heq; have hre := congrArg Complex.re heq; norm_num at hre
  · rw [h32, hnormc, hrpow_pos]; intro heq; have hre := congrArg Complex.re heq; norm_num at hre

end Remark75

/-! ### 2. Matsuda's Uniqueness Theorem and $\delta$-Form Equivalence (Remark 7.6) -/

section MatsudaRemark76

/-- Matsuda's uniqueness theorem on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$): `edgeSpaceQ1B hq0
0` is the unique one-edge quantum graph on $(M_2(\mathbb{C}), \psi_q)$ that is both loopfree and
GNS-undirected. -/
theorem eq_edgeSpaceQ1B_zero_iff_loopfree_gnsUndirected_one_edge {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (S : Submodule ℂ (Mat 2)) :
    (numQuantumEdges S = 1 ∧
        IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S ∧
        IsGNSUndirectedEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S) ↔
      S = edgeSpaceQ1B hq0 0 := by
  let hψ := psiQ_isFaithfulPosFunctional hq0
  refine ⟨fun ⟨hS, hL, hGNS⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases classification_nontracial_one_edge hq0 hq1 hS with ⟨rfl, -, -⟩ |
      ⟨⟨α, hα, -⟩, -, -⟩ | ⟨⟨p, ⟨_, hp⟩, -⟩, -, -⟩
    · have h0 := (isLoopfreeEdgeSpace_iff (psiQ q) hψ).mp hL 1
        (by rw [trivialEdgeSpace_def]; exact Submodule.mem_span_singleton_self 1)
      exact False.elim ((one_ne_zero : (1 : Mat 2) ≠ 0)
        ((kmsInvInner_self_eq_zero_iff (psiQ q) hψ).mp h0))
    · rw [(isIsomorphicEdgeSpace_edgeSpaceQ1B_right_iff hq0 hq1 S α).mp hα] at hL ⊢
      rw [(isLoopfree_edgeSpaceQ1B_iff hq0 α).mp hL]
    · exact False.elim (not_isGNSUndirected_edgeSpaceQ1C hq0 hq1 p.1 p.2.1 p.2.2
        ((hp.isGNSUndirectedEdgeSpace_iff hψ).mp hGNS))
  · subst h; exact ⟨numQuantumEdges_edgeSpaceQ1B hq0 0, (isLoopfree_edgeSpaceQ1B_iff hq0 0).mpr rfl,
      (isGNSUndirected_edgeSpaceQ1B_iff hq0 0).mpr Complex.zero_im⟩

/-- Up to quantum graph isomorphism on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$), a one-edge
quantum graph is loopfree and GNS-undirected if and only if it is isomorphic to
`edgeSpaceQ1B hq0 0`. -/
theorem isIsomorphic_edgeSpaceQ1B_zero_iff_loopfree_gnsUndirected_one_edge {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (S : Submodule ℂ (Mat 2)) :
    (numQuantumEdges S = 1 ∧
        IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S ∧
        IsGNSUndirectedEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S) ↔
      IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1B hq0 0) := by
  rw [eq_edgeSpaceQ1B_zero_iff_loopfree_gnsUndirected_one_edge hq0 hq1 S,
    isIsomorphicEdgeSpace_edgeSpaceQ1B_right_iff hq0 hq1 S 0]

/-- Scaling a faithful positive functional $\psi$ by a positive real scalar $c > 0$ scales the
GNS comultiplication $m^\ast$ by $c^{-1}$. -/
theorem comul_smul_real {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [FiniteDimensional ℂ B] {ψ : B →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ)
    {c : ℝ} (hc : 0 < c) (hψ' : IsFaithfulPosFunctional ((c : ℂ) • ψ)) :
    comul ((c : ℂ) • ψ) hψ' = ((c⁻¹ : ℝ) : ℂ) • comul ψ hψ := by
  have hgns : ∀ x y : B, gnsInner ((c : ℂ) • ψ) x y = (c : ℂ) * gnsInner ψ x y := fun x y ↦ by
    rw [gnsInner_def, gnsInner_def, LinearMap.smul_apply, smul_eq_mul]
  have hten : ∀ (u v : B ⊗[ℂ] B),
      gnsInnerTensor ((c : ℂ) • ψ) u v = ((c : ℂ) * (c : ℂ)) * gnsInnerTensor ψ u v := by
    intro u v
    refine u.inductionOn (fun a₁ b₁ ↦ ?_) fun u₁ u₂ h₁ h₂ ↦ by
      rw [gnsInnerTensor_add_left, gnsInnerTensor_add_left, h₁, h₂, mul_add]
    refine v.inductionOn (fun a₂ b₂ ↦ ?_) fun v₁ v₂ h₁ h₂ ↦ by
      rw [gnsInnerTensor_add_right, gnsInnerTensor_add_right, h₁, h₂, mul_add]
    rw [gnsInnerTensor_tmul, gnsInnerTensor_tmul, hgns, hgns]; ring
  symm; refine eq_comul_of_gnsInnerTensor_eq hψ' fun a b d ↦ ?_
  rw [LinearMap.smul_apply, gnsInnerTensor_smul_left, hten, comul_spec, hgns, Complex.star_def,
    Complex.conj_ofReal]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  push_cast; field_simp [hcC]

/-- A $\mathbb{C}$-linear map $A : B \to B$ is a **quantum adjacency matrix in the $\delta$-form
framework** on $(B, \psi)$ if $A(x^\ast) = A(x)^\ast$ and
$m \circ (A \otimes A) \circ m^\ast_\psi = \delta^2 A$. -/
def IsDeltaFormAdjMatrix {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [FiniteDimensional ℂ B] (ψ : B →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) (δ : ℝ)
    (A : B →ₗ[ℂ] B) : Prop :=
  (∀ x : B, A (star x) = star (A x)) ∧
    (mulLinearMap B).comp ((TensorProduct.map A A).comp (comul ψ hψ)) = ((δ ^ 2 : ℝ) : ℂ) • A

theorem isDeltaFormAdjMatrix_def {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [FiniteDimensional ℂ B] (ψ : B →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) (δ : ℝ)
    (A : B →ₗ[ℂ] B) :
    IsDeltaFormAdjMatrix ψ hψ δ A =
      ((∀ x : B, A (star x) = star (A x)) ∧
        (mulLinearMap B).comp ((TensorProduct.map A A).comp (comul ψ hψ)) =
          ((δ ^ 2 : ℝ) : ℂ) • A) := by rfl

@[simp, grind =] theorem isDeltaFormAdjMatrix_iff {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] [FiniteDimensional ℂ B] {ψ : B →ₗ[ℂ] ℂ} {hψ : IsFaithfulPosFunctional ψ}
    {δ : ℝ} {A : B →ₗ[ℂ] B} :
    IsDeltaFormAdjMatrix ψ hψ δ A ↔
      (∀ x : B, A (star x) = star (A x)) ∧
        (mulLinearMap B).comp ((TensorProduct.map A A).comp (comul ψ hψ)) =
          ((δ ^ 2 : ℝ) : ℂ) • A := Iff.rfl

/-- General equivalence between quantum adjacency matrices for the quantum set $(B, \delta^2 \psi)$
and $\delta$-form quantum adjacency matrices for $(B, \psi)$ ($\delta > 0$). -/
theorem isQuantumAdjMatrix_smul_real_iff {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] [FiniteDimensional ℂ B] {ψ : B →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ)
    {δ : ℝ} (hδ : 0 < δ) (hψ' : IsFaithfulPosFunctional (((δ ^ 2 : ℝ) : ℂ) • ψ))
    (A : B →ₗ[ℂ] B) :
    IsQuantumAdjMatrix (((δ ^ 2 : ℝ) : ℂ) • ψ) hψ' A ↔ IsDeltaFormAdjMatrix ψ hψ δ A := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hδ2C : (((δ ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ2.ne'
  rw [isQuantumAdjMatrix_def, isDeltaFormAdjMatrix_iff, comul_smul_real hψ hδ2 hψ']
  refine and_congr_right fun _ ↦ ?_
  have hcomp :
      (mulLinearMap B).comp ((TensorProduct.map A A).comp ((((δ ^ 2)⁻¹ : ℝ) : ℂ) • comul ψ hψ)) =
        (((δ ^ 2)⁻¹ : ℝ) : ℂ) •
          ((mulLinearMap B).comp ((TensorProduct.map A A).comp (comul ψ hψ))) := by
    ext x; simp
  rw [hcomp]
  constructor
  · intro h
    calc (mulLinearMap B).comp ((TensorProduct.map A A).comp (comul ψ hψ))
        = (((δ ^ 2 : ℝ) : ℂ) • (((δ ^ 2)⁻¹ : ℝ) : ℂ) •
            ((mulLinearMap B).comp ((TensorProduct.map A A).comp (comul ψ hψ)))) := by
          rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hδ2.ne', Complex.ofReal_one,
            one_smul]
      _ = ((δ ^ 2 : ℝ) : ℂ) • A := by rw [h]
  · intro h
    rw [h, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hδ2.ne', Complex.ofReal_one, one_smul]

/-- **Matsuda framework equivalence**: a linear map $A : M_2(\mathbb{C}) \to M_2(\mathbb{C})$
is a quantum adjacency matrix on the quantum set $(M_2(\mathbb{C}), \psi_q)$ if and only if it is
a quantum adjacency matrix on the Powers state $(M_2(\mathbb{C}), \omega_q)$ in Matsuda's
$\delta$-form framework ($\delta = q + q^{-1}$). -/
theorem isQuantumAdjMatrix_psiQ_iff_powersState {q : ℝ} (hq0 : 0 < q)
    (A : Mat 2 →ₗ[ℂ] Mat 2) :
    IsQuantumAdjMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0) A ↔
      IsDeltaFormAdjMatrix (powersState q) (powersState_isFaithfulPosFunctional hq0)
        (q + q⁻¹) A := by
  have hδ : 0 < q + q⁻¹ := by positivity
  have hψ_eq := psiQ_eq_sq_add_inv_smul_powersState hq0
  have hψ' : IsFaithfulPosFunctional ((((q + q⁻¹) ^ 2 : ℝ) : ℂ) • powersState q) :=
    hψ_eq ▸ psiQ_isFaithfulPosFunctional hq0
  rw [← isQuantumAdjMatrix_smul_real_iff (powersState_isFaithfulPosFunctional hq0) hδ hψ' A]
  simp_rw [isQuantumAdjMatrix_def, comul_congr hψ_eq (psiQ_isFaithfulPosFunctional hq0) hψ']

/-- GNS-self-adjointness of $A : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ coincides on
$(M_2(\mathbb{C}), \psi_q)$ and the Powers state $(M_2(\mathbb{C}), \omega_q)$ ($q > 0$). -/
theorem isGNSUndirectedAdjMatrix_psiQ_iff_powersState {q : ℝ} (hq0 : 0 < q)
    (A : Mat 2 →ₗ[ℂ] Mat 2) :
    IsGNSUndirectedAdjMatrix (psiQ q) A ↔ IsGNSUndirectedAdjMatrix (powersState q) A := by
  have hc : (((q + q⁻¹) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (by positivity))
  simp_rw [isGNSUndirectedAdjMatrix_iff, gnsInner_def, psiQ_eq_sq_add_inv_smul_powersState hq0,
    LinearMap.smul_apply, smul_eq_mul]
  exact forall₂_congr fun _ _ ↦
    ⟨fun h ↦ mul_left_cancel₀ hc h, fun h ↦ by rw [h]⟩

/-- Reflexivity of a quantum adjacency matrix $A$ on $(M_2(\mathbb{C}), \psi_q)$ is equivalent to
the $\delta$-form reflexivity condition
$m \circ (A \otimes \mathrm{Id}) \circ m^\ast_{\omega_q} = (q + q^{-1})^2 \mathrm{Id}$ on
$(M_2(\mathbb{C}), \omega_q)$. -/
theorem isReflexiveAdjMatrix_psiQ_iff_powersState {q : ℝ} (hq0 : 0 < q)
    (A : Mat 2 →ₗ[ℂ] Mat 2) :
    IsReflexiveAdjMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0) A ↔
      (mulLinearMap (Mat 2)).comp ((TensorProduct.map A LinearMap.id).comp
        (comul (powersState q) (powersState_isFaithfulPosFunctional hq0))) =
          (((q + q⁻¹) ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  have hδ2 : 0 < (q + q⁻¹) ^ 2 := by positivity
  have hψ_eq := psiQ_eq_sq_add_inv_smul_powersState hq0
  have hψ' : IsFaithfulPosFunctional ((((q + q⁻¹) ^ 2 : ℝ) : ℂ) • powersState q) :=
    hψ_eq ▸ psiQ_isFaithfulPosFunctional hq0
  rw [isReflexiveAdjMatrix_iff, comul_congr hψ_eq (psiQ_isFaithfulPosFunctional hq0) hψ',
    comul_smul_real (powersState_isFaithfulPosFunctional hq0) hδ2 hψ']
  have hcomp :
      (mulLinearMap (Mat 2)).comp ((TensorProduct.map A LinearMap.id).comp
          (((((q + q⁻¹) ^ 2)⁻¹ : ℝ) : ℂ) •
            comul (powersState q) (powersState_isFaithfulPosFunctional hq0))) =
        ((((q + q⁻¹) ^ 2)⁻¹ : ℝ) : ℂ) •
          ((mulLinearMap (Mat 2)).comp ((TensorProduct.map A LinearMap.id).comp
            (comul (powersState q) (powersState_isFaithfulPosFunctional hq0)))) := by
    ext x; simp
  rw [hcomp]
  constructor
  · intro h
    calc (mulLinearMap (Mat 2)).comp ((TensorProduct.map A LinearMap.id).comp
            (comul (powersState q) (powersState_isFaithfulPosFunctional hq0)))
        = (((q + q⁻¹) ^ 2 : ℝ) : ℂ) • ((((q + q⁻¹) ^ 2)⁻¹ : ℝ) : ℂ) •
            ((mulLinearMap (Mat 2)).comp ((TensorProduct.map A LinearMap.id).comp
              (comul (powersState q) (powersState_isFaithfulPosFunctional hq0)))) := by
          rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hδ2.ne', Complex.ofReal_one,
            one_smul]
      _ = (((q + q⁻¹) ^ 2 : ℝ) : ℂ) • LinearMap.id := by rw [h]
  · intro h
    rw [h, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hδ2.ne', Complex.ofReal_one, one_smul]

/-- Loopfreeness of a quantum adjacency matrix $A$ coincides on $(M_2(\mathbb{C}), \psi_q)$ and the
Powers state $(M_2(\mathbb{C}), \omega_q)$ ($q > 0$). -/
theorem isLoopfreeAdjMatrix_psiQ_iff_powersState {q : ℝ} (hq0 : 0 < q)
    (A : Mat 2 →ₗ[ℂ] Mat 2) :
    IsLoopfreeAdjMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0) A ↔
      IsLoopfreeAdjMatrix (powersState q) (powersState_isFaithfulPosFunctional hq0) A := by
  have hδ2 : 0 < (q + q⁻¹) ^ 2 := by positivity
  have hc : ((((q + q⁻¹) ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero hδ2.ne')
  have hψ_eq := psiQ_eq_sq_add_inv_smul_powersState hq0
  have hψ' : IsFaithfulPosFunctional ((((q + q⁻¹) ^ 2 : ℝ) : ℂ) • powersState q) :=
    hψ_eq ▸ psiQ_isFaithfulPosFunctional hq0
  rw [isLoopfreeAdjMatrix_iff, isLoopfreeAdjMatrix_iff,
    comul_congr hψ_eq (psiQ_isFaithfulPosFunctional hq0) hψ',
    comul_smul_real (powersState_isFaithfulPosFunctional hq0) hδ2 hψ']
  have hcomp :
      (mulLinearMap (Mat 2)).comp ((TensorProduct.map A LinearMap.id).comp
          (((((q + q⁻¹) ^ 2)⁻¹ : ℝ) : ℂ) •
            comul (powersState q) (powersState_isFaithfulPosFunctional hq0))) =
        ((((q + q⁻¹) ^ 2)⁻¹ : ℝ) : ℂ) •
          ((mulLinearMap (Mat 2)).comp ((TensorProduct.map A LinearMap.id).comp
            (comul (powersState q) (powersState_isFaithfulPosFunctional hq0)))) := by
    ext x; simp
  rw [hcomp, smul_eq_zero]; exact or_iff_right hc

end MatsudaRemark76

/-! ### 3. Complete Loopfree Classification on $(M_2(\mathbb{C}), \psi_q)$ (Theorem 1.2) -/

section LoopfreeClassification

/-- Specialization of `InIndexSetQ1C` at $\alpha = 0$: $(\beta, \gamma)$ lies in the loopfree slice
of $J^{(q,1C)}$ if and only if $\beta \in [-1, 1]$, $|\beta| = 1 \implies \gamma \in [0, \infty)$,
and $|\beta| < 1 \implies \arg(\gamma) \in [0, \pi)$. -/
@[grind =] theorem inIndexSetQ1C_zero_iff (β : ℝ) (γ : ℂ) :
    InIndexSetQ1C 0 β γ ↔ β ∈ Set.Icc (-1 : ℝ) 1 ∧ (|β| = 1 → IsNonnegRealComplex γ) ∧
      (|β| < 1 → InArgHalfPlane γ) := by
  rw [inIndexSetQ1C_def, abs_eq (by norm_num), abs_lt]; simp

/-- Counterexample witnessing that the swapped boundary condition $|\beta| = 1 \implies
\arg(\gamma) \in [0, \pi)$ fails uniqueness on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$): at
$\beta = 1$, both $\gamma = 1$ and $\gamma = i$ satisfy `InArgHalfPlane`, yet
`edgeSpaceQ1C hq0 0 1 1` and `edgeSpaceQ1C hq0 0 1 Complex.I` are isomorphic loopfree one-edge
quantum graphs. -/
theorem iso_edgeSpaceQ1C_zero_one_one_I {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    InArgHalfPlane (1 : ℂ) ∧ InArgHalfPlane Complex.I ∧ (1 : ℂ) ≠ Complex.I ∧
      IsIsomorphicEdgeSpace (psiQ q) (edgeSpaceQ1C hq0 0 1 1)
        (edgeSpaceQ1C hq0 0 1 Complex.I) := by
  refine ⟨(inArgHalfPlane_iff 1).mpr (Or.inr ⟨Complex.one_im, by norm_num⟩),
    (inArgHalfPlane_iff Complex.I).mpr (Or.inl (by simp)),
    fun h ↦ by simpa using congrArg Complex.im h, ?_⟩
  rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ1C,
    qPauliSpace_edgeSpaceQ1C]
  let R : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    ⟨Matrix.of ![![0, -1], ![1, 0]], by rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]; simp⟩
  refine ⟨R, ?_⟩
  rw [qPauliSpace1C_def, qPauliSpace1C_def, Submodule.map_span, Set.image_singleton]
  have hmid := blockDiag1SO21_middle R (qPauliVec1C 0 1 1)
  have hvec : blockDiag1SO21 R (qPauliVec1C 0 1 1) = (-Complex.I) • qPauliVec1C 0 1 Complex.I := by
    ext i; fin_cases i
    · simp
    · have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) hmid
      simp only [Fin.isValue, Matrix.cons_val_zero, soActLinearIsometryEquiv_apply_coord,
        Fin.sum_univ_two, R, Matrix.of_apply, Matrix.cons_val_one, qPauliVec1C_one,
        qPauliVec1C_two] at h0
      change blockDiag1SO21 R (qPauliVec1C 0 1 1) 1 = (-Complex.I • qPauliVec1C 0 1 Complex.I) 1
      rw [h0]; simp
    · have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) hmid
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_two, R, Matrix.of_apply,
        qPauliVec1C_one, qPauliVec1C_two] at h1
      change blockDiag1SO21 R (qPauliVec1C 0 1 1) 2 = (-Complex.I • qPauliVec1C 0 1 Complex.I) 2
      rw [h1]; simp
    · simp
  change Submodule.span ℂ {blockDiag1SO21 R (qPauliVec1C 0 1 1)} = _
  rw [hvec, Submodule.span_singleton_smul_eq (IsUnit.mk0 (-Complex.I)
    (neg_ne_zero.mpr Complex.I_ne_zero))]

/-- Counterexample witnessing that the swapped interior condition $|\beta| < 1 \implies \gamma \ge
0$ fails existence on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$): the loopfree one-edge quantum
graph `edgeSpaceQ1C hq0 0 0 Complex.I` ($\beta = 0$) is not isomorphic to
`edgeSpaceQ1C hq0 0 β' γ'` for any $\beta' \in [-1, 1]$ and nonnegative real $\gamma'$. -/
theorem not_exists_nonneg_iso_edgeSpaceQ1C_zero_zero_I {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ∃ (β' : ℝ) (γ' : ℂ), β' ∈ Set.Icc (-1 : ℝ) 1 ∧ IsNonnegRealComplex γ' ∧
        IsIsomorphicEdgeSpace (psiQ q) (edgeSpaceQ1C hq0 0 0 Complex.I)
          (edgeSpaceQ1C hq0 0 β' γ') := by
  rintro ⟨β', γ', hβ', hγ', hiso⟩
  have hJI : InIndexSetQ1C 0 0 Complex.I := (inIndexSetQ1C_zero_iff 0 Complex.I).mpr
    ⟨by simp, fun h ↦ by norm_num at h, fun _ ↦ (inArgHalfPlane_iff _).mpr (Or.inl (by simp))⟩
  have hJ' : InIndexSetQ1C 0 β' γ' := (inIndexSetQ1C_zero_iff β' γ').mpr
    ⟨hβ', fun _ ↦ hγ', fun _ ↦ hγ'.inArgHalfPlane⟩
  obtain ⟨-, -, hγ_eq⟩ := (isIsomorphicEdgeSpace_edgeSpaceQ1C_iff hq0 hq1 hJI hJ').mp hiso
  have him := ((isNonnegRealComplex_iff γ').mp hγ').1; rw [← hγ_eq] at him; simp at him

/-- Entry `(2, 0)` (0-indexed, corresponding to row 3 and column 1) of `adjMatQ1CExplicit q 0 β γ`
equals $c^{-1} q^{-5/2} (1 - \beta) \overline{\gamma}$ ($q > 0$). -/
theorem adjMatQ1CExplicit_zero_apply_two_zero {q : ℝ} (hq0 : 0 < q) (β : ℝ) (γ : ℂ) :
    adjMatQ1CExplicit q 0 β γ 2 0 = (((normConstQ1C q 0 β γ)⁻¹ : ℝ) : ℂ) *
      (((q ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) * ((1 - β : ℝ) : ℂ) * star γ) := by
  rw [adjMatQ1CExplicit_apply]
  have hpowC : ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((q⁻¹ ^ 2 : ℝ) : ℂ) =
      ((q ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) := by exact_mod_cast rpow_neg_half_mul_inv_sq hq0
  have hst : star (((q⁻¹ ^ 2 : ℝ) : ℂ) * γ) = ((q⁻¹ ^ 2 : ℝ) : ℂ) * star γ := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.cons_val_zero, zero_add, hst]
  linear_combination (((normConstQ1C q 0 β γ)⁻¹ : ℝ) : ℂ) * ((1 - β : ℝ) : ℂ) * star γ * hpowC

/-- Concrete counterexample at $q = 1 / 4 \in (0, 1)$, $\beta = 0$, and $\gamma = 1$ witnessing that
entry `(2, 0)` (row 3, column 1) of the Kronecker adjacency matrix of
`Submodule.span ℂ {genMatQ1C (1 / 4) 0 0 1}` carries exponent $q^{-5/2}$ rather than $q^{3/2}$. -/
theorem adjKroneckerMatrix_span_genMatQ1C_zero_entry_two_zero_ne :
    let hq0 : (0 : ℝ) < 1 / 4 := by norm_num
    adjKroneckerMatrix (psiQ (1 / 4)) (psiQ_isFaithfulPosFunctional hq0)
      (Submodule.span ℂ {genMatQ1C (1 / 4) 0 0 1}) 2 0 ≠
      (((normConstQ1C (1 / 4) 0 0 1)⁻¹ : ℝ) : ℂ) *
        ((((1 / 4 : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ((1 - (0 : ℝ) : ℝ) : ℂ) * star (1 : ℂ)) := by
  intro hq0
  rw [adjKroneckerMatrix_span_genMatQ1C hq0 0 0 1, adjMatQ1CExplicit_zero_apply_two_zero hq0]
  intro heq
  have hc_ne : (((normConstQ1C (1 / 4) 0 0 1)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (normConstQ1C_pos hq0 0 0 1).ne')
  have hreal : (1 / 4 : ℝ) ^ (-(5 / 2 : ℝ)) = (1 / 4 : ℝ) ^ (3 / 2 : ℝ) :=
    Complex.ofReal_injective (by simpa using mul_left_cancel₀ hc_ne heq)
  linarith [Real.rpow_lt_rpow_of_exponent_gt hq0 (by norm_num : (1 / 4 : ℝ) < 1)
    (by norm_num : -(5 / 2 : ℝ) < 3 / 2)]

/-- **Complete classification of loopfree quantum graphs on $(M_2(\mathbb{C}), \psi_q)$**
($q \in (0, 1)$): for every loopfree quantum edge space $S \subseteq M_2(\mathbb{C})$, one has
`numQuantumEdges S ≤ 3`, and:
1. If `numQuantumEdges S = 1`, exclusively either $S = \text{`edgeSpaceQ1B hq0 0`}$ (both GNS- and
   KMS-undirected, with Kronecker matrix $\mathrm{diag}(q^{-2}, -1, -1, q^2)$), or $S$ is
   isomorphic to `edgeSpaceQ1C hq0 0 β γ` for a unique $(\beta, \gamma)$ in the loopfree slice of
   $J^{(q,1C)}$ (never GNS-undirected).
2. If `numQuantumEdges S = 2`, exclusively either $S$ equals the loopfree complement of
   `edgeSpaceQ1B hq0 0`, or $S$ is isomorphic to the loopfree complement of `edgeSpaceQ1C hq0 0 β γ`
   for a unique $(\beta, \gamma)$ in the loopfree slice of $J^{(q,1C)}$.
3. If `numQuantumEdges S = 3`, $S$ equals the complete loopfree quantum graph
   `complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (trivialEdgeSpace 2)`. -/
theorem classification_loopfree_nontracial_M2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {S : Submodule ℂ (Mat 2)}
    (hL : IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S) :
    numQuantumEdges S ≤ 3 ∧
      (numQuantumEdges S = 1 →
        (S = edgeSpaceQ1B hq0 0 ∧
          IsGNSUndirectedEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S ∧
          IsKMSUndirectedEdgeSpace S ∧
          ¬ ∃ p : ℝ × ℂ, IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1C hq0 0 p.1 p.2)) ∨
        (S ≠ edgeSpaceQ1B hq0 0 ∧
          (∃! p : ℝ × ℂ, InIndexSetQ1C 0 p.1 p.2 ∧
            IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1C hq0 0 p.1 p.2)) ∧
          ¬ IsGNSUndirectedEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S)) ∧
      (numQuantumEdges S = 2 →
        (S = loopfreeComplementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
              (edgeSpaceQ1B hq0 0) ∧
          ¬ ∃ p : ℝ × ℂ, IsIsomorphicEdgeSpace (psiQ q) S
              (loopfreeComplementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
                (edgeSpaceQ1C hq0 0 p.1 p.2))) ∨
        (S ≠ loopfreeComplementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
              (edgeSpaceQ1B hq0 0) ∧
          ∃! p : ℝ × ℂ, InIndexSetQ1C 0 p.1 p.2 ∧
            IsIsomorphicEdgeSpace (psiQ q) S
              (loopfreeComplementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
                (edgeSpaceQ1C hq0 0 p.1 p.2)))) ∧
      (numQuantumEdges S = 3 →
        S = complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
              (trivialEdgeSpace 2)) := by
  let hψ := psiQ_isFaithfulPosFunctional hq0
  have hle : numQuantumEdges S ≤ 3 := by
    simpa using numQuantumEdges_le_pred_mul_self_of_isLoopfree (psiQ q) hψ hL
  have h1_fn : ∀ {T : Submodule ℂ (Mat 2)},
      IsLoopfreeEdgeSpace (psiQ q) hψ T → numQuantumEdges T = 1 →
        (T = edgeSpaceQ1B hq0 0 ∧ IsGNSUndirectedEdgeSpace (psiQ q) hψ T ∧
          IsKMSUndirectedEdgeSpace T ∧
          ¬ ∃ p : ℝ × ℂ, IsIsomorphicEdgeSpace (psiQ q) T (edgeSpaceQ1C hq0 0 p.1 p.2)) ∨
        (T ≠ edgeSpaceQ1B hq0 0 ∧
          (∃! p : ℝ × ℂ, InIndexSetQ1C 0 p.1 p.2 ∧
            IsIsomorphicEdgeSpace (psiQ q) T (edgeSpaceQ1C hq0 0 p.1 p.2)) ∧
          ¬ IsGNSUndirectedEdgeSpace (psiQ q) hψ T) := fun {T} hLT hT1 ↦ by
    rcases classification_nontracial_one_edge hq0 hq1 hT1 with ⟨rfl, -, -⟩ |
      ⟨⟨α, hα, -⟩, -, hnoC⟩ | ⟨⟨⟨α, β, γ⟩, ⟨hJ, hiso⟩, huniq⟩, -, hnoB⟩
    · have h0 := (isLoopfreeEdgeSpace_iff (psiQ q) hψ).mp hLT 1
        (by rw [trivialEdgeSpace_def]; exact Submodule.mem_span_singleton_self 1)
      exact False.elim ((one_ne_zero : (1 : Mat 2) ≠ 0)
        ((kmsInvInner_self_eq_zero_iff (psiQ q) hψ).mp h0))
    · have hT_eq := (isIsomorphicEdgeSpace_edgeSpaceQ1B_right_iff hq0 hq1 T α).mp hα; subst hT_eq
      have hα0 : α = 0 := (isLoopfree_edgeSpaceQ1B_iff hq0 α).mp hLT; subst hα0
      exact Or.inl ⟨rfl, (isGNSUndirected_edgeSpaceQ1B_iff hq0 0).mpr Complex.zero_im,
        (isKMSUndirected_edgeSpaceQ1B_iff hq0 0).mpr Complex.zero_im,
        fun ⟨⟨β, γ⟩, hC⟩ ↦ hnoC ⟨(0, β, γ), hC⟩⟩
    · have hα0 : α = 0 := (isLoopfree_edgeSpaceQ1C_iff hq0 α β γ).mp
        ((hiso.isLoopfreeEdgeSpace_iff hψ).mp hLT)
      subst hα0
      refine Or.inr ⟨fun hB0 ↦ hnoB ⟨0, hB0 ▸ IsIsomorphicEdgeSpace.refl _ _⟩,
        ⟨(β, γ), ⟨hJ, hiso⟩, fun ⟨β', γ'⟩ ⟨hJ', hiso'⟩ ↦ ?_⟩,
        fun hgns ↦ not_isGNSUndirected_edgeSpaceQ1C hq0 hq1 0 β γ
          ((hiso.isGNSUndirectedEdgeSpace_iff hψ).mp hgns)⟩
      have heq := huniq (0, β', γ') ⟨hJ', hiso'⟩
      exact Prod.ext (congrArg (fun x ↦ x.2.1) heq) (congrArg (fun x ↦ x.2.2) heq)
  refine ⟨hle, h1_fn hL, fun hS2 ↦ ?_, fun hS3 ↦ ?_⟩
  · let S' := loopfreeComplementEdgeSpace (psiQ q) hψ S
    have hLS' := isLoopfreeEdgeSpace_loopfreeComplementEdgeSpace (psiQ q) hψ S
    have hS'1 : numQuantumEdges S' = 1 := by
      dsimp only [S']; rw [numQuantumEdges_loopfreeComplementEdgeSpace (psiQ q) hψ hL, hS2]
    have hS_inv := loopfreeComplementEdgeSpace_loopfreeComplementEdgeSpace (psiQ q) hψ hL
    have hiso_iff : ∀ {U : Submodule ℂ (Mat 2)}, IsLoopfreeEdgeSpace (psiQ q) hψ U →
        (IsIsomorphicEdgeSpace (psiQ q) S (loopfreeComplementEdgeSpace (psiQ q) hψ U) ↔
          IsIsomorphicEdgeSpace (psiQ q) S' U) := fun hLU ↦ by
      rw [← hS_inv]
      exact isIsomorphicEdgeSpace_loopfreeComplementEdgeSpace_iff (psiQ q) hψ hLS' hLU
    have heq_B : S = loopfreeComplementEdgeSpace (psiQ q) hψ (edgeSpaceQ1B hq0 0) ↔
        S' = edgeSpaceQ1B hq0 0 := by
      refine ⟨fun h ↦ ?_, fun h ↦ hS_inv.symm.trans
        (congrArg (loopfreeComplementEdgeSpace (psiQ q) hψ) h)⟩
      have hLB0 := (isLoopfree_edgeSpaceQ1B_iff hq0 0).mpr rfl
      simpa [S', loopfreeComplementEdgeSpace_loopfreeComplementEdgeSpace (psiQ q) hψ hLB0] using
        congrArg (loopfreeComplementEdgeSpace (psiQ q) hψ) h
    rcases h1_fn hLS' hS'1 with ⟨hB, -, -, hnoC⟩ | ⟨hneB, ⟨p, ⟨hJp, hisop⟩, huniqp⟩, -⟩
    · refine Or.inl ⟨heq_B.mpr hB, fun ⟨p, hp⟩ ↦ hnoC
        ⟨p, (hiso_iff ((isLoopfree_edgeSpaceQ1C_iff hq0 0 p.1 p.2).mpr rfl)).mp hp⟩⟩
    · refine Or.inr ⟨fun h ↦ hneB (heq_B.mp h), ⟨p, ⟨hJp, ?_⟩, fun p' ⟨hJp', hisop'⟩ ↦ ?_⟩⟩
      · exact (hiso_iff ((isLoopfree_edgeSpaceQ1C_iff hq0 0 p.1 p.2).mpr rfl)).mpr hisop
      · exact huniqp p' ⟨hJp',
          (hiso_iff ((isLoopfree_edgeSpaceQ1C_iff hq0 0 p'.1 p'.2).mpr rfl)).mp hisop'⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · intro Y hY; rw [mem_complementEdgeSpace_iff]; intro X hX
      rw [trivialEdgeSpace_def, Submodule.mem_span_singleton] at hX; obtain ⟨c, rfl⟩ := hX
      rw [kmsInvInner_smul_left, (isLoopfreeEdgeSpace_iff (psiQ q) hψ).mp hL Y hY, mul_zero]
    · rw [← numQuantumEdges_def, ← numQuantumEdges_def, hS3,
        numQuantumEdges_complementEdgeSpace, numQuantumEdges_trivialEdgeSpace]

end LoopfreeClassification

end Papers.arxiv_2507_15534
