module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Yuehaw Khoo, Lexing Ying, "On a
   spherically lifted spin model at finite temperature", arXiv:2506.02220v1,
   https://arxiv.org/abs/2506.02220v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2506_02220.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Regularized SDP Uniqueness, Quadratic Bounds, and Zero-Temperature Limit

This module establishes the convex-analytic and asymptotic properties of the log-determinant
regularized Goemans-Williamson semidefinite program (SDP) over `Matrix.elliptope k`:

- **Uniqueness of the regularized SDP maximizer**: strict concavity of $\log \det$ on positive
  definite matrices (`strictConcaveOn_log_det_posDef`), existence and uniqueness of the maximizer
  $S^\star_\beta$ of $\beta\,\mathrm{tr}(AS) + \frac{1}{2}\log\det(S)$ over the elliptope
  (`existsUnique_gwRegularized_maximizer`, `gwMaximizer`), exact evaluation at $\beta = 0$
  (`gwOptimalValue_zero_eq_zero`, `gwMaximizer_zero_eq_one`), and its interior strictly
  lower-triangular representation $L^\star_\beta$ (`strictLowerMaximizer`) via
  `TauCeti.correlationMatrix`.
- **Local quadratic sandwich**: second-order curvature bounds for
  $L \mapsto f_\beta(\mathrm{correlationMatrix}_k(L))$ around $L^\star_\beta$ inside
  `TauCeti.posDefCorrelationRegion k` (`gwRegularizedObj_strictLower_quadratic_bounds`).
- **Zero-temperature limit**: convergence $\lim_{\beta \to \infty} \mathrm{tr}(A S^\star_\beta)
  = \max_{S \in \mathcal{G}} \mathrm{tr}(AS)$ (`tendsto_trace_mul_gwMaximizer_atTop`).

## Source correspondence

- `main.tex` (`\label{prop: uniqueness of f_beta maximizer}`):
  `strictConcaveOn_log_det_posDef`, `existsUnique_gwRegularized_maximizer`, `gwMaximizer`,
  `strictLowerMaximizer`.
- `main.tex` (`\label{thm: characterization of free energy}`):
  `gwOptimalValue_zero_eq_zero`, `gwMaximizer_zero_eq_one`.
- `main.tex` (`\label{prop: laplace method}`):
  `gwRegularizedObj_strictLower_quadratic_bounds`.
- `main.tex` (`\label{eqn: concentration with rate WTS 2}`):
  `tendsto_trace_mul_gwMaximizer_atTop`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2506_02220

/-! ### Uniqueness of the Regularized SDP Maximizer -/

/-- `S ↦ Real.log S.det` is strictly concave on `{S : Matrix (Fin k) (Fin k) ℝ | S.PosDef}`. -/
theorem strictConcaveOn_log_det_posDef (k : ℕ) :
    StrictConcaveOn ℝ {S : Matrix (Fin k) (Fin k) ℝ | S.PosDef}
      (fun S ↦ Real.log S.det) :=
  Matrix.strictConcaveOn_log_det_posDef

/-- For any `β` and `A`, the regularized SDP objective `gwRegularizedObj β A` is strictly concave
on the open convex cone `{S : Matrix (Fin k) (Fin k) ℝ | S.PosDef}`. -/
theorem strictConcaveOn_gwRegularizedObj {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    StrictConcaveOn ℝ {S : Matrix (Fin k) (Fin k) ℝ | S.PosDef} (gwRegularizedObj β A) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun S₁ hS₁ S₂ hS₂ hne a b ha hb hab ↦ ?_⟩
  have hlog := (strictConcaveOn_log_det_posDef k).2 hS₁ hS₂ hne ha hb hab
  have htr : (A * (a • S₁ + b • S₂)).trace = a * (A * S₁).trace + b * (A * S₂).trace := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  simp only [gwRegularizedObj_def, htr, smul_eq_mul] at hlog ⊢
  linarith

/-- Extended-real negated objective `-gwRegularizedObj β A S` on `PosDef` matrices, taking `⊤`
outside `{S | S.PosDef}` so that compactness yields a global minimizer. -/
private def negGWRegularizedEReal {k : ℕ} (β : ℝ) (A S : Matrix (Fin k) (Fin k) ℝ) : EReal := by
  classical
  exact if S.PosDef then ((-gwRegularizedObj β A S : ℝ) : EReal) else ⊤

/-- `negGWRegularizedEReal β A` is lower semicontinuous on `Matrix (Fin k) (Fin k) ℝ`. -/
private theorem lowerSemicontinuous_negGWRegularizedEReal {k : ℕ} (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    LowerSemicontinuous (negGWRegularizedEReal β A) := by
  classical
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  induction r using EReal.rec with
  | bot =>
    have hemp : negGWRegularizedEReal β A ⁻¹' Set.Iic ⊥ = ∅ := by
      ext S
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
        negGWRegularizedEReal]
      split_ifs <;> simp
    rw [hemp]
    exact isClosed_empty
  | top =>
    have huniv : negGWRegularizedEReal β A ⁻¹' Set.Iic ⊤ = Set.univ := by ext S; simp
    rw [huniv]
    exact isClosed_univ
  | coe r =>
    have hsub : negGWRegularizedEReal β A ⁻¹' Set.Iic (r : EReal) =
        {S : Matrix (Fin k) (Fin k) ℝ |
          Matrix.negLogDetEReal S ≤ ((2 * (r + β * (A * S).trace) : ℝ) : EReal)} := by
      ext S
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, negGWRegularizedEReal]
      by_cases hS : S.PosDef
      · simp only [hS, ↓reduceIte, Matrix.negLogDetEReal_of_posDef hS, EReal.coe_le_coe_iff,
          gwRegularizedObj_def]
        constructor <;> intro h <;> linarith
      · simp only [hS, ↓reduceIte, Matrix.negLogDetEReal_of_not_posDef hS, top_le_iff,
          EReal.coe_ne_top]
    rw [hsub]
    let e : Matrix (Fin k) (Fin k) ℝ ≃ₜ (Fin k × Fin k → ℝ) :=
      { toFun := fun M p ↦ M p.1 p.2
        invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
        continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j) }
    refine e.symm.isClosed_preimage.mp
      (IsSeqClosed.isClosed fun u f hu_mem hu_tendsto ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hu_mem ⊢
    let w : ℕ → ℝ := fun n ↦ 2 * (r + β * (A * e.symm (u n)).trace)
    let w₀ : ℝ := 2 * (r + β * (A * e.symm f).trace)
    have htr : Continuous fun M : Matrix (Fin k) (Fin k) ℝ ↦ 2 * (r + β * (A * M).trace) := by
      have : Continuous fun M : Matrix (Fin k) (Fin k) ℝ ↦ (A * M).trace :=
        continuous_id.matrix_trace.comp (continuous_const.matrix_mul continuous_id)
      fun_prop
    have hu_mat : Tendsto (fun n ↦ e.symm (u n)) atTop (nhds (e.symm f)) :=
      e.symm.continuous.continuousAt.tendsto.comp hu_tendsto
    have hw_lim : Tendsto (fun n ↦ (w n : EReal)) atTop (nhds (w₀ : EReal)) :=
      (EReal.continuous_coe_iff.mpr htr).continuousAt.tendsto.comp hu_mat
    have h1 : Matrix.negLogDetEReal (e.symm f) ≤
        liminf (fun n ↦ Matrix.negLogDetEReal (e.symm (u n))) atTop := by
      rw [← Function.comp_def Matrix.negLogDetEReal, Filter.liminf_comp]
      exact (Matrix.lowerSemicontinuous_negLogDetEReal.le_liminf (e.symm f)).trans
        (Filter.liminf_le_liminf_of_le hu_mat)
    have h2 : liminf (fun n ↦ Matrix.negLogDetEReal (e.symm (u n))) atTop ≤
        liminf (fun n ↦ (w n : EReal)) atTop :=
      liminf_le_liminf (Filter.Eventually.of_forall hu_mem)
    rw [hw_lim.liminf_eq] at h2
    exact h1.trans h2

/-- **Proposition 3.1**: For every `k`, `β`, and `A`, the log-determinant regularized
Goemans-Williamson SDP has a unique positive definite maximizer `S⋆ ∈ Matrix.elliptope k`. -/
theorem existsUnique_gwRegularized_maximizer (k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    ∃! SStar : Matrix (Fin k) (Fin k) ℝ,
      SStar ∈ Matrix.elliptope k ∧ SStar.PosDef ∧
      gwRegularizedObj β A SStar = gwOptimalValue β A ∧
      ∀ S ∈ Matrix.elliptope k, S.PosDef → S ≠ SStar →
        gwRegularizedObj β A S < gwRegularizedObj β A SStar := by
  classical
  obtain ⟨SStar, hSStar_mem, hSStar_min⟩ :=
    ((lowerSemicontinuous_negGWRegularizedEReal β A).lowerSemicontinuousOn
      (Matrix.elliptope k)).exists_isMinOn
        (Matrix.elliptope_nonempty k) (Matrix.isCompact_elliptope k)
  have h1_lt : negGWRegularizedEReal β A 1 < ⊤ := by
    simp only [negGWRegularizedEReal, Matrix.PosDef.one, ↓reduceIte]
    exact EReal.coe_lt_top _
  have hSStar_lt : negGWRegularizedEReal β A SStar < ⊤ :=
    lt_of_le_of_lt (hSStar_min (Matrix.one_mem_elliptope k)) h1_lt
  have hSStar_pos : SStar.PosDef := by
    by_contra hnot
    simp [negGWRegularizedEReal, hnot] at hSStar_lt
  have hle_all : ∀ S ∈ Matrix.elliptope k, S.PosDef →
      gwRegularizedObj β A S ≤ gwRegularizedObj β A SStar := by
    intro S hS_mem hS_pos
    have hmin : negGWRegularizedEReal β A SStar ≤ negGWRegularizedEReal β A S :=
      hSStar_min hS_mem
    simp only [negGWRegularizedEReal, hSStar_pos, hS_pos, ↓reduceIte,
      EReal.coe_le_coe_iff] at hmin
    linarith
  have hopt_eq : gwRegularizedObj β A SStar = gwOptimalValue β A := by
    rw [gwOptimalValue_def]
    refine le_antisymm ?_ ?_
    · refine le_csSup ⟨gwRegularizedObj β A SStar, ?_⟩ ⟨SStar, ⟨hSStar_mem, hSStar_pos⟩, rfl⟩
      rintro _ ⟨S, ⟨hS_mem, hS_pos⟩, rfl⟩
      exact hle_all S hS_mem hS_pos
    · refine csSup_le ⟨gwRegularizedObj β A SStar, ⟨SStar, ⟨hSStar_mem, hSStar_pos⟩, rfl⟩⟩ ?_
      rintro _ ⟨S, ⟨hS_mem, hS_pos⟩, rfl⟩
      exact hle_all S hS_mem hS_pos
  have hstrict : ∀ S ∈ Matrix.elliptope k, S.PosDef → S ≠ SStar →
      gwRegularizedObj β A S < gwRegularizedObj β A SStar := by
    intro S hS_mem hS_pos hne
    let M : Matrix (Fin k) (Fin k) ℝ := (1 / 2 : ℝ) • S + (1 / 2 : ℝ) • SStar
    have hM_mem : M ∈ Matrix.elliptope k :=
      (Matrix.convex_elliptope k) hS_mem hSStar_mem (by norm_num) (by norm_num) (by norm_num)
    have hM_pos : M.PosDef :=
      TauCeti.convex_setOfPred_posDef hS_pos hSStar_pos (by norm_num) (by norm_num) (by norm_num)
    have hsc := (strictConcaveOn_gwRegularizedObj β A).2 hS_pos hSStar_pos hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hsc
    have hM_le : gwRegularizedObj β A M ≤ gwRegularizedObj β A SStar := hle_all M hM_mem hM_pos
    linarith
  refine ⟨SStar, ⟨hSStar_mem, hSStar_pos, hopt_eq, hstrict⟩, ?_⟩
  intro S' ⟨hS'_mem, hS'_pos, _, hS'_strict⟩
  by_contra hne
  have h1 := hstrict S' hS'_mem hS'_pos hne
  have h2 := hS'_strict SStar hSStar_mem hSStar_pos (Ne.symm hne)
  linarith

/-- The unique positive definite maximizer `S⋆_β ∈ Matrix.elliptope k` of the log-determinant
regularized Goemans-Williamson SDP. -/
def gwMaximizer {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Classical.choose (existsUnique_gwRegularized_maximizer k β A).exists

/-- Unfolding lemma for `gwMaximizer`. -/
theorem gwMaximizer_def {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    gwMaximizer β A = Classical.choose (existsUnique_gwRegularized_maximizer k β A).exists := by
  rw [gwMaximizer]

/-- `gwMaximizer β A` belongs to `Matrix.elliptope k`. -/
theorem gwMaximizer_mem_elliptope {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    gwMaximizer β A ∈ Matrix.elliptope k :=
  (Classical.choose_spec (existsUnique_gwRegularized_maximizer k β A).exists).1

/-- `gwMaximizer β A` is positive definite. -/
theorem gwMaximizer_posDef {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    (gwMaximizer β A).PosDef :=
  (Classical.choose_spec (existsUnique_gwRegularized_maximizer k β A).exists).2.1

/-- `gwMaximizer β A` achieves `gwOptimalValue β A`. -/
theorem gwRegularizedObj_gwMaximizer_eq {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    gwRegularizedObj β A (gwMaximizer β A) = gwOptimalValue β A :=
  (Classical.choose_spec (existsUnique_gwRegularized_maximizer k β A).exists).2.2.1

/-- Any other positive definite matrix in `Matrix.elliptope k` has strictly smaller regularized
objective than `gwMaximizer β A`. -/
theorem gwRegularizedObj_lt_gwRegularizedObj_gwMaximizer {k : ℕ} (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS_mem : S ∈ Matrix.elliptope k) (hS_pos : S.PosDef) (hne : S ≠ gwMaximizer β A) :
    gwRegularizedObj β A S < gwRegularizedObj β A (gwMaximizer β A) :=
  (Classical.choose_spec (existsUnique_gwRegularized_maximizer k β A).exists).2.2.2
    S hS_mem hS_pos hne

/-- Uniqueness characterization of `gwMaximizer β A`. -/
theorem gwMaximizer_unique {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS_mem : S ∈ Matrix.elliptope k) (hS_pos : S.PosDef)
    (hopt : gwRegularizedObj β A S = gwOptimalValue β A) :
    S = gwMaximizer β A := by
  by_contra hne
  have hlt := gwRegularizedObj_lt_gwRegularizedObj_gwMaximizer β A hS_mem hS_pos hne
  rw [hopt, gwRegularizedObj_gwMaximizer_eq] at hlt
  exact lt_irrefl _ hlt

/-- At `β = 0`, the regularized SDP optimal value vanishes: `gwOptimalValue 0 A = 0`. -/
theorem gwOptimalValue_zero_eq_zero (k : ℕ) (A : Matrix (Fin k) (Fin k) ℝ) :
    gwOptimalValue 0 A = 0 := by
  have hle : gwOptimalValue 0 A ≤ 0 := by
    have hlog := Matrix.log_det_le_trace_sub_card (gwMaximizer_posDef 0 A)
    have htr : (gwMaximizer 0 A).trace = (k : ℝ) := by
      simp [Matrix.trace, Matrix.diag_eq_one_of_mem_elliptope (gwMaximizer_mem_elliptope 0 A)]
    rw [Fintype.card_fin] at hlog
    rw [← gwRegularizedObj_gwMaximizer_eq 0 A, gwRegularizedObj_def]
    linarith
  have hge : 0 ≤ gwOptimalValue 0 A := by
    have h1_obj : gwRegularizedObj 0 A 1 = 0 := by simp [gwRegularizedObj_def]
    by_cases hEq : (1 : Matrix (Fin k) (Fin k) ℝ) = gwMaximizer 0 A
    · have h0 : (0 : ℝ) = gwOptimalValue 0 A :=
        h1_obj.symm.trans (by rw [hEq, gwRegularizedObj_gwMaximizer_eq])
      exact h0.le
    · have hlt := gwRegularizedObj_lt_gwRegularizedObj_gwMaximizer 0 A
        (Matrix.one_mem_elliptope k) Matrix.PosDef.one hEq
      rw [h1_obj, gwRegularizedObj_gwMaximizer_eq] at hlt
      exact hlt.le
  exact le_antisymm hle hge

/-- At `β = 0`, the unique regularized SDP maximizer is the identity matrix:
`gwMaximizer 0 A = 1`. -/
theorem gwMaximizer_zero_eq_one (k : ℕ) (A : Matrix (Fin k) (Fin k) ℝ) :
    gwMaximizer 0 A = 1 := by
  refine (gwMaximizer_unique 0 A (Matrix.one_mem_elliptope k) Matrix.PosDef.one ?_).symm
  rw [gwOptimalValue_zero_eq_zero]
  simp [gwRegularizedObj_def]

/-- The strictly lower-triangular coordinates `L⋆_β` of the regularized SDP maximizer
`gwMaximizer β A`. -/
def strictLowerMaximizer {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    TauCeti.strictLowerTriangle k → ℝ :=
  fun ij ↦ gwMaximizer β A ij.1.1 ij.1.2

/-- Unfolding lemma for `strictLowerMaximizer`. -/
theorem strictLowerMaximizer_def {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    strictLowerMaximizer β A = fun ij ↦ gwMaximizer β A ij.1.1 ij.1.2 := by
  ext ij
  rw [strictLowerMaximizer]

/-- Entrywise evaluation of `strictLowerMaximizer`. -/
@[simp]
theorem strictLowerMaximizer_apply {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (ij : TauCeti.strictLowerTriangle k) :
    strictLowerMaximizer β A ij = gwMaximizer β A ij.1.1 ij.1.2 := by
  rw [strictLowerMaximizer_def]

/-- Reconstructing a symmetric unit-diagonal correlation matrix from `strictLowerMaximizer β A`
recovers `gwMaximizer β A`. -/
@[simp]
theorem coe_correlationMatrix_strictLowerMaximizer {k : ℕ} (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    (TauCeti.correlationMatrix k (strictLowerMaximizer β A) : Matrix (Fin k) (Fin k) ℝ) =
      gwMaximizer β A := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [TauCeti.coe_correlationMatrix_apply_of_lt (strictLowerMaximizer β A) hij,
      strictLowerMaximizer_apply]
    have hsymm := congrFun (congrFun (gwMaximizer_posDef β A).isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using hsymm
  · rw [TauCeti.coe_correlationMatrix_apply_self]
    exact ((Matrix.mem_elliptope_iff.mp (gwMaximizer_mem_elliptope β A)).2 i).symm
  · rw [TauCeti.coe_correlationMatrix_apply_of_gt (strictLowerMaximizer β A) hji,
      strictLowerMaximizer_apply]

/-- `strictLowerMaximizer β A` lies in the interior of `strictLowerSupport k`. -/
theorem strictLowerMaximizer_mem_interior_strictLowerSupport {k : ℕ} (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    strictLowerMaximizer β A ∈ interior (strictLowerSupport k) := by
  refine mem_interior.mpr ⟨TauCeti.posDefCorrelationRegion k,
    fun L hL ↦ mem_strictLowerSupport_iff.mpr
      (TauCeti.mem_posDefCorrelationRegion.mp hL).posSemidef,
    TauCeti.isOpen_posDefCorrelationRegion k, ?_⟩
  simp only [TauCeti.mem_posDefCorrelationRegion, coe_correlationMatrix_strictLowerMaximizer]
  exact gwMaximizer_posDef β A

/-! ### Local Quadratic Bounds for the Regularized SDP -/

/-- Symmetric matrix `H(u) = u + uᵀ` with zero diagonal associated to a perturbation vector
`u : TauCeti.strictLowerTriangle k → ℝ`. -/
private def symmLinear (k : ℕ) (u : TauCeti.strictLowerTriangle k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if hji : j < i then u ⟨(i, j), hji⟩
    else if hij : i < j then u ⟨(j, i), hij⟩
    else 0

private theorem coe_correlationMatrix_add_smul (k : ℕ)
    (L u : TauCeti.strictLowerTriangle k → ℝ) (t : ℝ) :
    (TauCeti.correlationMatrix k (L + t • u) : Matrix (Fin k) (Fin k) ℝ) =
      (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) + t • symmLinear k u := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [TauCeti.coe_correlationMatrix_apply_of_lt _ hij, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, symmLinear, Matrix.of_apply,
      not_lt_of_gt hij, ↓reduceDIte, hij]
  · simp [symmLinear]
  · simp only [TauCeti.coe_correlationMatrix_apply_of_gt _ hji, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, symmLinear, Matrix.of_apply, hji,
      ↓reduceDIte]

private theorem symmLinear_isSymm (k : ℕ) (u : TauCeti.strictLowerTriangle k → ℝ) :
    (symmLinear k u).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmLinear, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij]
  · simp
  · simp [hji, not_lt_of_gt hji]

private theorem symmLinear_ne_zero {k : ℕ} {u : TauCeti.strictLowerTriangle k → ℝ} (hu : u ≠ 0) :
    symmLinear k u ≠ 0 := by
  intro h0
  apply hu
  funext ij
  have h := congrFun (congrFun h0 ij.1.1) ij.1.2
  simp only [symmLinear, Matrix.of_apply, ij.2, ↓reduceDIte, Matrix.zero_apply] at h
  exact h

/-- For `P.PosDef` and symmetric nonzero `H`, `(P⁻¹ * H * P⁻¹ * H).trace > 0`. -/
private theorem trace_inv_mul_symm_pos {k : ℕ} {P H : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosDef) (hH : H.IsSymm) (hH0 : H ≠ 0) :
    0 < (P⁻¹ * H * P⁻¹ * H).trace := by
  obtain ⟨C, hC⟩ := hP.inv.exists_generalLinearGroup_mul_transpose_eq
  let M : Matrix (Fin k) (Fin k) ℝ := (C : Matrix (Fin k) (Fin k) ℝ)
  let W : Matrix (Fin k) (Fin k) ℝ := Mᵀ * H * M
  have hW_symm : W.IsSymm := by
    calc
      Wᵀ = (Mᵀ * H * M)ᵀ := rfl
      _ = Mᵀ * (Mᵀ * H)ᵀ := Matrix.transpose_mul (Mᵀ * H) M
      _ = Mᵀ * (Hᵀ * (Mᵀ)ᵀ) := by rw [Matrix.transpose_mul]
      _ = Mᵀ * H * M := by rw [hH.eq, Matrix.transpose_transpose, Matrix.mul_assoc]
  have htrace_eq : (P⁻¹ * H * P⁻¹ * H).trace = (W * W).trace := by
    have hM_mul : M * Mᵀ = P⁻¹ := hC
    calc
      (P⁻¹ * H * P⁻¹ * H).trace
        = ((M * Mᵀ) * H * (M * Mᵀ) * H).trace := by rw [hM_mul]
      _ = (M * ((Mᵀ * H * M) * (Mᵀ * H))).trace := by simp only [Matrix.mul_assoc]
      _ = (((Mᵀ * H * M) * (Mᵀ * H)) * M).trace :=
            Matrix.trace_mul_comm M ((Mᵀ * H * M) * (Mᵀ * H))
      _ = (W * W).trace := by simp only [W, Matrix.mul_assoc]
  have hW_ne : W ≠ 0 := by
    intro hW0
    apply hH0
    obtain ⟨u, hu⟩ := C.isUnit
    have hM_unit : IsUnit M := ⟨u, hu⟩
    have hM_tr_unit : IsUnit Mᵀ := by
      refine ⟨⟨Mᵀ, (↑u⁻¹ : Matrix (Fin k) (Fin k) ℝ)ᵀ, ?_, ?_⟩, rfl⟩
      · rw [← Matrix.transpose_mul]
        dsimp [M]
        rw [← hu, Units.inv_mul, Matrix.transpose_one]
      · rw [← Matrix.transpose_mul]
        dsimp [M]
        rw [← hu, Units.mul_inv, Matrix.transpose_one]
    have h1 : Mᵀ * H = 0 := hM_unit.mul_left_eq_zero.mp (by simpa [W] using hW0)
    exact hM_tr_unit.mul_right_eq_zero.mp h1
  rw [htrace_eq]
  have hsum : (W * W).trace = ∑ i : Fin k, ∑ j : Fin k, (W i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : W j i = W i j := congrFun (congrFun hW_symm.eq i) j
    rw [hji, sq]
  rw [hsum]
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) ?_
  have hex : ∃ i j : Fin k, W i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hW_ne (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  exact ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hij₀⟩⟩

open scoped Matrix.Norms.Operator in
/-- Matrix inverse `M ↦ M⁻¹` is continuous at every nonsingular matrix `M`. -/
private theorem continuousAt_matrix_inv {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.det ≠ 0) :
    ContinuousAt (Inv.inv : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ) M := by
  have heq : (Inv.inv : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ) =
      fun N ↦ (N.det)⁻¹ • N.adjugate := by
    funext N
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) :=
    (Matrix.contDiff_det (r := 1)).continuous
  have hadj_cont :
      Continuous (Matrix.adjugate : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.adjugate_apply]
    refine hdet_cont.comp (continuous_pi fun a ↦ continuous_pi fun b ↦ ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact continuous_const
    · exact (continuous_apply b).comp (continuous_apply a)
  exact (hdet_cont.continuousAt.inv₀ hM).smul hadj_cont.continuousAt

/-- Derivative of `s ↦ ((P₀ + s • H)⁻¹ * H).trace` at `t` when `P₀ + t • H` is positive
definite. -/
private theorem hasDerivAt_trace_inv_mul {k : ℕ} {P₀ H : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (ht : (P₀ + t • H).PosDef) :
    HasDerivAt (fun s : ℝ ↦ ((P₀ + s • H)⁻¹ * H).trace)
      (-((P₀ + t • H)⁻¹ * H * (P₀ + t • H)⁻¹ * H).trace) t := by
  open scoped Matrix.Norms.Operator in
  let Q : ℝ → Matrix (Fin k) (Fin k) ℝ := fun s ↦ P₀ + s • H
  have hQ_cont : Continuous Q := continuous_const.add (continuous_id.smul continuous_const)
  have hQt : ContinuousAt Q t := hQ_cont.continuousAt
  have hinv_cont : ContinuousAt (fun s : ℝ ↦ (Q s)⁻¹) t :=
    (continuousAt_matrix_inv (M := Q t) ht.det_pos.ne').comp hQt
  have hinv_deriv : HasDerivAt (fun s : ℝ ↦ (Q s)⁻¹) (-((Q t)⁻¹ * H * (Q t)⁻¹)) t := by
    have hadd_cont : Continuous fun h : ℝ ↦ t + h := continuous_const.add continuous_id
    have hadd_lim : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (nhds t) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hadd_cont.continuousAt (x := (0 : ℝ)))
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • ((Q (t + h))⁻¹ - (Q t)⁻¹)) (𝓝[≠] 0)
        (nhds (-((Q t)⁻¹ * H * (Q t)⁻¹))) := by
      have ht_inv : Q t * (Q t)⁻¹ = 1 := Matrix.mul_nonsing_inv (Q t) ht.det_pos.ne'.isUnit
      have hlim : Tendsto (fun h : ℝ ↦ -((Q (t + h))⁻¹ * H * (Q t)⁻¹)) (𝓝[≠] 0)
          (nhds (-((Q t)⁻¹ * H * (Q t)⁻¹))) :=
        (((hinv_cont.tendsto.comp hadd_lim).mul tendsto_const_nhds).mul tendsto_const_nhds).neg
      refine hlim.congr' ?_
      have hdet_nhds : ∀ᶠ h : ℝ in 𝓝[≠] 0, (Q (t + h)).det ≠ 0 := by
        have hdet_c : Continuous fun h : ℝ ↦ (Q (t + h)).det :=
          (Matrix.contDiff_det (r := 1)).continuous.comp (hQ_cont.comp hadd_cont)
        have h0 : ContinuousAt (fun h : ℝ ↦ (Q (t + h)).det) 0 := hdet_c.continuousAt
        exact (h0.eventually_ne (by simpa [Q] using ht.det_pos.ne')).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [hdet_nhds, self_mem_nhdsWithin] with h hQh hh0
      have hQh_inv : (Q (t + h))⁻¹ * Q (t + h) = 1 :=
        Matrix.nonsing_inv_mul (Q (t + h)) hQh.isUnit
      have hdiff : Q t - Q (t + h) = -(h • H) := by simp only [Q, add_smul]; abel
      have hsub : (Q (t + h))⁻¹ - (Q t)⁻¹ = -(h • ((Q (t + h))⁻¹ * H * (Q t)⁻¹)) := by
        calc
          (Q (t + h))⁻¹ - (Q t)⁻¹
            = (Q (t + h))⁻¹ * 1 - 1 * (Q t)⁻¹ := by rw [Matrix.mul_one, Matrix.one_mul]
          _ = (Q (t + h))⁻¹ * (Q t * (Q t)⁻¹) - ((Q (t + h))⁻¹ * Q (t + h)) * (Q t)⁻¹ := by
                rw [ht_inv, hQh_inv]
          _ = (Q (t + h))⁻¹ * (Q t - Q (t + h)) * (Q t)⁻¹ := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          _ = (Q (t + h))⁻¹ * (-(h • H)) * (Q t)⁻¹ := by rw [hdiff]
          _ = -(h • ((Q (t + h))⁻¹ * H * (Q t)⁻¹)) := by
                simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hsub, smul_neg, smul_smul, inv_mul_cancel₀ hh0, one_smul]
    exact hasDerivAt_iff_tendsto_slope_zero.mpr hslope
  let φ : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (M * H).trace
      map_add' := fun M N ↦ by simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c M ↦ by simp [Matrix.trace_smul] }
  have hφ_cont : Continuous φ :=
    continuous_id.matrix_trace.comp (continuous_id.matrix_mul continuous_const)
  let L_tr : Matrix (Fin k) (Fin k) ℝ →L[ℝ] ℝ := { toLinearMap := φ, cont := hφ_cont }
  have hcomp : HasDerivAt (fun s : ℝ ↦ ((Q s)⁻¹ * H).trace)
      (-((Q t)⁻¹ * H * (Q t)⁻¹ * H).trace) t :=
    (L_tr.hasFDerivAt.comp_hasDerivAt t hinv_deriv).congr_deriv (by
      change (-((Q t)⁻¹ * H * (Q t)⁻¹) * H).trace = -((Q t)⁻¹ * H * (Q t)⁻¹ * H).trace
      rw [Matrix.neg_mul, Matrix.trace_neg])
  simpa [Q] using hcomp

/-- Helper: a continuous function on `[0, r]` with nonpositive derivative on `(0, r)` is
antitone. -/
private theorem antitoneOn_Icc_of_deriv_nonpos {r : ℝ} {φ : ℝ → ℝ}
    (hcont : ∀ s ∈ Set.Icc 0 r, ContinuousAt φ s)
    (hderiv : ∀ s ∈ Set.Ioo 0 r, ∃ d, HasDerivAt φ d s ∧ d ≤ 0) :
    AntitoneOn φ (Set.Icc 0 r) := by
  have hmono : MonotoneOn (fun s ↦ -φ s) (Set.Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun s hs ↦ (hcont s hs).neg.continuousWithinAt)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      obtain ⟨d, hd, _⟩ := hderiv s hs
      exact hd.neg.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      obtain ⟨d, hd, _⟩ := hderiv s hs
      have hd' : HasDerivAt (fun t ↦ -φ t) (-d) s := hd.neg
      rw [hd'.deriv]
      linarith
  intro a ha b hb hab
  have := hmono ha hb hab
  linarith

/-- Second-order interval bound on `[0, r]`. -/
private theorem quadratic_bound_of_second_deriv {g g' g'' : ℝ → ℝ} {r m₂ M₂ : ℝ} (hr : 0 ≤ r)
    (hg : ∀ s ∈ Set.Icc 0 r, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Set.Icc 0 r, HasDerivAt g' (g'' s) s)
    (hg'0 : g' 0 = 0)
    (hcurv : ∀ s ∈ Set.Icc 0 r, -M₂ ≤ g'' s ∧ g'' s ≤ -m₂) :
    g 0 - (M₂ / 2) * r ^ 2 ≤ g r ∧ g r ≤ g 0 - (m₂ / 2) * r ^ 2 := by
  have h1_anti : AntitoneOn (fun s ↦ g' s + m₂ * s) (Set.Icc 0 r) :=
    antitoneOn_Icc_of_deriv_nonpos
      (fun s hs ↦ (hg' s hs).continuousAt.add (continuousAt_const.mul continuousAt_id))
      fun s hs ↦ ⟨g'' s + m₂ * 1,
        (hg' s (Ioo_subset_Icc_self hs)).add ((hasDerivAt_id s).const_mul m₂),
        by linarith [(hcurv s (Ioo_subset_Icc_self hs)).2]⟩
  have h2_anti : AntitoneOn (fun s ↦ -(g' s + M₂ * s)) (Set.Icc 0 r) :=
    antitoneOn_Icc_of_deriv_nonpos
      (fun s hs ↦ ((hg' s hs).continuousAt.add (continuousAt_const.mul continuousAt_id)).neg)
      fun s hs ↦ ⟨-(g'' s + M₂ * 1),
        ((hg' s (Ioo_subset_Icc_self hs)).add ((hasDerivAt_id s).const_mul M₂)).neg,
        by linarith [(hcurv s (Ioo_subset_Icc_self hs)).1]⟩
  have H1_anti : AntitoneOn (fun s ↦ g s + (m₂ / 2) * s ^ 2) (Set.Icc 0 r) :=
    antitoneOn_Icc_of_deriv_nonpos
      (fun s hs ↦ (hg s hs).continuousAt.add (continuousAt_const.mul (continuousAt_id.pow 2)))
      fun s hs ↦ ⟨g' s + (m₂ / 2) * (2 * s ^ 1),
        (hg s (Ioo_subset_Icc_self hs)).add ((hasDerivAt_pow 2 s).const_mul (m₂ / 2)), by
        have hle := h1_anti ⟨le_rfl, hr⟩ (Ioo_subset_Icc_self hs) hs.1.le
        simp only [hg'0, mul_zero, add_zero, pow_one] at hle ⊢
        linarith⟩
  have H2_anti : AntitoneOn (fun s ↦ -(g s + (M₂ / 2) * s ^ 2)) (Set.Icc 0 r) :=
    antitoneOn_Icc_of_deriv_nonpos
      (fun s hs ↦
        ((hg s hs).continuousAt.add (continuousAt_const.mul (continuousAt_id.pow 2))).neg)
      fun s hs ↦ ⟨-(g' s + (M₂ / 2) * (2 * s ^ 1)),
        ((hg s (Ioo_subset_Icc_self hs)).add ((hasDerivAt_pow 2 s).const_mul (M₂ / 2))).neg, by
        have hle := h2_anti ⟨le_rfl, hr⟩ (Ioo_subset_Icc_self hs) hs.1.le
        simp only [hg'0, mul_zero, add_zero, pow_one] at hle ⊢
        linarith⟩
  have hup := H1_anti ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
  have hlo := H2_anti ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at hup hlo
  exact ⟨by linarith, by linarith⟩

/-- Local quadratic sandwich for
`L ↦ gwRegularizedObj β A (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)` around
`strictLowerMaximizer β A` inside `TauCeti.posDefCorrelationRegion k`. -/
theorem gwRegularizedObj_strictLower_quadratic_bounds {k : ℕ} (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    ∃ m M δ : ℝ, 0 < m ∧ 0 < M ∧ 0 < δ ∧
      Metric.ball (strictLowerMaximizer β A) δ ⊆ TauCeti.posDefCorrelationRegion k ∧
      ∀ L ∈ Metric.ball (strictLowerMaximizer β A) δ,
        gwRegularizedObj β A (gwMaximizer β A) - M * ‖L - strictLowerMaximizer β A‖ ^ 2 ≤
          gwRegularizedObj β A
            (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) ∧
        gwRegularizedObj β A
            (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) ≤
          gwRegularizedObj β A (gwMaximizer β A) -
            m * ‖L - strictLowerMaximizer β A‖ ^ 2 := by
  let LStar := strictLowerMaximizer β A
  let SStar := gwMaximizer β A
  have hLStar_mem : LStar ∈ TauCeti.posDefCorrelationRegion k := by
    simp only [TauCeti.mem_posDefCorrelationRegion, LStar,
      coe_correlationMatrix_strictLowerMaximizer]
    exact gwMaximizer_posDef β A
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
    Metric.isOpen_iff.mp (TauCeti.isOpen_posDefCorrelationRegion k) LStar hLStar_mem
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hclosed_sub : Metric.closedBall LStar δ ⊆ TauCeti.posDefCorrelationRegion k :=
    Subset.trans (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)) hδ₀_sub
  have hball_sub : Metric.ball LStar δ ⊆ TauCeti.posDefCorrelationRegion k :=
    Subset.trans Metric.ball_subset_closedBall hclosed_sub
  by_cases hempty : IsEmpty (TauCeti.strictLowerTriangle k)
  · refine ⟨1, 1, δ, zero_lt_one, zero_lt_one, hδ_pos, hball_sub, fun L _ ↦ ?_⟩
    have hL_eq : L = LStar := Subsingleton.elim L LStar
    simp [hL_eq, LStar]
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨i₀⟩ := hempty
    let 𝕊 : Set (TauCeti.strictLowerTriangle k → ℝ) := Metric.sphere 0 1
    have hu₀ : Pi.single i₀ (1 : ℝ) ∈ 𝕊 := by simp [𝕊, Pi.norm_single]
    let K : Set ((TauCeti.strictLowerTriangle k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ)) :=
      Metric.closedBall LStar δ ×ˢ 𝕊
    have hK_comp : IsCompact K := (isCompact_closedBall LStar δ).prod (isCompact_sphere 0 1)
    have hK_ne : K.Nonempty :=
      ⟨(LStar, Pi.single i₀ 1), Metric.mem_closedBall_self hδ_pos.le, hu₀⟩
    let curv : (TauCeti.strictLowerTriangle k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) → ℝ :=
      fun p ↦ (1 / 4 : ℝ) *
        (((TauCeti.correlationMatrix k p.1 : Matrix (Fin k) (Fin k) ℝ)⁻¹ *
            symmLinear k p.2 *
          (TauCeti.correlationMatrix k p.1 : Matrix (Fin k) (Fin k) ℝ)⁻¹ *
            symmLinear k p.2).trace)
    have hcurv_cont : ContinuousOn curv K := by
      have hcorr_cont :
          Continuous (fun L : TauCeti.strictLowerTriangle k → ℝ ↦
            (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)) :=
        continuous_subtype_val.comp (TauCeti.correlationMatrix k).continuous
      have hinv : ContinuousOn
          (fun L : TauCeti.strictLowerTriangle k → ℝ ↦
            (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)⁻¹)
          (Metric.closedBall LStar δ) := fun L hL ↦ by
        have hinv_at : ContinuousAt
            (Inv.inv : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ)
            (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) :=
          continuousAt_matrix_inv
            (TauCeti.mem_posDefCorrelationRegion.mp (hclosed_sub hL)).det_pos.ne'
        exact (ContinuousAt.comp
          (f := fun M : TauCeti.strictLowerTriangle k → ℝ ↦
            (TauCeti.correlationMatrix k M : Matrix (Fin k) (Fin k) ℝ))
          hinv_at (hcorr_cont.continuousAt (x := L))).continuousWithinAt
      have hsymm_lin : Continuous (symmLinear k) := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        simp only [symmLinear, Matrix.of_apply]
        split_ifs <;> fun_prop
      have h1 : ContinuousOn
          (fun p : (TauCeti.strictLowerTriangle k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) ↦
            (TauCeti.correlationMatrix k p.1 : Matrix (Fin k) (Fin k) ℝ)⁻¹) K :=
        hinv.comp continuousOn_fst (fun _ hp ↦ hp.1)
      have h2 : ContinuousOn
          (fun p : (TauCeti.strictLowerTriangle k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) ↦
            symmLinear k p.2) K := (hsymm_lin.comp continuous_snd).continuousOn
      exact continuousOn_const.mul
        (continuous_id.matrix_trace.comp_continuousOn (((h1.mul h2).mul h1).mul h2))
    have hcurv_pos : ∀ p ∈ K, 0 < curv p := by
      intro p hp
      have hp2_ne : p.2 ≠ 0 := by
        intro h0
        have : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
        simp [h0] at this
      have htr := trace_inv_mul_symm_pos
        (TauCeti.mem_posDefCorrelationRegion.mp (hclosed_sub hp.1))
        (symmLinear_isSymm k p.2) (symmLinear_ne_zero hp2_ne)
      dsimp [curv]
      linarith
    obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := hK_comp.exists_isMinOn hK_ne hcurv_cont
    obtain ⟨p_max, hp_max_mem, hp_max_ge⟩ := hK_comp.exists_isMaxOn hK_ne hcurv_cont
    refine ⟨curv p_min, curv p_max, δ, hcurv_pos p_min hp_min_mem,
      hcurv_pos p_max hp_max_mem, hδ_pos, hball_sub, fun L hL ↦ ?_⟩
    by_cases hL_eq : L = LStar
    · simp [hL_eq, LStar]
    · let r : ℝ := ‖L - LStar‖
      have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hL_eq)
      have hr_lt : r < δ := by simpa [r, dist_eq_norm] using hL
      let u : TauCeti.strictLowerTriangle k → ℝ := r⁻¹ • (L - LStar)
      have hu_mem : u ∈ 𝕊 := by
        rw [mem_sphere_zero_iff_norm]
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne', r]
      have hL_repr : LStar + r • u = L := by
        simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
      let H : Matrix (Fin k) (Fin k) ℝ := symmLinear k u
      have hseg_closed :
          ∀ s ∈ Set.Icc (0 : ℝ) r, LStar + s • u ∈ Metric.closedBall LStar δ := by
        intro s hs
        rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.1,
          mem_sphere_zero_iff_norm.mp hu_mem, mul_one]
        exact hs.2.trans hr_lt.le
      let g : ℝ → ℝ := fun s ↦
        gwRegularizedObj β A
          (TauCeti.correlationMatrix k (LStar + s • u) : Matrix (Fin k) (Fin k) ℝ)
      let g' : ℝ → ℝ := fun s ↦
        β * (A * H).trace + (1 / 2 : ℝ) * (((SStar + s • H)⁻¹ * H).trace)
      let g'' : ℝ → ℝ := fun s ↦ -2 * curv (LStar + s • u, u)
      have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) r, HasDerivAt g (g' s) s := by
        intro s hs
        have hs_pos : (SStar + s • H).PosDef := by
          have := TauCeti.mem_posDefCorrelationRegion.mp (hclosed_sub (hseg_closed s hs))
          simpa [coe_correlationMatrix_add_smul, LStar, SStar, H] using this
        have hlin_tr : HasDerivAt (fun t : ℝ ↦ β * (A * (SStar + t • H)).trace)
            (β * (A * H).trace) s := by
          have heq : (fun t : ℝ ↦ β * (A * (SStar + t • H)).trace) =
              fun t : ℝ ↦ β * (A * SStar).trace + (β * (A * H).trace) * t := by
            funext t
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
            ring
          rw [heq]
          simpa using ((hasDerivAt_id s).const_mul (β * (A * H).trace)).const_add
            (β * (A * SStar).trace)
        have hlog_tr : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (SStar + t • H).det)
            ((1 / 2 : ℝ) * (((SStar + s • H)⁻¹ * H).trace)) s :=
          (Matrix.hasDerivAt_log_det_add_smul_at hs_pos).const_mul (1 / 2 : ℝ)
        have heq_g : g = fun t : ℝ ↦
            β * (A * (SStar + t • H)).trace + (1 / 2 : ℝ) * Real.log (SStar + t • H).det := by
          funext t
          simp [g, gwRegularizedObj_def, coe_correlationMatrix_add_smul, LStar, SStar, H]
        rw [heq_g]
        exact hlin_tr.add hlog_tr
      have hg'_deriv : ∀ s ∈ Set.Icc (0 : ℝ) r, HasDerivAt g' (g'' s) s := by
        intro s hs
        have hs_pos : (SStar + s • H).PosDef := by
          have := TauCeti.mem_posDefCorrelationRegion.mp (hclosed_sub (hseg_closed s hs))
          simpa [coe_correlationMatrix_add_smul, LStar, SStar, H] using this
        have hd := ((hasDerivAt_trace_inv_mul hs_pos).const_mul (1 / 2 : ℝ)).const_add
          (β * (A * H).trace)
        refine hd.congr_deriv ?_
        dsimp [g'', curv]
        have hS_eq :
            (TauCeti.correlationMatrix k (LStar + s • u) : Matrix (Fin k) (Fin k) ℝ) =
              SStar + s • H := by
          simp [coe_correlationMatrix_add_smul, LStar, SStar, H]
        rw [hS_eq]
        ring
      have hg'0 : g' 0 = 0 := by
        have hloc : IsLocalMax g 0 := by
          have hnhds : {s : ℝ | LStar + s • u ∈ Metric.closedBall LStar δ} ∈ nhds (0 : ℝ) := by
            have hcont : Continuous fun s : ℝ ↦ LStar + s • u :=
              continuous_const.add (continuous_id.smul continuous_const)
            exact hcont.continuousAt.preimage_mem_nhds
              (by simpa using Metric.closedBall_mem_nhds LStar hδ_pos)
          filter_upwards [hnhds] with s hs
          have hpos_s :
              (TauCeti.correlationMatrix k (LStar + s • u) : Matrix (Fin k) (Fin k) ℝ).PosDef :=
            TauCeti.mem_posDefCorrelationRegion.mp (hclosed_sub hs)
          have hmem_s :
              (TauCeti.correlationMatrix k (LStar + s • u) : Matrix (Fin k) (Fin k) ℝ) ∈
                Matrix.elliptope k :=
            coe_correlationMatrix_mem_elliptope hpos_s.posSemidef
          have hle_s :
              gwRegularizedObj β A
                  (TauCeti.correlationMatrix k (LStar + s • u) : Matrix (Fin k) (Fin k) ℝ) ≤
                gwRegularizedObj β A SStar := by
            by_cases hEq :
                (TauCeti.correlationMatrix k (LStar + s • u) : Matrix (Fin k) (Fin k) ℝ) = SStar
            · simp [hEq]
            · exact (gwRegularizedObj_lt_gwRegularizedObj_gwMaximizer β A hmem_s hpos_s hEq).le
          simpa [g, LStar, SStar] using hle_s
        exact hloc.hasDerivAt_eq_zero (hg_deriv 0 ⟨le_rfl, hr_pos.le⟩)
      have hquad := quadratic_bound_of_second_deriv (m₂ := 2 * curv p_min) (M₂ := 2 * curv p_max)
        hr_pos.le hg_deriv hg'_deriv hg'0 fun s hs ↦ by
          have hpK : (LStar + s • u, u) ∈ K := ⟨hseg_closed s hs, hu_mem⟩
          have h1 : curv p_min ≤ curv (LStar + s • u, u) := hp_min_le hpK
          have h2 : curv (LStar + s • u, u) ≤ curv p_max := hp_max_ge hpK
          dsimp [g'']
          exact ⟨by linarith, by linarith⟩
      have hg0 : g 0 = gwRegularizedObj β A SStar := by simp [g, LStar, SStar]
      have hgr : g r =
          gwRegularizedObj β A
            (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) := by
        simp [g, hL_repr]
      rw [hg0, hgr] at hquad
      exact ⟨by linarith, by linarith⟩

/-! ### Zero-Temperature Limit of the Regularized SDP Maximizer -/

/-- **Zero-temperature limit (`\label{eqn: concentration with rate WTS 2}`)**: As `β → ∞`,
`tr(A * S⋆_β)` converges to the unregularized Goemans-Williamson SDP optimal value
`gwMaxCutValue A`. -/
theorem tendsto_trace_mul_gwMaximizer_atTop {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    Tendsto (fun β : ℝ ↦ (A * gwMaximizer β A).trace) atTop (nhds (gwMaxCutValue A)) := by
  have htr_cont : Continuous fun S : Matrix (Fin k) (Fin k) ℝ ↦ (A * S).trace :=
    continuous_id.matrix_trace.comp (continuous_const.matrix_mul continuous_id)
  have hbdd :
      BddAbove ((fun S : Matrix (Fin k) (Fin k) ℝ ↦ (A * S).trace) '' Matrix.elliptope k) :=
    ((Matrix.isCompact_elliptope k).image htr_cont).bddAbove
  obtain ⟨S_GW, hS_GW_mem, hS_GW_max⟩ :=
    (Matrix.isCompact_elliptope k).exists_isMaxOn
      (Matrix.elliptope_nonempty k) htr_cont.continuousOn
  have hS_GW_val : (A * S_GW).trace = gwMaxCutValue A := by
    rw [gwMaxCutValue_def]
    refine le_antisymm (le_csSup hbdd ⟨S_GW, hS_GW_mem, rfl⟩)
      (csSup_le ⟨(A * S_GW).trace, ⟨S_GW, hS_GW_mem, rfl⟩⟩ ?_)
    rintro _ ⟨S, hS, rfl⟩
    exact hS_GW_max hS
  let lowerBound : ℝ → ℝ := fun β ↦
    gwMaxCutValue A + (A.trace - gwMaxCutValue A) * (1 / β) +
      ((k : ℝ) / 2) * (Real.log (1 / β) / β)
  have hlow_tendsto : Tendsto lowerBound atTop (nhds (gwMaxCutValue A)) := by
    have h1 : Tendsto (fun β : ℝ ↦ (1 : ℝ) / β) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun β : ℝ ↦ Real.log (1 / β) / β) atTop (nhds 0) := by
      have hlog : Tendsto (fun β : ℝ ↦ -(Real.log β / β)) atTop (nhds 0) := by
        simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).neg
      refine hlog.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
      rw [one_div, Real.log_inv]
      ring
    have hsum := (tendsto_const_nhds (x := gwMaxCutValue A).add
      (h1.const_mul (A.trace - gwMaxCutValue A))).add (h2.const_mul ((k : ℝ) / 2))
    simpa [lowerBound] using hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with β hβ
    have hβ_pos : 0 < β := zero_lt_one.trans hβ
    let α : ℝ := 1 - 1 / β
    have h1_sub_α : 1 - α = 1 / β := by dsimp [α]; ring
    have hα_pos : 0 < α := by dsimp [α]; rw [sub_pos, div_lt_one hβ_pos]; exact hβ
    have h1α_pos : 0 < 1 - α := by rw [h1_sub_α]; exact div_pos zero_lt_one hβ_pos
    let S_α : Matrix (Fin k) (Fin k) ℝ := α • S_GW + (1 - α) • 1
    have hS_α_mem : S_α ∈ Matrix.elliptope k :=
      (Matrix.convex_elliptope k) hS_GW_mem (Matrix.one_mem_elliptope k)
        hα_pos.le h1α_pos.le (by ring)
    have hS_α_pos : S_α.PosDef := by
      have h1 := (Matrix.mem_elliptope_iff.mp hS_GW_mem).1.smul hα_pos.le
      have h2 : ((1 - α) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef :=
        Matrix.PosDef.smul Matrix.PosDef.one h1α_pos
      have hpos : ∀ x : Fin k → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ S_α *ᵥ x) := by
        intro x hx
        dsimp only [RCLike.re_to_real]
        rw [Matrix.add_mulVec, dotProduct_add]
        exact add_pos_of_nonneg_of_pos (by simpa using h1.dotProduct_mulVec_nonneg x)
          (by simpa using h2.dotProduct_mulVec_pos hx)
      exact Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨h1.1.add h2.1, hpos⟩
    have hlog_S_α : (k : ℝ) * Real.log (1 - α) ≤ Real.log S_α.det := by
      have hHerm : S_α.IsHermitian := hS_α_pos.isHermitian
      rw [hHerm.det_eq_prod_eigenvalues]
      dsimp only [RCLike.ofReal_real_eq_id, id_eq]
      have heig_ge : ∀ i : Fin k, 1 - α ≤ hHerm.eigenvalues i := by
        intro i
        let v := hHerm.eigenvectorBasis i
        have hv_norm : dotProduct (star v.ofLp) v.ofLp = 1 := by
          have h1 : ‖v‖ ^ 2 = 1 := by simp [v]
          rw [PiLp.norm_sq_eq_of_L2] at h1
          simpa [dotProduct, sq] using h1
        have hv_eq : hHerm.eigenvalues i = dotProduct (star v.ofLp) (S_α.mulVec v.ofLp) := by
          rw [hHerm.mulVec_eigenvectorBasis i, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
        have hpsd_v : 0 ≤ dotProduct (star v.ofLp) (S_GW.mulVec v.ofLp) := by
          simpa using
            (Matrix.mem_elliptope_iff.mp hS_GW_mem).1.dotProduct_mulVec_nonneg v.ofLp
        rw [hv_eq]
        have hexpand : dotProduct (star v.ofLp) (S_α.mulVec v.ofLp) =
            α * dotProduct (star v.ofLp) (S_GW.mulVec v.ofLp) +
              (1 - α) * dotProduct (star v.ofLp) v.ofLp := by
          simp only [S_α, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_add, dotProduct_smul, smul_eq_mul]
        rw [hexpand, hv_norm]
        nlinarith
      rw [Real.log_prod fun i _ ↦ (lt_of_lt_of_le h1α_pos (heig_ge i)).ne']
      calc
        (k : ℝ) * Real.log (1 - α) = ∑ _ : Fin k, Real.log (1 - α) := by simp
        _ ≤ ∑ i : Fin k, Real.log (hHerm.eigenvalues i) :=
            Finset.sum_le_sum fun i _ ↦ Real.log_le_log h1α_pos (heig_ge i)
    have hlog_SStar : Real.log (gwMaximizer β A).det ≤ 0 := by
      have hle := Matrix.log_det_le_trace_sub_card (gwMaximizer_posDef β A)
      have htr1 : (gwMaximizer β A).trace = (k : ℝ) := by
        simp [Matrix.trace, Matrix.diag_eq_one_of_mem_elliptope (gwMaximizer_mem_elliptope β A)]
      rw [Fintype.card_fin] at hle
      linarith
    have hopt_ineq : gwRegularizedObj β A S_α ≤ gwRegularizedObj β A (gwMaximizer β A) := by
      rw [gwRegularizedObj_gwMaximizer_eq, gwOptimalValue_def]
      exact le_csSup ⟨gwRegularizedObj β A (gwMaximizer β A), by
        rintro _ ⟨S, ⟨hSm, hSp⟩, rfl⟩
        by_cases hEq : S = gwMaximizer β A
        · simp [hEq]
        · exact (gwRegularizedObj_lt_gwRegularizedObj_gwMaximizer β A hSm hSp hEq).le⟩
        ⟨S_α, ⟨hS_α_mem, hS_α_pos⟩, rfl⟩
    have htr_S_α : (A * S_α).trace = α * gwMaxCutValue A + (1 - α) * A.trace := by
      simp only [S_α, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, hS_GW_val]
    simp only [gwRegularizedObj_def, htr_S_α] at hopt_ineq
    have hdiv : (β * (α * gwMaxCutValue A + (1 - α) * A.trace) +
        (1 / 2 : ℝ) * ((k : ℝ) * Real.log (1 - α))) / β ≤ (A * gwMaximizer β A).trace :=
      (div_le_iff₀ hβ_pos).mpr (by linarith)
    dsimp [lowerBound]
    have h1 : (β * (α * gwMaxCutValue A + (1 - α) * A.trace) +
        (1 / 2 : ℝ) * ((k : ℝ) * Real.log (1 - α))) / β =
        gwMaxCutValue A + (A.trace - gwMaxCutValue A) * (1 / β) +
          ((k : ℝ) / 2) * (Real.log (1 / β) / β) := by
      rw [h1_sub_α]; dsimp [α]; field_simp; ring
    linarith
  · filter_upwards with β
    rw [gwMaxCutValue_def]
    exact le_csSup hbdd ⟨gwMaximizer β A, gwMaximizer_mem_elliptope β A, rfl⟩

end Papers.arxiv_2506_02220

end
