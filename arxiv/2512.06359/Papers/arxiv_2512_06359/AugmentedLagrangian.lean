module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh, "A
   Low-rank Augmented Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of
   Polynomial Optimization", arXiv:2512.06359 (v1), https://arxiv.org/abs/2512.06359, DOI:
   https://doi.org/10.1007/s10107-026-02395-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06359.Defs
public import Papers.arxiv_2512_06359.FacialStructure
public import Papers.arxiv_2512_06359.DualRecoveryAndProjection

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.PosDef

/-!
# Augmented Lagrangian Splitting, KKT Optimality, Two-Phase Reduction, and Moment-SOS Extension

This module formalizes Sections 3.0--3.3 (`\label{sec-alg}`, `\eqref{eq-SDP-general}`,
`\eqref{prob-ALM-reform}`, `\eqref{KKT}`, `\eqref{ALM-sub-XY}`,
`\eqref{ALM-sub-Y}`, `\eqref{eq-reduction}`, `\eqref{ALM-sub-LR-M}`, `\eqref{LR-stop}`,
`\eqref{CVX-stop}`, `main.tex:1218-1394`) and Section 4 (`\label{sec-extension}`,
`\eqref{eq-eq-ieq-general-facial-moment-compact}`,
`\eqref{eq-eq-ieq-general-facial-moment-split}`, `\eqref{mom-ALM-sub-Y}`, `main.tex:1643-1730`)
of `arXiv:2512.06359v1` inside `namespace Papers.arxiv_2512_06359` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Splitting, KKT certification, sign analysis, and Assumption 1 (`main.tex:1218-1263`)**:
   `polySdpFeasibleSet_eq_generalSdpFeasibleSet`, `splitSdpObj`, `splitSdpConstraintSet`,
   `sInf_splitSdpObj_eq_generalSdpOptVal`, `IsGeneralSdpKKT`, `isMinOn_of_isGeneralSdpKKT`,
   `alm_update_mem_normalCone`, `IsLiteralGeneralSdpKKT`, `literal_kkt_sign_counterexample`,
   `MildSdpAssumption`, `mildSdpAssumption_iff_exists_kkt`, and `mildSdpAssumption_kktInstance`.
2. **Completed-square identity and inner `Y`-minimization (`main.tex:1266-1295`)**:
   `almLagrange_eq_completed_square` and `almLagrange_min_Y_eq_almSubObj`.
3. **Low-rank Burer--Monteiro phase (`main.tex:1326-1362`)**:
   `bmOuter_facial_reduction_tfae`, `bmSubObj_le_iff`, `rank_toMatrix_bmOuter_le`,
   `exists_bmOuter_eq_of_mem_psdCone_of_rank_le`, `infObjVal_almSubObj_le_infObjVal_bmSubObj`,
   `exists_bmSubObj_globalMin_of_rank_le`, and `bmSubObj_inf_eq_almSubObj_inf`.
4. **Convex lifting projected-gradient decrease (`main.tex:1367-1394`)**:
   `hasGradientAt_lipschitz_quad_upper_bound`, `pg_step_cvx_stop`, `pg_step_strict_descent`,
   `almSubObj_pg_step_cvx_stop`, and `almSubObj_pg_step_strict_descent`.
5. **Moment-SOS extension of RiNNAL-POP (`main.tex:1643-1730`)**:
   `psdCone_moreau_decomp`, `sub_psdCone_proj_eq_neg_psdCone_proj_neg`,
   `norm_sub_psdCone_proj_eq_norm_psdCone_proj_neg`, `facialMomSosFeasibleSet`,
   `facialMomSosOptVal`, `splitMomSosObj`, `splitMomSosConstraintSet`,
   `sInf_splitMomSosObj_eq_facialMomSosOptVal`, `momAlmLagrange`,
   `momAlmLagrange_eq_almLagrange_add`, `momAlmSubObj`, `momAlmLagrange_min_Y_eq_momAlmSubObj`,
   `momAlmSubGrad`, `hasGradientAt_momAlmSubObj`, `convexOn_momAlmSubObj`,
   `lipschitzWith_momAlmSubGrad`, and `momAlmSubObj_pg_step_cvx_stop`.

## Formalization notes

In `arXiv:2512.06359v1` (`main.tex:1248`), `\eqref{KKT}` prints $W \in N_{\mathcal{P}}(Y)$,
whereas $-\langle W, X - Y \rangle$ in `L_\sigma` (`main.tex:1270`), the stationarity equation
$C - W - A^\top U - U^\top A - \mathcal{Q}^*(y) = S$ (`main.tex:1242`), and the multiplier update
$W^{k+1} = W^k - \sigma_k (X^{k+1} - Y^{k+1})$ with $Y^{k+1} = \Pi_{\mathcal{P}}(X^{k+1} -
\sigma_k^{-1} W^k)$ (`main.tex:1277, 1313-1315, 1765`) correspond to $-W \in N_{\mathcal{P}}(Y)$.
We formalize `-W ∈ Optimization.normalCone P Y` in `IsGeneralSdpKKT` and prove a genuine `Fin 2`
counterexample in `literal_kkt_sign_counterexample` satisfying all standing assumptions (`A` full
row rank, `P` nonempty closed convex polyhedral, bounded-below objective, and `MildSdpAssumption`)
where $W \in N_{\mathcal{P}}(Y)$ certifies the unique maximizer rather than the unique minimizer.
-/

public section

namespace Papers.arxiv_2512_06359

open scoped Matrix NNReal InnerProductSpace

private theorem ereal_add_top_of_ne_bot {a : EReal} (ha : a ≠ ⊥) : a + ⊤ = ⊤ := by
  cases a <;> first | exact False.elim (ha rfl) | rfl

private theorem ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  cases a with
  | bot => exact False.elim (ha rfl)
  | top => cases b <;> first | exact False.elim (hb rfl) | intro h; cases h
  | coe r =>
    cases b with
    | bot => exact False.elim (hb rfl)
    | top => intro h; cases h
    | coe s => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _

private theorem erealIndicator_nonneg {X : Type*} (Ω : Set X) (x : X) :
    (0 : EReal) ≤ Optimization.erealIndicator Ω x := by
  by_cases hx : x ∈ Ω
  · rw [Optimization.erealIndicator_of_mem hx]
  · rw [Optimization.erealIndicator_of_notMem hx]; exact le_top

private theorem ereal_le_add_erealIndicator {a b : EReal} {X : Type*} {Ω : Set X} {x : X}
    (hb : b ≠ ⊥) (h : x ∈ Ω → a ≤ b) : a ≤ b + Optimization.erealIndicator Ω x := by
  by_cases hx : x ∈ Ω
  · rw [Optimization.erealIndicator_of_mem hx, add_zero]; exact h hx
  · rw [Optimization.erealIndicator_of_notMem hx, ereal_add_top_of_ne_bot hb]; exact le_top

private theorem ereal_le_add_sum_erealIndicator {a b : EReal} {p : ℕ} {X : Fin p → Type*}
    {Ω : ∀ j, Set (X j)} {x : ∀ j, X j} (hb : b ≠ ⊥) (h : (∀ j, x j ∈ Ω j) → a ≤ b) :
    a ≤ b + ∑ j : Fin p, Optimization.erealIndicator (Ω j) (x j) := by
  by_cases hx : ∀ j, x j ∈ Ω j
  · rw [Finset.sum_eq_zero fun j _ ↦ Optimization.erealIndicator_of_mem (hx j), add_zero]
    exact h hx
  · push Not at hx; obtain ⟨j₀, hj₀⟩ := hx
    have htop : (∑ j : Fin p, Optimization.erealIndicator (Ω j) (x j)) = ⊤ := eq_top_iff.mpr <|
      (Optimization.erealIndicator_of_notMem hj₀).symm.le.trans
        (Finset.single_le_sum (fun j _ ↦ erealIndicator_nonneg _ _) (Finset.mem_univ j₀))
    rw [htop, ereal_add_top_of_ne_bot hb]; exact le_top

/-! ### 1. Splitting Reformulation, KKT Certification, Sign Analysis, and Mild SDP Assumption -/

/-- `polySdpFeasibleSet` is an instance of `generalSdpFeasibleSet`. -/
theorem polySdpFeasibleSet_eq_generalSdpFeasibleSet {n τ m l : ℕ} (𝒜 : Finset (HomogExp n τ))
    (he : leadExp n τ ∈ 𝒜) (Pcone : Set (Matrix.SymmFrobenius 𝒜)) (A : Matrix (Fin m) 𝒜 ℝ)
    (Q : Fin l → Matrix.SymmFrobenius 𝒜) :
    let Qmap : Matrix.SymmFrobenius 𝒜 →ₗ[ℝ] EuclideanSpace ℝ (Fin l) :=
      { toFun := fun X ↦ WithLp.toLp 2 fun i ↦ inner ℝ (Q i) X
        map_add' := fun X Y ↦ by ext i; simp [inner_add_right]
        map_smul' := fun c X ↦ by ext i; simp [real_inner_smul_right] }
    let Pset : Set (Matrix.SymmFrobenius 𝒜) :=
      Pcone ∩ (consistencySubspace 𝒜 : Set _) ∩ {X | inner ℝ (normMatrix 𝒜 he) X = 1}
    polySdpFeasibleSet 𝒜 he Pcone A Q = generalSdpFeasibleSet A Qmap 0 Pset := by
  intro Qmap Pset; ext X
  simp only [mem_polySdpFeasibleSet_iff, mem_generalSdpFeasibleSet_iff, mem_facialSubspace_iff,
    Pset, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq]
  have hQ : Qmap X = 0 ↔ ∀ i, inner ℝ (Q i) X = 0 :=
    ⟨fun h i ↦ by simpa [Qmap] using congrFun (congrArg WithLp.ofLp h) i,
     fun h ↦ by ext i; simp [Qmap, h i]⟩
  rw [hQ]; tauto

/-- Extended-real objective `(X, Y) ↦ ⟪C, X⟫ + δ_{F ∩ S_+^ι}(X) + δ_P(Y)` of the split SDP. -/
noncomputable def splitSdpObj {m ι : Type*} [Fintype ι] (C : Matrix.SymmFrobenius ι)
    (A : Matrix m ι ℝ) (P : Set (Matrix.SymmFrobenius ι))
    (p : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι) : EReal :=
  (inner ℝ C p.1 : EReal) +
    Optimization.erealIndicator ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
      p.1 + Optimization.erealIndicator P p.2
/-- Unapplied definitional formula for `splitSdpObj`. -/
theorem splitSdpObj_def {m ι : Type*} [Fintype ι] (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (P : Set (Matrix.SymmFrobenius ι)) :
    splitSdpObj C A P = fun p ↦ (inner ℝ C p.1 : EReal) +
      Optimization.erealIndicator ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
        p.1 + Optimization.erealIndicator P p.2 := by ext p; dsimp [splitSdpObj]
/-- Pointwise evaluation formula for `splitSdpObj`. -/
@[simp] theorem splitSdpObj_apply {m ι : Type*} [Fintype ι] (C : Matrix.SymmFrobenius ι)
    (A : Matrix m ι ℝ) (P : Set (Matrix.SymmFrobenius ι))
    (p : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι) :
    splitSdpObj C A P p = (inner ℝ C p.1 : EReal) +
      Optimization.erealIndicator ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
        p.1 + Optimization.erealIndicator P p.2 := by dsimp [splitSdpObj]

/-- Linear equality constraint set `{(X, Y) | X - Y = 0 ∧ Q X = b}` of the split SDP. -/
def splitSdpConstraintSet {ι d : Type*} (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) : Set (Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι) :=
  {p | p.1 - p.2 = 0 ∧ Q p.1 = b}
/-- Definitional formula for `splitSdpConstraintSet`. -/
theorem splitSdpConstraintSet_def {ι d : Type*}
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d) :
    splitSdpConstraintSet Q b = {p | p.1 - p.2 = 0 ∧ Q p.1 = b} := by
  dsimp [splitSdpConstraintSet]
/-- Membership characterization for `splitSdpConstraintSet`. -/
@[simp] theorem mem_splitSdpConstraintSet_iff {ι d : Type*}
    {Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d} {b : EuclideanSpace ℝ d}
    {p : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι} :
    p ∈ splitSdpConstraintSet Q b ↔ p.1 - p.2 = 0 ∧ Q p.1 = b := Iff.rfl

/-- Exact optimal-value equivalence between the split indicator problem and `generalSdpOptVal`. -/
theorem sInf_splitSdpObj_eq_generalSdpOptVal {m ι d : Type*} [Fintype ι]
    (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι)) :
    sInf (splitSdpObj C A P ''
        {p : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι | p.1 - p.2 = 0 ∧ Q p.1 = b}) =
      generalSdpOptVal C A Q b P := by
  rw [generalSdpOptVal_def, infObjVal_def]
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨hQ, hF, hP, hPsd⟩ := mem_generalSdpFeasibleSet_iff.mp hX
    have hFP : X ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _) := ⟨hF, hPsd⟩
    have hmem : (X, X) ∈ {p : _ × _ | p.1 - p.2 = 0 ∧ Q p.1 = b} := ⟨sub_self X, hQ⟩
    calc sInf (splitSdpObj C A P '' _)
        _ ≤ splitSdpObj C A P (X, X) := sInf_le (Set.mem_image_of_mem _ hmem)
        _ = (inner ℝ C X : EReal) := by
          rw [splitSdpObj_apply]; dsimp only
          rw [Optimization.erealIndicator_of_mem hFP, Optimization.erealIndicator_of_mem hP,
            add_zero, add_zero]
  · rintro _ ⟨⟨X, Y⟩, ⟨hXY, hQ⟩, rfl⟩
    obtain rfl : X = Y := sub_eq_zero.mp hXY
    rw [splitSdpObj_apply]; dsimp only
    refine ereal_le_add_erealIndicator
      (ereal_add_ne_bot (EReal.coe_ne_bot _) (Optimization.erealIndicator_ne_bot _ _)) fun hP ↦ ?_
    refine ereal_le_add_erealIndicator (EReal.coe_ne_bot _) fun hFP ↦ ?_
    exact sInf_le ⟨X, mem_generalSdpFeasibleSet_iff.mpr ⟨hQ, hFP.1, hP, hFP.2⟩, rfl⟩

section GeneralSdpKKT
variable {m ι d : Type*} [Fintype m] [Fintype ι] [Fintype d]

/-- Karush--Kuhn--Tucker optimality conditions for the split polyhedral-SDP problem, with the
consistent normal-cone inclusion `-W ∈ Optimization.normalCone P Y`. -/
def IsGeneralSdpKKT (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι)) (X Y : Matrix.SymmFrobenius ι) (U : Matrix m ι ℝ)
    (W : Matrix.SymmFrobenius ι) (y : EuclideanSpace ℝ d) (S : Matrix.SymmFrobenius ι) : Prop :=
  X - Y = 0 ∧ X ∈ facialSubspace A ∧ Q X = b ∧
    C.toMatrix - W.toMatrix - Aᵀ * U - Uᵀ * A - (LinearMap.adjoint Q y).toMatrix = S.toMatrix ∧
    inner ℝ X S = 0 ∧ X ∈ ProperCone.psdCone ι ∧ S ∈ ProperCone.psdCone ι ∧
    -W ∈ Optimization.normalCone P Y ∧ Y ∈ P
/-- Definitional formula for `IsGeneralSdpKKT`. -/
theorem isGeneralSdpKKT_def (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι)) (X Y : Matrix.SymmFrobenius ι) (U : Matrix m ι ℝ)
    (W : Matrix.SymmFrobenius ι) (y : EuclideanSpace ℝ d) (S : Matrix.SymmFrobenius ι) :
    IsGeneralSdpKKT C A Q b P X Y U W y S =
      (X - Y = 0 ∧ X ∈ facialSubspace A ∧ Q X = b ∧
        C.toMatrix - W.toMatrix - Aᵀ * U - Uᵀ * A - (LinearMap.adjoint Q y).toMatrix =
          S.toMatrix ∧ inner ℝ X S = 0 ∧ X ∈ ProperCone.psdCone ι ∧ S ∈ ProperCone.psdCone ι ∧
        -W ∈ Optimization.normalCone P Y ∧ Y ∈ P) := by dsimp [IsGeneralSdpKKT]
/-- Unfolding equivalence for `IsGeneralSdpKKT`. -/
@[simp] theorem isGeneralSdpKKT_iff {C : Matrix.SymmFrobenius ι} {A : Matrix m ι ℝ}
    {Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d} {b : EuclideanSpace ℝ d}
    {P : Set (Matrix.SymmFrobenius ι)} {X Y : Matrix.SymmFrobenius ι} {U : Matrix m ι ℝ}
    {W : Matrix.SymmFrobenius ι} {y : EuclideanSpace ℝ d} {S : Matrix.SymmFrobenius ι} :
    IsGeneralSdpKKT C A Q b P X Y U W y S ↔
      X - Y = 0 ∧ X ∈ facialSubspace A ∧ Q X = b ∧
        C.toMatrix - W.toMatrix - Aᵀ * U - Uᵀ * A - (LinearMap.adjoint Q y).toMatrix =
          S.toMatrix ∧ inner ℝ X S = 0 ∧ X ∈ ProperCone.psdCone ι ∧ S ∈ ProperCone.psdCone ι ∧
        -W ∈ Optimization.normalCone P Y ∧ Y ∈ P := Iff.rfl

/-- Global optimality certification via `IsGeneralSdpKKT`: any primal-dual tuple satisfying
`IsGeneralSdpKKT` certifies feasibility, global optimality, and optimal-value attainment. -/
theorem isMinOn_of_isGeneralSdpKKT {C : Matrix.SymmFrobenius ι} {A : Matrix m ι ℝ}
    {Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d} {b : EuclideanSpace ℝ d}
    {P : Set (Matrix.SymmFrobenius ι)} {XStar YStar : Matrix.SymmFrobenius ι} {U : Matrix m ι ℝ}
    {W : Matrix.SymmFrobenius ι} {y : EuclideanSpace ℝ d} {S : Matrix.SymmFrobenius ι}
    (hkkt : IsGeneralSdpKKT C A Q b P XStar YStar U W y S) :
    XStar ∈ generalSdpFeasibleSet A Q b P ∧
      IsMinOn (fun X ↦ inner ℝ C X) (generalSdpFeasibleSet A Q b P) XStar ∧
      generalSdpOptVal C A Q b P = (inner ℝ C XStar : EReal) := by
  obtain ⟨hXY, hXF, hQX, hstat, hcompl, hXPsd, hSPsd, hWnorm, hYP⟩ :=
    isGeneralSdpKKT_iff.mp hkkt
  have hEq : XStar = YStar := sub_eq_zero.mp hXY
  have hFeas : XStar ∈ generalSdpFeasibleSet A Q b P :=
    mem_generalSdpFeasibleSet_iff.mpr ⟨hQX, hXF, hEq.symm ▸ hYP, hXPsd⟩
  have hMin : IsMinOn (fun X ↦ inner ℝ C X) (generalSdpFeasibleSet A Q b P) XStar := fun X hX ↦ by
    obtain ⟨hQ_X, hF_X, hP_X, hPsd_X⟩ := mem_generalSdpFeasibleSet_iff.mp hX
    let Δ : Matrix.SymmFrobenius ι := X - XStar
    have hΔF : Δ ∈ facialSubspace A := (facialSubspace A).sub_mem hF_X hXF
    have hC_eq : C.toMatrix = S.toMatrix + W.toMatrix + Aᵀ * U + Uᵀ * A +
        (LinearMap.adjoint Q y).toMatrix := by
      ext i j; have hij := congrFun (congrFun hstat i) j
      simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢; linarith
    have htr_AtU : ((Aᵀ * U) * Δ.toMatrix).trace = 0 := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
        mul_transpose_eq_zero_of_mem_facialSubspace hΔF, Matrix.mul_zero, Matrix.trace_zero]
    have htr_UtA : ((Uᵀ * A) * Δ.toMatrix).trace = 0 := by
      rw [Matrix.mul_assoc, mem_facialSubspace_iff.mp hΔF, Matrix.mul_zero, Matrix.trace_zero]
    have hQ_inner : inner ℝ (LinearMap.adjoint Q y) Δ = 0 := by
      rw [LinearMap.adjoint_inner_left, map_sub, hQ_X, hQX, sub_self, inner_zero_right]
    have hW_nonneg : 0 ≤ inner ℝ W Δ := by
      have hnc := (Optimization.mem_normalCone_iff.mp hWnorm).2 X hP_X
      rwa [← hEq, inner_neg_left, Right.neg_nonpos_iff] at hnc
    have hS_nonneg : 0 ≤ inner ℝ S Δ := by
      change 0 ≤ inner ℝ S (X - XStar)
      rw [inner_sub_right, real_inner_comm XStar S, hcompl, sub_zero]
      exact ProperCone.inner_nonneg_of_mem_psdCone hSPsd hPsd_X
    have hC_Δ : inner ℝ C Δ = inner ℝ S Δ + inner ℝ W Δ + inner ℝ (LinearMap.adjoint Q y) Δ := by
      simp only [Matrix.SymmFrobenius.inner_eq_trace_mul, hC_eq, Matrix.add_mul, Matrix.trace_add,
        htr_AtU, htr_UtA, add_zero]
    have hdiff : 0 ≤ inner ℝ C (X - XStar) := by
      change 0 ≤ inner ℝ C Δ; rw [hC_Δ, hQ_inner, add_zero]; exact add_nonneg hS_nonneg hW_nonneg
    rw [inner_sub_right] at hdiff; change inner ℝ C XStar ≤ inner ℝ C X; linarith
  have hOpt : generalSdpOptVal C A Q b P = (inner ℝ C XStar : EReal) := by
    rw [generalSdpOptVal_def, infObjVal_def]
    refine le_antisymm (sInf_le ⟨XStar, hFeas, rfl⟩) ?_
    rw [← infObjVal_def]
    exact le_infObjVal_iff.mpr fun X hX ↦ EReal.coe_le_coe_iff.mpr (hMin hX)
  exact ⟨hFeas, hMin, hOpt⟩

/-- Literal KKT predicate reproducing the printed condition `W ∈ Optimization.normalCone P Y`
instead of `-W ∈ Optimization.normalCone P Y`. -/
def IsLiteralGeneralSdpKKT (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι)) (X Y : Matrix.SymmFrobenius ι) (U : Matrix m ι ℝ)
    (W : Matrix.SymmFrobenius ι) (y : EuclideanSpace ℝ d) (S : Matrix.SymmFrobenius ι) : Prop :=
  X - Y = 0 ∧ X ∈ facialSubspace A ∧ Q X = b ∧
    C.toMatrix - W.toMatrix - Aᵀ * U - Uᵀ * A - (LinearMap.adjoint Q y).toMatrix = S.toMatrix ∧
    inner ℝ X S = 0 ∧ X ∈ ProperCone.psdCone ι ∧ S ∈ ProperCone.psdCone ι ∧
    W ∈ Optimization.normalCone P Y ∧ Y ∈ P
/-- Definitional formula for `IsLiteralGeneralSdpKKT`. -/
theorem isLiteralGeneralSdpKKT_def (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι)) (X Y : Matrix.SymmFrobenius ι) (U : Matrix m ι ℝ)
    (W : Matrix.SymmFrobenius ι) (y : EuclideanSpace ℝ d) (S : Matrix.SymmFrobenius ι) :
    IsLiteralGeneralSdpKKT C A Q b P X Y U W y S =
      (X - Y = 0 ∧ X ∈ facialSubspace A ∧ Q X = b ∧
        C.toMatrix - W.toMatrix - Aᵀ * U - Uᵀ * A - (LinearMap.adjoint Q y).toMatrix =
          S.toMatrix ∧ inner ℝ X S = 0 ∧ X ∈ ProperCone.psdCone ι ∧ S ∈ ProperCone.psdCone ι ∧
        W ∈ Optimization.normalCone P Y ∧ Y ∈ P) := by dsimp [IsLiteralGeneralSdpKKT]
/-- Unfolding equivalence for `IsLiteralGeneralSdpKKT`. -/
@[simp] theorem isLiteralGeneralSdpKKT_iff {C : Matrix.SymmFrobenius ι} {A : Matrix m ι ℝ}
    {Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d} {b : EuclideanSpace ℝ d}
    {P : Set (Matrix.SymmFrobenius ι)} {X Y : Matrix.SymmFrobenius ι} {U : Matrix m ι ℝ}
    {W : Matrix.SymmFrobenius ι} {y : EuclideanSpace ℝ d} {S : Matrix.SymmFrobenius ι} :
    IsLiteralGeneralSdpKKT C A Q b P X Y U W y S ↔
      X - Y = 0 ∧ X ∈ facialSubspace A ∧ Q X = b ∧
        C.toMatrix - W.toMatrix - Aᵀ * U - Uᵀ * A - (LinearMap.adjoint Q y).toMatrix =
          S.toMatrix ∧ inner ℝ X S = 0 ∧ X ∈ ProperCone.psdCone ι ∧ S ∈ ProperCone.psdCone ι ∧
        W ∈ Optimization.normalCone P Y ∧ Y ∈ P := Iff.rfl

/-- Standing mild regularity assumption on `(SDP)`: existence of an optimal solution satisfying
`IsGeneralSdpKKT` together with lower boundedness of the objective on the feasible set. -/
def MildSdpAssumption (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι)) : Prop :=
  (∃ (XStar YStar : Matrix.SymmFrobenius ι) (U : Matrix m ι ℝ) (W : Matrix.SymmFrobenius ι)
      (y : EuclideanSpace ℝ d) (S : Matrix.SymmFrobenius ι),
    XStar ∈ generalSdpFeasibleSet A Q b P ∧
      IsMinOn (fun X ↦ inner ℝ C X) (generalSdpFeasibleSet A Q b P) XStar ∧
      IsGeneralSdpKKT C A Q b P XStar YStar U W y S) ∧
    BddBelow ((fun X ↦ inner ℝ C X) '' generalSdpFeasibleSet A Q b P)
/-- Definitional formula for `MildSdpAssumption`. -/
theorem mildSdpAssumption_def (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι)) :
    MildSdpAssumption C A Q b P =
      ((∃ (XStar YStar : Matrix.SymmFrobenius ι) (U : Matrix m ι ℝ) (W : Matrix.SymmFrobenius ι)
          (y : EuclideanSpace ℝ d) (S : Matrix.SymmFrobenius ι),
        XStar ∈ generalSdpFeasibleSet A Q b P ∧
          IsMinOn (fun X ↦ inner ℝ C X) (generalSdpFeasibleSet A Q b P) XStar ∧
          IsGeneralSdpKKT C A Q b P XStar YStar U W y S) ∧
        BddBelow ((fun X ↦ inner ℝ C X) '' generalSdpFeasibleSet A Q b P)) := by
  dsimp [MildSdpAssumption]
/-- Unfolding equivalence for `MildSdpAssumption`. -/
@[simp] theorem mildSdpAssumption_iff {C : Matrix.SymmFrobenius ι} {A : Matrix m ι ℝ}
    {Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d} {b : EuclideanSpace ℝ d}
    {P : Set (Matrix.SymmFrobenius ι)} :
    MildSdpAssumption C A Q b P ↔
      (∃ (XStar YStar : Matrix.SymmFrobenius ι) (U : Matrix m ι ℝ) (W : Matrix.SymmFrobenius ι)
          (y : EuclideanSpace ℝ d) (S : Matrix.SymmFrobenius ι),
        XStar ∈ generalSdpFeasibleSet A Q b P ∧
          IsMinOn (fun X ↦ inner ℝ C X) (generalSdpFeasibleSet A Q b P) XStar ∧
          IsGeneralSdpKKT C A Q b P XStar YStar U W y S) ∧
        BddBelow ((fun X ↦ inner ℝ C X) '' generalSdpFeasibleSet A Q b P) := Iff.rfl

/-- `MildSdpAssumption` is equivalent to solvability of `IsGeneralSdpKKT`. -/
theorem mildSdpAssumption_iff_exists_kkt (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι)) :
    MildSdpAssumption C A Q b P ↔
      ∃ (XStar YStar : Matrix.SymmFrobenius ι) (U : Matrix m ι ℝ) (W : Matrix.SymmFrobenius ι)
        (y : EuclideanSpace ℝ d) (S : Matrix.SymmFrobenius ι),
        IsGeneralSdpKKT C A Q b P XStar YStar U W y S := by
  refine ⟨fun ⟨⟨XStar, YStar, U, W, y, S, _, _, hkkt⟩, _⟩ ↦
    ⟨XStar, YStar, U, W, y, S, hkkt⟩, ?_⟩
  rintro ⟨XStar, YStar, U, W, y, S, hkkt⟩
  obtain ⟨hFeas, hMin, _⟩ := isMinOn_of_isGeneralSdpKKT hkkt
  exact ⟨⟨XStar, YStar, U, W, y, S, hFeas, hMin, hkkt⟩,
    ⟨inner ℝ C XStar, by rintro _ ⟨X, hX, rfl⟩; exact hMin hX⟩⟩

end GeneralSdpKKT

/-- Automatic normal-cone feasibility of the ALM multiplier update for `0 < σ` and nonempty
closed convex `P`. -/
theorem alm_update_mem_normalCone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : Set H} (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    {σ : ℝ} (hσ : 0 < σ) (XNext WCurr : H) :
    let YNext := Optimization.metricProj P (XNext - σ⁻¹ • WCurr)
    let WNext := WCurr - σ • (XNext - YNext)
    YNext ∈ P ∧ -WNext ∈ Optimization.normalCone P YNext := by
  intro YNext WNext
  have hY_mem : YNext ∈ P := Optimization.metricProj_mem hne hclosed hconv (XNext - σ⁻¹ • WCurr)
  refine ⟨hY_mem, Optimization.mem_normalCone_iff.mpr ⟨hY_mem, fun Y hY ↦ ?_⟩⟩
  have hnegW : -WNext = σ • ((XNext - σ⁻¹ • WCurr) - YNext) := by
    calc -WNext = σ • XNext - WCurr - σ • YNext := by dsimp [WNext]; rw [smul_sub]; abel
      _ = σ • XNext - σ • (σ⁻¹ • WCurr) - σ • YNext := by rw [smul_inv_smul₀ (ne_of_gt hσ)]
      _ = σ • ((XNext - σ⁻¹ • WCurr) - YNext) := by rw [← smul_sub, ← smul_sub]
  rw [hnegW, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hσ.le
    (Optimization.inner_sub_metricProj_le_zero hne hclosed hconv (XNext - σ⁻¹ • WCurr) hY)

/-- Full-row-rank facial constraint matrix `A = [1, 0]` on `Fin 2`. -/
def kktSignCounterexampleA : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0
/-- Definitional formula for `kktSignCounterexampleA`. -/
theorem kktSignCounterexampleA_def :
    kktSignCounterexampleA =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0 := by
  dsimp [kktSignCounterexampleA]

/-- Cost matrix `C = I_2` on `Matrix.SymmFrobenius (Fin 2)` for the KKT sign counterexample. -/
noncomputable def kktSignCounterexampleC : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm 1 (by ext i j; simp [Matrix.one_apply, eq_comm])
/-- Underlying matrix of `kktSignCounterexampleC` is `1`. -/
@[simp] theorem toMatrix_kktSignCounterexampleC : kktSignCounterexampleC.toMatrix = 1 :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

/-- Polyhedral slab `{Y | 1 ≤ Y_{1,1} ≤ 2}` in `Matrix.SymmFrobenius (Fin 2)`. -/
def kktSignCounterexampleP : Set (Matrix.SymmFrobenius (Fin 2)) :=
  {Y | 1 ≤ Y.toMatrix 1 1 ∧ Y.toMatrix 1 1 ≤ 2}
/-- Definitional formula for `kktSignCounterexampleP`. -/
theorem kktSignCounterexampleP_def :
    kktSignCounterexampleP = {Y | 1 ≤ Y.toMatrix 1 1 ∧ Y.toMatrix 1 1 ≤ 2} := by
  dsimp [kktSignCounterexampleP]
/-- Membership characterization for `kktSignCounterexampleP`. -/
@[simp] theorem mem_kktSignCounterexampleP_iff {Y : Matrix.SymmFrobenius (Fin 2)} :
    Y ∈ kktSignCounterexampleP ↔ 1 ≤ Y.toMatrix 1 1 ∧ Y.toMatrix 1 1 ≤ 2 := Iff.rfl

private theorem mem_facialSubspace_kktSignCounterexampleA_iff {X : Matrix.SymmFrobenius (Fin 2)} :
    X ∈ facialSubspace kktSignCounterexampleA ↔
      X.toMatrix 0 0 = 0 ∧ X.toMatrix 0 1 = 0 ∧ X.toMatrix 1 0 = 0 := by
  rw [mem_facialSubspace_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h00, h01, _⟩ ↦ ?_⟩
  · have h0 : (kktSignCounterexampleA * X.toMatrix) 0 0 = 0 := by rw [h]; rfl
    have h1 : (kktSignCounterexampleA * X.toMatrix) 0 1 = 0 := by rw [h]; rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
    simp only [kktSignCounterexampleA, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_mul,
      one_ne_zero, zero_mul, add_zero] at h0 h1
    exact ⟨h0, h1, (X.toMatrix_apply_comm 1 0).trans h1⟩
  · ext i j; fin_cases i; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [kktSignCounterexampleA, h00, h01]

/-- Genuine-carrier counterexample to the literal normal-cone sign `W ∈ N_P(Y)` on `Fin 2`
under all standing assumptions (`HasFullRowRank`, nonempty closed convex polyhedral `P`, and
`MildSdpAssumption`). -/
theorem literal_kkt_sign_counterexample :
    let C := kktSignCounterexampleC
    let A := kktSignCounterexampleA
    let Q : Matrix.SymmFrobenius (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0) := 0
    let b : EuclideanSpace ℝ (Fin 0) := 0
    let P := kktSignCounterexampleP
    let XStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let XMax : Matrix.SymmFrobenius (Fin 2) := (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1
    HasFullRowRank A ∧ P.Nonempty ∧ IsClosed P ∧ Convex ℝ P ∧ MildSdpAssumption C A Q b P ∧
      (XMax ∈ generalSdpFeasibleSet A Q b P ∧
        (∃ U W y S, IsLiteralGeneralSdpKKT C A Q b P XMax XMax U W y S) ∧
        inner ℝ C XStar = 1 ∧ inner ℝ C XMax = 2 ∧
        ¬ IsMinOn (fun X ↦ inner ℝ C X) (generalSdpFeasibleSet A Q b P) XMax) ∧
      (XStar ∈ generalSdpFeasibleSet A Q b P ∧
        (∀ X ∈ generalSdpFeasibleSet A Q b P,
          inner ℝ C XStar ≤ inner ℝ C X ∧ (inner ℝ C X ≤ inner ℝ C XStar → X = XStar)) ∧
        (∃ U W y S, IsGeneralSdpKKT C A Q b P XStar XStar U W y S) ∧
        ¬ ∃ U W y S, IsLiteralGeneralSdpKKT C A Q b P XStar XStar U W y S) := by
  intro C A Q b P XStar XMax
  have hFull : HasFullRowRank A := hasFullRowRank_iff.mpr fun v ↦
    ⟨fun j ↦ if j = 0 then v 0 else 0, by
      ext i; fin_cases i; change (A *ᵥ fun j ↦ if j = 0 then v 0 else 0) 0 = v 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [A, kktSignCounterexampleA]⟩
  have hXStar_P : XStar ∈ P := by
    simp [P, XStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left]
  have hXMax_P : XMax ∈ P := by
    simp [P, XMax, Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left]
  have hClosed : IsClosed P :=
    (isClosed_le continuous_const (Matrix.SymmFrobenius.continuous_toMatrix_apply 1 1)).inter
      (isClosed_le (Matrix.SymmFrobenius.continuous_toMatrix_apply 1 1) continuous_const)
  have hConv : Convex ℝ P := fun Y₁ hY₁ Y₂ hY₂ a₁ a₂ ha₁ ha₂ hab ↦ by
    obtain ⟨h1L, h1U⟩ := mem_kktSignCounterexampleP_iff.mp hY₁
    obtain ⟨h2L, h2U⟩ := mem_kktSignCounterexampleP_iff.mp hY₂
    rw [mem_kktSignCounterexampleP_iff]
    simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  have hXStar_F : XStar ∈ facialSubspace A := by
    rw [mem_facialSubspace_kktSignCounterexampleA_iff]
    simp [XStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hXMax_F : XMax ∈ facialSubspace A := (facialSubspace A).smul_mem 2 hXStar_F
  have hXStar_Psd : XStar ∈ ProperCone.psdCone (Fin 2) := ProperCone.symmSingle_self_mem_psdCone 1
  have hXMax_Psd : XMax ∈ ProperCone.psdCone (Fin 2) := ProperCone.mem_psdCone_iff.mpr <| by
    rw [map_smul]; exact (ProperCone.mem_psdCone_iff.mp hXStar_Psd).smul zero_le_two
  have hXStar_feas : XStar ∈ generalSdpFeasibleSet A Q b P :=
    mem_generalSdpFeasibleSet_iff.mpr ⟨rfl, hXStar_F, hXStar_P, hXStar_Psd⟩
  have hXMax_feas : XMax ∈ generalSdpFeasibleSet A Q b P :=
    mem_generalSdpFeasibleSet_iff.mpr ⟨rfl, hXMax_F, hXMax_P, hXMax_Psd⟩
  let S₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let W₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  have hS₀_Psd : S₀ ∈ ProperCone.psdCone (Fin 2) := ProperCone.symmSingle_self_mem_psdCone 0
  have hstat₀ : C.toMatrix - W₀.toMatrix - Aᵀ * (0 : Matrix (Fin 1) (Fin 2) ℝ) -
      (0 : Matrix (Fin 1) (Fin 2) ℝ)ᵀ * A - (LinearMap.adjoint Q 0).toMatrix = S₀.toMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, W₀, S₀, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hKKT_XStar : IsGeneralSdpKKT C A Q b P XStar XStar 0 W₀ 0 S₀ := by
    refine ⟨sub_self XStar, hXStar_F, rfl, hstat₀, ?_, hXStar_Psd, hS₀_Psd, ?_, hXStar_P⟩
    · rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
      simp [S₀, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [Optimization.mem_normalCone_iff]; refine ⟨hXStar_P, fun Z hZ ↦ ?_⟩
      rw [inner_neg_left, Matrix.SymmFrobenius.inner_symmSingle_self_left]
      have hZ1 := (mem_kktSignCounterexampleP_iff.mp hZ).1
      simp only [map_sub, Matrix.sub_apply, XStar,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left]; linarith
  have hLit_XMax : IsLiteralGeneralSdpKKT C A Q b P XMax XMax 0 W₀ 0 S₀ := by
    refine ⟨sub_self XMax, hXMax_F, rfl, hstat₀, ?_, hXMax_Psd, hS₀_Psd, ?_, hXMax_P⟩
    · dsimp [XMax]; rw [real_inner_smul_left, Matrix.SymmFrobenius.inner_symmSingle_self_left]
      simp [S₀, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [Optimization.mem_normalCone_iff]; refine ⟨hXMax_P, fun Z hZ ↦ ?_⟩
      rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
      have hZ2 := (mem_kktSignCounterexampleP_iff.mp hZ).2
      simp only [map_sub, Matrix.sub_apply, XMax, map_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left]; linarith
  have hMild : MildSdpAssumption C A Q b P :=
    (mildSdpAssumption_iff_exists_kkt C A Q b P).mpr ⟨XStar, XStar, 0, W₀, 0, S₀, hKKT_XStar⟩
  have hObj_facial : ∀ X ∈ facialSubspace A, inner ℝ C X = X.toMatrix 1 1 := fun X hXF ↦ by
    obtain ⟨h00, _, _⟩ := mem_facialSubspace_kktSignCounterexampleA_iff.mp hXF
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_kktSignCounterexampleC, Matrix.one_mul,
      Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, h00, zero_add]
  have hObj_XStar : inner ℝ C XStar = 1 := by
    rw [hObj_facial XStar hXStar_F]; exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left 1 1
  have hObj_XMax : inner ℝ C XMax = 2 := by
    rw [hObj_facial XMax hXMax_F]
    simp [XMax, Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left]
  have hNotMin_XMax : ¬ IsMinOn (fun X ↦ inner ℝ C X) (generalSdpFeasibleSet A Q b P) XMax :=
    fun hmin ↦ by have hle : inner ℝ C XMax ≤ inner ℝ C XStar := hmin hXStar_feas; linarith
  have hUnique : ∀ X ∈ generalSdpFeasibleSet A Q b P,
      inner ℝ C XStar ≤ inner ℝ C X ∧ (inner ℝ C X ≤ inner ℝ C XStar → X = XStar) := fun X hX ↦ by
    obtain ⟨_, hXF, hXP, _⟩ := mem_generalSdpFeasibleSet_iff.mp hX
    obtain ⟨h00, h01, h10⟩ := mem_facialSubspace_kktSignCounterexampleA_iff.mp hXF
    have hX11_ge : 1 ≤ X.toMatrix 1 1 := (mem_kktSignCounterexampleP_iff.mp hXP).1
    have hObjX : inner ℝ C X = X.toMatrix 1 1 := hObj_facial X hXF
    refine ⟨by linarith, fun hle ↦ Matrix.SymmFrobenius.ext fun i j ↦ ?_⟩
    have hX11_eq : X.toMatrix 1 1 = 1 := by linarith
    fin_cases i <;> fin_cases j <;>
      simp [XStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply, h00, h01, h10, hX11_eq]
  have hNoLit_XStar : ¬ ∃ U W y S, IsLiteralGeneralSdpKKT C A Q b P XStar XStar U W y S := by
    rintro ⟨U, W, y, S, _, _, _, hstat, hcompl, _, _, hWnc, _⟩
    have hQadj : LinearMap.adjoint Q y = 0 := by rw [Subsingleton.elim y 0, map_zero]
    have h11 := congrFun (congrFun hstat 1) 1
    have hAtU11 : (Aᵀ * U) 1 1 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_one]; simp [A, kktSignCounterexampleA]
    have hUtA11 : (Uᵀ * A) 1 1 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_one]; simp [A, kktSignCounterexampleA]
    have hS11 : S.toMatrix 1 1 = 0 :=
      (Matrix.SymmFrobenius.inner_symmSingle_self_left 1 S).symm.trans hcompl
    simp only [C, toMatrix_kktSignCounterexampleC, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
      hAtU11, hUtA11, hQadj, map_zero, Matrix.zero_apply, hS11, sub_zero] at h11
    have hnc := (Optimization.mem_normalCone_iff.mp hWnc).2 XMax hXMax_P
    have hdiff : XMax - XStar = Matrix.SymmFrobenius.symmSingle 1 1 := by
      dsimp [XMax, XStar]; rw [two_smul, add_sub_cancel_right]
    rw [hdiff, Matrix.SymmFrobenius.inner_symmSingle_self_right] at hnc; linarith
  exact ⟨hFull, ⟨XStar, hXStar_P⟩, hClosed, hConv, hMild,
    ⟨hXMax_feas, ⟨0, W₀, 0, S₀, hLit_XMax⟩, hObj_XStar, hObj_XMax, hNotMin_XMax⟩,
    ⟨hXStar_feas, hUnique, ⟨0, W₀, 0, S₀, hKKT_XStar⟩, hNoLit_XStar⟩⟩

/-- Satisfaction of `MildSdpAssumption` on the concrete `Fin 2` polyhedral-SDP instance. -/
theorem mildSdpAssumption_kktInstance :
    MildSdpAssumption kktSignCounterexampleC kktSignCounterexampleA
      (0 : Matrix.SymmFrobenius (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0)) 0
      kktSignCounterexampleP :=
  literal_kkt_sign_counterexample.2.2.2.2.1

/-! ### 2. Augmented Lagrangian Completed-Square Identity and Inner `Y`-Minimization -/

private theorem completed_square_term {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} (hσ : σ ≠ 0) (u v : E) :
    -inner ℝ v u + (σ / 2) * ‖u‖ ^ 2 =
      (σ / 2) * ‖u - σ⁻¹ • v‖ ^ 2 - (1 / (2 * σ)) * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u v, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp [hσ]; ring

/-- Completed-square representation of the augmented Lagrangian `almLagrange` for `σ ≠ 0`. -/
theorem almLagrange_eq_completed_square {ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) {σ : ℝ} (hσ : σ ≠ 0) (X Y : Matrix.SymmFrobenius ι)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι) :
    almLagrange C Q b σ X Y y W = inner ℝ C X + (σ / 2) * ‖Q X - b - σ⁻¹ • y‖ ^ 2 +
      (σ / 2) * ‖X - Y - σ⁻¹ • W‖ ^ 2 - (1 / (2 * σ)) * ‖y‖ ^ 2 - (1 / (2 * σ)) * ‖W‖ ^ 2 := by
  rw [almLagrange_def]
  linarith [completed_square_term hσ (Q X - b) y, completed_square_term hσ (X - Y) W]

private theorem norm_sub_metricProj_sq_le_and_eq_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : Set H} (hne : P.Nonempty)
    (hclosed : IsClosed P) (hconv : Convex ℝ P) (Z : H) {Y : H} (hY : Y ∈ P) :
    ‖Z - Optimization.metricProj P Z‖ ^ 2 ≤ ‖Z - Y‖ ^ 2 ∧
      (‖Z - Y‖ ^ 2 = ‖Z - Optimization.metricProj P Z‖ ^ 2 ↔
        Y = Optimization.metricProj P Z) := by
  let p := Optimization.metricProj P Z
  have hvi : inner ℝ (Z - p) (p - Y) ≥ 0 := by
    have h0 := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv Z hY
    rw [show p - Y = -(Y - p) by abel, inner_neg_right]; linarith
  have hexp : ‖Z - Y‖ ^ 2 = ‖Z - p‖ ^ 2 + 2 * inner ℝ (Z - p) (p - Y) + ‖p - Y‖ ^ 2 := by
    rw [show Z - Y = (Z - p) + (p - Y) by abel, norm_add_sq_real]
  have hnn : 0 ≤ ‖p - Y‖ ^ 2 := sq_nonneg _
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hEq ↦ by rw [hEq]⟩⟩
  have hp0 : ‖p - Y‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp0))).symm

private theorem isMinOn_prod_iff_of_inner_min {α β : Type*} {Ω : Set α} {S : Set β}
    {L : α → β → ℝ} {φ : α → ℝ} {yOpt : α → β} {c : ℝ} (hy_mem : ∀ x, yOpt x ∈ S)
    (hpt : ∀ x, ∀ y ∈ S, φ x - c ≤ L x y ∧ (L x y = φ x - c ↔ y = yOpt x)) (xTil : α) (yTil : β) :
    ((xTil, yTil) ∈ Ω ×ˢ S ∧ IsMinOn (fun p : α × β ↦ L p.1 p.2) (Ω ×ˢ S) (xTil, yTil)) ↔
      (xTil ∈ Ω ∧ IsMinOn φ Ω xTil ∧ yTil = yOpt xTil) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hx_mem, hy_mem_til⟩, hmin⟩
    have hle₀ : L xTil yTil ≤ L xTil (yOpt xTil) := @hmin (xTil, yOpt xTil) ⟨hx_mem, hy_mem xTil⟩
    have heq₀ := (hpt xTil (yOpt xTil) (hy_mem xTil)).2.mpr rfl
    have hge_til := (hpt xTil yTil hy_mem_til).1
    have hy_eq : yTil = yOpt xTil := (hpt xTil yTil hy_mem_til).2.mp (by linarith)
    refine ⟨hx_mem, fun x hx ↦ ?_, hy_eq⟩
    have hcmp : L xTil yTil ≤ L x (yOpt x) := @hmin (x, yOpt x) ⟨hx, hy_mem x⟩
    have heq_x := (hpt x (yOpt x) (hy_mem x)).2.mpr rfl
    have heq_til := (hpt xTil yTil hy_mem_til).2.mpr hy_eq
    change φ xTil ≤ φ x; linarith
  · rintro ⟨hx_mem, hmin_x, rfl⟩
    refine ⟨⟨hx_mem, hy_mem xTil⟩, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
    have heq_til := (hpt xTil (yOpt xTil) (hy_mem xTil)).2.mpr rfl
    have hle_x : φ xTil ≤ φ x := hmin_x hx
    have hle_xy := (hpt x y hy).1
    change L xTil (yOpt xTil) ≤ L x y; linarith

/-- Exact inner `Y`-minimization reduction from `almLagrange` to `almSubObj`. -/
theorem almLagrange_min_Y_eq_almSubObj {m ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    {P : Set (Matrix.SymmFrobenius ι)} {σ : ℝ} (hσ : 0 < σ)
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι) :
    let Ω := (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)
    (∀ X : Matrix.SymmFrobenius ι, ∀ Y ∈ P,
      almSubObj C Q b P σ y W X - (1 / (2 * σ)) * ‖y‖ ^ 2 - (1 / (2 * σ)) * ‖W‖ ^ 2 ≤
        almLagrange C Q b σ X Y y W ∧
      (almLagrange C Q b σ X Y y W =
          almSubObj C Q b P σ y W X - (1 / (2 * σ)) * ‖y‖ ^ 2 - (1 / (2 * σ)) * ‖W‖ ^ 2 ↔
        Y = Optimization.metricProj P (X - σ⁻¹ • W))) ∧
    (∀ XTil YTil : Matrix.SymmFrobenius ι,
      ((XTil, YTil) ∈ Ω ×ˢ P ∧
        IsMinOn (fun p : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι ↦
          almLagrange C Q b σ p.1 p.2 y W) (Ω ×ˢ P) (XTil, YTil)) ↔
      (XTil ∈ Ω ∧ IsMinOn (almSubObj C Q b P σ y W) Ω XTil ∧
        YTil = Optimization.metricProj P (XTil - σ⁻¹ • W))) := by
  intro Ω
  have hpoint (X Y : Matrix.SymmFrobenius ι) (hY : Y ∈ P) :
      almSubObj C Q b P σ y W X - (1 / (2 * σ)) * ‖y‖ ^ 2 - (1 / (2 * σ)) * ‖W‖ ^ 2 ≤
        almLagrange C Q b σ X Y y W ∧
      (almLagrange C Q b σ X Y y W =
          almSubObj C Q b P σ y W X - (1 / (2 * σ)) * ‖y‖ ^ 2 - (1 / (2 * σ)) * ‖W‖ ^ 2 ↔
        Y = Optimization.metricProj P (X - σ⁻¹ • W)) := by
    obtain ⟨hle_sq, heq_iff⟩ :=
      norm_sub_metricProj_sq_le_and_eq_iff hne hclosed hconv (X - σ⁻¹ • W) hY
    rw [almLagrange_eq_completed_square C Q b (ne_of_gt hσ), almSubObj_def,
      norm_sub_rev (σ⁻¹ • y) (Q X - b), show X - Y - σ⁻¹ • W = (X - σ⁻¹ • W) - Y by abel]
    have hσ2 : 0 < σ / 2 := half_pos hσ
    refine ⟨by nlinarith, ?_⟩; rw [← heq_iff]; constructor <;> intro h <;> nlinarith
  exact ⟨hpoint, fun XTil YTil ↦ isMinOn_prod_iff_of_inner_min
    (c := (1 / (2 * σ)) * ‖y‖ ^ 2 + (1 / (2 * σ)) * ‖W‖ ^ 2)
    (fun X ↦ Optimization.metricProj_mem hne hclosed hconv (X - σ⁻¹ • W))
    (fun X Y hY ↦ by rw [sub_add_eq_sub_sub]; exact hpoint X Y hY) XTil YTil⟩

/-! ### 3. Low-Rank Burer--Monteiro Phase Equivalence -/

/-- Three-way facial constraint reduction for factorized matrices `X = bmOuter R`. -/
theorem bmOuter_facial_reduction_tfae {m ι r : Type*} [Fintype ι] [Fintype r]
    (A : Matrix m ι ℝ) (R : Matrix ι r ℝ) :
    List.TFAE [bmOuter R ∈ facialSubspace A, A * (R * Rᵀ) = 0, A * R = 0] := by
  tfae_have 1 ↔ 2 := by rw [mem_facialSubspace_iff, toMatrix_bmOuter]
  tfae_have 1 ↔ 3 := bmOuter_mem_facialSubspace_iff A R
  tfae_finish

/-- Equivalence of the low-rank non-increasing condition between `bmSubObj` and `almSubObj`. -/
theorem bmSubObj_le_iff {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (P : Set (Matrix.SymmFrobenius ι)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι) (RNext RCurr : Matrix ι r ℝ) :
    bmSubObj C Q b P σ y W RNext ≤ bmSubObj C Q b P σ y W RCurr ↔
      almSubObj C Q b P σ y W (bmOuter RNext) ≤ almSubObj C Q b P σ y W (bmOuter RCurr) := by
  rw [bmSubObj_def, bmSubObj_def]

/-- For every `R : Matrix ι r ℝ`, `(bmOuter R).toMatrix.rank ≤ Fintype.card r`. -/
theorem rank_toMatrix_bmOuter_le {ι r : Type*} [Fintype ι] [Fintype r] (R : Matrix ι r ℝ) :
    (bmOuter R).toMatrix.rank ≤ Fintype.card r := by
  rw [toMatrix_bmOuter]
  exact le_trans (Matrix.rank_mul_le_left R Rᵀ) (Matrix.rank_le_card_width R)

/-- Every positive semidefinite matrix `X ∈ ProperCone.psdCone ι` of rank at most `Fintype.card r`
admits a Burer--Monteiro factorization `bmOuter R = X` with `R : Matrix ι r ℝ`. -/
theorem exists_bmOuter_eq_of_mem_psdCone_of_rank_le {ι r : Type*} [Fintype ι] [Fintype r]
    {X : Matrix.SymmFrobenius ι} (hX : X ∈ ProperCone.psdCone ι)
    (hrank : X.toMatrix.rank ≤ Fintype.card r) : ∃ R : Matrix ι r ℝ, bmOuter R = X := by
  classical
  obtain ⟨k, B, hsurj, hBtB, _⟩ := exists_fullRowRank_gramSymm_eq_of_mem_psdCone hX
  have hX_eq : Bᵀ * B = X.toMatrix := by
    simpa only [toMatrix_gramSymm] using congrArg Matrix.SymmFrobenius.toMatrix hBtB
  have hpos := hasFullRowRank_iff_posDef_mul_transpose.mp (hasFullRowRank_iff.mpr hsurj)
  have hdet : ((B * Bᵀ) * (B * Bᵀ)).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero (ne_of_gt hpos.det_pos) (ne_of_gt hpos.det_pos)
  have hprod : (B * Bᵀ) * (B * Bᵀ) = B * X.toMatrix * Bᵀ := by
    rw [← hX_eq]; simp only [Matrix.mul_assoc]
  have hk_le_r : k ≤ Fintype.card r := by
    refine le_trans ?_ hrank; rw [← Fintype.card_fin k, ← Matrix.rank_of_det_ne_zero hdet, hprod]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  let er : Fin (Fintype.card r) ≃ r := (Fintype.equivFin r).symm
  let emb : Fin k → r := fun p ↦ er ⟨p.1, lt_of_lt_of_le p.2 hk_le_r⟩
  have hemb_inj : Function.Injective emb := fun p₁ p₂ hp ↦ Fin.ext (Fin.mk.inj (er.injective hp))
  let R : Matrix ι r ℝ := Matrix.of fun i j ↦ ∑ p : Fin k, if emb p = j then B p i else 0
  refine ⟨R, Matrix.SymmFrobenius.toMatrix_injective ?_⟩
  rw [toMatrix_bmOuter, ← hX_eq]; ext i₁ i₂; rw [Matrix.mul_apply, Matrix.mul_apply]
  have hterm (j : r) : R i₁ j * Rᵀ j i₂ =
      ∑ p : Fin k, if emb p = j then B p i₁ * B p i₂ else 0 := by
    simp only [R, Matrix.of_apply, Matrix.transpose_apply]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hpj : emb p = j
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hpj),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hpj), Finset.mul_sum, Finset.sum_eq_single p]
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hpj)]
      · intro q _ hqp
        have hnej : emb q ≠ j := fun hqj ↦ hqp (hemb_inj (hqj.trans hpj.symm))
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnej h), mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ p))
    · simp [hpj]
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single (emb p)]
  · simp [Matrix.transpose_apply]
  · intro j _ hjp; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hjp h.symm)
  · intro hm; exact False.elim (hm (Finset.mem_univ (emb p)))

section BurerMonteiroEquiv
variable {m ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]

/-- The convex ALM subproblem optimal value lower-bounds the Burer--Monteiro optimal value. -/
theorem infObjVal_almSubObj_le_infObjVal_bmSubObj (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι)) (σ : ℝ) (y : EuclideanSpace ℝ d)
    (W : Matrix.SymmFrobenius ι) :
    infObjVal (almSubObj C Q b P σ y W)
        ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) ≤
      infObjVal (bmSubObj C Q b P σ y W) {R : Matrix ι r ℝ | A * R = 0} := by
  refine le_infObjVal_iff.mpr fun R hR ↦ ?_
  rw [bmSubObj_def, infObjVal_def]
  exact sInf_le ⟨bmOuter R, ⟨(bmOuter_mem_facialSubspace_iff A R).mpr hR, bmOuter_mem_psdCone R⟩,
    rfl⟩

/-- Exact Burer--Monteiro global minimizer recovery when `XStar.toMatrix.rank ≤ Fintype.card r`.
-/
theorem exists_bmSubObj_globalMin_of_rank_le (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι)) (σ : ℝ) (y : EuclideanSpace ℝ d)
    (W : Matrix.SymmFrobenius ι) {XStar : Matrix.SymmFrobenius ι}
    (hXStar : XStar ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
    (hmin : IsMinOn (almSubObj C Q b P σ y W)
      ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) XStar)
    (hrank : XStar.toMatrix.rank ≤ Fintype.card r) :
    ∃ RStar : Matrix ι r ℝ, A * RStar = 0 ∧ bmOuter RStar = XStar ∧
      IsMinOn (bmSubObj C Q b P σ y W) {R : Matrix ι r ℝ | A * R = 0} RStar ∧
      infObjVal (bmSubObj C Q b P σ y W) {R : Matrix ι r ℝ | A * R = 0} =
        infObjVal (almSubObj C Q b P σ y W)
          ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) := by
  obtain ⟨RStar, hRStar_eq⟩ := exists_bmOuter_eq_of_mem_psdCone_of_rank_le hXStar.2 hrank
  have hAR : A * RStar = 0 :=
    (bmOuter_mem_facialSubspace_iff A RStar).mp (hRStar_eq.symm ▸ hXStar.1)
  have hmin_BM : IsMinOn (bmSubObj C Q b P σ y W) {R : Matrix ι r ℝ | A * R = 0} RStar :=
    fun R hR ↦ by
      change bmSubObj C Q b P σ y W RStar ≤ bmSubObj C Q b P σ y W R
      rw [bmSubObj_def, bmSubObj_def, hRStar_eq]
      exact hmin ⟨(bmOuter_mem_facialSubspace_iff A R).mpr hR, bmOuter_mem_psdCone R⟩
  have hinf_eq : infObjVal (bmSubObj C Q b P σ y W) {R : Matrix ι r ℝ | A * R = 0} =
      infObjVal (almSubObj C Q b P σ y W)
        ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) := by
    refine le_antisymm ?_ (infObjVal_almSubObj_le_infObjVal_bmSubObj C A Q b P σ y W)
    have hle1 : infObjVal (bmSubObj C Q b P σ y W) {R : Matrix ι r ℝ | A * R = 0} ≤
        (bmSubObj C Q b P σ y W RStar : EReal) := by
      rw [infObjVal_def]; exact sInf_le ⟨RStar, hAR, rfl⟩
    calc infObjVal (bmSubObj C Q b P σ y W) {R : Matrix ι r ℝ | A * R = 0}
        _ ≤ (almSubObj C Q b P σ y W XStar : EReal) := by rwa [bmSubObj_def, hRStar_eq] at hle1
        _ ≤ _ := le_infObjVal_iff.mpr fun X hX ↦ EReal.coe_le_coe_iff.mpr (hmin hX)
  exact ⟨RStar, hAR, hRStar_eq, hmin_BM, hinf_eq⟩

/-- Optimal-value equality between `bmSubObj` and `almSubObj` under a rank-`r` minimizer. -/
theorem bmSubObj_inf_eq_almSubObj_inf (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι)) (σ : ℝ) (y : EuclideanSpace ℝ d)
    (W : Matrix.SymmFrobenius ι) {XStar : Matrix.SymmFrobenius ι}
    (hXStar : XStar ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
    (hmin : IsMinOn (almSubObj C Q b P σ y W)
      ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) XStar)
    (hrank : XStar.toMatrix.rank ≤ Fintype.card r) :
    infObjVal (bmSubObj C Q b P σ y W) {R : Matrix ι r ℝ | A * R = 0} =
      infObjVal (almSubObj C Q b P σ y W)
        ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) :=
  (exists_bmSubObj_globalMin_of_rank_le C A Q b P σ y W hXStar hmin hrank).choose_spec.2.2.2

end BurerMonteiroEquiv

/-! ### 4. Convex Lifting Phase Sufficient Decrease -/

section ConvexLifting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Quadratic upper bound (`L`-smooth descent inequality) for a differentiable function on a real
Hilbert space with `L`-Lipschitz gradient. -/
theorem hasGradientAt_lipschitz_quad_upper_bound {φ : H → ℝ} {gradφ : H → H} {L : ℝ≥0}
    (hgrad : ∀ X, HasGradientAt φ (gradφ X) X) (hlip : LipschitzWith L gradφ) (X Y : H) :
    φ Y ≤ φ X + ⟪gradφ X, Y - X⟫_ℝ + ((L : ℝ) / 2) * ‖Y - X‖ ^ 2 := by
  let f : ℝ → ℝ := fun s ↦ φ (X + s • (Y - X)) - φ X - s * ⟪gradφ X, Y - X⟫_ℝ
  let f' : ℝ → ℝ := fun s ↦ ⟪gradφ (X + s • (Y - X)) - gradφ X, Y - X⟫_ℝ
  let g : ℝ → ℝ := fun s ↦ s ^ 2 / 2
  let g' : ℝ → ℝ := fun s ↦ s
  have hf' : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
    let Z := X + s • (Y - X)
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have ho := hasGradientAt_iff_isLittleO_nhds_zero.mp (hgrad Z)
    have htend : Filter.Tendsto (fun h : ℝ ↦ h • (Y - X)) (nhds (0 : ℝ)) (nhds (0 : H)) := by
      have hc : Continuous (fun h : ℝ ↦ h • (Y - X)) := continuous_id'.smul continuous_const
      simpa using hc.tendsto 0
    have hO : (fun h : ℝ ↦ h • (Y - X)) =O[nhds (0 : ℝ)] fun h : ℝ ↦ h :=
      Asymptotics.isBigO_iff.mpr ⟨‖Y - X‖, Filter.Eventually.of_forall fun h ↦ by
        rw [norm_smul, mul_comm]⟩
    refine ((ho.comp_tendsto htend).trans_isBigO hO).congr_left fun h ↦ ?_
    dsimp only [Function.comp_def, f, f', Z]
    rw [add_smul, ← add_assoc, real_inner_smul_right, inner_sub_left, smul_eq_mul]; ring
  have hg' : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    convert ((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const (2 : ℝ) using 1
    · ext r; dsimp [g]; ring
    · dsimp [g']; ring
  obtain ⟨c, ⟨hc0, _⟩, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' zero_lt_one
    (fun s _ ↦ (hf' s).continuousAt.continuousWithinAt) (fun s _ ↦ hf' s) g g'
    (fun s _ ↦ (hg' s).continuousAt.continuousWithinAt) (fun s _ ↦ hg' s)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = φ Y - φ X - ⟪gradφ X, Y - X⟫_ℝ := by simp [f]
  have hg_diff : g 1 - g 0 = 1 / 2 := by norm_num [g]
  rw [hg_diff, hf0, hf1, sub_zero] at hc_eq
  have hlip_c : ‖gradφ (X + c • (Y - X)) - gradφ X‖ ≤ (L : ℝ) * (c * ‖Y - X‖) := by
    simpa only [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hc0.le] using
      hlip.dist_le_mul (X + c • (Y - X)) X
  have hfc_le : f' c ≤ c * ((L : ℝ) * ‖Y - X‖ ^ 2) := by
    calc f' c ≤ ‖gradφ (X + c • (Y - X)) - gradφ X‖ * ‖Y - X‖ := real_inner_le_norm _ _
      _ ≤ ((L : ℝ) * (c * ‖Y - X‖)) * ‖Y - X‖ := mul_le_mul_of_nonneg_right hlip_c (norm_nonneg _)
      _ = c * ((L : ℝ) * ‖Y - X‖ ^ 2) := by ring
  dsimp [g'] at hc_eq; nlinarith

/-- Projected-gradient sufficient decrease for an `L`-smooth objective on closed convex `Ω`. -/
theorem pg_step_cvx_stop {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {φ : H → ℝ} {gradφ : H → H} {L : ℝ≥0} (hgrad : ∀ X, HasGradientAt φ (gradφ X) X)
    (hlip : LipschitzWith L gradφ) (hL : 0 < (L : ℝ)) {δ : ℝ} {XCurr XHat : H} (hXHat : XHat ∈ Ω)
    (hle : φ XHat ≤ φ XCurr) {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 2 * δ / (L : ℝ)) :
    let XNext := Optimization.metricProj Ω (XHat - t • gradφ XHat)
    XNext ∈ Ω ∧ φ XNext ≤ φ XHat + ⟪gradφ XHat, XNext - XHat⟫_ℝ + (δ / t) * ‖XNext - XHat‖ ^ 2 ∧
      φ XNext ≤ φ XCurr + ⟪gradφ XHat, XNext - XHat⟫_ℝ + (δ / t) * ‖XNext - XHat‖ ^ 2 := by
  intro XNext
  have hmem : XNext ∈ Ω := Optimization.metricProj_mem ⟨XHat, hXHat⟩ hclosed hconv _
  have hquad := hasGradientAt_lipschitz_quad_upper_bound hgrad hlip XHat XNext
  have htl : t * (L : ℝ) ≤ 2 * δ := (le_div_iff₀ hL).mp ht_le
  have hL_le : (L : ℝ) / 2 ≤ δ / t := (div_le_div_iff₀ zero_lt_two ht_pos).mpr (by linarith)
  have hsq : ((L : ℝ) / 2) * ‖XNext - XHat‖ ^ 2 ≤ (δ / t) * ‖XNext - XHat‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hL_le (sq_nonneg _)
  exact ⟨hmem, by linarith, by linarith⟩

/-- Monotonic and strict descent of the projected-gradient step for `δ ∈ (0, 1)`. -/
theorem pg_step_strict_descent {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {φ : H → ℝ} {gradφ : H → H} {L : ℝ≥0} (hgrad : ∀ X, HasGradientAt φ (gradφ X) X)
    (hlip : LipschitzWith L gradφ) (hL : 0 < (L : ℝ)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {XCurr XHat : H} (hXHat : XHat ∈ Ω) (hle : φ XHat ≤ φ XCurr)
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 2 * δ / (L : ℝ)) :
    let XNext := Optimization.metricProj Ω (XHat - t • gradφ XHat)
    φ XNext ≤ φ XHat - ((1 - δ) / t) * ‖XNext - XHat‖ ^ 2 ∧
      (XNext ≠ XHat → φ XNext < φ XHat ∧ φ XNext < φ XCurr) := by
  intro XNext
  obtain ⟨_, hstop, _⟩ := pg_step_cvx_stop hclosed hconv hgrad hlip hL hXHat hle ht_pos ht_le
  have hproj : ⟪gradφ XHat, XNext - XHat⟫_ℝ ≤ -(1 / t) * ‖XNext - XHat‖ ^ 2 :=
    Optimization.inner_neg_smul_metricProj_le hclosed hconv hXHat (gradφ XHat) ht_pos
  have hcomb : -(1 / t) * ‖XNext - XHat‖ ^ 2 + (δ / t) * ‖XNext - XHat‖ ^ 2 =
      -((1 - δ) / t) * ‖XNext - XHat‖ ^ 2 := by ring
  refine ⟨by linarith, fun hne ↦ ?_⟩
  have hpos : 0 < ((1 - δ) / t) * ‖XNext - XHat‖ ^ 2 :=
    mul_pos (div_pos (sub_pos.mpr hδ.2) ht_pos)
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  exact ⟨by linarith, by linarith⟩

end ConvexLifting

/-- Specialization of `pg_step_cvx_stop` and `pg_step_strict_descent` to `almSubObj`. -/
theorem almSubObj_pg_step_cvx_stop {m ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    {P : Set (Matrix.SymmFrobenius ι)} {σ : ℝ} (hσ : 0 < σ)
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {XCurr XHat : Matrix.SymmFrobenius ι}
    (hXHat : XHat ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
    (hle : almSubObj C Q b P σ y W XHat ≤ almSubObj C Q b P σ y W XCurr) {t : ℝ} (ht_pos : 0 < t)
    (ht_le : t ≤ 2 * δ / ((Real.toNNReal σ *
      (‖((LinearMap.adjoint Q).comp Q).toContinuousLinearMap‖₊ + 1) : ℝ≥0) : ℝ)) :
    let Ω := (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)
    let XNext := Optimization.metricProj Ω (XHat - t • almSubGrad C Q b P σ y W XHat)
    XNext ∈ Ω ∧
      almSubObj C Q b P σ y W XNext ≤ almSubObj C Q b P σ y W XHat +
        ⟪almSubGrad C Q b P σ y W XHat, XNext - XHat⟫_ℝ + (δ / t) * ‖XNext - XHat‖ ^ 2 ∧
      almSubObj C Q b P σ y W XNext ≤ almSubObj C Q b P σ y W XCurr +
        ⟪almSubGrad C Q b P σ y W XHat, XNext - XHat⟫_ℝ + (δ / t) * ‖XNext - XHat‖ ^ 2 ∧
      almSubObj C Q b P σ y W XNext ≤
        almSubObj C Q b P σ y W XHat - ((1 - δ) / t) * ‖XNext - XHat‖ ^ 2 ∧
      (XNext ≠ XHat → almSubObj C Q b P σ y W XNext < almSubObj C Q b P σ y W XHat ∧
        almSubObj C Q b P σ y W XNext < almSubObj C Q b P σ y W XCurr) := by
  intro Ω XNext
  have hclΩ : IsClosed Ω := (Submodule.isClosed_of_finiteDimensional (facialSubspace A)).inter
    (ProperCone.psdCone ι).isClosed
  have hcvΩ : Convex ℝ Ω := (facialSubspace A).convex.inter (ProperCone.psdCone ι).convex
  have hgrad := hasGradientAt_almSubObj C Q b (σ := σ) hne hclosed hconv y W
  have hlip := lipschitzWith_almSubGrad C Q b (σ := σ) hσ.le hne hclosed hconv y W
  have hL : 0 < ((Real.toNNReal σ *
      (‖((LinearMap.adjoint Q).comp Q).toContinuousLinearMap‖₊ + 1) : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal σ hσ.le]
    exact mul_pos hσ (by positivity)
  obtain ⟨hmem, hs1, hs2⟩ := pg_step_cvx_stop hclΩ hcvΩ hgrad hlip hL hXHat hle ht_pos ht_le
  obtain ⟨hdesc, hstrict⟩ :=
    pg_step_strict_descent hclΩ hcvΩ hgrad hlip hL hδ hXHat hle ht_pos ht_le
  exact ⟨hmem, hs1, hs2, hdesc, hstrict⟩

/-- Strict-descent corollary for `almSubObj` on `(facialSubspace A) ∩ (ProperCone.psdCone ι)`. -/
theorem almSubObj_pg_step_strict_descent {m ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    {P : Set (Matrix.SymmFrobenius ι)} {σ : ℝ} (hσ : 0 < σ)
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {XCurr XHat : Matrix.SymmFrobenius ι}
    (hXHat : XHat ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
    (hle : almSubObj C Q b P σ y W XHat ≤ almSubObj C Q b P σ y W XCurr) {t : ℝ} (ht_pos : 0 < t)
    (ht_le : t ≤ 2 * δ / ((Real.toNNReal σ *
      (‖((LinearMap.adjoint Q).comp Q).toContinuousLinearMap‖₊ + 1) : ℝ≥0) : ℝ)) :
    let Ω := (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)
    let XNext := Optimization.metricProj Ω (XHat - t • almSubGrad C Q b P σ y W XHat)
    almSubObj C Q b P σ y W XNext ≤
      almSubObj C Q b P σ y W XHat - ((1 - δ) / t) * ‖XNext - XHat‖ ^ 2 ∧
      (XNext ≠ XHat → almSubObj C Q b P σ y W XNext < almSubObj C Q b P σ y W XHat ∧
        almSubObj C Q b P σ y W XNext < almSubObj C Q b P σ y W XCurr) := by
  have h := almSubObj_pg_step_cvx_stop C A Q b hσ hne hclosed hconv y W hδ hXHat hle ht_pos ht_le
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-! ### 5. Extension of RiNNAL-POP for Moment-SOS Relaxations -/

/-- Self-dual Moreau decomposition `Z = (psdCone n).proj Z - (psdCone n).proj (-Z)`. -/
theorem psdCone_moreau_decomp {n : Type*} [Fintype n] (Z : Matrix.SymmFrobenius n) :
    Z = (ProperCone.psdCone n).proj Z - (ProperCone.psdCone n).proj (-Z) := by
  have h1 := (ProperCone.psdCone n).add_polar_proj_eq_self Z
  have h2 := (ProperCone.psdCone n).polar_proj_eq_neg_innerDual_proj_neg Z
  rw [ProperCone.innerDual_psdCone] at h2; exact h1.symm.trans (by rw [h2, sub_eq_add_neg])

/-- Residual identity `Z - (psdCone n).proj Z = -(psdCone n).proj (-Z)`. -/
theorem sub_psdCone_proj_eq_neg_psdCone_proj_neg {n : Type*} [Fintype n]
    (Z : Matrix.SymmFrobenius n) :
    Z - (ProperCone.psdCone n).proj Z = -(ProperCone.psdCone n).proj (-Z) := by
  have h1 := congrArg (· - (ProperCone.psdCone n).proj Z)
    ((ProperCone.psdCone n).add_polar_proj_eq_self Z)
  have h2 := (ProperCone.psdCone n).polar_proj_eq_neg_innerDual_proj_neg Z
  rw [ProperCone.innerDual_psdCone] at h2; rw [← h1, add_sub_cancel_left, h2]

/-- Norm identity `‖Z - (psdCone n).proj Z‖ = ‖(psdCone n).proj (-Z)‖` for `psdCone n`. -/
theorem norm_sub_psdCone_proj_eq_norm_psdCone_proj_neg {n : Type*} [Fintype n]
    (Z : Matrix.SymmFrobenius n) :
    ‖Z - (ProperCone.psdCone n).proj Z‖ = ‖(ProperCone.psdCone n).proj (-Z)‖ := by
  rw [sub_psdCone_proj_eq_neg_psdCone_proj_neg, norm_neg]

/-- Linear equality constraint set of the split Moment-SOS problem. -/
def splitMomSosConstraintSet {ι d : Type*} {p : ℕ} {κ : Fin p → Type*}
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) :
    Set (Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι ×
      (∀ j : Fin p, Matrix.SymmFrobenius (κ j))) :=
  {z | Q z.1 = b ∧ z.1 - z.2.1 = 0 ∧ ∀ j : Fin p, Mloc j z.1 - z.2.2 j = 0}
/-- Definitional formula for `splitMomSosConstraintSet`. -/
theorem splitMomSosConstraintSet_def {ι d : Type*} {p : ℕ} {κ : Fin p → Type*}
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) :
    splitMomSosConstraintSet Q b Mloc =
      {z | Q z.1 = b ∧ z.1 - z.2.1 = 0 ∧ ∀ j : Fin p, Mloc j z.1 - z.2.2 j = 0} := by
  dsimp [splitMomSosConstraintSet]
/-- Membership characterization for `splitMomSosConstraintSet`. -/
@[simp] theorem mem_splitMomSosConstraintSet_iff {ι d : Type*} {p : ℕ} {κ : Fin p → Type*}
    {Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d} {b : EuclideanSpace ℝ d}
    {Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)}
    {z : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι ×
      (∀ j : Fin p, Matrix.SymmFrobenius (κ j))} :
    z ∈ splitMomSosConstraintSet Q b Mloc ↔
      Q z.1 = b ∧ z.1 - z.2.1 = 0 ∧ ∀ j : Fin p, Mloc j z.1 - z.2.2 j = 0 := Iff.rfl

section MomentSosSplitting
variable {m ι d : Type*} [Fintype ι] {p : ℕ} {κ : Fin p → Type*} [∀ j, Fintype (κ j)]

/-- Feasible set of the general facial Moment-SOS relaxation with localizing PSD constraints. -/
def facialMomSosFeasibleSet (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι))
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) :
    Set (Matrix.SymmFrobenius ι) :=
  {X | Q X = b ∧ (∀ j : Fin p, Mloc j X ∈ ProperCone.psdCone (κ j)) ∧
    X ∈ facialSubspace A ∧ X ∈ P ∧ X ∈ ProperCone.psdCone ι}
/-- Definitional formula for `facialMomSosFeasibleSet`. -/
theorem facialMomSosFeasibleSet_def (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι))
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) :
    facialMomSosFeasibleSet A Q b P Mloc =
      {X | Q X = b ∧ (∀ j : Fin p, Mloc j X ∈ ProperCone.psdCone (κ j)) ∧
        X ∈ facialSubspace A ∧ X ∈ P ∧ X ∈ ProperCone.psdCone ι} := by
  dsimp [facialMomSosFeasibleSet]
/-- Membership characterization for `facialMomSosFeasibleSet`. -/
@[simp] theorem mem_facialMomSosFeasibleSet_iff {A : Matrix m ι ℝ}
    {Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d} {b : EuclideanSpace ℝ d}
    {P : Set (Matrix.SymmFrobenius ι)}
    {Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)}
    {X : Matrix.SymmFrobenius ι} :
    X ∈ facialMomSosFeasibleSet A Q b P Mloc ↔
      Q X = b ∧ (∀ j : Fin p, Mloc j X ∈ ProperCone.psdCone (κ j)) ∧
        X ∈ facialSubspace A ∧ X ∈ P ∧ X ∈ ProperCone.psdCone ι := Iff.rfl

/-- Optimal value in `EReal` of the general facial Moment-SOS relaxation. -/
noncomputable def facialMomSosOptVal (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι))
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) : EReal :=
  infObjVal (fun X ↦ inner ℝ C X) (facialMomSosFeasibleSet A Q b P Mloc)
/-- Definitional formula for `facialMomSosOptVal`. -/
theorem facialMomSosOptVal_def (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι))
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) :
    facialMomSosOptVal C A Q b P Mloc =
      infObjVal (fun X ↦ inner ℝ C X) (facialMomSosFeasibleSet A Q b P Mloc) := by
  dsimp [facialMomSosOptVal]

/-- Extended-real objective of the split facial Moment-SOS problem on `(X, Y, Yloc)`. -/
noncomputable def splitMomSosObj (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (P : Set (Matrix.SymmFrobenius ι))
    (z : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι ×
      (∀ j : Fin p, Matrix.SymmFrobenius (κ j))) : EReal :=
  splitSdpObj C A P (z.1, z.2.1) +
    ∑ j : Fin p, Optimization.erealIndicator (ProperCone.psdCone (κ j) : Set _) (z.2.2 j)
/-- Unapplied definitional formula for `splitMomSosObj`. -/
theorem splitMomSosObj_def (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (P : Set (Matrix.SymmFrobenius ι)) :
    splitMomSosObj (κ := κ) C A P = fun z ↦ splitSdpObj C A P (z.1, z.2.1) +
      ∑ j : Fin p, Optimization.erealIndicator (ProperCone.psdCone (κ j) : Set _) (z.2.2 j) := by
  ext z; dsimp [splitMomSosObj]
/-- Pointwise evaluation formula for `splitMomSosObj`. -/
@[simp] theorem splitMomSosObj_apply (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (P : Set (Matrix.SymmFrobenius ι))
    (z : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι ×
      (∀ j : Fin p, Matrix.SymmFrobenius (κ j))) :
    splitMomSosObj C A P z = splitSdpObj C A P (z.1, z.2.1) +
      ∑ j : Fin p, Optimization.erealIndicator (ProperCone.psdCone (κ j) : Set _) (z.2.2 j) := by
  dsimp [splitMomSosObj]

/-- Optimal-value equivalence between the split Moment-SOS problem and `facialMomSosOptVal`. -/
theorem sInf_splitMomSosObj_eq_facialMomSosOptVal (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι))
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) :
    sInf (splitMomSosObj C A P '' splitMomSosConstraintSet Q b Mloc) =
      facialMomSosOptVal C A Q b P Mloc := by
  rw [facialMomSosOptVal_def, infObjVal_def]
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨hQ, hLoc, hF, hP, hPsd⟩ := mem_facialMomSosFeasibleSet_iff.mp hX
    let z₀ : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι ×
        (∀ j : Fin p, Matrix.SymmFrobenius (κ j)) := (X, X, fun j ↦ Mloc j X)
    have hz₀ : z₀ ∈ splitMomSosConstraintSet Q b Mloc :=
      mem_splitMomSosConstraintSet_iff.mpr ⟨hQ, sub_self X, fun j ↦ sub_self (Mloc j X)⟩
    have hFP : X ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _) := ⟨hF, hPsd⟩
    calc sInf (splitMomSosObj C A P '' splitMomSosConstraintSet Q b Mloc)
        _ ≤ splitMomSosObj C A P z₀ := sInf_le ⟨z₀, hz₀, rfl⟩
        _ = (inner ℝ C X : EReal) := by
          rw [splitMomSosObj_apply, splitSdpObj_apply]; dsimp only [z₀]
          rw [Optimization.erealIndicator_of_mem hFP, Optimization.erealIndicator_of_mem hP,
            Finset.sum_eq_zero fun j _ ↦ Optimization.erealIndicator_of_mem (hLoc j),
            add_zero, add_zero, add_zero]
  · rintro _ ⟨⟨X, Y, Yloc⟩, hz, rfl⟩
    obtain ⟨hQ, hXY, hMY⟩ := mem_splitMomSosConstraintSet_iff.mp hz
    obtain rfl : X = Y := sub_eq_zero.mp hXY
    have hEqLoc : ∀ j : Fin p, Yloc j = Mloc j X := fun j ↦ (sub_eq_zero.mp (hMY j)).symm
    have hsplit_ne_bot : splitSdpObj C A P (X, X) ≠ ⊥ := ereal_add_ne_bot
      (ereal_add_ne_bot (EReal.coe_ne_bot _) (Optimization.erealIndicator_ne_bot _ _))
      (Optimization.erealIndicator_ne_bot _ _)
    rw [splitMomSosObj_apply]
    refine ereal_le_add_sum_erealIndicator
      (Ω := fun j ↦ (ProperCone.psdCone (κ j) : Set (Matrix.SymmFrobenius (κ j))))
      hsplit_ne_bot fun hLoc ↦ ?_
    rw [splitSdpObj_apply]; dsimp only
    refine ereal_le_add_erealIndicator
      (ereal_add_ne_bot (EReal.coe_ne_bot _) (Optimization.erealIndicator_ne_bot _ _)) fun hP ↦ ?_
    refine ereal_le_add_erealIndicator (EReal.coe_ne_bot _) fun hFP ↦ ?_
    exact sInf_le ⟨X, mem_facialMomSosFeasibleSet_iff.mpr
      ⟨hQ, fun j ↦ hEqLoc j ▸ hLoc j, hFP.1, hP, hFP.2⟩, rfl⟩

end MomentSosSplitting

section MomentSosALM
variable {ι d : Type*} [Fintype ι] [Fintype d] {p : ℕ} {κ : Fin p → Type*} [∀ j, Fintype (κ j)]

/-- Augmented Lagrangian function for the split Moment-SOS relaxation. -/
noncomputable def momAlmLagrange (C : Matrix.SymmFrobenius ι)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) (σ : ℝ)
    (X Y : Matrix.SymmFrobenius ι) (Yloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j))
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) : ℝ :=
  inner ℝ C X + (σ / 2) * ‖Q X - b - σ⁻¹ • y‖ ^ 2 + (σ / 2) * ‖X - Y - σ⁻¹ • W‖ ^ 2 +
    (σ / 2) * (∑ j : Fin p, ‖Mloc j X - Yloc j - σ⁻¹ • Wloc j‖ ^ 2) -
    (1 / (2 * σ)) * ‖y‖ ^ 2 - (1 / (2 * σ)) * ‖W‖ ^ 2 - (1 / (2 * σ)) * ∑ j : Fin p, ‖Wloc j‖ ^ 2
/-- Definitional formula for `momAlmLagrange`. -/
theorem momAlmLagrange_def (C : Matrix.SymmFrobenius ι)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) (σ : ℝ)
    (X Y : Matrix.SymmFrobenius ι) (Yloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j))
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) :
    momAlmLagrange C Q b Mloc σ X Y Yloc y W Wloc =
      inner ℝ C X + (σ / 2) * ‖Q X - b - σ⁻¹ • y‖ ^ 2 + (σ / 2) * ‖X - Y - σ⁻¹ • W‖ ^ 2 +
        (σ / 2) * (∑ j : Fin p, ‖Mloc j X - Yloc j - σ⁻¹ • Wloc j‖ ^ 2) -
        (1 / (2 * σ)) * ‖y‖ ^ 2 - (1 / (2 * σ)) * ‖W‖ ^ 2 -
        (1 / (2 * σ)) * ∑ j : Fin p, ‖Wloc j‖ ^ 2 := by dsimp [momAlmLagrange]

/-- For `σ ≠ 0`, `momAlmLagrange` equals `almLagrange` plus the localizing penalty terms. -/
theorem momAlmLagrange_eq_almLagrange_add (C : Matrix.SymmFrobenius ι)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) {σ : ℝ}
    (hσ : σ ≠ 0) (X Y : Matrix.SymmFrobenius ι) (Yloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j))
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) :
    momAlmLagrange C Q b Mloc σ X Y Yloc y W Wloc = almLagrange C Q b σ X Y y W +
      ∑ j : Fin p, (-inner ℝ (Wloc j) (Mloc j X - Yloc j) +
        (σ / 2) * ‖Mloc j X - Yloc j‖ ^ 2) := by
  rw [momAlmLagrange_def, almLagrange_eq_completed_square C Q b hσ, Finset.mul_sum,
    Finset.mul_sum]
  have hsum : (∑ j : Fin p, (-inner ℝ (Wloc j) (Mloc j X - Yloc j) +
      (σ / 2) * ‖Mloc j X - Yloc j‖ ^ 2)) =
      (∑ j : Fin p, (σ / 2) * ‖Mloc j X - Yloc j - σ⁻¹ • Wloc j‖ ^ 2) -
        ∑ j : Fin p, (1 / (2 * σ)) * ‖Wloc j‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ completed_square_term hσ (Mloc j X - Yloc j) (Wloc j)
  linarith

/-- Reduced convex Moment-SOS ALM subproblem objective `momAlmSubObj`. -/
noncomputable def momAlmSubObj (C : Matrix.SymmFrobenius ι)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι))
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) (X : Matrix.SymmFrobenius ι) : ℝ :=
  almSubObj C Q b P σ y W X +
    (σ / 2) * ∑ j : Fin p, ‖(ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X)‖ ^ 2
/-- Unapplied definitional formula for `momAlmSubObj`. -/
theorem momAlmSubObj_def (C : Matrix.SymmFrobenius ι)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι))
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) :
    momAlmSubObj C Q b P Mloc σ y W Wloc = fun X ↦ almSubObj C Q b P σ y W X +
      (σ / 2) * ∑ j : Fin p, ‖(ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X)‖ ^ 2 := by
  ext X; dsimp [momAlmSubObj]
/-- Pointwise evaluation formula for `momAlmSubObj`. -/
@[simp] theorem momAlmSubObj_apply (C : Matrix.SymmFrobenius ι)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι))
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) (X : Matrix.SymmFrobenius ι) :
    momAlmSubObj C Q b P Mloc σ y W Wloc X = almSubObj C Q b P σ y W X +
      (σ / 2) * ∑ j : Fin p, ‖(ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X)‖ ^ 2 := by
  dsimp [momAlmSubObj]

/-- Exact inner `(Y, Yloc)`-minimization reduction from `momAlmLagrange` to `momAlmSubObj`. -/
theorem momAlmLagrange_min_Y_eq_momAlmSubObj {m : Type*} (C : Matrix.SymmFrobenius ι)
    (A : Matrix m ι ℝ) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) {P : Set (Matrix.SymmFrobenius ι)}
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j))
    {σ : ℝ} (hσ : 0 < σ) (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) :
    let Ω := (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)
    let Kset : Set (∀ j : Fin p, Matrix.SymmFrobenius (κ j)) :=
      {Yloc | ∀ j : Fin p, Yloc j ∈ ProperCone.psdCone (κ j)}
    let cConst : ℝ := (1 / (2 * σ)) * ‖y‖ ^ 2 + (1 / (2 * σ)) * ‖W‖ ^ 2 +
      (1 / (2 * σ)) * ∑ j : Fin p, ‖Wloc j‖ ^ 2
    (∀ (X Y : Matrix.SymmFrobenius ι), Y ∈ P → ∀ Yloc ∈ Kset,
      momAlmSubObj C Q b P Mloc σ y W Wloc X - cConst ≤
        momAlmLagrange C Q b Mloc σ X Y Yloc y W Wloc ∧
      (momAlmLagrange C Q b Mloc σ X Y Yloc y W Wloc =
          momAlmSubObj C Q b P Mloc σ y W Wloc X - cConst ↔
        Y = Optimization.metricProj P (X - σ⁻¹ • W) ∧
          ∀ j : Fin p, Yloc j = (ProperCone.psdCone (κ j)).proj (Mloc j X - σ⁻¹ • Wloc j))) ∧
    (∀ (XTil YTil : Matrix.SymmFrobenius ι)
        (YTilLoc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)),
      ((XTil, YTil, YTilLoc) ∈ Ω ×ˢ (P ×ˢ Kset) ∧
        IsMinOn (fun z : Matrix.SymmFrobenius ι × Matrix.SymmFrobenius ι ×
              (∀ j : Fin p, Matrix.SymmFrobenius (κ j)) ↦
            momAlmLagrange C Q b Mloc σ z.1 z.2.1 z.2.2 y W Wloc)
          (Ω ×ˢ (P ×ˢ Kset)) (XTil, YTil, YTilLoc)) ↔
      (XTil ∈ Ω ∧ IsMinOn (momAlmSubObj C Q b P Mloc σ y W Wloc) Ω XTil ∧
        YTil = Optimization.metricProj P (XTil - σ⁻¹ • W) ∧
        ∀ j : Fin p,
          YTilLoc j = (ProperCone.psdCone (κ j)).proj (Mloc j XTil - σ⁻¹ • Wloc j))) := by
  intro Ω Kset cConst
  have hbase := (almLagrange_min_Y_eq_almSubObj C A Q b hσ hne hclosed hconv y W).1
  have hloc_term (X : Matrix.SymmFrobenius ι) (Yloc : ∀ j, Matrix.SymmFrobenius (κ j))
      (hYloc : Yloc ∈ Kset) (j : Fin p) :
      ‖(ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X)‖ ^ 2 ≤
        ‖Mloc j X - Yloc j - σ⁻¹ • Wloc j‖ ^ 2 ∧
      (‖Mloc j X - Yloc j - σ⁻¹ • Wloc j‖ ^ 2 =
          ‖(ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X)‖ ^ 2 ↔
        Yloc j = (ProperCone.psdCone (κ j)).proj (Mloc j X - σ⁻¹ • Wloc j)) := by
    let Kj := ProperCone.psdCone (κ j); let Zj := Mloc j X - σ⁻¹ • Wloc j
    have hmor : ‖Kj.proj (σ⁻¹ • Wloc j - Mloc j X)‖ ^ 2 =
        ‖Zj - Optimization.metricProj (Kj : Set _) Zj‖ ^ 2 := by
      rw [Optimization.metricProj_eq_properCone_proj,
        norm_sub_psdCone_proj_eq_norm_psdCone_proj_neg Zj,
        show -Zj = σ⁻¹ • Wloc j - Mloc j X by dsimp [Zj]; abel]
    obtain ⟨hle_j, heq_j⟩ :=
      norm_sub_metricProj_sq_le_and_eq_iff Kj.nonempty Kj.isClosed Kj.convex Zj (hYloc j)
    rw [show Mloc j X - Yloc j - σ⁻¹ • Wloc j = Zj - Yloc j by dsimp [Zj]; abel, hmor]
    rw [Optimization.metricProj_eq_properCone_proj] at hle_j heq_j ⊢; exact ⟨hle_j, heq_j⟩
  have hpoint (X Y : Matrix.SymmFrobenius ι) (hY : Y ∈ P)
      (Yloc : ∀ j, Matrix.SymmFrobenius (κ j)) (hYloc : Yloc ∈ Kset) :
      momAlmSubObj C Q b P Mloc σ y W Wloc X - cConst ≤
        momAlmLagrange C Q b Mloc σ X Y Yloc y W Wloc ∧
      (momAlmLagrange C Q b Mloc σ X Y Yloc y W Wloc =
          momAlmSubObj C Q b P Mloc σ y W Wloc X - cConst ↔
        Y = Optimization.metricProj P (X - σ⁻¹ • W) ∧
          ∀ j : Fin p, Yloc j = (ProperCone.psdCone (κ j)).proj (Mloc j X - σ⁻¹ • Wloc j)) := by
    obtain ⟨hY_le, hY_eq⟩ := hbase X Y hY
    have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (hloc_term X Yloc hYloc j).1
    have hmom_d : momAlmLagrange C Q b Mloc σ X Y Yloc y W Wloc = almLagrange C Q b σ X Y y W +
        (σ / 2) * (∑ j : Fin p, ‖Mloc j X - Yloc j - σ⁻¹ • Wloc j‖ ^ 2) -
        (1 / (2 * σ)) * ∑ j : Fin p, ‖Wloc j‖ ^ 2 := by
      rw [momAlmLagrange_def, almLagrange_eq_completed_square C Q b (ne_of_gt hσ)]; ring
    have hsub_d : momAlmSubObj C Q b P Mloc σ y W Wloc X - cConst =
        (almSubObj C Q b P σ y W X - (1 / (2 * σ)) * ‖y‖ ^ 2 - (1 / (2 * σ)) * ‖W‖ ^ 2) +
        (σ / 2) * (∑ j : Fin p, ‖(ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X)‖ ^ 2) -
        (1 / (2 * σ)) * ∑ j : Fin p, ‖Wloc j‖ ^ 2 := by
      rw [momAlmSubObj_apply]; dsimp [cConst]; ring
    have hσ2 : 0 < σ / 2 := half_pos hσ
    rw [hmom_d, hsub_d]
    refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun ⟨hY_opt, hLoc_opt⟩ ↦ ?_⟩⟩
    · have hY_part : almLagrange C Q b σ X Y y W =
          almSubObj C Q b P σ y W X - (1 / (2 * σ)) * ‖y‖ ^ 2 - (1 / (2 * σ)) * ‖W‖ ^ 2 := by
        nlinarith
      have hsum_part : (∑ j : Fin p, ‖Mloc j X - Yloc j - σ⁻¹ • Wloc j‖ ^ 2) =
          ∑ j : Fin p, ‖(ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X)‖ ^ 2 := by
        nlinarith
      have hall := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ (hloc_term X Yloc hYloc j).1).mp
        hsum_part.symm
      exact ⟨hY_eq.mp hY_part,
        fun j ↦ (hloc_term X Yloc hYloc j).2.mp (hall j (Finset.mem_univ j)).symm⟩
    · rw [hY_eq.mpr hY_opt,
        Finset.sum_congr rfl fun j _ ↦ (hloc_term X Yloc hYloc j).2.mpr (hLoc_opt j)]
  refine ⟨hpoint, fun XTil YTil YTilLoc ↦ ?_⟩
  have hequiv := isMinOn_prod_iff_of_inner_min (Ω := Ω) (S := P ×ˢ Kset)
    (L := fun X w ↦ momAlmLagrange C Q b Mloc σ X w.1 w.2 y W Wloc)
    (φ := momAlmSubObj C Q b P Mloc σ y W Wloc)
    (yOpt := fun X ↦ (Optimization.metricProj P (X - σ⁻¹ • W),
      fun j ↦ (ProperCone.psdCone (κ j)).proj (Mloc j X - σ⁻¹ • Wloc j))) (c := cConst)
    (fun X ↦ ⟨Optimization.metricProj_mem hne hclosed hconv _,
      fun j ↦ (ProperCone.psdCone (κ j)).proj_mem _⟩)
    (fun X ⟨Y, Yloc⟩ ⟨hY, hYloc⟩ ↦ by
      rw [Prod.mk.injEq]; exact (hpoint X Y hY Yloc hYloc).imp_right
        (Iff.trans · (and_congr_right' funext_iff.symm))) XTil (YTil, YTilLoc)
  simpa only [Prod.mk.injEq, funext_iff, and_assoc] using hequiv

/-- Gradient of the reduced Moment-SOS ALM objective `momAlmSubObj`. -/
noncomputable def momAlmSubGrad (C : Matrix.SymmFrobenius ι)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι))
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) (X : Matrix.SymmFrobenius ι) :
    Matrix.SymmFrobenius ι :=
  almSubGrad C Q b P σ y W X - σ • ∑ j : Fin p, LinearMap.adjoint (Mloc j)
    ((ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X))
/-- Unapplied definitional formula for `momAlmSubGrad`. -/
theorem momAlmSubGrad_def (C : Matrix.SymmFrobenius ι)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι))
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) :
    momAlmSubGrad C Q b P Mloc σ y W Wloc = fun X ↦ almSubGrad C Q b P σ y W X -
      σ • ∑ j : Fin p, LinearMap.adjoint (Mloc j)
        ((ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X)) := by
  ext X; dsimp [momAlmSubGrad]
/-- Pointwise evaluation formula for `momAlmSubGrad`. -/
@[simp] theorem momAlmSubGrad_apply (C : Matrix.SymmFrobenius ι)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (P : Set (Matrix.SymmFrobenius ι))
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) (X : Matrix.SymmFrobenius ι) :
    momAlmSubGrad C Q b P Mloc σ y W Wloc X = almSubGrad C Q b P σ y W X -
      σ • ∑ j : Fin p, LinearMap.adjoint (Mloc j)
        ((ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X)) := by dsimp [momAlmSubGrad]

private theorem almSubObj_zero_psdCone_eq {n : Type*} [Fintype n] (σ : ℝ)
    (Wloc Z : Matrix.SymmFrobenius n) :
    almSubObj 0 (0 : Matrix.SymmFrobenius n →ₗ[ℝ] EuclideanSpace ℝ (Fin 0)) 0
        (ProperCone.psdCone n : Set _) σ 0 Wloc Z =
      (σ / 2) * ‖(ProperCone.psdCone n).proj (σ⁻¹ • Wloc - Z)‖ ^ 2 := by
  rw [almSubObj_def, Optimization.metricProj_eq_properCone_proj,
    norm_sub_psdCone_proj_eq_norm_psdCone_proj_neg (Z - σ⁻¹ • Wloc),
    show -(Z - σ⁻¹ • Wloc) = σ⁻¹ • Wloc - Z by abel]; simp
private theorem almSubGrad_zero_psdCone_eq {n : Type*} [Fintype n] (σ : ℝ)
    (Wloc Z : Matrix.SymmFrobenius n) :
    almSubGrad 0 (0 : Matrix.SymmFrobenius n →ₗ[ℝ] EuclideanSpace ℝ (Fin 0)) 0
        (ProperCone.psdCone n : Set _) σ 0 Wloc Z =
      -(σ • (ProperCone.psdCone n).proj (σ⁻¹ • Wloc - Z)) := by
  rw [almSubGrad_apply, Optimization.metricProj_eq_properCone_proj,
    sub_psdCone_proj_eq_neg_psdCone_proj_neg (Z - σ⁻¹ • Wloc),
    show -(Z - σ⁻¹ • Wloc) = σ⁻¹ • Wloc - Z by abel]; simp

/-- `momAlmSubObj` is differentiable everywhere with explicit gradient `momAlmSubGrad`. -/
theorem hasGradientAt_momAlmSubObj (C : Matrix.SymmFrobenius ι)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    {P : Set (Matrix.SymmFrobenius ι)}
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) (σ : ℝ)
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P) (y : EuclideanSpace ℝ d)
    (W : Matrix.SymmFrobenius ι) (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j))
    (X : Matrix.SymmFrobenius ι) :
    HasGradientAt (momAlmSubObj C Q b P Mloc σ y W Wloc)
      (momAlmSubGrad C Q b P Mloc σ y W Wloc X) X := by
  have hbase := (hasGradientAt_almSubObj C Q b (σ := σ) hne hclosed hconv y W X).hasFDerivAt
  have hloc (j : Fin p) : HasFDerivAt (fun Z : Matrix.SymmFrobenius ι ↦
      (σ / 2) * ‖(ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j Z)‖ ^ 2)
      (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius ι) (-(σ • LinearMap.adjoint (Mloc j)
        ((ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X))))) X := by
    let Kj := ProperCone.psdCone (κ j)
    let Q0 : Matrix.SymmFrobenius (κ j) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0) := 0
    have hj_grad := (hasGradientAt_almSubObj 0 Q0 0 (σ := σ) Kj.nonempty Kj.isClosed Kj.convex
      0 (Wloc j) (Mloc j X)).hasFDerivAt
    rw [almSubGrad_zero_psdCone_eq] at hj_grad
    have h1 : HasFDerivAt (fun Z : Matrix.SymmFrobenius ι ↦
          almSubObj 0 Q0 0 (Kj : Set _) σ 0 (Wloc j) (Mloc j Z))
        (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius ι) (-(σ • LinearMap.adjoint (Mloc j)
          ((ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X))))) X := by
      refine (hj_grad.comp X (Mloc j).toContinuousLinearMap.hasFDerivAt).congr_fderiv ?_
      ext V; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        LinearMap.coe_toContinuousLinearMap', inner_neg_left, real_inner_smul_left,
        LinearMap.adjoint_inner_left]
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦
      (almSubObj_zero_psdCone_eq σ (Wloc j) (Mloc j Z)).symm)
  have hsum := HasFDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin p))) ↦ hloc j
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hbase.add hsum).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦ by
    simp [momAlmSubObj_apply, Finset.mul_sum])).congr_fderiv ?_; ext V
  simp only [momAlmSubGrad_apply, add_apply, sum_apply, InnerProductSpace.toDual_apply_apply,
    inner_sub_left, real_inner_smul_left, sum_inner, inner_neg_left]
  rw [Finset.mul_sum, Finset.sum_neg_distrib, ← sub_eq_add_neg]

/-- Global convexity of `momAlmSubObj` when `0 ≤ σ` and `P` is nonempty, closed, and convex. -/
theorem convexOn_momAlmSubObj (C : Matrix.SymmFrobenius ι)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    {P : Set (Matrix.SymmFrobenius ι)}
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) {σ : ℝ}
    (hσ : 0 ≤ σ) (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) :
    ConvexOn ℝ Set.univ (momAlmSubObj C Q b P Mloc σ y W Wloc) := by
  have hbase := convexOn_almSubObj C Q b hσ hne hclosed hconv y W
  have hloc (j : Fin p) : ConvexOn ℝ Set.univ (fun X : Matrix.SymmFrobenius ι ↦
      (σ / 2) * ‖(ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X)‖ ^ 2) := by
    let Kj := ProperCone.psdCone (κ j)
    let Q0 : Matrix.SymmFrobenius (κ j) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0) := 0
    refine ((convexOn_almSubObj 0 Q0 0 hσ Kj.nonempty Kj.isClosed Kj.convex 0
      (Wloc j)).comp_linearMap (Mloc j)).congr fun X _ ↦ ?_
    dsimp only [Function.comp_def]; exact almSubObj_zero_psdCone_eq σ (Wloc j) (Mloc j X)
  have hsum : ConvexOn ℝ Set.univ (fun X : Matrix.SymmFrobenius ι ↦ ∑ j : Fin p,
      (σ / 2) * ‖(ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X)‖ ^ 2) := by
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin p))
      (by simpa using convexOn_const (0 : ℝ) convex_univ) fun j s hjs ih ↦
      ((hloc j).add ih).congr fun X _ ↦ by simp [Finset.sum_insert hjs]
  exact (hbase.add hsum).congr fun X _ ↦ by
    simp only [momAlmSubObj_apply, Finset.mul_sum, Pi.add_apply]

/-- Global Lipschitz continuity of `momAlmSubGrad` when `0 ≤ σ` and `P` is nonempty, closed, and
convex. -/
theorem lipschitzWith_momAlmSubGrad (C : Matrix.SymmFrobenius ι)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    {P : Set (Matrix.SymmFrobenius ι)}
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j)) {σ : ℝ}
    (hσ : 0 ≤ σ) (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) :
    LipschitzWith
      (Real.toNNReal σ * (‖((LinearMap.adjoint Q).comp Q).toContinuousLinearMap‖₊ + 1 +
        ∑ j : Fin p, ‖(LinearMap.adjoint (Mloc j)).toContinuousLinearMap‖₊ *
          ‖(Mloc j).toContinuousLinearMap‖₊))
      (momAlmSubGrad C Q b P Mloc σ y W Wloc) := by
  let L₁ : ℝ≥0 := Real.toNNReal σ * (‖((LinearMap.adjoint Q).comp Q).toContinuousLinearMap‖₊ + 1)
  let Lj : Fin p → ℝ≥0 := fun j ↦
    ‖(LinearMap.adjoint (Mloc j)).toContinuousLinearMap‖₊ * ‖(Mloc j).toContinuousLinearMap‖₊
  have hlip₁ := lipschitzWith_almSubGrad C Q b (σ := σ) hσ hne hclosed hconv y W
  have hterm_bound (X₁ X₂ : Matrix.SymmFrobenius ι) (j : Fin p) :
      ‖LinearMap.adjoint (Mloc j)
          ((ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X₁)) -
        LinearMap.adjoint (Mloc j)
          ((ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X₂))‖ ≤
        (Lj j : ℝ) * ‖X₁ - X₂‖ := by
    set u₁ := (ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X₁)
    set u₂ := (ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X₂)
    let Aj := (LinearMap.adjoint (Mloc j)).toContinuousLinearMap
    let Mj := (Mloc j).toContinuousLinearMap
    rw [← LinearMap.map_sub]
    have h2 : ‖u₁ - u₂‖ ≤ ‖Mloc j (X₂ - X₁)‖ := by
      have hp := (ProperCone.psdCone (κ j)).lipschitzWith_one_proj.dist_le_mul
        (σ⁻¹ • Wloc j - Mloc j X₁) (σ⁻¹ • Wloc j - Mloc j X₂)
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm,
        show (σ⁻¹ • Wloc j - Mloc j X₁) - (σ⁻¹ • Wloc j - Mloc j X₂) = Mloc j (X₂ - X₁) by
          rw [map_sub]; abel] using hp
    have h3 : ‖Mloc j (X₂ - X₁)‖ ≤ ‖Mj‖ * ‖X₁ - X₂‖ := by
      simpa only [Mj, LinearMap.coe_toContinuousLinearMap', norm_sub_rev X₂ X₁] using
        Mj.le_opNorm (X₂ - X₁)
    have h123 : ‖Aj (u₁ - u₂)‖ ≤ (‖Aj‖ * ‖Mj‖) * ‖X₁ - X₂‖ := by
      calc ‖Aj (u₁ - u₂)‖ ≤ ‖Aj‖ * ‖u₁ - u₂‖ := Aj.le_opNorm (u₁ - u₂)
        _ ≤ ‖Aj‖ * (‖Mj‖ * ‖X₁ - X₂‖) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg Aj)
        _ = (‖Aj‖ * ‖Mj‖) * ‖X₁ - X₂‖ := (mul_assoc _ _ _).symm
    simpa only [Lj, Aj, Mj, NNReal.coe_mul, coe_nnNorm, LinearMap.coe_toContinuousLinearMap']
      using h123
  let gTerm : Matrix.SymmFrobenius ι → Matrix.SymmFrobenius ι := fun X ↦
    ∑ j : Fin p, LinearMap.adjoint (Mloc j)
      ((ProperCone.psdCone (κ j)).proj (σ⁻¹ • Wloc j - Mloc j X))
  have hlip₂ : LipschitzWith (Real.toNNReal σ * ∑ j : Fin p, Lj j) (fun X ↦ -(σ • gTerm X)) := by
    refine LipschitzWith.of_dist_le_mul fun X₁ X₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, show -(σ • gTerm X₁) - -(σ • gTerm X₂) =
        -(σ • (gTerm X₁ - gTerm X₂)) by rw [smul_sub]; abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hσ]
    simp only [NNReal.coe_mul, NNReal.coe_sum, Real.coe_toNNReal σ hσ]; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hσ
    dsimp only [gTerm]; rw [← Finset.sum_sub_distrib]
    exact le_trans (le_trans (norm_sum_le _ _)
      (Finset.sum_le_sum fun j _ ↦ hterm_bound X₁ X₂ j)) (Finset.sum_mul _ _ _).symm.le
  have hadd := hlip₁.add hlip₂
  have hconst : L₁ + Real.toNNReal σ * ∑ j : Fin p, Lj j = Real.toNNReal σ *
      (‖((LinearMap.adjoint Q).comp Q).toContinuousLinearMap‖₊ + 1 + ∑ j : Fin p, Lj j) := by
    dsimp [L₁]; rw [← mul_add]
  have hfun : (fun X ↦ almSubGrad C Q b P σ y W X + -(σ • gTerm X)) =
      momAlmSubGrad C Q b P Mloc σ y W Wloc := by
    ext X; simp only [momAlmSubGrad_apply, gTerm, sub_eq_add_neg]
  rwa [hconst, hfun] at hadd

/-- Projected-gradient sufficient decrease and strict descent for `momAlmSubObj`. -/
theorem momAlmSubObj_pg_step_cvx_stop {m : Type*} (C : Matrix.SymmFrobenius ι)
    (A : Matrix m ι ℝ) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) {P : Set (Matrix.SymmFrobenius ι)}
    (Mloc : ∀ j : Fin p, Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius (κ j))
    {σ : ℝ} (hσ : 0 < σ) (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    (Wloc : ∀ j : Fin p, Matrix.SymmFrobenius (κ j)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {XCurr XHat : Matrix.SymmFrobenius ι}
    (hXHat : XHat ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
    (hle : momAlmSubObj C Q b P Mloc σ y W Wloc XHat ≤
      momAlmSubObj C Q b P Mloc σ y W Wloc XCurr) {t : ℝ} (ht_pos : 0 < t)
    (ht_le : t ≤ 2 * δ /
      ((Real.toNNReal σ * (‖((LinearMap.adjoint Q).comp Q).toContinuousLinearMap‖₊ + 1 +
        ∑ j : Fin p, ‖(LinearMap.adjoint (Mloc j)).toContinuousLinearMap‖₊ *
          ‖(Mloc j).toContinuousLinearMap‖₊) : ℝ≥0) : ℝ)) :
    let Ω := (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)
    let XNext := Optimization.metricProj Ω (XHat - t • momAlmSubGrad C Q b P Mloc σ y W Wloc XHat)
    XNext ∈ Ω ∧
      momAlmSubObj C Q b P Mloc σ y W Wloc XNext ≤ momAlmSubObj C Q b P Mloc σ y W Wloc XHat +
        ⟪momAlmSubGrad C Q b P Mloc σ y W Wloc XHat, XNext - XHat⟫_ℝ +
        (δ / t) * ‖XNext - XHat‖ ^ 2 ∧
      momAlmSubObj C Q b P Mloc σ y W Wloc XNext ≤ momAlmSubObj C Q b P Mloc σ y W Wloc XCurr +
        ⟪momAlmSubGrad C Q b P Mloc σ y W Wloc XHat, XNext - XHat⟫_ℝ +
        (δ / t) * ‖XNext - XHat‖ ^ 2 ∧
      momAlmSubObj C Q b P Mloc σ y W Wloc XNext ≤
        momAlmSubObj C Q b P Mloc σ y W Wloc XHat - ((1 - δ) / t) * ‖XNext - XHat‖ ^ 2 ∧
      (XNext ≠ XHat →
        momAlmSubObj C Q b P Mloc σ y W Wloc XNext < momAlmSubObj C Q b P Mloc σ y W Wloc XHat ∧
        momAlmSubObj C Q b P Mloc σ y W Wloc XNext <
          momAlmSubObj C Q b P Mloc σ y W Wloc XCurr) := by
  intro Ω XNext
  have hclΩ : IsClosed Ω := (Submodule.isClosed_of_finiteDimensional (facialSubspace A)).inter
    (ProperCone.psdCone ι).isClosed
  have hcvΩ : Convex ℝ Ω := (facialSubspace A).convex.inter (ProperCone.psdCone ι).convex
  have hgrad := hasGradientAt_momAlmSubObj C Q b Mloc σ hne hclosed hconv y W Wloc
  have hlip := lipschitzWith_momAlmSubGrad C Q b Mloc hσ.le hne hclosed hconv y W Wloc
  have hL : 0 < ((Real.toNNReal σ * (‖((LinearMap.adjoint Q).comp Q).toContinuousLinearMap‖₊ + 1 +
      ∑ j : Fin p, ‖(LinearMap.adjoint (Mloc j)).toContinuousLinearMap‖₊ *
        ‖(Mloc j).toContinuousLinearMap‖₊) : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal σ hσ.le]
    exact mul_pos hσ (by positivity)
  obtain ⟨hmem, hs1, hs2⟩ := pg_step_cvx_stop hclΩ hcvΩ hgrad hlip hL hXHat hle ht_pos ht_le
  obtain ⟨hdesc, hstrict⟩ :=
    pg_step_strict_descent hclΩ hcvΩ hgrad hlip hL hδ hXHat hle ht_pos ht_le
  exact ⟨hmem, hs1, hs2, hdesc, hstrict⟩

end MomentSosALM

end Papers.arxiv_2512_06359
