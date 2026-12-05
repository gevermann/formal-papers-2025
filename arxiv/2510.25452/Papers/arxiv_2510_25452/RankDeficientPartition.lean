module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, Tren M.
   J. T. Baltussen, W. P. M. H. Heemels, "Data-Driven Stabilization Using Prior Knowledge on
   Stabilizability and Controllability", arXiv:2510.25452 (v1),
   https://arxiv.org/abs/2510.25452, DOI: https://doi.org/10.1109/TAC.2026.3740618. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25452.Defs
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Pi

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.Analysis.Matrix.SchurLoewner
import PaperLib.LinearAlgebra.KalmanObservability.RankSupport
import PaperLib.Optimization.Control.DiscreteLyapunov.DiscreteKYPBase
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.DiscreteH2.LqrSdp
import PaperLib.Optimization.Control.DiscreteH2.PinvSpectral

/-!
# Rank-Deficient State-Space Partition, Sufficiency, and Reduced-Order LMI

This module formalizes the rank-deficient state-space decomposition and stabilization results for
`arXiv:2510.25452v1` (*Data-Driven Stabilization Using Prior Knowledge on Stabilizability and
Controllability*):

* The row-space decomposition predicate `IsRowSpaceDecomp`, projected future state matrix
  `rowSpacePlus`, and existence theorem `exists_isRowSpaceDecomp`.
* The rank-deficient range conditions `SatisfiesRankDeficientRangeCond` with both their
  `Submodule` equality formulation and pointwise vector characterization.
* Simultaneous data-driven block upper-triangular decomposition of all systems in
  $\Sigma_{\mathcal{D}} \cap \Sigma_{\mathrm{stab}}$ (`exists_rowSpace_partition_of_range_cond`),
  together with the pseudoinverse identification formula
  $\begin{bmatrix} A_{11} & B_1 \end{bmatrix} = \hat{X}_+ \begin{bmatrix} \hat{X}_- \\ U_-
  \end{bmatrix}^\dagger$.
* Sufficiency of the range conditions for $\Sigma_{\mathrm{stab}}$-informativity
  (`isPkInformative_sigmaStab_of_range_cond`) and feasibility/soundness of the reduced-order
  data-driven LMI (`exists_lmi_and_isSchurStable_of_range_cond`).

## Main declarations

* `IsRowSpaceDecomp`, `exists_isRowSpaceDecomp`, `rowSpacePlus`.
* `SatisfiesRankDeficientRangeCond`, `satisfiesRankDeficientRangeCond_iff`.
* `exists_rowSpace_partition_of_range_cond`.
* `isPkInformative_sigmaStab_of_range_cond`.
* `exists_lmi_of_range_cond`, `isSchurStable_of_lmi_of_range_cond`,
  `exists_lmi_and_isSchurStable_of_range_cond`.

## Source correspondence

Corresponds to `stabilizability.tex`:
* `\label{eq:def:SXhat_-}`, `\label{eq:def:SXhat_+}` (`stabilizability.tex:562-575`):
  `IsRowSpaceDecomp`, `rowSpacePlus`, `exists_isRowSpaceDecomp`.
* `\label{th:3}`, `\label{th:3(a)}`, `\label{th:3(b)}` (`stabilizability.tex:551-560, 794-832`):
  `SatisfiesRankDeficientRangeCond`, `isPkInformative_sigmaStab_of_range_cond`.
* `\label{lem:partition_proof}`, `\label{eq:partition_proof}`,
  `\label{eq:partition_formula_A_11_B1}` (`stabilizability.tex:744-790`):
  `exists_rowSpace_partition_of_range_cond`.
* `\label{prop:K=[K1 K2]}`, `\label{eq:dd_lmi_stab}` (`stabilizability.tex:578-594, 845-907`):
  `exists_lmi_and_isSchurStable_of_range_cond`.
-/

public section

namespace Papers.arxiv_2510_25452

open scoped Matrix

/-! ### 1. Row-space decomposition and range conditions -/

section RowSpaceDecomp

/-- State-space row-space decomposition predicate: `S` is invertible, `XhatMinus` has full row
rank equal to `Xminus.rank`, and `(S * Xminus)` partitioned by `kalmanCtrlBlockEquiv` equals
`fromRows XhatMinus 0`. -/
def IsRowSpaceDecomp {n T : ℕ} (Xminus : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (XhatMinus : Matrix (Fin Xminus.rank) (Fin T) ℝ) : Prop :=
  IsUnit S.det ∧ XhatMinus.rank = Xminus.rank ∧
    (S * Xminus).submatrix
        (kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)) id =
      Matrix.fromRows XhatMinus 0

/-- Definitional unfolding of `IsRowSpaceDecomp`. -/
theorem isRowSpaceDecomp_def {n T : ℕ} (Xminus : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (XhatMinus : Matrix (Fin Xminus.rank) (Fin T) ℝ) :
    IsRowSpaceDecomp Xminus S XhatMinus =
      (IsUnit S.det ∧ XhatMinus.rank = Xminus.rank ∧
        (S * Xminus).submatrix
            (kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)) id =
          Matrix.fromRows XhatMinus 0) := by
  rfl

/-- Characterization of `IsRowSpaceDecomp`. -/
@[simp, grind =]
theorem isRowSpaceDecomp_iff {n T : ℕ} {Xminus : Matrix (Fin n) (Fin T) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} {XhatMinus : Matrix (Fin Xminus.rank) (Fin T) ℝ} :
    IsRowSpaceDecomp Xminus S XhatMinus ↔
      IsUnit S.det ∧ XhatMinus.rank = Xminus.rank ∧
        (S * Xminus).submatrix
            (kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)) id =
          Matrix.fromRows XhatMinus 0 := by
  rfl

/-- Every matrix `Xminus` admits an invertible state-space transformation `S` and full-row-rank
factor `XhatMinus` satisfying `IsRowSpaceDecomp`. -/
theorem exists_isRowSpaceDecomp {n T : ℕ} (Xminus : Matrix (Fin n) (Fin T) ℝ) :
    ∃ (S : Matrix (Fin n) (Fin n) ℝ) (XhatMinus : Matrix (Fin Xminus.rank) (Fin T) ℝ),
      IsRowSpaceDecomp Xminus S XhatMinus :=
  exists_rowSpace_decomp Xminus

/-- Top `Xminus.rank` rows of `S * Xplus` under the block partition `kalmanCtrlBlockEquiv`. -/
noncomputable def rowSpacePlus {n T : ℕ} (Xminus : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Xplus : Matrix (Fin n) (Fin T) ℝ) :
    Matrix (Fin Xminus.rank) (Fin T) ℝ :=
  ((S * Xplus).submatrix
    (kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)) id).toRows₁

/-- Definitional unfolding of `rowSpacePlus`. -/
theorem rowSpacePlus_def {n T : ℕ} (Xminus : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Xplus : Matrix (Fin n) (Fin T) ℝ) :
    rowSpacePlus Xminus S Xplus =
      ((S * Xplus).submatrix
        (kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)) id).toRows₁ := by
  rfl

/-- Entrywise evaluation of `rowSpacePlus`. -/
@[simp, grind =]
theorem rowSpacePlus_apply {n T : ℕ} (Xminus : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Xplus : Matrix (Fin n) (Fin T) ℝ)
    (i : Fin Xminus.rank) (t : Fin T) :
    rowSpacePlus Xminus S Xplus i t =
      (S * Xplus)
        (kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height) (Sum.inl i)) t := by
  rfl

/-- Rank-deficient range conditions: $\mathrm{im}\, X_+ \subseteq \mathrm{im}\, X_-$ and
$\mathrm{im}\,\begin{bmatrix} X_- \\ U_- \end{bmatrix} = \mathrm{im}\, X_- \times
\mathbb{R}^m$. -/
def SatisfiesRankDeficientRangeCond {n m T : ℕ} (Xminus : Matrix (Fin n) (Fin T) ℝ)
    (Uminus : Matrix (Fin m) (Fin T) ℝ) (Xplus : Matrix (Fin n) (Fin T) ℝ) : Prop :=
  LinearMap.range Xplus.mulVecLin ≤ LinearMap.range Xminus.mulVecLin ∧
    LinearMap.range (Matrix.fromRows Xminus Uminus).mulVecLin =
      Submodule.map (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).symm.toLinearMap
        ((LinearMap.range Xminus.mulVecLin).prod ⊤)

/-- Definitional unfolding of `SatisfiesRankDeficientRangeCond`. -/
theorem satisfiesRankDeficientRangeCond_def {n m T : ℕ} (Xminus : Matrix (Fin n) (Fin T) ℝ)
    (Uminus : Matrix (Fin m) (Fin T) ℝ) (Xplus : Matrix (Fin n) (Fin T) ℝ) :
    SatisfiesRankDeficientRangeCond Xminus Uminus Xplus =
      (LinearMap.range Xplus.mulVecLin ≤ LinearMap.range Xminus.mulVecLin ∧
        LinearMap.range (Matrix.fromRows Xminus Uminus).mulVecLin =
          Submodule.map
            (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).symm.toLinearMap
            ((LinearMap.range Xminus.mulVecLin).prod ⊤)) := by
  rfl

/-- Pointwise characterization of `SatisfiesRankDeficientRangeCond`: the column space of `Xplus`
is contained in that of `Xminus`, and `(x, u)` lies in the column space of `fromRows Xminus Uminus`
if and only if `x` lies in the column space of `Xminus`. -/
theorem satisfiesRankDeficientRangeCond_iff {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} :
    SatisfiesRankDeficientRangeCond Xminus Uminus Xplus ↔
      LinearMap.range Xplus.mulVecLin ≤ LinearMap.range Xminus.mulVecLin ∧
      ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
        (∃ w : Fin T → ℝ, Xminus *ᵥ w = x ∧ Uminus *ᵥ w = u) ↔
          x ∈ LinearMap.range Xminus.mulVecLin := by
  rw [satisfiesRankDeficientRangeCond_def]
  refine and_congr_right fun _ ↦ ?_
  let eqv := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ
  have hmem : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
      Sum.elim x u ∈ LinearMap.range (Matrix.fromRows Xminus Uminus).mulVecLin ↔
        ∃ w : Fin T → ℝ, Xminus *ᵥ w = x ∧ Uminus *ᵥ w = u := by
    intro x u
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, funext fun i ↦ congrFun hw (Sum.inl i), funext fun j ↦ congrFun hw (Sum.inr j)⟩
    · rintro ⟨w, hx, hu⟩
      exact ⟨w, by ext (i | j) <;> [exact congrFun hx i; exact congrFun hu j]⟩
  have hmap : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
      Sum.elim x u ∈ Submodule.map eqv.symm.toLinearMap
          ((LinearMap.range Xminus.mulVecLin).prod ⊤) ↔
        x ∈ LinearMap.range Xminus.mulVecLin := by
    intro x u
    have hsymm : eqv.symm (x, u) = Sum.elim x u := by
      ext (i | j) <;> rfl
    rw [← hsymm, Submodule.mem_map_equiv]
    simp [Submodule.mem_prod]
  constructor
  · intro h x u
    have heq := SetLike.ext_iff.mp h (Sum.elim x u)
    rw [hmem, hmap] at heq
    exact heq
  · intro h
    ext y
    have hy : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := by
      ext (i | j) <;> rfl
    rw [hy, hmem, hmap]
    exact h _ _

end RowSpaceDecomp

/-! ### 2. Simultaneous block partition lemma -/

section PartitionLemma

private lemma submatrix_mul_equiv_left {α β γ δ : Type*} [Fintype γ]
    (e : δ ≃ β) (M : Matrix β γ ℝ) (N : Matrix γ α ℝ) :
    (M * N).submatrix e id = M.submatrix e id * N := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.mul_apply]

private lemma submatrix_mul_equiv_mid {α β γ δ₁ δ₂ : Type*} [Fintype β] [Fintype δ₂]
    (e₁ : δ₁ ≃ α) (e₂ : δ₂ ≃ β) (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).submatrix e₁ id = M.submatrix e₁ e₂ * N.submatrix e₂ id := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  exact (Equiv.sum_comp e₂ (fun b ↦ M (e₁ i) b * N b j)).symm

private lemma submatrix_mul_equiv_both {α β γ δ₁ δ₂ δ₃ : Type*} [Fintype β] [Fintype δ₂]
    (e₁ : δ₁ ≃ α) (e₂ : δ₂ ≃ β) (e₃ : δ₃ ≃ γ) (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).submatrix e₁ e₃ = M.submatrix e₁ e₂ * N.submatrix e₂ e₃ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e₂ (fun b ↦ M (e₁ i) b * N b (e₃ j))).symm

private lemma fromRows_add {α β₁ β₂ γ : Type*} [Add γ]
    (A₁ : Matrix β₁ α γ) (B₁ : Matrix β₂ α γ) (A₂ : Matrix β₁ α γ) (B₂ : Matrix β₂ α γ) :
    Matrix.fromRows A₁ B₁ + Matrix.fromRows A₂ B₂ = Matrix.fromRows (A₁ + A₂) (B₁ + B₂) := by
  ext (i | j) t <;> simp

private lemma submatrix_S_mul_Xplus_eq_fromRows {n T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Xplus : Matrix (Fin n) (Fin T) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} {XhatMinus : Matrix (Fin Xminus.rank) (Fin T) ℝ}
    (hdecomp : IsRowSpaceDecomp Xminus S XhatMinus)
    (hsub : LinearMap.range Xplus.mulVecLin ≤ LinearMap.range Xminus.mulVecLin) :
    (S * Xplus).submatrix
        (kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)) id =
      Matrix.fromRows (rowSpacePlus Xminus S Xplus) 0 := by
  let e := kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)
  have hSX : (S * Xminus).submatrix e id = Matrix.fromRows XhatMinus 0 :=
    (isRowSpaceDecomp_iff.mp hdecomp).2.2
  ext (i | j) t
  · rfl
  · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromRows_apply_inr, Matrix.zero_apply]
    have hcol : Xplus *ᵥ Pi.single t (1 : ℝ) ∈ LinearMap.range Xplus.mulVecLin :=
      ⟨Pi.single t 1, rfl⟩
    obtain ⟨w, hw⟩ := hsub hcol
    change Xminus *ᵥ w = Xplus *ᵥ Pi.single t 1 at hw
    have hXt : (S * Xplus) (e (Sum.inr j)) t =
        (S *ᵥ (Xplus *ᵥ Pi.single t 1)) (e (Sum.inr j)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single, op_smul_eq_smul, one_smul]
      rfl
    rw [hXt, ← hw, Matrix.mulVec_mulVec]
    change ∑ k : Fin T, (S * Xminus) (e (Sum.inr j)) k * w k = 0
    have hrow : ∀ k : Fin T, (S * Xminus) (e (Sum.inr j)) k = 0 := by
      intro k
      have hk := congrFun (congrFun hSX (Sum.inr j)) k
      simpa [e] using hk
    simp [hrow]

private lemma injective_vecMul_fromRows_of_range_cond {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} {XhatMinus : Matrix (Fin Xminus.rank) (Fin T) ℝ}
    (hdecomp : IsRowSpaceDecomp Xminus S XhatMinus)
    (hrange : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
      (∃ w : Fin T → ℝ, Xminus *ᵥ w = x ∧ Uminus *ᵥ w = u) ↔
        x ∈ LinearMap.range Xminus.mulVecLin) :
    Function.Injective (Matrix.fromRows XhatMinus Uminus).vecMul := by
  let e := kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)
  have hrank : XhatMinus.rank = Xminus.rank := (isRowSpaceDecomp_iff.mp hdecomp).2.1
  have hSX : (S * Xminus).submatrix e id = Matrix.fromRows XhatMinus 0 :=
    (isRowSpaceDecomp_iff.mp hdecomp).2.2
  have hker : LinearMap.ker (Matrix.fromRows XhatMinus Uminus).vecMulLinear = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hv
    let v₁ : Fin Xminus.rank → ℝ := v ∘ Sum.inl
    let v₂ : Fin m → ℝ := v ∘ Sum.inr
    have hv_eq : v = Sum.elim v₁ v₂ := by ext (i | j) <;> rfl
    have hsum : v₁ ᵥ* XhatMinus + v₂ ᵥ* Uminus = 0 := by
      ext t
      have ht := congrFun hv t
      rw [hv_eq] at ht
      simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using ht
    obtain ⟨w, hwX, hwU⟩ := (hrange 0 v₂).mpr (Submodule.zero_mem _)
    have hwXhat : XhatMinus *ᵥ w = 0 := by
      ext i
      have hrow : ∀ t : Fin T, XhatMinus i t = (S * Xminus) (e (Sum.inl i)) t := by
        intro t
        have ht := congrFun (congrFun hSX (Sum.inl i)) t
        simpa [e] using ht.symm
      calc (XhatMinus *ᵥ w) i = ∑ t : Fin T, (S * Xminus) (e (Sum.inl i)) t * w t := by
            simp [Matrix.mulVec, dotProduct, hrow]
        _ = ((S * Xminus) *ᵥ w) (e (Sum.inl i)) := rfl
        _ = (S *ᵥ (Xminus *ᵥ w)) (e (Sum.inl i)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hwX, Matrix.mulVec_zero, Pi.zero_apply]
    have hv₂_dot : v₂ ⬝ᵥ v₂ = 0 := by
      calc v₂ ⬝ᵥ v₂ = v₁ ⬝ᵥ (XhatMinus *ᵥ w) + v₂ ⬝ᵥ (Uminus *ᵥ w) := by
            rw [hwXhat, hwU, dotProduct_zero, zero_add]
        _ = (v₁ ᵥ* XhatMinus + v₂ ᵥ* Uminus) ⬝ᵥ w := by
            rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, add_dotProduct]
        _ = 0 := by rw [hsum, zero_dotProduct]
    have hv₂ : v₂ = 0 := dotProduct_self_eq_zero.mp hv₂_dot
    have hv₁_vec : v₁ ᵥ* XhatMinus = 0 := by
      simpa [hv₂, Matrix.zero_vecMul] using hsum
    have hker_bot : LinearMap.ker XhatMinus.vecMulLinear = ⊥ := by
      rw [← Submodule.finrank_eq_zero (R := ℝ), Matrix.finrank_ker_vecMulLinear_eq,
        Fintype.card_fin, hrank, Nat.sub_self]
    have hv₁_mem : v₁ ∈ LinearMap.ker XhatMinus.vecMulLinear := by
      rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply]
      exact hv₁_vec
    rw [hker_bot, Submodule.mem_bot] at hv₁_mem
    rw [hv_eq, hv₁_mem, hv₂]
    ext (i | j) <;> rfl
  exact LinearMap.ker_eq_bot.mp hker

private lemma mul_pinv_eq_one_of_vecMul_injective {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.vecMul) :
    A * A.pinv = 1 := by
  classical
  ext i j
  have hrow : (A * A.pinv) i ᵥ* A = (1 : Matrix m m ℝ) i ᵥ* A := by
    ext k
    have h1 := congrFun (congrFun (Matrix.mul_pinv_mul_self A) i) k
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.one_apply] using h1
  exact congrFun (hA hrow) j

private lemma isStabilizable_submatrix_equiv {n₁ n₂ m : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m]
    (e : n₁ ≃ n₂) (A : Matrix n₂ n₂ ℝ) (B : Matrix n₂ m ℝ) :
    Matrix.IsStabilizable (A.submatrix e e) (B.submatrix e id) ↔ Matrix.IsStabilizable A B := by
  simp only [← exists_isSchurStable_add_iff_isStabilizable]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K.submatrix id e.symm, ?_⟩
    have hsub : (A + B * K.submatrix id e.symm).submatrix e e =
        A.submatrix e e + B.submatrix e id * K := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.mul_apply]
    have hreidx : Matrix.reindex e.symm e.symm (A + B * K.submatrix id e.symm) =
        A.submatrix e e + B.submatrix e id * K := by
      simpa [Matrix.reindex_apply] using hsub
    exact (Matrix.isSchurStable_reindex e.symm _).mp (hreidx ▸ hK)
  · rintro ⟨K, hK⟩
    refine ⟨K.submatrix id e, ?_⟩
    have hsub : (A + B * K).submatrix e e =
        A.submatrix e e + B.submatrix e id * K.submatrix id e := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.mul_apply]
    have hreidx : Matrix.reindex e.symm e.symm (A + B * K) =
        A.submatrix e e + B.submatrix e id * K.submatrix id e := by
      simpa [Matrix.reindex_apply] using hsub
    rw [← hreidx]
    exact (Matrix.isSchurStable_reindex e.symm _).mpr hK

private lemma partition_equations_of_mem_sigmaD {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {XhatMinus : Matrix (Fin Xminus.rank) (Fin T) ℝ}
    (hAB : (A, B) ∈ SigmaD Xminus Uminus Xplus)
    (hdecomp : IsRowSpaceDecomp Xminus S XhatMinus)
    (hrange : SatisfiesRankDeficientRangeCond Xminus Uminus Xplus) :
    let e := kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)
    let XhatPlus := rowSpacePlus Xminus S Xplus
    let Ablk := (S * A * S⁻¹).submatrix e e
    let Bblk := (S * B).submatrix e id
    Ablk.toBlocks₂₁ = 0 ∧ Bblk.toRows₂ = 0 ∧
      XhatPlus = Ablk.toBlocks₁₁ * XhatMinus + Bblk.toRows₁ * Uminus ∧
      Matrix.fromCols Ablk.toBlocks₁₁ Bblk.toRows₁ =
        XhatPlus * (Matrix.fromRows XhatMinus Uminus).pinv := by
  intro e XhatPlus Ablk Bblk
  let r := Xminus.rank
  have hSdet : IsUnit S.det := (isRowSpaceDecomp_iff.mp hdecomp).1
  have hSX : (S * Xminus).submatrix e id = Matrix.fromRows XhatMinus 0 :=
    (isRowSpaceDecomp_iff.mp hdecomp).2.2
  obtain ⟨hsub_range, hpt_range⟩ := satisfiesRankDeficientRangeCond_iff.mp hrange
  have hSXplus : (S * Xplus).submatrix e id = Matrix.fromRows XhatPlus 0 :=
    submatrix_S_mul_Xplus_eq_fromRows hdecomp hsub_range
  have hD : Xplus = A * Xminus + B * Uminus := (mem_sigmaD_iff.mp hAB)
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hS_eq : S * Xplus = (S * A * S⁻¹) * (S * Xminus) + (S * B) * Uminus := by
    calc S * Xplus = S * (A * Xminus + B * Uminus) := by rw [hD]
      _ = S * A * Xminus + S * B * Uminus := by
          rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (S * A * S⁻¹) * (S * Xminus) + (S * B) * Uminus := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc S⁻¹ S Xminus, hSinvS, Matrix.one_mul]
  have hblk_eq : Matrix.fromRows XhatPlus 0 =
      Ablk * Matrix.fromRows XhatMinus 0 + Bblk * Uminus := by
    have hsub_eq := congrArg (fun M : Matrix (Fin n) (Fin T) ℝ ↦ M.submatrix e id) hS_eq
    rw [hSXplus] at hsub_eq
    have hadd : ((S * A * S⁻¹) * (S * Xminus) + (S * B) * Uminus).submatrix e id =
        Ablk * (S * Xminus).submatrix e id + Bblk * Uminus := by
      rw [Matrix.submatrix_add, Pi.add_apply, Pi.add_apply,
        submatrix_mul_equiv_mid e e (S * A * S⁻¹) (S * Xminus),
        submatrix_mul_equiv_left e (S * B) Uminus]
    rw [hadd, hSX] at hsub_eq
    exact hsub_eq
  have hAblk_eq : Ablk =
      Matrix.fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ Ablk.toBlocks₂₁ Ablk.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks Ablk).symm
  have hBblk_eq : Bblk = Matrix.fromRows Bblk.toRows₁ Bblk.toRows₂ :=
    (Matrix.fromRows_toRows Bblk).symm
  have hrhs_eq : Ablk * Matrix.fromRows XhatMinus 0 + Bblk * Uminus =
      Matrix.fromRows (Ablk.toBlocks₁₁ * XhatMinus + Bblk.toRows₁ * Uminus)
        (Ablk.toBlocks₂₁ * XhatMinus + Bblk.toRows₂ * Uminus) := by
    conv_lhs => rw [hAblk_eq, hBblk_eq]
    rw [Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero,
      Matrix.fromRows_mul, fromRows_add]
  rw [hrhs_eq] at hblk_eq
  have htop : XhatPlus = Ablk.toBlocks₁₁ * XhatMinus + Bblk.toRows₁ * Uminus := by
    ext i t
    simpa using congrFun (congrFun hblk_eq (Sum.inl i)) t
  have hbot : (0 : Matrix (Fin (n - r)) (Fin T) ℝ) =
      Ablk.toBlocks₂₁ * XhatMinus + Bblk.toRows₂ * Uminus := by
    ext j t
    simpa using congrFun (congrFun hblk_eq (Sum.inr j)) t
  have hinj : Function.Injective (Matrix.fromRows XhatMinus Uminus).vecMul :=
    injective_vecMul_fromRows_of_range_cond hdecomp hpt_range
  have hpinv : Matrix.fromRows XhatMinus Uminus * (Matrix.fromRows XhatMinus Uminus).pinv = 1 :=
    mul_pinv_eq_one_of_vecMul_injective hinj
  have hbot_mul : Matrix.fromCols Ablk.toBlocks₂₁ Bblk.toRows₂ *
      Matrix.fromRows XhatMinus Uminus = 0 := by
    rw [Matrix.fromCols_mul_fromRows, ← hbot]
  have hbot_zero : Matrix.fromCols Ablk.toBlocks₂₁ Bblk.toRows₂ = 0 := by
    calc Matrix.fromCols Ablk.toBlocks₂₁ Bblk.toRows₂
        = Matrix.fromCols Ablk.toBlocks₂₁ Bblk.toRows₂ *
            (Matrix.fromRows XhatMinus Uminus * (Matrix.fromRows XhatMinus Uminus).pinv) := by
          rw [hpinv, Matrix.mul_one]
      _ = (Matrix.fromCols Ablk.toBlocks₂₁ Bblk.toRows₂ * Matrix.fromRows XhatMinus Uminus) *
            (Matrix.fromRows XhatMinus Uminus).pinv := by
          rw [Matrix.mul_assoc]
      _ = 0 := by rw [hbot_mul, Matrix.zero_mul]
  have hA21 : Ablk.toBlocks₂₁ = 0 := by
    ext j i
    simpa using congrFun (congrFun hbot_zero j) (Sum.inl i)
  have hB2 : Bblk.toRows₂ = 0 := by
    ext j k
    simpa using congrFun (congrFun hbot_zero j) (Sum.inr k)
  have htop_mul : Matrix.fromCols Ablk.toBlocks₁₁ Bblk.toRows₁ *
      Matrix.fromRows XhatMinus Uminus = XhatPlus := by
    rw [Matrix.fromCols_mul_fromRows, ← htop]
  have hformula : Matrix.fromCols Ablk.toBlocks₁₁ Bblk.toRows₁ =
      XhatPlus * (Matrix.fromRows XhatMinus Uminus).pinv := by
    calc Matrix.fromCols Ablk.toBlocks₁₁ Bblk.toRows₁
        = Matrix.fromCols Ablk.toBlocks₁₁ Bblk.toRows₁ *
            (Matrix.fromRows XhatMinus Uminus * (Matrix.fromRows XhatMinus Uminus).pinv) := by
          rw [hpinv, Matrix.mul_one]
      _ = (Matrix.fromCols Ablk.toBlocks₁₁ Bblk.toRows₁ * Matrix.fromRows XhatMinus Uminus) *
            (Matrix.fromRows XhatMinus Uminus).pinv := by
          rw [Matrix.mul_assoc]
      _ = XhatPlus * (Matrix.fromRows XhatMinus Uminus).pinv := by rw [htop_mul]
  exact ⟨hA21, hB2, htop, hformula⟩

/-- Simultaneous data-driven state-space partition for rank-deficient state data: under the range
conditions, any `S` satisfying `IsRowSpaceDecomp` block upper-triangularizes every pair
`(A, B) ∈ SigmaD ∩ SigmaStab` into a stabilizable subsystem `(A₁₁, B₁)` determined explicitly by
the pseudoinverse formula `fromCols A₁₁ B₁ = rowSpacePlus Xminus S Xplus * (fromRows XhatMinus
Uminus).pinv` and an autonomous Schur-stable block `A₂₂`. -/
theorem exists_rowSpace_partition_of_range_cond {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {XhatMinus : Matrix (Fin Xminus.rank) (Fin T) ℝ}
    (hAB : (A, B) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m)
    (hdecomp : IsRowSpaceDecomp Xminus S XhatMinus)
    (hrange : SatisfiesRankDeficientRangeCond Xminus Uminus Xplus) :
    let r := Xminus.rank
    let e := kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)
    let XhatPlus := rowSpacePlus Xminus S Xplus
    ∃ (A₁₁ : Matrix (Fin r) (Fin r) ℝ) (A₁₂ : Matrix (Fin r) (Fin (n - r)) ℝ)
      (A₂₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (B₁ : Matrix (Fin r) (Fin m) ℝ),
      (S * A * S⁻¹).submatrix e e = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ ∧
      (S * B).submatrix e id = Matrix.fromRows B₁ 0 ∧
      Matrix.IsStabilizable A₁₁ B₁ ∧
      A₂₂.IsSchurStable ∧
      Matrix.fromCols A₁₁ B₁ = XhatPlus * (Matrix.fromRows XhatMinus Uminus).pinv := by
  intro r e XhatPlus
  obtain ⟨hA21, hB2, _, hformula⟩ := partition_equations_of_mem_sigmaD hAB.1 hdecomp hrange
  let Ablk := (S * A * S⁻¹).submatrix e e
  let Bblk := (S * B).submatrix e id
  have hAblk : Ablk = Matrix.fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 Ablk.toBlocks₂₂ := by
    calc Ablk = Matrix.fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ Ablk.toBlocks₂₁
          Ablk.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks Ablk).symm
      _ = Matrix.fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 Ablk.toBlocks₂₂ := by rw [hA21]
  have hBblk : Bblk = Matrix.fromRows Bblk.toRows₁ 0 := by
    calc Bblk = Matrix.fromRows Bblk.toRows₁ Bblk.toRows₂ := (Matrix.fromRows_toRows Bblk).symm
      _ = Matrix.fromRows Bblk.toRows₁ 0 := by rw [hB2]
  have hSdet : IsUnit S.det := (isRowSpaceDecomp_iff.mp hdecomp).1
  have hconj : Matrix.IsStabilizable (S * A * S⁻¹) (S * B) :=
    (isStabilizable_conj hSdet).mpr (mem_sigmaStab_iff.mp hAB.2)
  have hsub_stab : Matrix.IsStabilizable Ablk Bblk :=
    (isStabilizable_submatrix_equiv e (S * A * S⁻¹) (S * B)).mpr hconj
  rw [hAblk, hBblk, isStabilizable_fromBlocks_zero₂₁_zero] at hsub_stab
  exact ⟨Ablk.toBlocks₁₁, Ablk.toBlocks₁₂, Ablk.toBlocks₂₂, Bblk.toRows₁,
    hAblk, hBblk, hsub_stab.1, hsub_stab.2, hformula⟩

end PartitionLemma

/-! ### 3. Sufficiency for $\Sigma_{\mathrm{stab}}$-informativity and reduced-order LMI -/

section SufficiencyAndLMI

private lemma conj_closedLoop_submatrix_eq {n m r : ℕ} (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    {S : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A₁₁ : Matrix (Fin r) (Fin r) ℝ} {A₁₂ : Matrix (Fin r) (Fin (n - r)) ℝ}
    {A₂₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {B₁ : Matrix (Fin r) (Fin m) ℝ}
    (hA : (S * A * S⁻¹).submatrix e e = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂)
    (hB : (S * B).submatrix e id = Matrix.fromRows B₁ 0)
    (K₁ : Matrix (Fin m) (Fin r) ℝ) (K₂ : Matrix (Fin m) (Fin (n - r)) ℝ)
    {K : Matrix (Fin m) (Fin n) ℝ} (hK : (K * S⁻¹).submatrix id e = Matrix.fromCols K₁ K₂) :
    (S * (A + B * K) * S⁻¹).submatrix e e =
      Matrix.fromBlocks (A₁₁ + B₁ * K₁) (A₁₂ + B₁ * K₂) 0 A₂₂ := by
  have hconj : S * (A + B * K) * S⁻¹ = S * A * S⁻¹ + (S * B) * (K * S⁻¹) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [hconj, Matrix.submatrix_add, Pi.add_apply, Pi.add_apply,
    submatrix_mul_equiv_both e (Equiv.refl (Fin m)) e (S * B) (K * S⁻¹),
    Equiv.coe_refl, hA, hB, hK, Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul,
    Matrix.fromBlocks_add, add_zero, add_zero]

private lemma isSchurStable_of_block_stabilizer {n m r : ℕ} (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hSdet : IsUnit S.det)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A₁₁ : Matrix (Fin r) (Fin r) ℝ} {A₁₂ : Matrix (Fin r) (Fin (n - r)) ℝ}
    {A₂₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {B₁ : Matrix (Fin r) (Fin m) ℝ}
    (hA : (S * A * S⁻¹).submatrix e e = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂)
    (hB : (S * B).submatrix e id = Matrix.fromRows B₁ 0)
    (K₁ : Matrix (Fin m) (Fin r) ℝ) (K₂ : Matrix (Fin m) (Fin (n - r)) ℝ)
    {K : Matrix (Fin m) (Fin n) ℝ} (hK : (K * S⁻¹).submatrix id e = Matrix.fromCols K₁ K₂)
    (h11 : (A₁₁ + B₁ * K₁).IsSchurStable) (h22 : A₂₂.IsSchurStable) :
    (A + B * K).IsSchurStable := by
  have hblk : ((S * (A + B * K) * S⁻¹).submatrix e e).IsSchurStable := by
    rw [conj_closedLoop_submatrix_eq e hA hB K₁ K₂ hK, Matrix.isSchurStable_fromBlocks]
    exact ⟨h11, h22⟩
  have hreidx : Matrix.reindex e.symm e.symm (S * (A + B * K) * S⁻¹) =
      (S * (A + B * K) * S⁻¹).submatrix e e := by
    ext i j
    simp [Matrix.reindex_apply]
  have hconj_stab : (S * (A + B * K) * S⁻¹).IsSchurStable :=
    (Matrix.isSchurStable_reindex e.symm _).mp (hreidx ▸ hblk)
  exact (Matrix.isSchurStable_conj hSdet).mp hconj_stab

/-- Sufficiency direction of $\Sigma_{\mathrm{stab}}$-informativity for stabilization: if
`(Atrue, Btrue) ∈ SigmaD ∩ SigmaStab` and `SatisfiesRankDeficientRangeCond` holds, then
`(Xminus, Uminus, Xplus)` is $\Sigma_{\mathrm{stab}}$-informative for stabilization. -/
theorem isPkInformative_sigmaStab_of_range_cond {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} {Atrue : Matrix (Fin n) (Fin n) ℝ}
    {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (htrue : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m)
    (hrange : SatisfiesRankDeficientRangeCond Xminus Uminus Xplus) :
    IsPkInformativeForStabilization Xminus Uminus Xplus (SigmaStab n m) := by
  obtain ⟨S, XhatMinus, hdecomp⟩ := exists_isRowSpaceDecomp Xminus
  have hSdet : IsUnit S.det := (isRowSpaceDecomp_iff.mp hdecomp).1
  let r := Xminus.rank
  let e := kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)
  let XhatPlus := rowSpacePlus Xminus S Xplus
  obtain ⟨Atrue₁₁, Atrue₁₂, Atrue₂₂, Btrue₁, hAtrue, hBtrue, _, _, hformula_true⟩ :=
    exists_rowSpace_partition_of_range_cond htrue hdecomp hrange
  obtain ⟨K, hK_true⟩ := mem_sigmaStab_iff_exists_add.mp htrue.2
  let K₁ : Matrix (Fin m) (Fin r) ℝ := ((K * S⁻¹).submatrix id e).toCols₁
  let K₂ : Matrix (Fin m) (Fin (n - r)) ℝ := ((K * S⁻¹).submatrix id e).toCols₂
  have hK_sub : (K * S⁻¹).submatrix id e = Matrix.fromCols K₁ K₂ :=
    (Matrix.fromCols_toCols _).symm
  have hK_conj : ((S * (Atrue + Btrue * K) * S⁻¹).submatrix e e).IsSchurStable := by
    have hreidx : Matrix.reindex e.symm e.symm (S * (Atrue + Btrue * K) * S⁻¹) =
        (S * (Atrue + Btrue * K) * S⁻¹).submatrix e e := by
      ext i j
      simp [Matrix.reindex_apply]
    rw [← hreidx, Matrix.isSchurStable_reindex]
    exact (Matrix.isSchurStable_conj hSdet).mpr hK_true
  rw [conj_closedLoop_submatrix_eq e hAtrue hBtrue K₁ K₂ hK_sub,
    Matrix.isSchurStable_fromBlocks] at hK_conj
  have hK1_true : (Atrue₁₁ + Btrue₁ * K₁).IsSchurStable := hK_conj.1
  rw [isPkInformativeForStabilization_iff]
  refine ⟨K, fun A B hAB ↦ ?_⟩
  obtain ⟨A₁₁, A₁₂, A₂₂, B₁, hA, hB, _, hA22, hformula⟩ :=
    exists_rowSpace_partition_of_range_cond hAB hdecomp hrange
  have hcols : Matrix.fromCols A₁₁ B₁ = Matrix.fromCols Atrue₁₁ Btrue₁ :=
    hformula.trans hformula_true.symm
  have hA11 : A₁₁ = Atrue₁₁ := by
    ext i j
    simpa using congrFun (congrFun hcols i) (Sum.inl j)
  have hB1 : B₁ = Btrue₁ := by
    ext i k
    simpa using congrFun (congrFun hcols i) (Sum.inr k)
  have h11 : (A₁₁ + B₁ * K₁).IsSchurStable := by
    rw [hA11, hB1]
    exact hK1_true
  exact isSchurStable_of_block_stabilizer e hSdet hA hB K₁ K₂ hK_sub h11 hA22

/-- Feasibility of the reduced-order data-driven stabilization LMI under the rank-deficient
range conditions. -/
theorem exists_lmi_of_range_cond {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} {Atrue : Matrix (Fin n) (Fin n) ℝ}
    {Btrue : Matrix (Fin n) (Fin m) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {XhatMinus : Matrix (Fin Xminus.rank) (Fin T) ℝ}
    (htrue : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m)
    (hrange : SatisfiesRankDeficientRangeCond Xminus Uminus Xplus)
    (hdecomp : IsRowSpaceDecomp Xminus S XhatMinus) :
    let r := Xminus.rank
    let XhatPlus := rowSpacePlus Xminus S Xplus
    ∃ Θ : Matrix (Fin T) (Fin r) ℝ,
      (XhatMinus * Θ).IsSymm ∧
      (Matrix.fromBlocks (XhatMinus * Θ) (XhatPlus * Θ) ((XhatPlus * Θ)ᵀ)
        (XhatMinus * Θ)).PosDef := by
  intro r XhatPlus
  obtain ⟨A₁₁, _, _, B₁, _, _, hstab, _, hformula⟩ :=
    exists_rowSpace_partition_of_range_cond htrue hdecomp hrange
  obtain ⟨K₁, hK₁⟩ := exists_isSchurStable_add_iff_isStabilizable.mpr hstab
  let M : Matrix (Fin r) (Fin r) ℝ := A₁₁ + B₁ * K₁
  have hMt : Mᵀ.IsSchurStable := hK₁.transpose
  let P : Matrix (Fin r) (Fin r) ℝ := Matrix.steinSeries Mᵀ (1 : Matrix (Fin r) (Fin r) ℝ)
  have hP_pos : P.PosDef := hMt.posDef_steinSeries Matrix.PosDef.one
  have hP_symm : P.IsSymm := hP_pos.isHermitian.isSymm
  have hP_lyap : P - M * P * Mᵀ = 1 := by
    have hstein := hMt.steinLinearMap_steinSeries (1 : Matrix (Fin r) (Fin r) ℝ)
    simpa [P, Matrix.steinLinearMap_apply] using hstein
  let Z : Matrix (Fin r ⊕ Fin m) (Fin T) ℝ := Matrix.fromRows XhatMinus Uminus
  have hpt : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
      (∃ w : Fin T → ℝ, Xminus *ᵥ w = x ∧ Uminus *ᵥ w = u) ↔
        x ∈ LinearMap.range Xminus.mulVecLin :=
    (satisfiesRankDeficientRangeCond_iff.mp hrange).2
  have hinj : Function.Injective Z.vecMul :=
    injective_vecMul_fromRows_of_range_cond hdecomp hpt
  have hpinv : Z * Z.pinv = 1 := mul_pinv_eq_one_of_vecMul_injective hinj
  let Θ : Matrix (Fin T) (Fin r) ℝ :=
    Z.pinv * (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) K₁ * P)
  have hXhatMinus_pinv : XhatMinus * Z.pinv =
      Matrix.fromCols (1 : Matrix (Fin r) (Fin r) ℝ) (0 : Matrix (Fin r) (Fin m) ℝ) := by
    have hleft : XhatMinus =
        Matrix.fromCols (1 : Matrix (Fin r) (Fin r) ℝ) (0 : Matrix (Fin r) (Fin m) ℝ) * Z := by
      rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
    calc XhatMinus * Z.pinv
        = (Matrix.fromCols (1 : Matrix (Fin r) (Fin r) ℝ) (0 : Matrix (Fin r) (Fin m) ℝ) * Z) *
            Z.pinv := by rw [hleft]
      _ = Matrix.fromCols (1 : Matrix (Fin r) (Fin r) ℝ) (0 : Matrix (Fin r) (Fin m) ℝ) *
            (Z * Z.pinv) := by rw [Matrix.mul_assoc]
      _ = Matrix.fromCols (1 : Matrix (Fin r) (Fin r) ℝ) (0 : Matrix (Fin r) (Fin m) ℝ) := by
          rw [hpinv, Matrix.mul_one]
  have hXminus_Θ : XhatMinus * Θ = P := by
    dsimp [Θ]
    rw [← Matrix.mul_assoc, hXhatMinus_pinv, ← Matrix.mul_assoc, Matrix.fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.one_mul]
  have hXplus_Θ : XhatPlus * Θ = M * P := by
    dsimp [Θ]
    rw [← Matrix.mul_assoc, ← hformula, ← Matrix.mul_assoc, Matrix.fromCols_mul_fromRows,
      Matrix.mul_one]
  refine ⟨Θ, ?_, ?_⟩
  · rw [hXminus_Θ]
    exact hP_symm
  · rw [hXminus_Θ, hXplus_Θ]
    have hconj : (M * P)ᴴ = (M * P)ᵀ := Matrix.conjTranspose_eq_transpose_of_trivial _
    rw [← hconj, Matrix.fromBlocks_posDef_iff_posDef_schurComplement]
    refine ⟨hP_pos, ?_⟩
    have hPinv : P * P⁻¹ = 1 :=
      Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hP_pos).ne')
    have hschur : Matrix.schurComplement P (M * P) P = 1 := by
      rw [Matrix.schurComplement_eq_sub_transpose, Matrix.transpose_mul, hP_symm.eq,
        Matrix.mul_assoc M P P⁻¹, hPinv, Matrix.mul_one, ← Matrix.mul_assoc M P Mᵀ, hP_lyap]
    rw [hschur]
    exact Matrix.PosDef.one

/-- Soundness of the reduced-order data-driven stabilization LMI: any `Θ` satisfying the LMI yields
a stabilizing feedback `K = [U_- Θ (XhatMinus Θ)⁻¹  K₂] S` for every `(A, B) ∈ SigmaD ∩ SigmaStab`
regardless of the choice of `K₂`. -/
theorem isSchurStable_of_lmi_of_range_cond {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {XhatMinus : Matrix (Fin Xminus.rank) (Fin T) ℝ}
    (hrange : SatisfiesRankDeficientRangeCond Xminus Uminus Xplus)
    (hdecomp : IsRowSpaceDecomp Xminus S XhatMinus)
    (Θ : Matrix (Fin T) (Fin Xminus.rank) ℝ)
    (hsymm : (XhatMinus * Θ).IsSymm)
    (hlmi : (Matrix.fromBlocks (XhatMinus * Θ) (rowSpacePlus Xminus S Xplus * Θ)
      ((rowSpacePlus Xminus S Xplus * Θ)ᵀ) (XhatMinus * Θ)).PosDef)
    (K₂ : Matrix (Fin m) (Fin (n - Xminus.rank)) ℝ) :
    let r := Xminus.rank
    let e := kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)
    let K₁ : Matrix (Fin m) (Fin r) ℝ := Uminus * Θ * (XhatMinus * Θ)⁻¹
    let K : Matrix (Fin m) (Fin n) ℝ := (Matrix.fromCols K₁ K₂).submatrix id e.symm * S
    ∀ A B, (A, B) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m →
      (A + B * K).IsSchurStable := by
  intro r e K₁ K A B hAB
  let XhatPlus := rowSpacePlus Xminus S Xplus
  let P : Matrix (Fin r) (Fin r) ℝ := XhatMinus * Θ
  have hlmi' : (Matrix.fromBlocks P (XhatPlus * Θ) (XhatPlus * Θ)ᴴ P).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hlmi
  rw [Matrix.fromBlocks_posDef_iff_posDef_schurComplement] at hlmi'
  rcases hlmi' with ⟨hP_pos, hS_pos⟩
  have hP_unit : IsUnit P.det :=
    isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hP_pos).ne'
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_unit
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_unit
  have hSdet : IsUnit S.det := (isRowSpaceDecomp_iff.mp hdecomp).1
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hK_sub : (K * S⁻¹).submatrix id e = Matrix.fromCols K₁ K₂ := by
    have hKS : K * S⁻¹ = (Matrix.fromCols K₁ K₂).submatrix id e.symm := by
      dsimp [K]
      rw [Matrix.mul_assoc, hSSinv, Matrix.mul_one]
    rw [hKS]
    ext i j
    simp [Matrix.submatrix_apply]
  obtain ⟨hA21, hB2, htop, _⟩ := partition_equations_of_mem_sigmaD hAB.1 hdecomp hrange
  let Ablk := (S * A * S⁻¹).submatrix e e
  let Bblk := (S * B).submatrix e id
  have hAblk : Ablk = Matrix.fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 Ablk.toBlocks₂₂ := by
    calc Ablk = Matrix.fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ Ablk.toBlocks₂₁
          Ablk.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks Ablk).symm
      _ = Matrix.fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 Ablk.toBlocks₂₂ := by rw [hA21]
  have hBblk : Bblk = Matrix.fromRows Bblk.toRows₁ 0 := by
    calc Bblk = Matrix.fromRows Bblk.toRows₁ Bblk.toRows₂ := (Matrix.fromRows_toRows Bblk).symm
      _ = Matrix.fromRows Bblk.toRows₁ 0 := by rw [hB2]
  have hconj : Matrix.IsStabilizable (S * A * S⁻¹) (S * B) :=
    (isStabilizable_conj hSdet).mpr (mem_sigmaStab_iff.mp hAB.2)
  have hsub_stab : Matrix.IsStabilizable Ablk Bblk :=
    (isStabilizable_submatrix_equiv e (S * A * S⁻¹) (S * B)).mpr hconj
  rw [hAblk, hBblk, isStabilizable_fromBlocks_zero₂₁_zero] at hsub_stab
  have hA22 : Ablk.toBlocks₂₂.IsSchurStable := hsub_stab.2
  let M : Matrix (Fin r) (Fin r) ℝ := Ablk.toBlocks₁₁ + Bblk.toRows₁ * K₁
  have hMP : M * P = XhatPlus * Θ := by
    calc (Ablk.toBlocks₁₁ + Bblk.toRows₁ * K₁) * P
        = Ablk.toBlocks₁₁ * (XhatMinus * Θ) +
            Bblk.toRows₁ * (Uminus * Θ * P⁻¹) * P := by rw [Matrix.add_mul]
      _ = Ablk.toBlocks₁₁ * XhatMinus * Θ +
            Bblk.toRows₁ * Uminus * Θ * (P⁻¹ * P) := by
          simp only [Matrix.mul_assoc]
      _ = (Ablk.toBlocks₁₁ * XhatMinus + Bblk.toRows₁ * Uminus) * Θ := by
          rw [hPinvP, Matrix.mul_one, Matrix.add_mul]
      _ = XhatPlus * Θ := by rw [← htop]
  have hschur_eq : Matrix.schurComplement P (XhatPlus * Θ) P =
      Matrix.steinLinearMap Mᵀ P := by
    have hP_symm : P.IsSymm := hsymm
    rw [Matrix.schurComplement_eq_sub_transpose, ← hMP, Matrix.transpose_mul, hP_symm.eq,
      Matrix.mul_assoc M P P⁻¹, hPPinv, Matrix.mul_one, Matrix.steinLinearMap_apply,
      Matrix.transpose_transpose]
    dsimp only [P]
    simp only [Matrix.mul_assoc]
  rw [hschur_eq] at hS_pos
  have hMt : Mᵀ.IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨P, Matrix.steinLinearMap Mᵀ P, hP_pos, hS_pos, rfl⟩
  have h11 : M.IsSchurStable := Matrix.isSchurStable_transpose_iff.mp hMt
  exact isSchurStable_of_block_stabilizer e hSdet hAblk hBblk K₁ K₂ hK_sub h11 hA22

/-- Feasibility and soundness of the reduced-order data-driven stabilization LMI under the
rank-deficient range conditions. -/
theorem exists_lmi_and_isSchurStable_of_range_cond {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} {Atrue : Matrix (Fin n) (Fin n) ℝ}
    {Btrue : Matrix (Fin n) (Fin m) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {XhatMinus : Matrix (Fin Xminus.rank) (Fin T) ℝ}
    (htrue : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m)
    (hrange : SatisfiesRankDeficientRangeCond Xminus Uminus Xplus)
    (hdecomp : IsRowSpaceDecomp Xminus S XhatMinus) :
    let r := Xminus.rank
    let e := kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)
    let XhatPlus := rowSpacePlus Xminus S Xplus
    (∃ Θ : Matrix (Fin T) (Fin r) ℝ,
      (XhatMinus * Θ).IsSymm ∧
      (Matrix.fromBlocks (XhatMinus * Θ) (XhatPlus * Θ) ((XhatPlus * Θ)ᵀ)
        (XhatMinus * Θ)).PosDef) ∧
    (∀ (Θ : Matrix (Fin T) (Fin r) ℝ),
      (XhatMinus * Θ).IsSymm →
      (Matrix.fromBlocks (XhatMinus * Θ) (XhatPlus * Θ) ((XhatPlus * Θ)ᵀ)
        (XhatMinus * Θ)).PosDef →
      ∀ (K₂ : Matrix (Fin m) (Fin (n - r)) ℝ),
        let K₁ : Matrix (Fin m) (Fin r) ℝ := Uminus * Θ * (XhatMinus * Θ)⁻¹
        let K : Matrix (Fin m) (Fin n) ℝ := (Matrix.fromCols K₁ K₂).submatrix id e.symm * S
        ∀ A B, (A, B) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m →
          (A + B * K).IsSchurStable) :=
  ⟨exists_lmi_of_range_cond htrue hrange hdecomp,
    fun Θ hsymm hlmi K₂ ↦ isSchurStable_of_lmi_of_range_cond hrange hdecomp Θ hsymm hlmi K₂⟩

end SufficiencyAndLMI

end Papers.arxiv_2510_25452
