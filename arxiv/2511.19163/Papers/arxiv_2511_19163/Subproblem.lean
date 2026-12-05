module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun,
   "A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
   models", arXiv:2511.19163 (v1), https://arxiv.org/abs/2511.19163. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemiProximalAdmm.Convergence
public import Papers.arxiv_2511_19163.Stationarity
public import TauCeti.Analysis.Convex.EffectiveDomain

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Semi-Proximal ADMM Subproblem Formulation, Slater KKT, and Algorithm 2 Ball Projection

This module formalizes the first part of Section 3.1 ("Subproblem computation") of Wanqin Nie, Kai
Tu, Minglu Ye, and Shuqin Sun, *"A double iteratively reweighted algorithm for solving group sparse
nonconvex optimization models"*, `arXiv:2511.19163v1`, under standard Lean axioms. It embeds
subproblem (11) into two-block semi-proximal ADMM, proves Slater KKT multiplier existence via
Hahn–Banach separation, and formalizes Algorithm 2 together with its canonical iterate sequence and
closed-form Step 4 Euclidean ball projection.

## Source correspondence

- Subproblem (11) augmented Lagrangian & Slater KKT (`main.tex:566-575,631`): `girAdmmF`,
  `girAdmmG`, `girAugLag`, `girAugLag_eq_spAdmmAugLag`, `isSpAdmmKKT_girSubproblem_iff`,
  `isMinOn_girSubFeasibleSet_of_isSpAdmmKKT`, `exists_isSpAdmmKKT_girSubproblem_of_sigma_pos`,
  `exists_isSpAdmmKKT_girSubproblem`, `exists_isSpAdmmKKT_girSubproblem_of_isSigmaNonDegenerate`.
- Algorithm 2 & Step 4 ball projection (`\label{Algorithm2}`, `main.tex:577-598`): `girProxOp`,
  `isSelfAdjoint_girProxOp`, `IsGirAdmmRun`, `isGirAdmmRun_of_isSpAdmmRun`,
  `isGirAdmmRun_iff_isSpAdmmRun`, `girAdmmIter`, `isGirAdmmRun_girAdmmIter`,
  `isMinOn_girAugLag_stepU_iff`, `existsUnique_isMinOn_girAugLag_stepU`.
-/

public section

namespace Papers.arxiv_2511_19163

open Filter Set InnerProductSpace
open scoped Topology RealInnerProductSpace Matrix Pointwise

noncomputable section

variable {m n q : ℕ}

/-! ### 1. Subproblem (11) ADMM formulation, augmented Lagrangian, and Slater KKT existence -/

/-- Extended-real primal regularizer `f_k(x) = ‖ω_𝒢^k ∘ G(x)‖₁` for the relaxed outer subproblem.
-/
def girAdmmF (ψ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n)) (xk x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 x : EReal)

/-- Definitional unfolding of `girAdmmF`. -/
theorem girAdmmF_def (ψ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n)) (xk x : EuclideanSpace ℝ (Fin n)) :
    girAdmmF ψ 𝒢 xk x = (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 x : EReal) := by rfl

@[simp, grind =]
theorem girAdmmF_apply (ψ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n)) (xk x : EuclideanSpace ℝ (Fin n)) :
    girAdmmF ψ 𝒢 xk x = (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 x : EReal) := by rfl

/-- Extended-real slack indicator `g_k(u) = δ_{U^k}(u)` of the Euclidean slack ball `U^k`. -/
def girAdmmG (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : EReal :=
  VariationalAnalysis.charIndicator (girBall φ A b σ xk) u

/-- Definitional unfolding of `girAdmmG`. -/
theorem girAdmmG_def (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    girAdmmG φ A b σ xk u = VariationalAnalysis.charIndicator (girBall φ A b σ xk) u := by rfl

@[simp, grind =]
theorem girAdmmG_apply (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    girAdmmG φ A b σ xk u = VariationalAnalysis.charIndicator (girBall φ A b σ xk) u := by rfl

/-- Augmented Lagrangian `L_β(x, u; z)` of the two-block relaxed convex subproblem. -/
def girAugLag (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u z : EuclideanSpace ℝ (Fin m)) : EReal :=
  (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 x : EReal) +
    VariationalAnalysis.charIndicator (girBall φ A b σ xk) u +
    (((-⟪z, matVecLp (girMatrix φ A b xk) x - u - girRhs φ A b xk⟫_ℝ +
      (β / 2) * ‖matVecLp (girMatrix φ A b xk) x - u - girRhs φ A b xk‖ ^ 2) : ℝ) : EReal)

/-- Definitional unfolding of `girAugLag`. -/
theorem girAugLag_def (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u z : EuclideanSpace ℝ (Fin m)) :
    girAugLag ψ φ 𝒢 A b σ xk β x u z =
      (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 x : EReal) +
        VariationalAnalysis.charIndicator (girBall φ A b σ xk) u +
        (((-⟪z, matVecLp (girMatrix φ A b xk) x - u - girRhs φ A b xk⟫_ℝ +
          (β / 2) * ‖matVecLp (girMatrix φ A b xk) x - u - girRhs φ A b xk‖ ^ 2) : ℝ) : EReal) := by
  rfl

/-- Exact identification of `girAugLag` with `Optimization.spAdmmAugLag` for `A_op = matVecLp A_k`,
`B_op = -id`, and `c = b^k`. -/
theorem girAugLag_eq_spAdmmAugLag (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u z : EuclideanSpace ℝ (Fin m)) :
    girAugLag ψ φ 𝒢 A b σ xk β x u z =
      Optimization.spAdmmAugLag (girAdmmF ψ 𝒢 xk) (girAdmmG φ A b σ xk)
        (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
        (girRhs φ A b xk) β x u z := by
  rw [girAugLag_def, Optimization.spAdmmAugLag_def]; simp [sub_eq_add_neg]

private lemma girOmega_nonneg {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) (𝒢 : Fin q → Finset (Fin n))
    (xk : EuclideanSpace ℝ (Fin n)) (i : Fin q) : 0 ≤ girOmega ψ 𝒢 xk i := by
  rw [girOmega_apply]; exact (hψ.derivWithin_pos (norm_nonneg _)).le

private lemma girAdmmF_eq_sum_coe {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) (𝒢 : Fin q → Finset (Fin n))
    (xk : EuclideanSpace ℝ (Fin n)) :
    girAdmmF ψ 𝒢 xk =
      fun u ↦ ((∑ i : Fin q, girOmega ψ 𝒢 xk i * ‖groupBlock 𝒢 i u‖ : ℝ) : EReal) :=
  funext fun u ↦ by rw [girAdmmF_def, weightedGroupL1_eq_sum_of_nonneg (girOmega_nonneg hψ 𝒢 xk)]

/-- Identification of the convex subdifferential of `girAdmmF` with `weightedGroupSubdiff`. -/
lemma subdifferential_girAdmmF_eq {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ)
    (𝒢 : Fin q → Finset (Fin n)) (xk x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (girAdmmF ψ 𝒢 xk) x =
      weightedGroupSubdiff (girOmega ψ 𝒢 xk) 𝒢 x := by
  rw [girAdmmF_eq_sum_coe hψ, weightedGroupSubdiff_def]

/-- Properness of `girAdmmF`. -/
lemma isProper_girAdmmF (ψ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (xk : EuclideanSpace ℝ (Fin n)) : TauCeti.IsProper (girAdmmF ψ 𝒢 xk) :=
  TauCeti.isProper_coe (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢)

/-- Lower semicontinuity of `girAdmmF`. -/
lemma lowerSemicontinuous_girAdmmF (ψ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (xk : EuclideanSpace ℝ (Fin n)) : LowerSemicontinuous (girAdmmF ψ 𝒢 xk) :=
  (continuous_coe_real_ereal.comp
    (continuous_weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢)).lowerSemicontinuous

/-- Convexity of the epigraph of `girAdmmF`. -/
lemma convex_epigraph_girAdmmF {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ)
    (𝒢 : Fin q → Finset (Fin n)) (xk : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | girAdmmF ψ 𝒢 xk p.1 ≤ (p.2 : EReal)} := by
  rw [girAdmmF_eq_sum_coe hψ]
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at hx₁ hx₂ ⊢
  have hc := (convexOn_sum_mul_norm_groupBlock (girOmega_nonneg hψ 𝒢 xk) 𝒢).2
    (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hc; nlinarith

/-- Properness of `girAdmmG` whenever `0 ≤ girSigma φ A b σ xk`. -/
lemma isProper_girAdmmG {φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hσk : 0 ≤ girSigma φ A b σ xk) : TauCeti.IsProper (girAdmmG φ A b σ xk) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun u ↦ VariationalAnalysis.charIndicator_ne_bot _ u, 0, ?_⟩
  rw [girAdmmG_def, VariationalAnalysis.charIndicator_of_mem (by simp [mem_girBall_iff, hσk])]
  exact EReal.coe_ne_top 0

/-- Convexity of the epigraph of `girAdmmG`. -/
lemma convex_epigraph_girAdmmG (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | girAdmmG φ A b σ xk p.1 ≤ (p.2 : EReal)} :=
  VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_girBall φ A b σ xk)

/-- Lower semicontinuity of `girAdmmG`. -/
lemma lowerSemicontinuous_girAdmmG (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    LowerSemicontinuous (girAdmmG φ A b σ xk) :=
  VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr (isClosed_girBall φ A b σ xk)

private lemma adjoint_neg_id (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : (-ContinuousLinearMap.id ℝ E).adjoint = -ContinuousLinearMap.id ℝ E := by
  rw [map_neg, ContinuousLinearMap.adjoint_id]

/-- Identification of the convex subdifferential of `girAdmmG` with `convexNormalCone`. -/
lemma subdifferential_girAdmmG_eq (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (girAdmmG φ A b σ xk) u =
      VariationalAnalysis.convexNormalCone (girBall φ A b σ xk) u := by
  rw [show girAdmmG φ A b σ xk = VariationalAnalysis.charIndicator (girBall φ A b σ xk) from
    funext (girAdmmG_def φ A b σ xk), subdifferential_charIndicator_eq_convexNormalCone]

/-- Explicit characterization of `Optimization.IsSpAdmmKKT` for the two-block relaxed outer
subproblem in terms of `weightedGroupSubdiff` and `VariationalAnalysis.convexNormalCone`. -/
theorem isSpAdmmKKT_girSubproblem_iff {ψ φ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ)
    (𝒢 : Fin q → Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (xk xStar : EuclideanSpace ℝ (Fin n)) (uStar zStar : EuclideanSpace ℝ (Fin m)) :
    Optimization.IsSpAdmmKKT (girAdmmF ψ 𝒢 xk) (girAdmmG φ A b σ xk)
        (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
        (girRhs φ A b xk) xStar uStar zStar ↔
      matVecLp (girMatrix φ A b xk) xStar - uStar = girRhs φ A b xk ∧
        matVecLp (girMatrix φ A b xk)ᵀ zStar ∈
          weightedGroupSubdiff (girOmega ψ 𝒢 xk) 𝒢 xStar ∧
        -zStar ∈ VariationalAnalysis.convexNormalCone (girBall φ A b σ xk) uStar := by
  rw [Optimization.isSpAdmmKKT_iff, matVecLp_adjoint, adjoint_neg_id,
    subdifferential_girAdmmF_eq hψ, subdifferential_girAdmmG_eq]
  simp [sub_eq_add_neg]

/-- Any KKT triple `(xStar, uStar, zStar)` of the two-block relaxed outer subproblem has `xStar`
feasible and globally optimal for `weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢` on
`girSubFeasibleSet φ A b σ xk`. -/
theorem isMinOn_girSubFeasibleSet_of_isSpAdmmKKT {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    {xk xStar : EuclideanSpace ℝ (Fin n)} {uStar zStar : EuclideanSpace ℝ (Fin m)}
    (hkkt : Optimization.IsSpAdmmKKT (girAdmmF ψ 𝒢 xk) (girAdmmG φ A b σ xk)
      (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
      (girRhs φ A b xk) xStar uStar zStar) :
    xStar ∈ girSubFeasibleSet φ A b σ xk ∧
      IsMinOn (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢) (girSubFeasibleSet φ A b σ xk) xStar := by
  have huStar : uStar ∈ girBall φ A b σ xk :=
    (VariationalAnalysis.mem_convexNormalCone_iff.mp
      (subdifferential_girAdmmG_eq φ A b σ xk uStar ▸ hkkt.2.2)).1
  have hfeas : matVecLp (girMatrix φ A b xk) xStar - uStar = girRhs φ A b xk := by
    simpa [sub_eq_add_neg] using hkkt.1
  refine ⟨(mem_girSubFeasibleSet_iff_exists_girBall φ A b σ xk xStar).mpr
    ⟨uStar, huStar, hfeas⟩, fun x hx ↦ ?_⟩
  obtain ⟨u, hu, hxu⟩ := (mem_girSubFeasibleSet_iff_exists_girBall φ A b σ xk x).mp hx
  have hle := hkkt.add_le_of_eq (by simpa [sub_eq_add_neg] using hxu)
  rw [girAdmmF_def, girAdmmF_def, girAdmmG_def, girAdmmG_def,
    VariationalAnalysis.charIndicator_of_mem huStar, VariationalAnalysis.charIndicator_of_mem hu,
    add_zero, add_zero, EReal.coe_le_coe_iff] at hle
  exact hle

/-- **Slater KKT multiplier existence for the relaxed outer subproblem under `0 < girSigma`**:
under `IsModelAssumption`, `IsGroupPartition`, `xk ∈ feasibleSet`, and `0 < girSigma φ A b σ xk`,
the two-block relaxed outer subproblem admits a KKT triple `(xStar, uStar, zStar)` satisfying
`Optimization.IsSpAdmmKKT`. -/
theorem exists_isSpAdmmKKT_girSubproblem_of_sigma_pos {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ)
    (hσk : 0 < girSigma φ A b σ xk) :
    ∃ xStar uStar zStar,
      Optimization.IsSpAdmmKKT (girAdmmF ψ 𝒢 xk) (girAdmmG φ A b σ xk)
        (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
        (girRhs φ A b xk) xStar uStar zStar := by
  obtain ⟨xStar, hxStar_feas, hxStar_min⟩ := exists_isMinOn_girSubFeasibleSet h h𝒢 hxk
  let Ak := girMatrix φ A b xk; let bk := girRhs φ A b xk
  let Uk := girBall φ A b σ xk
  let ω := girOmega ψ 𝒢 xk; let uStar := matVecLp Ak xStar - bk
  have hω_nn : ∀ i, 0 ≤ ω i := girOmega_nonneg h.1 𝒢 xk
  have huStar : uStar ∈ Uk := mem_girBall_iff.mpr (mem_girSubFeasibleSet_iff.mp hxStar_feas)
  have hfeas : matVecLp Ak xStar - uStar = bk := sub_sub_cancel _ _
  let σk := girSigma φ A b σ xk
  let obj : EuclideanSpace ℝ (Fin n) → ℝ := weightedGroupL1 ω 𝒢
  have hobj_eq : ∀ y, obj y = ∑ i : Fin q, ω i * ‖groupBlock 𝒢 i y‖ :=
    weightedGroupL1_eq_sum_of_nonneg hω_nn 𝒢
  have hobj_conv : ConvexOn ℝ Set.univ obj := by
    rw [show obj = fun u ↦ ∑ i : Fin q, ω i * ‖groupBlock 𝒢 i u‖ from funext hobj_eq]
    exact convexOn_sum_mul_norm_groupBlock hω_nn 𝒢
  let S : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
    {p | ∃ x, ∃ u ∈ Uk, matVecLp Ak x - u - bk = p.1 ∧ obj x - obj xStar < p.2}
  have hS_conv : Convex ℝ S := by
    rintro ⟨q₁, r₁⟩ ⟨x₁, u₁, hu₁, hq₁, hr₁⟩ ⟨q₂, r₂⟩ ⟨x₂, u₂, hu₂, hq₂, hr₂⟩ a c ha hc hac
    dsimp only at hq₁ hr₁ hq₂ hr₂
    refine ⟨a • x₁ + c • x₂, a • u₁ + c • u₂,
      convex_girBall φ A b σ xk hu₁ hu₂ ha hc hac, ?_, ?_⟩
    · simp only [Prod.smul_mk, Prod.mk_add_mk]; rw [map_add, map_smul, map_smul, ← hq₁, ← hq₂]
      calc a • matVecLp Ak x₁ + c • matVecLp Ak x₂ - (a • u₁ + c • u₂) - bk
          = a • matVecLp Ak x₁ + c • matVecLp Ak x₂ - (a • u₁ + c • u₂) - (a + c) • bk := by
              rw [hac, one_smul]
        _ = a • (matVecLp Ak x₁ - u₁ - bk) + c • (matVecLp Ak x₂ - u₂ - bk) := by
              rw [add_smul, smul_sub, smul_sub, smul_sub, smul_sub]; abel
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      have hc_obj := hobj_conv.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hc hac
      simp only [smul_eq_mul] at hc_obj
      have hx_ac : obj xStar = a * obj xStar + c * obj xStar := by
        linear_combination -obj xStar * hac
      by_cases ha0 : a = 0
      · subst ha0; simp only [zero_mul, zero_add] at hac ⊢; subst hac; linarith
      · nlinarith [mul_lt_mul_of_pos_left hr₁ (lt_of_le_of_ne ha (Ne.symm ha0)),
          mul_le_mul_of_nonneg_left hr₂.le hc]
  have h0_notMem : ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) ∉ S := by
    rintro ⟨x, u, hu, hq, hr⟩; dsimp only at hq hr
    have hmin : obj xStar ≤ obj x :=
      hxStar_min ((mem_girSubFeasibleSet_iff_exists_girBall φ A b σ xk x).mpr
        ⟨u, hu, sub_eq_zero.mp hq⟩)
    linarith
  let x₀ := pinvVec A b
  have hx₀_eq : matVecLp Ak x₀ = bk := matVecLp_girMatrix_pinvVec_eq_girRhs φ h.2.2.1 b xk
  let V : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt σk) ×ˢ Set.Ioi (obj x₀ - obj xStar)
  have hV_sub : V ⊆ S := by
    rintro ⟨q, r⟩ ⟨hq, hr⟩; rw [Metric.mem_ball, dist_zero_right] at hq
    refine ⟨x₀, -q, ?_, by rw [hx₀_eq]; abel, hr⟩
    rw [mem_girBall_iff, norm_neg]
    have hsq : ‖q‖ ^ 2 < (Real.sqrt σk) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg q]) hq
    rw [Real.sq_sqrt hσk.le] at hsq; exact hsq.le
  obtain ⟨ℓ, hℓ_ne, hℓ_le⟩ := geometric_hahn_banach_of_nonempty_interior_point hS_conv
    (fun h0 ↦ h0_notMem (interior_subset h0))
    ⟨(0, obj x₀ - obj xStar + 1), mem_interior.mpr ⟨V, hV_sub, Metric.isOpen_ball.prod isOpen_Ioi,
      ⟨Metric.mem_ball_self (Real.sqrt_pos.mpr hσk), by simp [Set.mem_Ioi]⟩⟩⟩
  let ℓ₁ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    ℓ.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)
  let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ℓ₁
  let γ : ℝ := ℓ (0, 1)
  have hℓ0 : ℓ (0, 0) = 0 := map_zero ℓ
  have hℓ_apply : ∀ q r, ℓ (q, r) = ⟪w, q⟫_ℝ + γ * r := fun q r ↦ by
    have hd : (q, r) = (q, (0 : ℝ)) + r • ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) := by
      ext <;> simp
    have hw : ℓ (q, 0) = ⟪w, q⟫_ℝ := by
      change ℓ₁ q = ⟪w, q⟫_ℝ; exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hd, map_add, map_smul, smul_eq_mul, hw, mul_comm]
  have hγ_nonpos : γ ≤ 0 := by
    have hle := hℓ_le (0, 1) ⟨xStar, uStar, huStar, by dsimp only; rw [hfeas, sub_self],
      by dsimp only; rw [sub_self]; exact zero_lt_one⟩
    rwa [hℓ0] at hle
  have hγ_neg : γ < 0 := by
    refine lt_of_le_of_ne hγ_nonpos fun hγ0 ↦ ?_
    have hw_ne : w ≠ 0 := fun hw0 ↦ hℓ_ne <| ContinuousLinearMap.ext fun ⟨q, r⟩ ↦ by
      rw [hℓ_apply, hw0, hγ0]; simp
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let q_t : EuclideanSpace ℝ (Fin m) := (Real.sqrt σk / (2 * ‖w‖)) • w
    have hq_norm : ‖q_t‖ < Real.sqrt σk := by
      dsimp [q_t]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [show Real.sqrt σk / (2 * ‖w‖) * ‖w‖ = Real.sqrt σk / 2 by field_simp [hw_pos.ne']]
      linarith [Real.sqrt_pos.mpr hσk]
    have hle := hℓ_le (q_t, obj x₀ - obj xStar + 1)
      (hV_sub ⟨by rwa [Metric.mem_ball, dist_zero_right], lt_add_one _⟩)
    rw [hℓ0, hℓ_apply, hγ0, zero_mul, add_zero] at hle
    dsimp [q_t] at hle; rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < Real.sqrt σk / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
    linarith
  have hsep : ∀ x, ∀ u ∈ Uk, ⟪w, matVecLp Ak x - u - bk⟫_ℝ + γ * (obj x - obj xStar) ≤ 0 := by
    intro x u hu; by_contra! hgt
    let ε : ℝ := (⟪w, matVecLp Ak x - u - bk⟫_ℝ + γ * (obj x - obj xStar)) / (2 * (-γ))
    have hε_pos : 0 < ε := div_pos hgt (by linarith)
    have hle := hℓ_le (matVecLp Ak x - u - bk, obj x - obj xStar + ε)
      ⟨x, u, hu, rfl, lt_add_of_pos_right _ hε_pos⟩
    rw [hℓ0, hℓ_apply, mul_add] at hle
    have hγe : γ * ε = -(⟪w, matVecLp Ak x - u - bk⟫_ℝ + γ * (obj x - obj xStar)) / 2 := by
      dsimp [ε]; field_simp [hγ_neg.ne]
    linarith
  let zStar : EuclideanSpace ℝ (Fin m) := (-γ)⁻¹ • w
  refine ⟨xStar, uStar, zStar, (isSpAdmmKKT_girSubproblem_iff h.1 𝒢 A b σ xk
    xStar uStar zStar).mpr ⟨hfeas, ?_, ?_⟩⟩
  · rw [mem_weightedGroupSubdiff_iff_forall_le]; intro x
    have hs := hsep x uStar huStar
    rw [show matVecLp Ak x - uStar - bk = matVecLp Ak (x - xStar) by
      rw [map_sub, ← hfeas]; abel] at hs
    have hmul := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (neg_pos.mpr hγ_neg).le)
    rw [mul_zero, mul_add, ← real_inner_smul_left,
      show (-γ)⁻¹ * (γ * (obj x - obj xStar)) = -(obj x - obj xStar) by field_simp [hγ_neg.ne]]
      at hmul
    rw [← matVecLp_adjoint, ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
      ← hobj_eq xStar, ← hobj_eq x]
    dsimp [zStar]; linarith
  · rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨huStar, fun u hu ↦ ?_⟩
    have hs := hsep xStar u hu
    rw [sub_self, mul_zero, add_zero,
      show matVecLp Ak xStar - u - bk = uStar - u by dsimp [uStar]; abel] at hs
    have hmul := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (neg_pos.mpr hγ_neg).le)
    rw [mul_zero, ← real_inner_smul_left] at hmul
    rwa [inner_neg_left, ← inner_neg_right, neg_sub]

/-- **Slater KKT multiplier existence for the relaxed outer subproblem**: under `IsModelAssumption`,
`IsGroupPartition`, `HoldsMFCQ`, and `xk ∈ feasibleSet`, the two-block relaxed outer subproblem
admits a KKT triple `(xStar, uStar, zStar)` satisfying `Optimization.IsSpAdmmKKT`. -/
theorem exists_isSpAdmmKKT_girSubproblem {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢) (hmfcq : HoldsMFCQ φ A b σ)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ) :
    ∃ xStar uStar zStar,
      Optimization.IsSpAdmmKKT (girAdmmF ψ 𝒢 xk) (girAdmmG φ A b σ xk)
        (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
        (girRhs φ A b xk) xStar uStar zStar :=
  exists_isSpAdmmKKT_girSubproblem_of_sigma_pos h h𝒢 hxk (girSigma_pos h hmfcq hxk)

/-- Slater KKT multiplier existence for the two-block relaxed outer subproblem under
`IsSigmaNonDegenerate φ m σ`. -/
theorem exists_isSpAdmmKKT_girSubproblem_of_isSigmaNonDegenerate {ψ φ : ℝ → ℝ}
    {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hσ : IsSigmaNonDegenerate φ m σ) {xk : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ feasibleSet φ A b σ) :
    ∃ xStar uStar zStar,
      Optimization.IsSpAdmmKKT (girAdmmF ψ 𝒢 xk) (girAdmmG φ A b σ xk)
        (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
        (girRhs φ A b xk) xStar uStar zStar :=
  exists_isSpAdmmKKT_girSubproblem h h𝒢 (holdsMFCQ_of_isSigmaNonDegenerate h hσ) hxk

/-! ### 2. Algorithm 2 (Proximal ADMM), Step 4 ball projection, and canonical iterates -/

/-- Self-adjoint semi-proximal operator `ρ I - β A_k^T A_k` for the primal `x`-subproblem. -/
def girProxOp (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk : EuclideanSpace ℝ (Fin n)) (β ρ : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    β • ((matVecLp (girMatrix φ A b xk)).adjoint.comp (matVecLp (girMatrix φ A b xk)))

/-- Definitional unfolding of `girProxOp`. -/
theorem girProxOp_def (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk : EuclideanSpace ℝ (Fin n)) (β ρ : ℝ) :
    girProxOp φ A b xk β ρ =
      ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        β • ((matVecLp (girMatrix φ A b xk)).adjoint.comp (matVecLp (girMatrix φ A b xk))) := by
  rfl

/-- Self-adjointness of `girProxOp φ A b xk β ρ`. -/
theorem isSelfAdjoint_girProxOp (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) (β ρ : ℝ) :
    IsSelfAdjoint (girProxOp φ A b xk β ρ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp only [girProxOp_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]

/-- Exact cancellation `(ρ I - β A_k^T A_k) + β A_k^T A_k = ρ I`. -/
theorem girProxOp_add_smul_adjoint_comp (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) (β ρ : ℝ) :
    girProxOp φ A b xk β ρ +
        β • ((matVecLp (girMatrix φ A b xk)).adjoint.comp (matVecLp (girMatrix φ A b xk))) =
      ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
  sub_add_cancel _ _

/-- Strict positive definiteness of `(ρ I - β A_k^T A_k) + β A_k^T A_k` for `0 < ρ`. -/
lemma girProxOp_spd (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) (β : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (d : EuclideanSpace ℝ (Fin n)) (hd : d ≠ 0) :
    0 < ⟪d, (girProxOp φ A b xk β ρ +
      β • ((matVecLp (girMatrix φ A b xk)).adjoint.comp (matVecLp (girMatrix φ A b xk)))) d⟫_ℝ := by
  rw [girProxOp_add_smul_adjoint_comp, smul_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_pos hρ (sq_pos_of_pos (norm_pos_iff.mpr hd))

/-- Strict positive definiteness of `0 + β (-id)^* (-id)` for `0 < β`. -/
lemma neg_id_spd {β : ℝ} (hβ : 0 < β) (d : EuclideanSpace ℝ (Fin m)) (hd : d ≠ 0) :
    0 < ⟪d, ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) +
      β • ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).adjoint.comp
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))))) d⟫_ℝ := by
  rw [adjoint_neg_id]
  simp only [zero_add, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, neg_neg, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_pos hβ (sq_pos_of_pos (norm_pos_iff.mpr hd))

/-- Relational execution trace of the inner semi-proximal ADMM solver updating
`(x^{k,l}, u^{k,l}, z^{k,l})`. -/
def IsGirAdmmRun (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (β r ρ : ℝ)
    (xAdmm : ℕ → EuclideanSpace ℝ (Fin n)) (uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ l : ℕ,
    IsMinOn (fun x ↦ girAugLag ψ φ 𝒢 A b σ xk β x (uAdmm l) (zAdmm l) +
        (((1 / 2 : ℝ) * ⟪x - xAdmm l, girProxOp φ A b xk β ρ (x - xAdmm l)⟫_ℝ : ℝ) : EReal))
      Set.univ (xAdmm (l + 1)) ∧
    IsMinOn (fun u ↦ girAugLag ψ φ 𝒢 A b σ xk β (xAdmm (l + 1)) u (zAdmm l))
      Set.univ (uAdmm (l + 1)) ∧
    zAdmm (l + 1) = zAdmm l -
      (r * β) • (matVecLp (girMatrix φ A b xk) (xAdmm (l + 1)) - girRhs φ A b xk - uAdmm (l + 1))

/-- Definitional unfolding of `IsGirAdmmRun`. -/
theorem isGirAdmmRun_def (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (β r ρ : ℝ)
    (xAdmm : ℕ → EuclideanSpace ℝ (Fin n)) (uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm =
      (∀ l : ℕ,
        IsMinOn (fun x ↦ girAugLag ψ φ 𝒢 A b σ xk β x (uAdmm l) (zAdmm l) +
            (((1 / 2 : ℝ) * ⟪x - xAdmm l,
              girProxOp φ A b xk β ρ (x - xAdmm l)⟫_ℝ : ℝ) : EReal))
          Set.univ (xAdmm (l + 1)) ∧
        IsMinOn (fun u ↦ girAugLag ψ φ 𝒢 A b σ xk β (xAdmm (l + 1)) u (zAdmm l))
          Set.univ (uAdmm (l + 1)) ∧
        zAdmm (l + 1) = zAdmm l -
          (r * β) • (matVecLp (girMatrix φ A b xk) (xAdmm (l + 1)) -
            girRhs φ A b xk - uAdmm (l + 1))) := by rfl

@[simp, grind =]
theorem isGirAdmmRun_iff {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xk : EuclideanSpace ℝ (Fin n)} {β r ρ : ℝ}
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)} :
    IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm ↔
      ∀ l : ℕ,
        IsMinOn (fun x ↦ girAugLag ψ φ 𝒢 A b σ xk β x (uAdmm l) (zAdmm l) +
            (((1 / 2 : ℝ) * ⟪x - xAdmm l,
              girProxOp φ A b xk β ρ (x - xAdmm l)⟫_ℝ : ℝ) : EReal))
          Set.univ (xAdmm (l + 1)) ∧
        IsMinOn (fun u ↦ girAugLag ψ φ 𝒢 A b σ xk β (xAdmm (l + 1)) u (zAdmm l))
          Set.univ (uAdmm (l + 1)) ∧
        zAdmm (l + 1) = zAdmm l -
          (r * β) • (matVecLp (girMatrix φ A b xk) (xAdmm (l + 1)) -
            girRhs φ A b xk - uAdmm (l + 1)) := by rfl

private lemma coe_add_le_coe_add_iff (c : ℝ) (a b : EReal) :
    (c : EReal) + a ≤ (c : EReal) + b ↔ a ≤ b := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp [← EReal.coe_add]

private lemma girAugLag_stepY_eq (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (β : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (uPrev zPrev u : EuclideanSpace ℝ (Fin m)) :
    girAugLag ψ φ 𝒢 A b σ xk β xNext u zPrev =
      (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 xNext : EReal) +
        Optimization.spAdmmYObj (girAdmmG φ A b σ xk) (matVecLp (girMatrix φ A b xk))
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) (girRhs φ A b xk) β
          0 xNext zPrev uPrev u := by
  rw [girAugLag_def, Optimization.spAdmmYObj_def, girAdmmG_def]
  simp only [neg_apply, ContinuousLinearMap.id_apply, zero_apply, inner_zero_right, mul_zero,
    add_zero, ← sub_eq_add_neg, add_assoc]

/-- Equivalence between minimizing `u ↦ girAugLag` and minimizing `Optimization.spAdmmYObj` with
zero proximal operator. -/
lemma isMinOn_girAugLag_stepY_iff_spAdmmYObj (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (β : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (uPrev zPrev uNext : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun u ↦ girAugLag ψ φ 𝒢 A b σ xk β xNext u zPrev) Set.univ uNext ↔
      IsMinOn (Optimization.spAdmmYObj (girAdmmG φ A b σ xk) (matVecLp (girMatrix φ A b xk))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) (girRhs φ A b xk) β
        0 xNext zPrev uPrev) Set.univ uNext := by
  simp only [isMinOn_univ_iff, girAugLag_stepY_eq _ _ _ _ _ _ _ _ xNext uPrev zPrev,
    coe_add_le_coe_add_iff]

/-- Any slack `u`-subproblem minimizer `uNext` lies in `girBall φ A b σ xk` when
`0 ≤ girSigma φ A b σ xk`. -/
lemma mem_girBall_of_isMinOn_stepY {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {β : ℝ} (hσk : 0 ≤ girSigma φ A b σ xk)
    {xNext : EuclideanSpace ℝ (Fin n)} {zPrev uNext : EuclideanSpace ℝ (Fin m)}
    (hmin : IsMinOn (fun u ↦ girAugLag ψ φ 𝒢 A b σ xk β xNext u zPrev) Set.univ uNext) :
    uNext ∈ girBall φ A b σ xk := by
  by_contra hnot
  have hle := (isMinOn_univ_iff.mp hmin) 0
  rw [girAugLag_def, girAugLag_def, VariationalAnalysis.charIndicator_of_notMem hnot,
    VariationalAnalysis.charIndicator_of_mem (by simp [mem_girBall_iff, hσk]), EReal.coe_add_top,
    EReal.top_add_coe, add_zero, ← EReal.coe_add, top_le_iff] at hle
  exact EReal.coe_ne_top _ hle

/-- Identification of the semi-proximal `x`-subproblem objective with `Optimization.spAdmmXObj`
whenever `uPrev ∈ girBall φ A b σ xk`. -/
lemma girAugLag_stepX_eq_of_mem (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (β ρ : ℝ) {uPrev : EuclideanSpace ℝ (Fin m)}
    (hu : uPrev ∈ girBall φ A b σ xk) (zPrev : EuclideanSpace ℝ (Fin m))
    (xPrev x : EuclideanSpace ℝ (Fin n)) :
    girAugLag ψ φ 𝒢 A b σ xk β x uPrev zPrev +
        (((1 / 2 : ℝ) * ⟪x - xPrev, girProxOp φ A b xk β ρ (x - xPrev)⟫_ℝ : ℝ) : EReal) =
      Optimization.spAdmmXObj (girAdmmF ψ 𝒢 xk) (matVecLp (girMatrix φ A b xk))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) (girRhs φ A b xk) β
        (girProxOp φ A b xk β ρ) uPrev zPrev xPrev x := by
  rw [girAugLag_def, Optimization.spAdmmXObj_def, girAdmmF_def,
    VariationalAnalysis.charIndicator_of_mem hu, add_zero, add_assoc, ← EReal.coe_add]
  simp only [sub_eq_add_neg, neg_apply, ContinuousLinearMap.id_apply]

/-- Every `Optimization.IsSpAdmmRun` with `T = 0` for the two-block relaxed subproblem yields an
`IsGirAdmmRun` trace. -/
theorem isGirAdmmRun_of_isSpAdmmRun {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {β r ρ : ℝ}
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : Optimization.IsSpAdmmRun (girAdmmF ψ 𝒢 xk) (girAdmmG φ A b σ xk)
      (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
      (girRhs φ A b xk) β r (girProxOp φ A b xk β ρ) 0 xAdmm uAdmm zAdmm) :
    IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm := by
  intro l; obtain ⟨hx_min, hu_min, hz_eq⟩ := hrun l
  refine ⟨?_, (isMinOn_girAugLag_stepY_iff_spAdmmYObj ψ φ 𝒢 A b σ xk β
    (xAdmm (l + 1)) (uAdmm l) (zAdmm l) (uAdmm (l + 1))).mpr hu_min, ?_⟩
  · by_cases hu : uAdmm l ∈ girBall φ A b σ xk
    · simp_rw [girAugLag_stepX_eq_of_mem ψ φ 𝒢 A b σ xk β ρ hu (zAdmm l) (xAdmm l)]; exact hx_min
    · rw [isMinOn_univ_iff]; intro x
      simp only [girAugLag_def, VariationalAnalysis.charIndicator_of_notMem hu,
        EReal.coe_add_top, EReal.top_add_coe, le_rfl]
  · rw [hz_eq, Optimization.spAdmmStepZ_def]
    congr 2; simp only [neg_apply, ContinuousLinearMap.id_apply]; abel

/-- Whenever `0 ≤ girSigma φ A b σ xk` and `uAdmm 0 ∈ girBall φ A b σ xk`, `IsGirAdmmRun` is
equivalent to `Optimization.IsSpAdmmRun` with `T = 0`. -/
theorem isGirAdmmRun_iff_isSpAdmmRun {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {β r ρ : ℝ} (hσk : 0 ≤ girSigma φ A b σ xk)
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hu0 : uAdmm 0 ∈ girBall φ A b σ xk) :
    IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm ↔
      Optimization.IsSpAdmmRun (girAdmmF ψ 𝒢 xk) (girAdmmG φ A b σ xk)
        (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
        (girRhs φ A b xk) β r (girProxOp φ A b xk β ρ) 0 xAdmm uAdmm zAdmm := by
  refine ⟨fun hrun l ↦ ?_, isGirAdmmRun_of_isSpAdmmRun⟩
  have hu_mem : uAdmm l ∈ girBall φ A b σ xk :=
    l.casesOn hu0 fun k ↦ mem_girBall_of_isMinOn_stepY hσk (hrun k).2.1
  obtain ⟨hx_min, hu_min, hz_eq⟩ := hrun l
  refine ⟨by simp_rw [girAugLag_stepX_eq_of_mem ψ φ 𝒢 A b σ xk β ρ hu_mem (zAdmm l) (xAdmm l)]
      at hx_min; exact hx_min,
    (isMinOn_girAugLag_stepY_iff_spAdmmYObj ψ φ 𝒢 A b σ xk β
      (xAdmm (l + 1)) (uAdmm l) (zAdmm l) (uAdmm (l + 1))).mp hu_min, ?_⟩
  rw [hz_eq, Optimization.spAdmmStepZ_def]
  congr 2; simp only [neg_apply, ContinuousLinearMap.id_apply]; abel

/-- Canonical iterate sequence `(x^{k,l}, u^{k,l}, z^{k,l})` of the inner semi-proximal ADMM solver
starting from `s₀`. -/
def girAdmmIter (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (β r ρ : ℝ)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) (l : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  Optimization.spAdmmIter (girAdmmF ψ 𝒢 xk) (girAdmmG φ A b σ xk)
    (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
    (girRhs φ A b xk) β r (girProxOp φ A b xk β ρ) 0 s₀ l

/-- Definitional unfolding of `girAdmmIter`. -/
theorem girAdmmIter_def (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (β r ρ : ℝ)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) (l : ℕ) :
    girAdmmIter ψ φ 𝒢 A b σ xk β r ρ s₀ l =
      Optimization.spAdmmIter (girAdmmF ψ 𝒢 xk) (girAdmmG φ A b σ xk)
        (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
        (girRhs φ A b xk) β r (girProxOp φ A b xk β ρ) 0 s₀ l := by rfl

@[simp]
theorem girAdmmIter_zero (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (β r ρ : ℝ)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    girAdmmIter ψ φ 𝒢 A b σ xk β r ρ s₀ 0 = s₀ := by rfl

/-- For `IsPenaltyPsi ψ`, `0 ≤ girSigma`, `0 < β`, and `0 < ρ`, `girAdmmIter` generates a valid
`IsGirAdmmRun` execution trace. -/
theorem isGirAdmmRun_girAdmmIter {ψ φ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    {xk : EuclideanSpace ℝ (Fin n)} (hσk : 0 ≤ girSigma φ A b σ xk) {β : ℝ} (hβ : 0 < β) (r : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ
      (fun l ↦ (girAdmmIter ψ φ 𝒢 A b σ xk β r ρ s₀ l).1)
      (fun l ↦ (girAdmmIter ψ φ 𝒢 A b σ xk β r ρ s₀ l).2.1)
      (fun l ↦ (girAdmmIter ψ φ 𝒢 A b σ xk β r ρ s₀ l).2.2) :=
  isGirAdmmRun_of_isSpAdmmRun <|
    Optimization.isSpAdmmRun_spAdmmIter
      (isProper_girAdmmF ψ 𝒢 xk) (convex_epigraph_girAdmmF hψ 𝒢 xk)
      (lowerSemicontinuous_girAdmmF ψ 𝒢 xk) (isProper_girAdmmG hσk)
      (convex_epigraph_girAdmmG φ A b σ xk) (lowerSemicontinuous_girAdmmG φ A b σ xk)
      (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
      (girRhs φ A b xk) β r (isSelfAdjoint_girProxOp φ A b xk β ρ)
      (girProxOp_spd φ A b xk β hρ)
      (IsSelfAdjoint.zero (R := EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
      (neg_id_spd hβ) s₀

/-- Closed-form Euclidean ball projection for the slack `u`-subproblem: for `0 < β` and
`0 < girSigma φ A b σ xk`, `u` globally minimizes `v ↦ girAugLag ψ φ 𝒢 A b σ xk β xNext v zPrev`
if and only if `u = (rad / max rad ‖w‖) • w`, where `rad = √σ_k` and
`w = A_k xNext - b^k - (1 / β) • zPrev`. -/
theorem isMinOn_girAugLag_stepU_iff (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    {xk : EuclideanSpace ℝ (Fin n)} (hσk : 0 < girSigma φ A b σ xk) {β : ℝ} (hβ : 0 < β)
    (xNext : EuclideanSpace ℝ (Fin n)) (zPrev u : EuclideanSpace ℝ (Fin m)) :
    let w := matVecLp (girMatrix φ A b xk) xNext - girRhs φ A b xk - (1 / β) • zPrev
    let rad := Real.sqrt (girSigma φ A b σ xk)
    IsMinOn (fun v ↦ girAugLag ψ φ 𝒢 A b σ xk β xNext v zPrev) Set.univ u ↔
      u = (rad / max rad ‖w‖) • w := by
  intro w rad
  have hrad : 0 < rad := Real.sqrt_pos.mpr hσk
  let u₀ : EuclideanSpace ℝ (Fin m) := (rad / max rad ‖w‖) • w
  rw [isMinOn_girAugLag_stepY_iff_spAdmmYObj ψ φ 𝒢 A b σ xk β xNext 0 zPrev u]
  have h0_sa : IsSelfAdjoint (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    IsSelfAdjoint.zero (R := EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
  have hu₀_sub :
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).adjoint zPrev -
          β • (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).adjoint
            (matVecLp (girMatrix φ A b xk) xNext +
              (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) u₀ - girRhs φ A b xk) -
          (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (u₀ - 0) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (girAdmmG φ A b σ xk) u₀ := by
    rw [subdifferential_girAdmmG_eq, adjoint_neg_id]
    have hvec :
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) zPrev -
            β • (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
              (matVecLp (girMatrix φ A b xk) xNext +
                (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) u₀ - girRhs φ A b xk) -
            (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (u₀ - 0) =
          β • (w - u₀) := by
      simp only [neg_apply, ContinuousLinearMap.id_apply, zero_apply, sub_zero]
      dsimp [w]; rw [smul_sub, smul_sub, smul_smul, mul_one_div_cancel hβ.ne', one_smul]; module
    rw [hvec]
    rcases le_or_gt ‖w‖ rad with hle | hgt
    · have hu₀_eq : u₀ = w := by dsimp [u₀]; rw [max_eq_left hle, div_self hrad.ne', one_smul]
      have hu₀_mem : u₀ ∈ girBall φ A b σ xk := by
        rw [mem_girBall_iff, hu₀_eq]
        have hsq : ‖w‖ ^ 2 ≤ rad ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hle
        rwa [Real.sq_sqrt hσk.le] at hsq
      rw [mem_convexNormalCone_girBall_iff hσk hu₀_mem, hu₀_eq, sub_self, smul_zero]
      exact ⟨0, le_rfl, (zero_smul ℝ w).symm, zero_mul _⟩
    · have hw_pos : 0 < ‖w‖ := hrad.trans hgt
      have hu₀_eq : u₀ = (rad / ‖w‖) • w := by dsimp [u₀]; rw [max_eq_right hgt.le]
      have hu₀_sq : ‖u₀‖ ^ 2 = girSigma φ A b σ xk := by
        rw [hu₀_eq, norm_smul, Real.norm_of_nonneg (div_nonneg hrad.le hw_pos.le),
          div_mul_cancel₀ _ hw_pos.ne', Real.sq_sqrt hσk.le]
      rw [mem_convexNormalCone_girBall_iff hσk (mem_girBall_iff.mpr hu₀_sq.le)]
      refine ⟨β * (‖w‖ / rad - 1), mul_nonneg hβ.le (sub_nonneg.mpr ((one_le_div hrad).mpr hgt.le)),
        ?_, by rw [hu₀_sq, sub_self, mul_zero]⟩
      rw [hu₀_eq, smul_sub, smul_smul, smul_smul, ← sub_smul]
      congr 1; field_simp [hrad.ne', hw_pos.ne']
  have hu₀_step := (Optimization.eq_spAdmmStepY_iff_mem_subdifferential (isProper_girAdmmG hσk.le)
    (convex_epigraph_girAdmmG φ A b σ xk) (lowerSemicontinuous_girAdmmG φ A b σ xk)
    (matVecLp (girMatrix φ A b xk)) (girRhs φ A b xk) β h0_sa (neg_id_spd hβ)).mpr hu₀_sub
  rw [← (Optimization.eq_spAdmmStepY_iff_isMinOn (isProper_girAdmmG hσk.le)
    (convex_epigraph_girAdmmG φ A b σ xk) (lowerSemicontinuous_girAdmmG φ A b σ xk)
    (matVecLp (girMatrix φ A b xk)) (girRhs φ A b xk) β h0_sa (neg_id_spd hβ)), ← hu₀_step]

/-- Unique global attainment of the slack `u`-subproblem at the closed-form Euclidean ball
projection. -/
theorem existsUnique_isMinOn_girAugLag_stepU (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    {xk : EuclideanSpace ℝ (Fin n)} (hσk : 0 < girSigma φ A b σ xk) {β : ℝ} (hβ : 0 < β)
    (xNext : EuclideanSpace ℝ (Fin n)) (zPrev : EuclideanSpace ℝ (Fin m)) :
    let w := matVecLp (girMatrix φ A b xk) xNext - girRhs φ A b xk - (1 / β) • zPrev
    let rad := Real.sqrt (girSigma φ A b σ xk)
    IsMinOn (fun v ↦ girAugLag ψ φ 𝒢 A b σ xk β xNext v zPrev) Set.univ
        ((rad / max rad ‖w‖) • w) ∧
      ∃! u, IsMinOn (fun v ↦ girAugLag ψ φ 𝒢 A b σ xk β xNext v zPrev) Set.univ u := by
  dsimp only
  have hiff := isMinOn_girAugLag_stepU_iff ψ φ 𝒢 A b σ hσk hβ xNext zPrev
  exact ⟨(hiff _).mpr rfl, _, (hiff _).mpr rfl, fun u hu ↦ (hiff u).mp hu⟩

end

end Papers.arxiv_2511_19163
