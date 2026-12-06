module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, "On second-order
   Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$ vector optimization problems",
   arXiv:2503.00927, https://arxiv.org/abs/2503.00927. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderTangent
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.SecondOrderTaylor
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Preliminaries for $C^{1,1}$ Vector Optimization Problems (`arXiv:2503.00927`)

Section 2 of N. V. Tuyen, *On second-order Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$
vector optimization problems* (`arXiv:2503.00927`, posted 2025-03-02).

This module bridges the paper's notation and finite-dimensional variational-analysis preliminaries
directly onto canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Vector partial orders on `Fin m → ℝ` (`≦`, `≤`, and `Multiobjective.StronglyDominates`).
- Domain (`SetValuedMap.dom`), graph (`SetValuedMap.graph`), and sequential Painlevé–Kuratowski
  outer limit `pkLimsup`.
- Bouligand tangent cone `posTangentConeAt` and contingent second-order tangent set
  `secondOrderTangentSet` (Definition 2.1) with isotony (`secondOrderTangent_mono`) and
  first-order emptiness.
- Regular/Fréchet normal cone `innerFrechetNormalCone` (with emptiness outside the set
  `frechetNormalCone_eq_empty_of_notMem`) and limiting/Mordukhovich normal cone
  `innerLimitingNormalCone` (Definition 2.2) with convex normal-cone coincidence.
- Extended-real epigraph, hypograph, limiting subdifferential (`innerLimitingSubdiff`), upper
  subdifferential (`innerUpperSubdiff`), symmetric subdifferential (`innerSymmSubdiff`), Clarke
  subdifferential (`clarkeGradSubdiff` / `innerClarkeSubdiff`), and the eq. `(2.1)` chain
  `∂φ(x) ⊆ ∂_S φ(x) ⊆ ∂_C φ(x)` (Definition 2.3).
- Limiting and Clarke coderivatives (`innerLimitingCoderivative`, `innerClarkeCoderivative`,
  Definition 2.4).
- Mordukhovich second-order subdifferential `innerSecondOrderSubdiff`, strict differentiability,
  $C^{1,1}$ regularity `IsC11` (`ContDiff ℝ 1 φ ∧ LocallyLipschitz (gradient φ)`), scalarization
  `∂²φ(x)(u) = ∂⟨u, ∇φ⟩(x)` (Definition 2.5 & Proposition 2.6), second-order symmetric
  subdifferential `secondOrderSymmSubdiff` (Definition 2.7), eq. `(2.1)` second-order chain,
  structural properties (Proposition 2.8 `(i)`–`(iii)`), and Feng–Li second-order Taylor
  inequalities (Theorem 2.9).

## Source correspondence

- Section 2 (`main.tex:128-268`): Definitions 2.1–2.5, Proposition 2.6, Definition 2.7,
  Proposition 2.8 (`main.tex:254-262`), Theorem 2.9 (`main.tex:265-268`), and Eq. (2.1)
  (`main.tex:203-205`).
-/

public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2503_00927

/-! ### Componentwise Vector Orders on `Fin m → ℝ` -/

section VectorOrders

/-- Componentwise weak inequality `a ≦ b` on `ι → ℝ`: `a l ≤ b l` for all `l`. -/
@[expose, nolint defsWithUnderscore]
def VecLE {ι : Type*} (a b : ι → ℝ) : Prop := ∀ l, a l ≤ b l

/-- Componentwise Pareto dominance `a ≤ b` on `ι → ℝ`: `a ≦ b` and `a ≠ b`. -/
@[expose, nolint defsWithUnderscore]
def VecLtNe {ι : Type*} (a b : ι → ℝ) : Prop := VecLE a b ∧ a ≠ b

/-- Componentwise strict inequality `a < b` on `ι → ℝ`: `a l < b l` for all `l`. -/
@[expose, nolint defsWithUnderscore]
def VecStrictLt {ι : Type*} (a b : ι → ℝ) : Prop := Multiobjective.StronglyDominates a b

lemma vecLE_iff {ι : Type*} {a b : ι → ℝ} : VecLE a b ↔ a ≤ b := Iff.rfl

lemma vecLtNe_iff {ι : Type*} {a b : ι → ℝ} : VecLtNe a b ↔ a < b := by
  rw [lt_iff_le_and_ne]
  rfl

@[simp, grind =]
lemma vecStrictLt_iff {ι : Type*} {a b : ι → ℝ} : VecStrictLt a b ↔ ∀ l, a l < b l := Iff.rfl

end VectorOrders

/-! ### Set-Valued Maps, Painlevé–Kuratowski Limsup, and Tangent Sets (Definition 2.1) -/

section SetValuedAndTangents

/-- Painlevé–Kuratowski sequential outer limit `Limsup_{x → xBar} F x` in finite-dimensional
Euclidean space. -/
@[expose, nolint defsWithUnderscore]
def pkLimsup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Set Y) (xBar : X) : Set Y :=
  {y | ∃ (xSeq : ℕ → X) (ySeq : ℕ → Y),
    Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ F (xSeq k)}

@[simp, grind =]
lemma mem_pkLimsup_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Set Y} {xBar : X} {y : Y} :
    y ∈ pkLimsup F xBar ↔ ∃ (xSeq : ℕ → X) (ySeq : ℕ → Y),
      Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ F (xSeq k) :=
  Iff.rfl

/-- Domain `dom F` re-exported from `SetValuedMap.dom`. -/
@[nolint defsWithUnderscore]
abbrev mapDom {X Y : Type*} (F : X → Set Y) : Set X :=
  SetValuedMap.dom F

/-- Graph `gph F` re-exported from `SetValuedMap.graph`. -/
@[nolint defsWithUnderscore]
abbrev mapGph {X Y : Type*} (F : X → Set Y) : Set (X × Y) :=
  SetValuedMap.graph F

/-- Isotony of the Bouligand tangent cone `T(Ω; xBar)` (`posTangentConeAt`). -/
theorem tangentCone_mono {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂) (xBar : E) :
    posTangentConeAt Ω₁ xBar ⊆ posTangentConeAt Ω₂ xBar :=
  tangentConeAt_mono hsub

/-- Isotony of the contingent second-order tangent set `T²(Ω; xBar, u)`. -/
theorem secondOrderTangent_mono {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂) (xBar u : E) :
    VariationalAnalysis.secondOrderTangentSet Ω₁ xBar u ⊆
      VariationalAnalysis.secondOrderTangentSet Ω₂ xBar u :=
  VariationalAnalysis.secondOrderTangentSet_mono hsub xBar u

/-- `T(Ω; xBar)` is closed and contains `0` when `xBar ∈ Ω`. -/
theorem tangentCone_isClosed_and_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] {Ω : Set E} {xBar : E} (hx : xBar ∈ Ω) :
    IsClosed (posTangentConeAt Ω xBar) ∧ (0 : E) ∈ posTangentConeAt Ω xBar :=
  ⟨VariationalAnalysis.isClosed_posTangentConeAt Ω xBar,
    VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hx⟩

/-- `T²(Ω; xBar, u)` is closed, and empty whenever `u ∉ T(Ω; xBar)`. -/
theorem secondOrderTangent_isClosed_and_eq_empty {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (Ω : Set E) (xBar u : E) :
    IsClosed (VariationalAnalysis.secondOrderTangentSet Ω xBar u) ∧
      (u ∉ posTangentConeAt Ω xBar →
        VariationalAnalysis.secondOrderTangentSet Ω xBar u = ∅) :=
  ⟨VariationalAnalysis.isClosed_secondOrderTangentSet Ω xBar u,
    VariationalAnalysis.secondOrderTangentSet_of_notMem_posTangentConeAt⟩

end SetValuedAndTangents

/-! ### Normal Cones and Extended-Real Subdifferentials (Definitions 2.2–2.3, eq. 2.1) -/

section NormalConesAndSubdiffs

/-- Fréchet/regular normal cone `N̂(xBar, Ω) = innerFrechetNormalCone Ω xBar` is empty outside `Ω`.
-/
theorem frechetNormalCone_eq_empty_of_notMem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Set H} {xBar : H} (hx : xBar ∉ Ω) :
    VariationalAnalysis.innerFrechetNormalCone Ω xBar = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hv ↦ hx hv.1

/-- For a closed set `Ω`, the limiting/Mordukhovich normal cone `N(xBar, Ω) =
innerLimitingNormalCone Ω xBar` is empty outside `Ω`. -/
theorem limitingNormalCone_eq_empty_of_isClosed_of_notMem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} (hΩ : IsClosed Ω) {xBar : H}
    (hx : xBar ∉ Ω) :
    VariationalAnalysis.innerLimitingNormalCone Ω xBar = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq] at hv
  rcases hv with ⟨u, _, hu_mem, hu_lim, _, _⟩
  exact hx (hΩ.mem_of_tendsto hu_lim (Eventually.of_forall hu_mem))

/-- `N̂(xBar, Ω) ⊆ N(xBar, Ω)` for every set `Ω` and point `xBar`. -/
theorem frechetNormalCone_subset_limitingNormalCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Ω : Set H) (xBar : H) :
    VariationalAnalysis.innerFrechetNormalCone Ω xBar ⊆
      VariationalAnalysis.innerLimitingNormalCone Ω xBar :=
  fun _ hv ↦ VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone Ω xBar hv

/-- Convex normal-cone coincidence on `EuclideanSpace ℝ (Fin n)`: `N̂(xBar, Ω) = N(xBar, Ω) =
{v | ∀ x ∈ Ω, ⟪v, x - xBar⟫_ℝ ≤ 0}` when `Ω` is convex and `xBar ∈ Ω`. -/
theorem frechetNormalCone_eq_limitingNormalCone_of_convex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω) {xBar : EuclideanSpace ℝ (Fin n)}
    (hx : xBar ∈ Ω) :
    VariationalAnalysis.innerFrechetNormalCone Ω xBar = {v | ∀ x ∈ Ω, ⟪v, x - xBar⟫_ℝ ≤ 0} ∧
    VariationalAnalysis.innerLimitingNormalCone Ω xBar = {v | ∀ x ∈ Ω, ⟪v, x - xBar⟫_ℝ ≤ 0} := by
  have h1 : VariationalAnalysis.innerFrechetNormalCone Ω xBar =
      {v | ∀ x ∈ Ω, ⟪v, x - xBar⟫_ℝ ≤ 0} := by
    ext v
    rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
      VariationalAnalysis.frechetNormalCone_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hlim⟩ x hxΩ
      by_contra hgt
      push Not at hgt
      have hxne : x ≠ xBar := by rintro rfl; simp at hgt
      have hnorm_pos : 0 < ‖x - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hxne)
      let ε : ℝ := ⟪v, x - xBar⟫_ℝ / (2 * ‖x - xBar‖)
      have hε : 0 < ε := by positivity
      have hev := hlim ε hε
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ, hball⟩
      let t : ℝ := min (1 / 2) (δ / (2 * ‖x - xBar‖))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      let y : EuclideanSpace ℝ (Fin n) := xBar + t • (x - xBar)
      have hy_sub : y - xBar = t • (x - xBar) := add_sub_cancel_left _ _
      have hy_dist : dist y xBar < δ := by
        rw [dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have ht_le : t ≤ δ / (2 * ‖x - xBar‖) := min_le_right _ _
        calc t * ‖x - xBar‖ ≤ (δ / (2 * ‖x - xBar‖)) * ‖x - xBar‖ :=
              mul_le_mul_of_nonneg_right ht_le hnorm_pos.le
          _ = δ / 2 := by field_simp [hnorm_pos.ne']
          _ < δ := half_lt_self hδ
      have hy_mem : y ∈ Ω := by
        have hcomb := hΩ hx hxΩ (sub_nonneg.2 ht_le1) ht_pos.le (sub_add_cancel 1 t)
        have heq : (1 - t) • xBar + t • x = y := by
          dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
        rwa [heq] at hcomb
      have hineq := hball hy_dist hy_mem
      rw [innerSL_apply_apply, hy_sub, inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le] at hineq
      have hdiv : ⟪v, x - xBar⟫_ℝ ≤ ε * ‖x - xBar‖ :=
        le_of_mul_le_mul_left (by linarith) ht_pos
      have heps_mul : ε * ‖x - xBar‖ = ⟪v, x - xBar⟫_ℝ / 2 := by
        dsimp [ε]; field_simp [hnorm_pos.ne']
      linarith
    · intro h
      refine ⟨hx, fun ε hε ↦ eventually_nhdsWithin_of_forall fun y hy ↦ ?_⟩
      rw [innerSL_apply_apply]
      calc ⟪v, y - xBar⟫_ℝ ≤ 0 := h y hy
        _ ≤ ε * ‖y - xBar‖ := by positivity
  have h2 : VariationalAnalysis.innerLimitingNormalCone Ω xBar =
      {v | ∀ x ∈ Ω, ⟪v, x - xBar⟫_ℝ ≤ 0} := by
    ext v
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
      (Convex.isNormallyRegularAt hΩ hx).2,
      ← VariationalAnalysis.mem_innerFrechetNormalCone_iff, h1]
  exact ⟨h1, h2⟩

/-- Hypograph of an extended-real-valued function `φ : E → EReal`. -/
@[nolint defsWithUnderscore]
def hypograph {E : Type*} (φ : E → EReal) : Set (E × ℝ) :=
  {p | (p.2 : EReal) ≤ φ p.1}

/-- Upper (super-)subdifferential `∂⁺ φ(xBar)` of a real-valued function `φ : H → ℝ` defined via
`-(∂(-φ)(xBar))` in finite-dimensional Euclidean space (matching `(-x*, 1) ∈ N((xBar, φ xBar),
hypo φ)`). -/
@[expose, nolint defsWithUnderscore]
def innerUpperSubdiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (xBar : H) : Set H :=
  -VariationalAnalysis.innerLimitingSubdiff (fun x ↦ ((-φ x : ℝ) : EReal)) xBar

@[simp, grind =]
lemma mem_innerUpperSubdiff_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {xBar v : H} :
    v ∈ innerUpperSubdiff φ xBar ↔
      -v ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ ((-φ x : ℝ) : EReal)) xBar :=
  Iff.rfl

/-- Equivalence between `(-x*, 1) ∈ N((xBar, φ xBar), hypo φ)` and `x* ∈ ∂⁺ φ(xBar)` for
real-valued functions `φ : H → ℝ` (relating `hypo φ` and `epi (-φ)` via vertical reflection
`(x, α) ↦ (x, -α)`). -/
theorem mem_innerUpperSubdiff_iff_neg_mem_limitingNormalCone_hypograph {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {xBar v : H} :
    v ∈ innerUpperSubdiff φ xBar ↔
      WithLp.toLp 2 (-v, (1 : ℝ)) ∈
        VariationalAnalysis.innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' hypograph (fun x ↦ (φ x : EReal)))
          (WithLp.toLp 2 (xBar, φ xBar)) := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] WithLp 2 (H × ℝ) :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.ofLp.1, -p.ofLp.2)
      invFun := fun p ↦ WithLp.toLp 2 (p.ofLp.1, -p.ofLp.2)
      left_inv := fun p ↦ by apply WithLp.ofLp_injective; ext <;> simp
      right_inv := fun p ↦ by apply WithLp.ofLp_injective; ext <;> simp
      map_add' := fun p q ↦ by apply WithLp.ofLp_injective; ext <;> simp [add_comm]
      map_smul' := fun r p ↦ by apply WithLp.ofLp_injective; ext <;> simp
      continuous_toFun := by
        refine (WithLp.prod_continuous_toLp 2 H ℝ).comp ?_
        exact (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 H ℝ)).prodMk
          (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 H ℝ)).neg
      continuous_invFun := by
        refine (WithLp.prod_continuous_toLp 2 H ℝ).comp ?_
        exact (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 H ℝ)).prodMk
          (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 H ℝ)).neg }
  have hpre : e ⁻¹' (WithLp.ofLp ⁻¹' hypograph (fun x ↦ (φ x : EReal))) =
      WithLp.ofLp ⁻¹' VariationalAnalysis.epigraph (fun x ↦ ((-φ x : ℝ) : EReal)) := by
    ext p
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, hypograph, Set.mem_ofPred_eq,
      VariationalAnalysis.mem_epigraph_iff]
    dsimp [e]
    norm_cast
    exact neg_le
  have he_pt : e (WithLp.toLp 2 (xBar, -φ xBar)) = WithLp.toLp 2 (xBar, φ xBar) := by
    apply WithLp.ofLp_injective
    ext <;> simp [e]
  have he_symm_eq : (e.symm : WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) =
      (e : WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) := by
    ext q; rfl
  have hlin' : (innerSL ℝ (WithLp.toLp 2 (-v, (-1 : ℝ)))).comp
      (e.symm : WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) =
      innerSL ℝ (WithLp.toLp 2 (-v, (1 : ℝ))) := by
    rw [he_symm_eq]
    ext q
    simp [e, WithLp.prod_inner_apply]
  rw [mem_innerUpperSubdiff_iff,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
      (r := -φ xBar) (by simp),
    VariationalAnalysis.mem_innerLimitingNormalCone_iff,
    VariationalAnalysis.mem_innerLimitingNormalCone_iff]
  have hnorm_iff := VariationalAnalysis.mem_limitingNormalCone_preimage_iff e
    (S := WithLp.ofLp ⁻¹' hypograph (fun x ↦ (φ x : EReal)))
    (x := WithLp.toLp 2 (xBar, -φ xBar))
    (ξ := innerSL ℝ (WithLp.toLp 2 (-v, (-1 : ℝ))))
  rw [he_pt, hpre, hlin'] at hnorm_iff
  exact hnorm_iff

/-- Symmetric subdifferential `∂_S φ(xBar) = ∂φ(xBar) ∪ ∂⁺φ(xBar)` (Definition 2.3). -/
@[expose, nolint defsWithUnderscore]
def innerSymmSubdiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (xBar : H) : Set H :=
  VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (φ x : EReal)) xBar ∪ innerUpperSubdiff φ xBar

@[simp, grind =]
lemma mem_innerSymmSubdiff_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {xBar v : H} :
    v ∈ innerSymmSubdiff φ xBar ↔
      v ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (φ x : EReal)) xBar ∨
      v ∈ innerUpperSubdiff φ xBar := Iff.rfl

/-- Hilbert-space Clarke subdifferential `cl(conv ∂φ(xBar))` for locally Lipschitz functions
`φ : H → ℝ`, coinciding with `VariationalAnalysis.clarkeGradSubdiff φ xBar`. -/
@[nolint defsWithUnderscore]
def innerClarkeSubdiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (xBar : H) : Set H :=
  closure (convexHull ℝ (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (φ x : EReal)) xBar))

/-- In finite dimensions, for a locally Lipschitz function `φ : H → ℝ`, `cl(conv ∂φ(xBar))`
equals `convexHull ℝ (innerLimitingSubdiff φ xBar)` and coincides with `clarkeGradSubdiff φ xBar`.
-/
theorem innerClarkeSubdiff_eq_clarkeGradSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {φ : H → ℝ} {xBar : H}
    (hLip : VariationalAnalysis.LocallyLipschitzAt φ xBar) :
    innerClarkeSubdiff φ xBar = VariationalAnalysis.clarkeGradSubdiff φ xBar := by
  have hLip' : VariationalAnalysis.IsLocallyLipschitzAt φ xBar :=
    VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.1 hLip
  have hconv : VariationalAnalysis.clarkeGradSubdiff φ xBar =
      convexHull ℝ (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (φ x : EReal)) xBar) :=
    VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hLip'
  have hcl_compact : IsCompact (VariationalAnalysis.clarkeGradSubdiff φ xBar) := by
    obtain ⟨K, U, hU, hl⟩ := hLip
    have hwith :
        VariationalAnalysis.IsLocallyLipschitzWithAt (K : ℝ) φ xBar :=
      ⟨K.coe_nonneg, U, hU, fun y hy z hz ↦ by
        simpa [Real.dist_eq, dist_eq_norm] using
          hl.dist_le_mul y hy z hz⟩
    exact hwith.isCompact_clarkeGradSubdiff
  rw [innerClarkeSubdiff, ← hconv, hcl_compact.isClosed.closure_eq]

/-- Eq. (2.1) (`main.tex:203-205`) chain for locally Lipschitz `φ : H → ℝ`:
`∂φ(xBar) ⊆ ∂_S φ(xBar) ⊆ ∂_C φ(xBar)`. -/
theorem limitingSubdiff_subset_symmSubdiff_subset_clarkeSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {φ : H → ℝ} {xBar : H} (hLip : VariationalAnalysis.LocallyLipschitzAt φ xBar) :
    VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (φ x : EReal)) xBar ⊆
      innerSymmSubdiff φ xBar ∧
    innerSymmSubdiff φ xBar ⊆ VariationalAnalysis.clarkeGradSubdiff φ xBar := by
  refine ⟨Set.subset_union_left, ?_⟩
  rintro v (hv | hv)
  · rw [← innerClarkeSubdiff_eq_clarkeGradSubdiff hLip]
    exact subset_closure (subset_convexHull _ _ hv)
  · have hneg_lip : VariationalAnalysis.LocallyLipschitzAt (-φ) xBar := hLip.neg
    have hneg_in : -v ∈ VariationalAnalysis.clarkeGradSubdiff (-φ) xBar := by
      rw [← innerClarkeSubdiff_eq_clarkeGradSubdiff hneg_lip]
      exact subset_closure (subset_convexHull _ _ hv)
    rw [VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg, neg_neg] at hneg_in
    exact hneg_in

end NormalConesAndSubdiffs

/-! ### $C^{1,1}$ Functions, Second-Order Subdifferentials, and Feng–Li Taylor (2.4–2.9) -/

section SecondOrderC11

/-- A function `φ : H → ℝ` is of class `C^{1,1}` (`IsC11 φ`) when it is `C¹` everywhere and its
gradient `gradient φ` is locally Lipschitz everywhere (equivalently Fréchet differentiable with
locally Lipschitz gradient). -/
@[expose, nolint defsWithUnderscore]
def IsC11 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ LocallyLipschitz (gradient φ)

lemma isC11_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → ℝ) : IsC11 φ ↔ ContDiff ℝ 1 φ ∧ LocallyLipschitz (gradient φ) := Iff.rfl

/-- Every `C^{1,1}` function is strictly differentiable at every point, with `∂φ(xBar) =
{gradient φ xBar}`. -/
theorem IsC11.hasStrictFDerivAt_and_subdiff_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} (hφ : IsC11 φ) (xBar : H) :
    HasStrictFDerivAt φ (innerSL ℝ (gradient φ xBar)) xBar ∧
    VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (φ x : EReal)) xBar = {gradient φ xBar} := by
  have hgrad := hφ.1.hasStrictFDerivAt (x := xBar) one_ne_zero
  have h1 : HasStrictFDerivAt φ (innerSL ℝ (gradient φ xBar)) xBar := by
    rwa [show innerSL ℝ (gradient φ xBar) = fderiv ℝ φ xBar by
      change (InnerProductSpace.toDual ℝ H)
        ((InnerProductSpace.toDual ℝ H).symm (fderiv ℝ φ xBar)) = _
      simp]
  exact ⟨h1, VariationalAnalysis.innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt h1⟩

/-- Definition 2.5 and Proposition 2.6: for `φ ∈ C^{1,1}(H)` in finite dimensions,
`∂²φ(xBar)(u) := ∂²φ(xBar, ∇φ(xBar))(u) = (D* ∇φ)(xBar)(u) = ∂⟨u, ∇φ⟩(xBar)`. -/
theorem secondOrderSubdiff_eq_coderivative_and_subdiff_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {φ : H → ℝ} (hφ : IsC11 φ) (xBar u : H) :
    VariationalAnalysis.innerSecondOrderSubdiff (fun x ↦ (φ x : EReal)) xBar (gradient φ xBar) u =
      VariationalAnalysis.innerLimitingCoderivative (fun z ↦ {gradient φ z}) xBar
        (gradient φ xBar) u ∧
    VariationalAnalysis.innerSecondOrderSubdiff (fun x ↦ (φ x : EReal)) xBar (gradient φ xBar) u =
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (⟪u, gradient φ z⟫_ℝ : EReal)) xBar :=
  ⟨VariationalAnalysis.innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient
      hφ.1.contDiffAt u,
    VariationalAnalysis.innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner
      hφ.1.contDiffAt (hφ.2 xBar) u⟩

/-- Definition 2.7: Second-order symmetric subdifferential `∂_S² φ(xBar)(u) := ∂_S ⟨u, ∇φ⟩(xBar)`.
-/
@[nolint defsWithUnderscore]
noncomputable def secondOrderSymmSubdiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (φ : H → ℝ) (xBar u : H) : Set H :=
  innerSymmSubdiff (fun z ↦ ⟪u, gradient φ z⟫_ℝ) xBar

/-- Clarke second-order subdifferential `∂_C² φ(xBar)(u) := cl(conv ∂²φ(xBar)(u))` in `H`. -/
@[nolint defsWithUnderscore]
noncomputable def secondOrderClarkeSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ : H → ℝ) (xBar u : H) : Set H :=
  innerClarkeSubdiff (fun z ↦ ⟪u, gradient φ z⟫_ℝ) xBar

/-- Second-order inclusion chain (paper eq. after Def. 2.7):
`∂²φ(xBar)(u) ⊆ ∂_S²φ(xBar)(u) ⊆ ∂_C²φ(xBar)(u)` for `φ ∈ C^{1,1}(H)`. -/
theorem secondOrderSubdiff_subset_symm_subset_clarke {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : IsC11 φ) (xBar u : H) :
    VariationalAnalysis.innerSecondOrderSubdiff (fun x ↦ (φ x : EReal)) xBar (gradient φ xBar) u ⊆
      secondOrderSymmSubdiff φ xBar u ∧
    secondOrderSymmSubdiff φ xBar u ⊆ secondOrderClarkeSubdiff φ xBar u := by
  have hLip : VariationalAnalysis.LocallyLipschitzAt (fun z ↦ ⟪u, gradient φ z⟫_ℝ) xBar :=
    ((innerSL ℝ u).lipschitzWith.locallyLipschitzAt (gradient φ xBar)).comp (hφ.2 xBar)
  have hchain := limitingSubdiff_subset_symmSubdiff_subset_clarkeSubdiff hLip
  have heq : VariationalAnalysis.innerSecondOrderSubdiff (fun x ↦ (φ x : EReal)) xBar
      (gradient φ xBar) u =
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (⟪u, gradient φ z⟫_ℝ : EReal)) xBar :=
    (secondOrderSubdiff_eq_coderivative_and_subdiff_inner hφ xBar u).2
  rw [heq]
  refine ⟨hchain.1, ?_⟩
  rw [secondOrderClarkeSubdiff, innerClarkeSubdiff_eq_clarkeGradSubdiff hLip]
  exact hchain.2

/-- Proposition 2.8 (`main.tex:254-262`): structural properties `(i)`–`(iii)` of `∂²φ` for
`φ ∈ C^{1,1}`. -/
theorem secondOrderSubdiff_properties {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : IsC11 φ) (xBar : H) :
    (∀ lam : ℝ, 0 ≤ lam → ∀ u : H,
      VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar (gradient φ xBar)
        (lam • u) =
      lam • VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar
        (gradient φ xBar) u) ∧
    (∀ u : H,
      (VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar (gradient φ xBar)
        u).Nonempty ∧
      IsCompact (VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (φ z : EReal)) xBar
        (gradient φ xBar) u)) ∧
    (∀ u : H,
      (∃ U ∈ 𝓝 xBar, ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ U, ∀ v ∈
        VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (φ y : EReal)) z (gradient φ z) u,
        ‖v‖ ≤ R) ∧
      (∀ (xSeq vSeq : ℕ → H) (v : H),
        Tendsto xSeq atTop (𝓝 xBar) → Tendsto vSeq atTop (𝓝 v) →
        (∀ k, vSeq k ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (φ y : EReal))
          (xSeq k) (gradient φ (xSeq k)) u) →
        v ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (φ y : EReal)) xBar
          (gradient φ xBar) u)) := by
  refine ⟨fun lam hlam u ↦ VariationalAnalysis.innerSecondOrderSubdiff_coe_smul
      hφ.1.contDiffAt (hφ.2 xBar) hlam u,
    fun u ↦ ⟨VariationalAnalysis.nonempty_innerSecondOrderSubdiff_coe hφ.1.contDiffAt (hφ.2 xBar) u,
      VariationalAnalysis.isCompact_innerSecondOrderSubdiff_coe hφ.1.contDiffAt (hφ.2 xBar) u⟩,
    fun u ↦ ⟨VariationalAnalysis.locallyBounded_innerSecondOrderSubdiff_coe
        hφ.1.contDiffAt (hφ.2 xBar) u,
      fun xSeq vSeq v hx hv hmem ↦ VariationalAnalysis.mem_innerSecondOrderSubdiff_coe_of_tendsto
        hφ.1.contDiffAt hmem hx tendsto_const_nhds hv⟩⟩

/-- Theorem 2.9 (`main.tex:265-268`): Feng–Li second-order Taylor inequality for `φ ∈ C^{1,1}`
(note `PaperLib` establishes the stronger single-point form `ξ = ξ'`, which directly yields the
paper's `(z, ξ), (z', ξ')` form). -/
theorem secondOrderTaylor_inequality {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : IsC11 φ) (a b : H) :
    ∃ ξ ∈ segment ℝ a b, ∃ z ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (φ y : EReal))
      ξ (gradient φ ξ) (b - a),
    ∃ ξ' ∈ segment ℝ a b, ∃ z' ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (φ y : EReal))
      ξ' (gradient φ ξ') (b - a),
      (1 / 2 : ℝ) * ⟪z', b - a⟫_ℝ ≤ φ b - φ a - ⟪gradient φ a, b - a⟫_ℝ ∧
      φ b - φ a - ⟪gradient φ a, b - a⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪z, b - a⟫_ℝ := by
  obtain ⟨ξ, hξ, z', hz', z, hz, hle, hge⟩ :=
    VariationalAnalysis.exists_mem_segment_innerSecondOrderSubdiff_le_and_ge
      (fun x _ ↦ hφ.1.contDiffAt) (fun x _ ↦ hφ.2 x)
  exact ⟨ξ, hξ, z, hz, ξ, hξ, z', hz', hle, hge⟩

end SecondOrderC11

end Papers.arxiv_2503_00927
