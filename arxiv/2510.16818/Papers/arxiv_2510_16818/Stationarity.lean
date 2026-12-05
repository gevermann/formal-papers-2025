module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Meiqi
   Ma, "A Surrogate Value Function Formulation for Bilevel Optimization", arXiv:2510.16818 (v1),
   https://arxiv.org/abs/2510.16818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16818.Defs

/-!
# Stationarity Hierarchies, General MPECs, and Pseudoconvexity Bridges

Active/biactive/inactive index sets, W/C/M/S-stationarity hierarchies for `(SVF)`, S-stationarity
for `(KP)` and `(CP)`, Clarke stationarity for `(VP)`, general `MPECProgram` and `MPEC-NNAMCQ`
embeddings (`toSVFMPEC`, `toSVFBaseMPEC`, `toLowerKKTMPEC`, `toKPMPEC`), lower-level Lagrangian
pseudoconvexity (Assumption 3.1), and partial calmness for `(VP)` and `(SVF)` in
"A Surrogate Value Function Formulation for Bilevel Optimization" (Xu, Dai, Liu, and Ma,
`arXiv:2510.16818v1`), formalized under standard Lean axioms.

## Main declarations

- Stationarity hierarchies and index sets:
  `BilevelProgram.activeSet`, `BilevelProgram.indexIg`, `BilevelProgram.indexI0`,
  `BilevelProgram.indexIs`, `BilevelProgram.IsWStationarySVFWith`,
  `BilevelProgram.IsWStationarySVF`, `BilevelProgram.IsCStationarySVF`,
  `BilevelProgram.IsMStationarySVF`, `BilevelProgram.IsSStationarySVF`,
  `BilevelProgram.IsSStationaryKP`, `BilevelProgram.IsVPStationary`,
  `BilevelProgram.IsSStationaryCP`, `BilevelProgram.MemValueClarkeSubdiff`.
- MPEC framework and constraint qualification:
  `IsMMultiplierPair`, `MPECProgram`, `MPECProgram.IsSmooth`, `MPECProgram.IsFeasible`,
  `MPECProgram.feasibleSet`, `MPECProgram.indexIg`, `MPECProgram.indexAlpha`,
  `MPECProgram.indexBeta`, `MPECProgram.indexGamma`, `MPECProgram.IsAbnormalMMultiplier`,
  `MPECProgram.HasMPECNNAMCQ`, `MPECProgram.IsFritzJohnMStationary`, `MPECProgram.IsMStationary`,
  `MPECProgram.IsFritzJohnMStationary.isMStationary_of_hasMPECNNAMCQ`,
  `BilevelProgram.toSVFMPEC`, `BilevelProgram.toSVFBaseMPEC`, `BilevelProgram.toLowerKKTMPEC`,
  `BilevelProgram.toKPMPEC`.
- Pseudoconvexity and partial calmness:
  `BilevelProgram.HasPseudoconvexLagrangian`, `BilevelProgram.hasPseudoconvexLagrangian_of_convex`,
  `BilevelProgram.mem_lowerSolSet_of_isSVFBaseFeasible`,
  `BilevelProgram.mem_lowerSolSet_of_isSVFFeasible`,
  `BilevelProgram.IsVPPartiallyCalmAt`, `BilevelProgram.IsSVFPartiallyCalmAt`.

## Source correspondence

Anchored to `SPALapproxVP-251019.tex`:
- Section 2.1: active/biactive/inactive index sets and W-, C-, M-,
  and S-stationarity for `(SVF)`.
- Section 3.1: general MPEC, `MPEC-NNAMCQ`, Lagrangian pseudoconvexity
  (Assumption 3.1), and partial calmness of `(VP)` and `(SVF)`.
- Section 3.2: stationarity of `(VP)`, `(KP)`, and `(CP)`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2510_16818

namespace BilevelProgram
variable {d l m : ℕ}

/-! ### Index Sets, Stationarity Hierarchies, and Subgradient Inclusion -/

/-- Active lower-level constraint index set `I(x, y) = {i : g_i(x, y) = 0}`. -/
noncomputable def activeSet (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ P.lowerCon i (x, y) = 0
/-- Strongly active lower-level index set `I_g(x, u) = {i : g_i(x, u) = 0 ∧ s_i > 0}`. -/
noncomputable def indexIg (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ P.lowerCon i (x, u) = 0 ∧ 0 < s i
/-- Biactive lower-level index set `I_0(x, u) = {i : g_i(x, u) = 0 ∧ s_i = 0}`. -/
noncomputable def indexI0 (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ P.lowerCon i (x, u) = 0 ∧ s i = 0
/-- Inactive lower-level index set `I_s(x, u) = {i : g_i(x, u) < 0 ∧ s_i = 0}`. -/
noncomputable def indexIs (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ P.lowerCon i (x, u) < 0 ∧ s i = 0
/-- Definitional unfolding of `activeSet`. -/
theorem activeSet_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) :
    P.activeSet x y = Finset.univ.filter fun i ↦ P.lowerCon i (x, y) = 0 := rfl
/-- Definitional unfolding of `indexIg`. -/
theorem indexIg_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    P.indexIg x u s = Finset.univ.filter fun i ↦ P.lowerCon i (x, u) = 0 ∧ 0 < s i := rfl
/-- Definitional unfolding of `indexI0`. -/
theorem indexI0_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    P.indexI0 x u s = Finset.univ.filter fun i ↦ P.lowerCon i (x, u) = 0 ∧ s i = 0 := rfl
/-- Definitional unfolding of `indexIs`. -/
theorem indexIs_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    P.indexIs x u s = Finset.univ.filter fun i ↦ P.lowerCon i (x, u) < 0 ∧ s i = 0 := rfl
/-- Membership in `activeSet`. -/
@[simp, grind =] theorem mem_activeSet_iff (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) (i : Fin m) :
    i ∈ P.activeSet x y ↔ P.lowerCon i (x, y) = 0 := by simp [activeSet]
/-- Membership in `indexIg`. -/
@[simp, grind =] theorem mem_indexIg_iff (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    i ∈ P.indexIg x u s ↔ P.lowerCon i (x, u) = 0 ∧ 0 < s i := by simp [indexIg]
/-- Membership in `indexI0`. -/
@[simp, grind =] theorem mem_indexI0_iff (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    i ∈ P.indexI0 x u s ↔ P.lowerCon i (x, u) = 0 ∧ s i = 0 := by simp [indexI0]
/-- Membership in `indexIs`. -/
@[simp, grind =] theorem mem_indexIs_iff (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    i ∈ P.indexIs x u s ↔ P.lowerCon i (x, u) < 0 ∧ s i = 0 := by simp [indexIs]

/-- Disjointness of `indexIg` and `indexI0`. -/
theorem disjoint_indexIg_indexI0 (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    Disjoint (P.indexIg x u s) (P.indexI0 x u s) :=
  Finset.disjoint_left.2 fun i hg h0 ↦ (P.mem_indexIg_iff x u s i).1 hg |>.2.ne'
    ((P.mem_indexI0_iff x u s i).1 h0).2
/-- Disjointness of `indexIg` and `indexIs`. -/
theorem disjoint_indexIg_indexIs (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    Disjoint (P.indexIg x u s) (P.indexIs x u s) :=
  Finset.disjoint_left.2 fun i hg hs ↦ (P.mem_indexIg_iff x u s i).1 hg |>.2.ne'
    ((P.mem_indexIs_iff x u s i).1 hs).2
/-- Disjointness of `indexI0` and `indexIs`. -/
theorem disjoint_indexI0_indexIs (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    Disjoint (P.indexI0 x u s) (P.indexIs x u s) :=
  Finset.disjoint_left.2 fun i h0 hs ↦ ((P.mem_indexIs_iff x u s i).1 hs).1.ne
    ((P.mem_indexI0_iff x u s i).1 h0).1
/-- Under multiplier nonnegativity, `indexIg ∪ indexI0 = activeSet`. -/
theorem indexIg_union_indexI0 {P : BilevelProgram d l m} {x : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin l)} {s : EuclideanSpace ℝ (Fin m)} (hs : ∀ i, 0 ≤ s i) :
    P.indexIg x u s ∪ P.indexI0 x u s = P.activeSet x u := by
  ext i; simp only [Finset.mem_union, mem_indexIg_iff, mem_indexI0_iff, mem_activeSet_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hg ↦ ?_⟩
  rcases eq_or_lt_of_le (hs i) with h0 | hpos
  · exact Or.inr ⟨hg, h0.symm⟩
  · exact Or.inl ⟨hg, hpos⟩
/-- Under complementarity `0 ≤ s_i`, `g_i(x, u) ≤ 0`, and `s_i g_i(x, u) = 0`, the sets
`indexIg`, `indexI0`, and `indexIs` partition `Fin m`. -/
theorem indexIg_union_indexI0_union_indexIs {P : BilevelProgram d l m}
    {x : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin l)} {s : EuclideanSpace ℝ (Fin m)}
    (hcomp : ∀ i, 0 ≤ s i ∧ P.lowerCon i (x, u) ≤ 0 ∧ s i * P.lowerCon i (x, u) = 0) :
    P.indexIg x u s ∪ P.indexI0 x u s ∪ P.indexIs x u s = Finset.univ := by
  rw [P.indexIg_union_indexI0 fun i ↦ (hcomp i).1]; ext i
  simp only [Finset.mem_union, mem_activeSet_iff, mem_indexIs_iff, Finset.mem_univ, iff_true]
  rcases lt_or_eq_of_le (hcomp i).2.1 with hlt | heq
  · exact Or.inr ⟨hlt, (mul_eq_zero.1 (hcomp i).2.2).resolve_right hlt.ne⟩
  · exact Or.inl heq
/-- Under complementarity `s_i g_i(x, u) = 0`, sums weighted by `s_i` restrict to `activeSet`. -/
theorem sum_activeSet_smul_eq_sum {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {P : BilevelProgram d l m} {x : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)} (hcomp : ∀ i, s i * P.lowerCon i (x, u) = 0) (α : Fin m → M) :
    ∑ i ∈ P.activeSet x u, s i • α i = ∑ i, s i • α i := by
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [(mul_eq_zero.1 (hcomp i)).resolve_right (by rwa [mem_activeSet_iff] at hi), zero_smul]
/-- Under complementarity at `(x̄, ū, s̄)`, `kktMapY x' u' s̄` restricts to `activeSet x̄ ū`. -/
theorem kktMapY_eq_sum_activeSet {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hcomp : ∀ i, sBar i * P.lowerCon i (xBar, uBar) = 0)
    (x' : EuclideanSpace ℝ (Fin d)) (u' : EuclideanSpace ℝ (Fin l)) :
    P.kktMapY x' u' sBar =
      P.lowerGradY x' u' + ∑ i ∈ P.activeSet xBar uBar, sBar i • P.lowerConGradY i x' u' := by
  rw [kktMapY_def, sum_activeSet_smul_eq_sum hcomp]
/-- Under complementarity at `(x̄, ū, s̄)`, `kktJacXAdjoint` restricts to `activeSet x̄ ū`. -/
theorem kktJacXAdjoint_eq_sum_activeSet {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hcomp : ∀ i, sBar i * P.lowerCon i (xBar, uBar) = 0)
    (μPhi : EuclideanSpace ℝ (Fin l)) : P.kktJacXAdjoint xBar uBar sBar μPhi =
    ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerGradY x' uBar +
      ∑ i ∈ P.activeSet xBar uBar, sBar i • P.lowerConGradY i x' uBar) xBar) μPhi := by
  simp_rw [← kktMapY_eq_sum_activeSet hcomp]; rfl
/-- Under complementarity at `(x̄, ū, s̄)`, `kktJacUAdjoint` restricts to `activeSet x̄ ū`. -/
theorem kktJacUAdjoint_eq_sum_activeSet {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hcomp : ∀ i, sBar i * P.lowerCon i (xBar, uBar) = 0)
    (μPhi : EuclideanSpace ℝ (Fin l)) : P.kktJacUAdjoint xBar uBar sBar μPhi =
    ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerGradY xBar u' +
      ∑ i ∈ P.activeSet xBar uBar, sBar i • P.lowerConGradY i xBar u') uBar) μPhi := by
  simp_rw [← kktMapY_eq_sum_activeSet hcomp]; rfl

/-- Weak stationarity (W-stationarity) of `(x̄, ȳ, ū, s̄)` for `(SVF)` with explicit multipliers
`(λ_0, λ, μ_φ, μ^g)`. -/
def IsWStationarySVFWith (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m))
    (lam0 : ℝ) (lam : Fin m → ℝ) (μPhi : EuclideanSpace ℝ (Fin l)) (μg : Fin m → ℝ) : Prop :=
  P.IsSVFFeasible xBar yBar uBar sBar ∧ 0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
    lam0 * (P.lowerObj (xBar, yBar) - P.lowerObj (xBar, uBar)) = 0 ∧
    P.upperGradX xBar yBar + lam0 • (P.lowerGradX xBar yBar - P.lowerGradX xBar uBar) +
      ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradX i xBar yBar +
      P.kktJacXAdjoint xBar uBar sBar μPhi +
      ∑ i ∈ P.activeSet xBar uBar, μg i • P.lowerConGradX i xBar uBar = 0 ∧
    P.upperGradY xBar yBar + lam0 • P.lowerGradY xBar yBar +
      ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradY i xBar yBar = 0 ∧
    -(lam0 • P.lowerGradY xBar uBar) +
      ∑ i ∈ P.activeSet xBar uBar, μg i • P.lowerConGradY i xBar uBar +
      P.kktJacUAdjoint xBar uBar sBar μPhi = 0 ∧
    (∀ i ∈ P.indexIs xBar uBar sBar, μg i = 0) ∧
    (∀ i ∈ P.indexIg xBar uBar sBar, ⟪P.lowerConGradY i xBar uBar, μPhi⟫_ℝ = 0)
/-- Definitional unfolding of `IsWStationarySVFWith`. -/
theorem isWStationarySVFWith_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m))
    (lam0 : ℝ) (lam : Fin m → ℝ) (μPhi : EuclideanSpace ℝ (Fin l)) (μg : Fin m → ℝ) :
    P.IsWStationarySVFWith xBar yBar uBar sBar lam0 lam μPhi μg ↔
      P.IsSVFFeasible xBar yBar uBar sBar ∧ 0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
      lam0 * (P.lowerObj (xBar, yBar) - P.lowerObj (xBar, uBar)) = 0 ∧
      P.upperGradX xBar yBar + lam0 • (P.lowerGradX xBar yBar - P.lowerGradX xBar uBar) +
        ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradX i xBar yBar +
        P.kktJacXAdjoint xBar uBar sBar μPhi +
        ∑ i ∈ P.activeSet xBar uBar, μg i • P.lowerConGradX i xBar uBar = 0 ∧
      P.upperGradY xBar yBar + lam0 • P.lowerGradY xBar yBar +
        ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradY i xBar yBar = 0 ∧
      -(lam0 • P.lowerGradY xBar uBar) +
        ∑ i ∈ P.activeSet xBar uBar, μg i • P.lowerConGradY i xBar uBar +
        P.kktJacUAdjoint xBar uBar sBar μPhi = 0 ∧
      (∀ i ∈ P.indexIs xBar uBar sBar, μg i = 0) ∧
      (∀ i ∈ P.indexIg xBar uBar sBar, ⟪P.lowerConGradY i xBar uBar, μPhi⟫_ℝ = 0) := Iff.rfl

/-- Weak stationary point (W-stationary point) of `(SVF)`. -/
def IsWStationarySVF (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ lam0 lam μPhi μg, P.IsWStationarySVFWith xBar yBar uBar sBar lam0 lam μPhi μg
/-- Clarke stationary point (C-stationary point) of `(SVF)`. -/
def IsCStationarySVF (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ lam0 lam μPhi μg, P.IsWStationarySVFWith xBar yBar uBar sBar lam0 lam μPhi μg ∧
    ∀ i ∈ P.indexI0 xBar uBar sBar, 0 ≤ μg i * ⟪P.lowerConGradY i xBar uBar, μPhi⟫_ℝ
/-- Mordukhovich stationary point (M-stationary point) of `(SVF)`. -/
def IsMStationarySVF (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ lam0 lam μPhi μg, P.IsWStationarySVFWith xBar yBar uBar sBar lam0 lam μPhi μg ∧
    ∀ i ∈ P.indexI0 xBar uBar sBar,
      (0 < μg i ∧ 0 < ⟪P.lowerConGradY i xBar uBar, μPhi⟫_ℝ) ∨
        μg i * ⟪P.lowerConGradY i xBar uBar, μPhi⟫_ℝ = 0
/-- Strong stationary point (S-stationary point) of `(SVF)`. -/
def IsSStationarySVF (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ lam0 lam μPhi μg, P.IsWStationarySVFWith xBar yBar uBar sBar lam0 lam μPhi μg ∧
    ∀ i ∈ P.indexI0 xBar uBar sBar, 0 ≤ μg i ∧ 0 ≤ ⟪P.lowerConGradY i xBar uBar, μPhi⟫_ℝ
/-- Definitional unfolding of `IsWStationarySVF`. -/
theorem isWStationarySVF_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) :
    P.IsWStationarySVF xBar yBar uBar sBar ↔
      ∃ lam0 lam μPhi μg, P.IsWStationarySVFWith xBar yBar uBar sBar lam0 lam μPhi μg := Iff.rfl
/-- Definitional unfolding of `IsCStationarySVF`. -/
theorem isCStationarySVF_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) :
    P.IsCStationarySVF xBar yBar uBar sBar ↔
      ∃ lam0 lam μPhi μg, P.IsWStationarySVFWith xBar yBar uBar sBar lam0 lam μPhi μg ∧
        ∀ i ∈ P.indexI0 xBar uBar sBar, 0 ≤ μg i * ⟪P.lowerConGradY i xBar uBar, μPhi⟫_ℝ := Iff.rfl
/-- Definitional unfolding of `IsMStationarySVF`. -/
theorem isMStationarySVF_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) :
    P.IsMStationarySVF xBar yBar uBar sBar ↔
      ∃ lam0 lam μPhi μg, P.IsWStationarySVFWith xBar yBar uBar sBar lam0 lam μPhi μg ∧
        ∀ i ∈ P.indexI0 xBar uBar sBar,
          (0 < μg i ∧ 0 < ⟪P.lowerConGradY i xBar uBar, μPhi⟫_ℝ) ∨
            μg i * ⟪P.lowerConGradY i xBar uBar, μPhi⟫_ℝ = 0 := Iff.rfl
/-- Definitional unfolding of `IsSStationarySVF`. -/
theorem isSStationarySVF_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) :
    P.IsSStationarySVF xBar yBar uBar sBar ↔
      ∃ lam0 lam μPhi μg, P.IsWStationarySVFWith xBar yBar uBar sBar lam0 lam μPhi μg ∧
        ∀ i ∈ P.indexI0 xBar uBar sBar, 0 ≤ μg i ∧ 0 ≤ ⟪P.lowerConGradY i xBar uBar, μPhi⟫_ℝ :=
  Iff.rfl

/-- Every S-stationary point of `(SVF)` is M-stationary. -/
theorem IsSStationarySVF.isMStationarySVF {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (h : P.IsSStationarySVF xBar yBar uBar sBar) :
    P.IsMStationarySVF xBar yBar uBar sBar := by
  obtain ⟨lam0, lam, μPhi, μg, hw, hs⟩ := h; refine ⟨lam0, lam, μPhi, μg, hw, fun i hi ↦ ?_⟩
  rcases eq_or_lt_of_le (hs i hi).1 with h10 | h1pos
  · exact Or.inr (by rw [← h10, zero_mul])
  · rcases eq_or_lt_of_le (hs i hi).2 with h20 | h2pos
    · exact Or.inr (by rw [← h20, mul_zero])
    · exact Or.inl ⟨h1pos, h2pos⟩
/-- Every M-stationary point of `(SVF)` is C-stationary. -/
theorem IsMStationarySVF.isCStationarySVF {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (h : P.IsMStationarySVF xBar yBar uBar sBar) :
    P.IsCStationarySVF xBar yBar uBar sBar := by
  obtain ⟨lam0, lam, μPhi, μg, hw, hm⟩ := h
  exact ⟨lam0, lam, μPhi, μg, hw, fun i hi ↦
    (hm i hi).elim (fun ⟨h1, h2⟩ ↦ (mul_pos h1 h2).le) fun h0 ↦ h0.ge⟩
/-- Every C-stationary point of `(SVF)` is W-stationary. -/
theorem IsCStationarySVF.isWStationarySVF {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (h : P.IsCStationarySVF xBar yBar uBar sBar) :
    P.IsWStationarySVF xBar yBar uBar sBar :=
  let ⟨lam0, lam, μPhi, μg, hw, _⟩ := h; ⟨lam0, lam, μPhi, μg, hw⟩

/-- Strong stationary point (S-stationary point) of the KKT reformulation `(KP)`. -/
def IsSStationaryKP (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsKPFeasible xBar yBar sBar ∧ ∃ (μPhi : EuclideanSpace ℝ (Fin l)) (μ : Fin m → ℝ),
    P.upperGradX xBar yBar + P.kktJacXAdjoint xBar yBar sBar μPhi +
      ∑ i ∈ P.activeSet xBar yBar, μ i • P.lowerConGradX i xBar yBar = 0 ∧
    P.upperGradY xBar yBar +
      ∑ i ∈ P.activeSet xBar yBar, μ i • P.lowerConGradY i xBar yBar +
      P.kktJacUAdjoint xBar yBar sBar μPhi = 0 ∧
    (∀ i ∈ P.indexIs xBar yBar sBar, μ i = 0) ∧
    (∀ i ∈ P.indexIg xBar yBar sBar, ⟪P.lowerConGradY i xBar yBar, μPhi⟫_ℝ = 0) ∧
    (∀ i ∈ P.indexI0 xBar yBar sBar, 0 ≤ μ i ∧ 0 ≤ ⟪P.lowerConGradY i xBar yBar, μPhi⟫_ℝ)
/-- Definitional unfolding of `IsSStationaryKP`. -/
theorem isSStationaryKP_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) :
    P.IsSStationaryKP xBar yBar sBar ↔
      P.IsKPFeasible xBar yBar sBar ∧ ∃ (μPhi : EuclideanSpace ℝ (Fin l)) (μ : Fin m → ℝ),
        P.upperGradX xBar yBar + P.kktJacXAdjoint xBar yBar sBar μPhi +
          ∑ i ∈ P.activeSet xBar yBar, μ i • P.lowerConGradX i xBar yBar = 0 ∧
        P.upperGradY xBar yBar +
          ∑ i ∈ P.activeSet xBar yBar, μ i • P.lowerConGradY i xBar yBar +
          P.kktJacUAdjoint xBar yBar sBar μPhi = 0 ∧
        (∀ i ∈ P.indexIs xBar yBar sBar, μ i = 0) ∧
        (∀ i ∈ P.indexIg xBar yBar sBar, ⟪P.lowerConGradY i xBar yBar, μPhi⟫_ℝ = 0) ∧
        (∀ i ∈ P.indexI0 xBar yBar sBar,
          0 ≤ μ i ∧ 0 ≤ ⟪P.lowerConGradY i xBar yBar, μPhi⟫_ℝ) := Iff.rfl

/-- Nonsmooth Clarke stationary point of the value-function formulation `(VP)`. -/
def IsVPStationary (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) : Prop :=
  P.IsVPFeasible xBar yBar ∧ ∃ (lam0 : ℝ) (lam : Fin m → ℝ),
    0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * P.lowerCon i (xBar, yBar) = 0) ∧
    (∃ v ∈ clarkeSubdiffVec P.lowerValue xBar,
      P.upperGradX xBar yBar + lam0 • (P.lowerGradX xBar yBar - v) +
        ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradX i xBar yBar = 0) ∧
    P.upperGradY xBar yBar + lam0 • P.lowerGradY xBar yBar +
      ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradY i xBar yBar = 0
/-- Definitional unfolding of `IsVPStationary`. -/
theorem isVPStationary_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) : P.IsVPStationary xBar yBar ↔
    P.IsVPFeasible xBar yBar ∧ ∃ (lam0 : ℝ) (lam : Fin m → ℝ),
      0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * P.lowerCon i (xBar, yBar) = 0) ∧
      (∃ v ∈ clarkeSubdiffVec P.lowerValue xBar,
        P.upperGradX xBar yBar + lam0 • (P.lowerGradX xBar yBar - v) +
          ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradX i xBar yBar = 0) ∧
      P.upperGradY xBar yBar + lam0 • P.lowerGradY xBar yBar +
        ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradY i xBar yBar = 0 := Iff.rfl

/-- Strong stationary point (S-stationary point) of the combined program `(CP)`. -/
def IsSStationaryCP (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsCPFeasible xBar yBar sBar ∧
    ∃ (lam0 : ℝ) (νg : Fin m → ℝ) (μPhi : EuclideanSpace ℝ (Fin l)), 0 ≤ lam0 ∧
      (∃ v ∈ clarkeSubdiffVec P.lowerValue xBar,
        P.upperGradX xBar yBar + lam0 • (P.lowerGradX xBar yBar - v) +
          ∑ i ∈ P.activeSet xBar yBar, νg i • P.lowerConGradX i xBar yBar +
          P.kktJacXAdjoint xBar yBar sBar μPhi = 0) ∧
      P.upperGradY xBar yBar + lam0 • P.lowerGradY xBar yBar +
        ∑ i ∈ P.activeSet xBar yBar, νg i • P.lowerConGradY i xBar yBar +
        P.kktJacUAdjoint xBar yBar sBar μPhi = 0 ∧
      (∀ i ∈ P.indexIs xBar yBar sBar, νg i = 0) ∧
      (∀ i ∈ P.indexIg xBar yBar sBar, ⟪P.lowerConGradY i xBar yBar, μPhi⟫_ℝ = 0) ∧
      (∀ i ∈ P.indexI0 xBar yBar sBar,
        0 ≤ νg i ∧ 0 ≤ ⟪P.lowerConGradY i xBar yBar, μPhi⟫_ℝ)
/-- Definitional unfolding of `IsSStationaryCP`. -/
theorem isSStationaryCP_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) :
    P.IsSStationaryCP xBar yBar sBar ↔
      P.IsCPFeasible xBar yBar sBar ∧
        ∃ (lam0 : ℝ) (νg : Fin m → ℝ) (μPhi : EuclideanSpace ℝ (Fin l)), 0 ≤ lam0 ∧
          (∃ v ∈ clarkeSubdiffVec P.lowerValue xBar,
            P.upperGradX xBar yBar + lam0 • (P.lowerGradX xBar yBar - v) +
              ∑ i ∈ P.activeSet xBar yBar, νg i • P.lowerConGradX i xBar yBar +
              P.kktJacXAdjoint xBar yBar sBar μPhi = 0) ∧
          P.upperGradY xBar yBar + lam0 • P.lowerGradY xBar yBar +
            ∑ i ∈ P.activeSet xBar yBar, νg i • P.lowerConGradY i xBar yBar +
            P.kktJacUAdjoint xBar yBar sBar μPhi = 0 ∧
          (∀ i ∈ P.indexIs xBar yBar sBar, νg i = 0) ∧
          (∀ i ∈ P.indexIg xBar yBar sBar, ⟪P.lowerConGradY i xBar yBar, μPhi⟫_ℝ = 0) ∧
          (∀ i ∈ P.indexI0 xBar yBar sBar,
            0 ≤ νg i ∧ 0 ≤ ⟪P.lowerConGradY i xBar yBar, μPhi⟫_ℝ) := Iff.rfl

/-- Inclusion `∇_1 f(x̄, ū) + ∑_{i ∈ I(x̄, ū)} s̄_i ∇_1 g_i(x̄, ū) ∈ ∂^c V(x̄)`. -/
def MemValueClarkeSubdiff (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.lowerGradX xBar uBar + ∑ i ∈ P.activeSet xBar uBar, sBar i • P.lowerConGradX i xBar uBar ∈
    clarkeSubdiffVec P.lowerValue xBar
/-- Definitional unfolding of `MemValueClarkeSubdiff`. -/
theorem memValueClarkeSubdiff_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) :
    P.MemValueClarkeSubdiff xBar uBar sBar ↔
      P.lowerGradX xBar uBar +
        ∑ i ∈ P.activeSet xBar uBar, sBar i • P.lowerConGradX i xBar uBar ∈
          clarkeSubdiffVec P.lowerValue xBar := Iff.rfl
end BilevelProgram

/-! ### General MPEC Programs, `MPEC-NNAMCQ`, and Canonical Embeddings -/

/-- Mordukhovich multiplier sign condition `(a > 0 ∧ b > 0) ∨ a * b = 0` on biactive indices. -/
def IsMMultiplierPair (a b : ℝ) : Prop := (0 < a ∧ 0 < b) ∨ a * b = 0
/-- Definitional unfolding of `IsMMultiplierPair`. -/
theorem isMMultiplierPair_def (a b : ℝ) :
    IsMMultiplierPair a b ↔ (0 < a ∧ 0 < b) ∨ a * b = 0 := Iff.rfl

/-- General mathematical program with equilibrium constraints
`min { obj(z) : ineqCon(z) ≤ 0, eqCon(z) = 0, 0 ≤ compG(z) ⊥ compH(z) ≥ 0 }`. -/
@[ext] structure MPECProgram (E : Type*) (p q m : ℕ) where
  /-- Objective function `f : E → ℝ`. -/
  obj : E → ℝ
  /-- Inequality constraint components `g_i : E → ℝ` (`g_i(z) ≤ 0`). -/
  ineqCon : Fin p → E → ℝ
  /-- Equality constraint components `h_j : E → ℝ` (`h_j(z) = 0`). -/
  eqCon : Fin q → E → ℝ
  /-- First complementarity mapping `G_k : E → ℝ` (`G_k(z) ≥ 0`). -/
  compG : Fin m → E → ℝ
  /-- Second complementarity mapping `H_k : E → ℝ` (`H_k(z) ≥ 0`). -/
  compH : Fin m → E → ℝ

namespace MPECProgram
variable {E : Type*} {p q m : ℕ}

/-- Smoothness (`C^1`) of all objective and constraint functions of an `MPECProgram`. -/
def IsSmooth [NormedAddCommGroup E] [NormedSpace ℝ E] (M : MPECProgram E p q m) : Prop :=
  ContDiff ℝ 1 M.obj ∧ (∀ i, ContDiff ℝ 1 (M.ineqCon i)) ∧
    (∀ j, ContDiff ℝ 1 (M.eqCon j)) ∧ (∀ k, ContDiff ℝ 1 (M.compG k)) ∧
    (∀ k, ContDiff ℝ 1 (M.compH k))
/-- Definitional unfolding of `MPECProgram.IsSmooth`. -/
theorem isSmooth_def [NormedAddCommGroup E] [NormedSpace ℝ E] (M : MPECProgram E p q m) :
    M.IsSmooth ↔ ContDiff ℝ 1 M.obj ∧ (∀ i, ContDiff ℝ 1 (M.ineqCon i)) ∧
      (∀ j, ContDiff ℝ 1 (M.eqCon j)) ∧ (∀ k, ContDiff ℝ 1 (M.compG k)) ∧
      (∀ k, ContDiff ℝ 1 (M.compH k)) := Iff.rfl
/-- Feasibility of `z : E` for `M : MPECProgram E p q m`. -/
def IsFeasible (M : MPECProgram E p q m) (z : E) : Prop :=
  (∀ i, M.ineqCon i z ≤ 0) ∧ (∀ j, M.eqCon j z = 0) ∧
    ∀ k, 0 ≤ M.compG k z ∧ 0 ≤ M.compH k z ∧ M.compG k z * M.compH k z = 0
/-- Definitional unfolding of `MPECProgram.IsFeasible`. -/
theorem isFeasible_def (M : MPECProgram E p q m) (z : E) :
    M.IsFeasible z ↔ (∀ i, M.ineqCon i z ≤ 0) ∧ (∀ j, M.eqCon j z = 0) ∧
      ∀ k, 0 ≤ M.compG k z ∧ 0 ≤ M.compH k z ∧ M.compG k z * M.compH k z = 0 := Iff.rfl
/-- Feasible set `\mathcal{F}'_{EC}` of `M : MPECProgram E p q m`. -/
def feasibleSet (M : MPECProgram E p q m) : Set E := {z | M.IsFeasible z}
/-- Definitional unfolding of `MPECProgram.feasibleSet`. -/
theorem feasibleSet_def (M : MPECProgram E p q m) : M.feasibleSet = {z | M.IsFeasible z} := rfl
/-- Membership in `MPECProgram.feasibleSet`. -/
@[simp, grind =] theorem mem_feasibleSet_iff (M : MPECProgram E p q m) (z : E) :
    z ∈ M.feasibleSet ↔ M.IsFeasible z := Iff.rfl

/-- Active inequality index set `I_g(z) = {i : g_i(z) = 0}` of an MPEC. -/
noncomputable def indexIg (M : MPECProgram E p q m) (z : E) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ M.ineqCon i z = 0
/-- Complementarity index set `α(z) = {k : G_k(z) = 0 ∧ H_k(z) > 0}`. -/
noncomputable def indexAlpha (M : MPECProgram E p q m) (z : E) : Finset (Fin m) :=
  Finset.univ.filter fun k ↦ M.compG k z = 0 ∧ 0 < M.compH k z
/-- Biactive complementarity index set `β(z) = {k : G_k(z) = 0 ∧ H_k(z) = 0}`. -/
noncomputable def indexBeta (M : MPECProgram E p q m) (z : E) : Finset (Fin m) :=
  Finset.univ.filter fun k ↦ M.compG k z = 0 ∧ M.compH k z = 0
/-- Complementarity index set `γ(z) = {k : G_k(z) > 0 ∧ H_k(z) = 0}`. -/
noncomputable def indexGamma (M : MPECProgram E p q m) (z : E) : Finset (Fin m) :=
  Finset.univ.filter fun k ↦ 0 < M.compG k z ∧ M.compH k z = 0
/-- Definitional unfolding of `MPECProgram.indexIg`. -/
theorem indexIg_def (M : MPECProgram E p q m) (z : E) :
    M.indexIg z = Finset.univ.filter fun i ↦ M.ineqCon i z = 0 := rfl
/-- Definitional unfolding of `MPECProgram.indexAlpha`. -/
theorem indexAlpha_def (M : MPECProgram E p q m) (z : E) :
    M.indexAlpha z = Finset.univ.filter fun k ↦ M.compG k z = 0 ∧ 0 < M.compH k z := rfl
/-- Definitional unfolding of `MPECProgram.indexBeta`. -/
theorem indexBeta_def (M : MPECProgram E p q m) (z : E) :
    M.indexBeta z = Finset.univ.filter fun k ↦ M.compG k z = 0 ∧ M.compH k z = 0 := rfl
/-- Definitional unfolding of `MPECProgram.indexGamma`. -/
theorem indexGamma_def (M : MPECProgram E p q m) (z : E) :
    M.indexGamma z = Finset.univ.filter fun k ↦ 0 < M.compG k z ∧ M.compH k z = 0 := rfl
/-- Membership in `MPECProgram.indexIg`. -/
@[simp, grind =] theorem mem_indexIg_iff (M : MPECProgram E p q m) (z : E) (i : Fin p) :
    i ∈ M.indexIg z ↔ M.ineqCon i z = 0 := by simp [indexIg]
/-- Membership in `MPECProgram.indexAlpha`. -/
@[simp, grind =] theorem mem_indexAlpha_iff (M : MPECProgram E p q m) (z : E) (k : Fin m) :
    k ∈ M.indexAlpha z ↔ M.compG k z = 0 ∧ 0 < M.compH k z := by simp [indexAlpha]
/-- Membership in `MPECProgram.indexBeta`. -/
@[simp, grind =] theorem mem_indexBeta_iff (M : MPECProgram E p q m) (z : E) (k : Fin m) :
    k ∈ M.indexBeta z ↔ M.compG k z = 0 ∧ M.compH k z = 0 := by simp [indexBeta]
/-- Membership in `MPECProgram.indexGamma`. -/
@[simp, grind =] theorem mem_indexGamma_iff (M : MPECProgram E p q m) (z : E) (k : Fin m) :
    k ∈ M.indexGamma z ↔ 0 < M.compG k z ∧ M.compH k z = 0 := by simp [indexGamma]

section Calculus
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Abnormal Mordukhovich multiplier tuple `(λ^g, λ^h, λ^G, λ^H)` for `M` at `z`. -/
def IsAbnormalMMultiplier (M : MPECProgram E p q m) (z : E)
    (lamG_ineq : Fin p → ℝ) (lamH_eq : Fin q → ℝ) (lamG : Fin m → ℝ) (lamH : Fin m → ℝ) : Prop :=
  (∀ i, i ∉ M.indexIg z → lamG_ineq i = 0) ∧ (∀ i ∈ M.indexIg z, 0 ≤ lamG_ineq i) ∧
    (∀ k ∈ M.indexGamma z, lamG k = 0) ∧ (∀ k ∈ M.indexAlpha z, lamH k = 0) ∧
    (∀ k ∈ M.indexBeta z, IsMMultiplierPair (lamG k) (lamH k)) ∧
    ∑ i ∈ M.indexIg z, lamG_ineq i • fderiv ℝ (M.ineqCon i) z +
      ∑ j, lamH_eq j • fderiv ℝ (M.eqCon j) z -
      ∑ k, (lamG k • fderiv ℝ (M.compG k) z + lamH k • fderiv ℝ (M.compH k) z) = 0
/-- Definitional unfolding of `IsAbnormalMMultiplier`. -/
theorem isAbnormalMMultiplier_def (M : MPECProgram E p q m) (z : E)
    (lamG_ineq : Fin p → ℝ) (lamH_eq : Fin q → ℝ) (lamG : Fin m → ℝ) (lamH : Fin m → ℝ) :
    M.IsAbnormalMMultiplier z lamG_ineq lamH_eq lamG lamH ↔
      (∀ i, i ∉ M.indexIg z → lamG_ineq i = 0) ∧ (∀ i ∈ M.indexIg z, 0 ≤ lamG_ineq i) ∧
      (∀ k ∈ M.indexGamma z, lamG k = 0) ∧ (∀ k ∈ M.indexAlpha z, lamH k = 0) ∧
      (∀ k ∈ M.indexBeta z, IsMMultiplierPair (lamG k) (lamH k)) ∧
      ∑ i ∈ M.indexIg z, lamG_ineq i • fderiv ℝ (M.ineqCon i) z +
        ∑ j, lamH_eq j • fderiv ℝ (M.eqCon j) z -
        ∑ k, (lamG k • fderiv ℝ (M.compG k) z + lamH k • fderiv ℝ (M.compH k) z) = 0 := Iff.rfl
/-- MPEC no nonzero abnormal multiplier constraint qualification (`MPEC-NNAMCQ`) at `z`. -/
def HasMPECNNAMCQ (M : MPECProgram E p q m) (z : E) : Prop :=
  M.IsFeasible z ∧ ∀ lamG_ineq lamH_eq lamG lamH,
    M.IsAbnormalMMultiplier z lamG_ineq lamH_eq lamG lamH →
      lamG_ineq = 0 ∧ lamH_eq = 0 ∧ lamG = 0 ∧ lamH = 0
/-- Definitional unfolding of `HasMPECNNAMCQ`. -/
theorem hasMPECNNAMCQ_def (M : MPECProgram E p q m) (z : E) :
    M.HasMPECNNAMCQ z ↔ M.IsFeasible z ∧ ∀ lamG_ineq lamH_eq lamG lamH,
      M.IsAbnormalMMultiplier z lamG_ineq lamH_eq lamG lamH →
        lamG_ineq = 0 ∧ lamH_eq = 0 ∧ lamG = 0 ∧ lamH = 0 := Iff.rfl

/-- Fritz-John type Mordukhovich stationarity for an MPEC at `z`. -/
def IsFritzJohnMStationary (M : MPECProgram E p q m) (z : E) : Prop :=
  M.IsFeasible z ∧ ∃ (r : ℝ) (lamG_ineq : Fin p → ℝ) (lamH_eq : Fin q → ℝ)
      (lamG : Fin m → ℝ) (lamH : Fin m → ℝ),
    0 ≤ r ∧ ¬ (r = 0 ∧ lamG_ineq = 0 ∧ lamH_eq = 0 ∧ lamG = 0 ∧ lamH = 0) ∧
    (∀ i, i ∉ M.indexIg z → lamG_ineq i = 0) ∧ (∀ i ∈ M.indexIg z, 0 ≤ lamG_ineq i) ∧
    (∀ k ∈ M.indexGamma z, lamG k = 0) ∧ (∀ k ∈ M.indexAlpha z, lamH k = 0) ∧
    (∀ k ∈ M.indexBeta z, IsMMultiplierPair (lamG k) (lamH k)) ∧
    r • fderiv ℝ M.obj z + ∑ i ∈ M.indexIg z, lamG_ineq i • fderiv ℝ (M.ineqCon i) z +
      ∑ j, lamH_eq j • fderiv ℝ (M.eqCon j) z -
      ∑ k, (lamG k • fderiv ℝ (M.compG k) z + lamH k • fderiv ℝ (M.compH k) z) = 0
/-- Definitional unfolding of `IsFritzJohnMStationary`. -/
theorem isFritzJohnMStationary_def (M : MPECProgram E p q m) (z : E) :
    M.IsFritzJohnMStationary z ↔
      M.IsFeasible z ∧ ∃ (r : ℝ) (lamG_ineq : Fin p → ℝ) (lamH_eq : Fin q → ℝ)
          (lamG : Fin m → ℝ) (lamH : Fin m → ℝ),
        0 ≤ r ∧ ¬ (r = 0 ∧ lamG_ineq = 0 ∧ lamH_eq = 0 ∧ lamG = 0 ∧ lamH = 0) ∧
        (∀ i, i ∉ M.indexIg z → lamG_ineq i = 0) ∧ (∀ i ∈ M.indexIg z, 0 ≤ lamG_ineq i) ∧
        (∀ k ∈ M.indexGamma z, lamG k = 0) ∧ (∀ k ∈ M.indexAlpha z, lamH k = 0) ∧
        (∀ k ∈ M.indexBeta z, IsMMultiplierPair (lamG k) (lamH k)) ∧
        r • fderiv ℝ M.obj z + ∑ i ∈ M.indexIg z, lamG_ineq i • fderiv ℝ (M.ineqCon i) z +
          ∑ j, lamH_eq j • fderiv ℝ (M.eqCon j) z -
          ∑ k, (lamG k • fderiv ℝ (M.compG k) z + lamH k • fderiv ℝ (M.compH k) z) = 0 := Iff.rfl

/-- Mordukhovich stationary point (M-stationary point) for an MPEC at `z`. -/
def IsMStationary (M : MPECProgram E p q m) (z : E) : Prop :=
  M.IsFeasible z ∧ ∃ (lamG_ineq : Fin p → ℝ) (lamH_eq : Fin q → ℝ)
      (lamG : Fin m → ℝ) (lamH : Fin m → ℝ),
    (∀ i, i ∉ M.indexIg z → lamG_ineq i = 0) ∧ (∀ i ∈ M.indexIg z, 0 ≤ lamG_ineq i) ∧
    (∀ k ∈ M.indexGamma z, lamG k = 0) ∧ (∀ k ∈ M.indexAlpha z, lamH k = 0) ∧
    (∀ k ∈ M.indexBeta z, IsMMultiplierPair (lamG k) (lamH k)) ∧
    fderiv ℝ M.obj z + ∑ i ∈ M.indexIg z, lamG_ineq i • fderiv ℝ (M.ineqCon i) z +
      ∑ j, lamH_eq j • fderiv ℝ (M.eqCon j) z -
      ∑ k, (lamG k • fderiv ℝ (M.compG k) z + lamH k • fderiv ℝ (M.compH k) z) = 0
/-- Definitional unfolding of `IsMStationary`. -/
theorem isMStationary_def (M : MPECProgram E p q m) (z : E) :
    M.IsMStationary z ↔
      M.IsFeasible z ∧ ∃ (lamG_ineq : Fin p → ℝ) (lamH_eq : Fin q → ℝ)
          (lamG : Fin m → ℝ) (lamH : Fin m → ℝ),
        (∀ i, i ∉ M.indexIg z → lamG_ineq i = 0) ∧ (∀ i ∈ M.indexIg z, 0 ≤ lamG_ineq i) ∧
        (∀ k ∈ M.indexGamma z, lamG k = 0) ∧ (∀ k ∈ M.indexAlpha z, lamH k = 0) ∧
        (∀ k ∈ M.indexBeta z, IsMMultiplierPair (lamG k) (lamH k)) ∧
        fderiv ℝ M.obj z + ∑ i ∈ M.indexIg z, lamG_ineq i • fderiv ℝ (M.ineqCon i) z +
          ∑ j, lamH_eq j • fderiv ℝ (M.eqCon j) z -
          ∑ k, (lamG k • fderiv ℝ (M.compG k) z + lamH k • fderiv ℝ (M.compH k) z) = 0 := Iff.rfl

/-- Under `HasMPECNNAMCQ`, Fritz-John M-stationarity normalizes to `IsMStationary`. -/
theorem IsFritzJohnMStationary.isMStationary_of_hasMPECNNAMCQ
    {M : MPECProgram E p q m} {z : E}
    (hfj : M.IsFritzJohnMStationary z) (hcq : M.HasMPECNNAMCQ z) : M.IsMStationary z := by
  obtain ⟨hfeas, r, lg, lh, lG, lH, hr0, hne, hig0, hignn, hgam, halp, hbet, heq⟩ := hfj
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr0 with rfl | hpos
    · exfalso; rw [zero_smul, zero_add] at heq
      have habn := hcq.2 lg lh lG lH ⟨hig0, hignn, hgam, halp, hbet, heq⟩
      exact hne ⟨rfl, habn.1, habn.2.1, habn.2.2.1, habn.2.2.2⟩
    · exact hpos
  have hri : 0 < r⁻¹ := inv_pos.2 hr_pos
  refine ⟨hfeas, fun i ↦ r⁻¹ * lg i, fun j ↦ r⁻¹ * lh j, fun k ↦ r⁻¹ * lG k, fun k ↦ r⁻¹ * lH k,
    fun i hi ↦ by simp [hig0 i hi], fun i hi ↦ mul_nonneg hri.le (hignn i hi),
    fun k hk ↦ by simp [hgam k hk], fun k hk ↦ by simp [halp k hk], fun k hk ↦ ?_, ?_⟩
  · rcases hbet k hk with ⟨h1, h2⟩ | h0
    · exact Or.inl ⟨mul_pos hri h1, mul_pos hri h2⟩
    · exact Or.inr (by linear_combination (r⁻¹ * r⁻¹) * h0)
  · have hsc := congrArg (r⁻¹ • ·) heq
    simpa only [smul_sub, smul_add, Finset.smul_sum, smul_smul, inv_mul_cancel₀ hr_pos.ne',
      one_smul, smul_zero] using hsc
end Calculus
end MPECProgram

namespace BilevelProgram
variable {d l m : ℕ}

/-- Canonical MPEC representation of `(SVF)`. -/
noncomputable def toSVFMPEC (P : BilevelProgram d l m) :
    MPECProgram (SVFPoint d l m) (m + 1) l m where
  obj := fun q ↦ P.upperObj (q.1, q.2.1)
  ineqCon := Fin.cases (fun q ↦ P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1))
    (fun i q ↦ P.lowerCon i (q.1, q.2.1))
  eqCon := fun j q ↦ P.kktMapY q.1 q.2.2.1 q.2.2.2 j
  compG := fun k q ↦ -P.lowerCon k (q.1, q.2.2.1)
  compH := fun k q ↦ q.2.2.2 k
/-- Canonical MPEC representation of `(SVF_λ)` on `\widetilde{\mathcal{F}}`. -/
noncomputable def toSVFBaseMPEC (P : BilevelProgram d l m) (lam : ℝ) :
    MPECProgram (SVFPoint d l m) m l m where
  obj := fun q ↦ P.upperObj (q.1, q.2.1) +
    lam * (P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1))
  ineqCon := fun i q ↦ P.lowerCon i (q.1, q.2.1)
  eqCon := fun j q ↦ P.kktMapY q.1 q.2.2.1 q.2.2.2 j
  compG := fun k q ↦ -P.lowerCon k (q.1, q.2.2.1)
  compH := fun k q ↦ q.2.2.2 k
/-- Canonical MPEC representation of the parametric lower-level KKT system `\mathcal{F}(x̄)`. -/
noncomputable def toLowerKKTMPEC (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d)) :
    MPECProgram (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) 0 l m where
  obj := fun _ ↦ 0
  ineqCon := Fin.elim0
  eqCon := fun j q ↦ P.kktMapY xBar q.1 q.2 j
  compG := fun k q ↦ -P.lowerCon k (xBar, q.1)
  compH := fun k q ↦ q.2 k
/-- Canonical MPEC representation of the KKT reformulation `(KP)`. -/
noncomputable def toKPMPEC (P : BilevelProgram d l m) :
    MPECProgram (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m)) 0 l m where
  obj := fun q ↦ P.upperObj (q.1, q.2.1)
  ineqCon := Fin.elim0
  eqCon := fun j q ↦ P.kktMapY q.1 q.2.1 q.2.2 j
  compG := fun k q ↦ -P.lowerCon k (q.1, q.2.1)
  compH := fun k q ↦ q.2.2 k

/-- Feasibility of `toSVFMPEC` coincides with `IsSVFFeasible`. -/
@[simp, grind =] theorem toSVFMPEC_isFeasible_iff (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    P.toSVFMPEC.IsFeasible (x, y, u, s) ↔ P.IsSVFFeasible x y u s := by
  rw [MPECProgram.isFeasible_def, isSVFFeasible_def, isLowerFeasible_def]
  have hineq : (∀ i : Fin (m + 1), P.toSVFMPEC.ineqCon i (x, y, u, s) ≤ 0) ↔
      P.lowerObj (x, y) - P.lowerObj (x, u) ≤ 0 ∧ ∀ i : Fin m, P.lowerCon i (x, y) ≤ 0 :=
    Fin.forall_fin_succ
  have heq : (∀ j : Fin l, P.kktMapY x u s j = 0) ↔ P.kktMapY x u s = 0 :=
    ⟨fun h ↦ by ext j; exact h j, fun h j ↦ by simp [h]⟩
  rw [hineq]; change (_ ∧ (∀ j, P.kktMapY x u s j = 0) ∧ _) ↔ _; rw [heq]
  refine ⟨fun ⟨⟨h0, hy⟩, hk, hc⟩ ↦ ⟨h0, hk, fun i ↦ ?_, hy⟩,
    fun ⟨h0, hk, hc, hy⟩ ↦ ⟨⟨h0, hy⟩, hk, fun i ↦ ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hc i; dsimp [toSVFMPEC] at h1 h2 h3
    exact ⟨h2, neg_nonneg.1 h1, by linear_combination -h3⟩
  · obtain ⟨h1, h2, h3⟩ := hc i; dsimp [toSVFMPEC]
    exact ⟨neg_nonneg.2 h2, h1, by linear_combination -h3⟩
/-- Feasibility of `toSVFBaseMPEC lam` coincides with `IsSVFBaseFeasible`. -/
@[simp, grind =] theorem toSVFBaseMPEC_isFeasible_iff (P : BilevelProgram d l m) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.toSVFBaseMPEC lam).IsFeasible (x, y, u, s) ↔ P.IsSVFBaseFeasible x y u s := by
  rw [MPECProgram.isFeasible_def, isSVFBaseFeasible_def, isLowerFeasible_def]
  have heq : (∀ j : Fin l, P.kktMapY x u s j = 0) ↔ P.kktMapY x u s = 0 :=
    ⟨fun h ↦ by ext j; exact h j, fun h j ↦ by simp [h]⟩
  change ((∀ i, P.lowerCon i (x, y) ≤ 0) ∧ (∀ j, P.kktMapY x u s j = 0) ∧ _) ↔ _; rw [heq]
  refine ⟨fun ⟨hy, hk, hc⟩ ↦ ⟨hk, fun i ↦ ?_, hy⟩, fun ⟨hk, hc, hy⟩ ↦ ⟨hy, hk, fun i ↦ ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hc i; dsimp [toSVFBaseMPEC] at h1 h2 h3
    exact ⟨h2, neg_nonneg.1 h1, by linear_combination -h3⟩
  · obtain ⟨h1, h2, h3⟩ := hc i; dsimp [toSVFBaseMPEC]
    exact ⟨neg_nonneg.2 h2, h1, by linear_combination -h3⟩
/-- Feasibility of `toLowerKKTMPEC xBar` coincides with membership in `lowerKKTSystemSet xBar`. -/
@[simp, grind =] theorem toLowerKKTMPEC_isFeasible_iff (P : BilevelProgram d l m)
    (xBar : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.toLowerKKTMPEC xBar).IsFeasible (u, s) ↔ (u, s) ∈ P.lowerKKTSystemSet xBar := by
  rw [MPECProgram.isFeasible_def, mem_lowerKKTSystemSet_iff, isKPFeasible_def]
  have heq : (∀ j : Fin l, P.kktMapY xBar u s j = 0) ↔ P.kktMapY xBar u s = 0 :=
    ⟨fun h ↦ by ext j; exact h j, fun h j ↦ by simp [h]⟩
  change ((∀ i : Fin 0, _) ∧ (∀ j, P.kktMapY xBar u s j = 0) ∧ _) ↔ _
  rw [heq]; dsimp only
  refine ⟨fun ⟨_, hk, hc⟩ ↦ ⟨hk, fun i ↦ ?_⟩, fun ⟨hk, hc⟩ ↦ ⟨fun i ↦ i.elim0, hk, fun i ↦ ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hc i; dsimp [toLowerKKTMPEC] at h1 h2 h3
    exact ⟨h2, neg_nonneg.1 h1, by linear_combination -h3⟩
  · obtain ⟨h1, h2, h3⟩ := hc i; dsimp [toLowerKKTMPEC]
    exact ⟨neg_nonneg.2 h2, h1, by linear_combination -h3⟩
/-- Feasibility of `toKPMPEC` coincides with `IsKPFeasible`. -/
@[simp, grind =] theorem toKPMPEC_isFeasible_iff (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    P.toKPMPEC.IsFeasible (x, y, s) ↔ P.IsKPFeasible x y s := by
  rw [MPECProgram.isFeasible_def, isKPFeasible_def]
  have heq : (∀ j : Fin l, P.kktMapY x y s j = 0) ↔ P.kktMapY x y s = 0 :=
    ⟨fun h ↦ by ext j; exact h j, fun h j ↦ by simp [h]⟩
  change ((∀ i : Fin 0, _) ∧ (∀ j, P.kktMapY x y s j = 0) ∧ _) ↔ _; rw [heq]
  refine ⟨fun ⟨_, hk, hc⟩ ↦ ⟨hk, fun i ↦ ?_⟩, fun ⟨hk, hc⟩ ↦ ⟨fun i ↦ i.elim0, hk, fun i ↦ ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hc i; dsimp [toKPMPEC] at h1 h2 h3
    exact ⟨h2, neg_nonneg.1 h1, by linear_combination -h3⟩
  · obtain ⟨h1, h2, h3⟩ := hc i; dsimp [toKPMPEC]
    exact ⟨neg_nonneg.2 h2, h1, by linear_combination -h3⟩

/-- Active inequality index set of `toSVFBaseMPEC lam` equals `activeSet P x y`. -/
@[simp, grind =] theorem toSVFBaseMPEC_indexIg (P : BilevelProgram d l m) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.toSVFBaseMPEC lam).indexIg (x, y, u, s) = P.activeSet x y := by ext i; simp [toSVFBaseMPEC]
/-- Complementarity index set `α` of `toSVFBaseMPEC lam` equals `indexIg P x u s`. -/
@[simp, grind =] theorem toSVFBaseMPEC_indexAlpha (P : BilevelProgram d l m) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.toSVFBaseMPEC lam).indexAlpha (x, y, u, s) = P.indexIg x u s := by
  ext k; simp [toSVFBaseMPEC]
/-- Biactive complementarity index set `β` of `toSVFBaseMPEC lam` equals `indexI0 P x u s`. -/
@[simp, grind =] theorem toSVFBaseMPEC_indexBeta (P : BilevelProgram d l m) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.toSVFBaseMPEC lam).indexBeta (x, y, u, s) = P.indexI0 x u s := by
  ext k; simp [toSVFBaseMPEC]
/-- Inactive complementarity index set `γ` of `toSVFBaseMPEC lam` equals `indexIs P x u s`. -/
@[simp, grind =] theorem toSVFBaseMPEC_indexGamma (P : BilevelProgram d l m) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.toSVFBaseMPEC lam).indexGamma (x, y, u, s) = P.indexIs x u s := by
  ext k; simp [toSVFBaseMPEC]

/-! ### Lagrangian Pseudoconvexity and Partial Calmness -/

/-- Pseudoconvexity of the lower-level Lagrangian `L(x, ·, s)` on `Y(x)` at `s ∈ M(x, u₂)`. -/
def HasPseudoconvexLagrangian (P : BilevelProgram d l m) : Prop :=
  ∀ x u₁ u₂ s, P.IsLowerFeasible x u₁ → P.IsLowerFeasible x u₂ → s ∈ P.lowerMultiplierSet x u₂ →
    0 ≤ ⟪u₁ - u₂, grad₂ (fun p ↦ P.lowerLagrangian p.1 p.2 s) x u₂⟫_ℝ →
      P.lowerLagrangian x u₂ s ≤ P.lowerLagrangian x u₁ s
/-- Definitional unfolding of `HasPseudoconvexLagrangian`. -/
theorem hasPseudoconvexLagrangian_def (P : BilevelProgram d l m) :
    P.HasPseudoconvexLagrangian ↔ ∀ x u₁ u₂ s,
      P.IsLowerFeasible x u₁ → P.IsLowerFeasible x u₂ → s ∈ P.lowerMultiplierSet x u₂ →
        0 ≤ ⟪u₁ - u₂, grad₂ (fun p ↦ P.lowerLagrangian p.1 p.2 s) x u₂⟫_ℝ →
          P.lowerLagrangian x u₂ s ≤ P.lowerLagrangian x u₁ s := Iff.rfl

/-- Lower-level convexity with partial differentiability in `u` implies
`HasPseudoconvexLagrangian`. -/
theorem hasPseudoconvexLagrangian_of_convex {P : BilevelProgram d l m}
    (hf_conv : ∀ x, ConvexOn ℝ Set.univ (fun u ↦ P.lowerObj (x, u)))
    (hg_conv : ∀ x i, ConvexOn ℝ Set.univ (fun u ↦ P.lowerCon i (x, u)))
    (hf_diff : ∀ x u, DifferentiableAt ℝ (fun u' ↦ P.lowerObj (x, u')) u)
    (hg_diff : ∀ x i u, DifferentiableAt ℝ (fun u' ↦ P.lowerCon i (x, u')) u) :
    P.HasPseudoconvexLagrangian := by
  intro x u₁ u₂ s _ _ hs hgrad
  have hsum_conv : ∀ t : Finset (Fin m),
      ConvexOn ℝ Set.univ (fun u ↦ ∑ i ∈ t, s i * P.lowerCon i (x, u)) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | @insert a t ha ih =>
      have hterm : ConvexOn ℝ Set.univ (fun u ↦ s a * P.lowerCon a (x, u)) :=
        (hg_conv x a).smul (hs.2.1 a)
      have hadd : ConvexOn ℝ Set.univ
          (fun u ↦ s a * P.lowerCon a (x, u) + ∑ i ∈ t, s i * P.lowerCon i (x, u)) :=
        hterm.add ih
      simpa [Finset.sum_insert ha] using hadd
  have hL_conv : ConvexOn ℝ Set.univ (fun u ↦ P.lowerLagrangian x u s) :=
    (hf_conv x).add (hsum_conv Finset.univ)
  have hL_diff : DifferentiableAt ℝ (fun u ↦ P.lowerLagrangian x u s) u₂ :=
    (hf_diff x u₂).add (DifferentiableAt.fun_sum fun i _ ↦
      (hg_diff x i u₂).const_smul (s i))
  have hg_mem : grad₂ (fun p ↦ P.lowerLagrangian p.1 p.2 s) x u₂ ∈
      VariationalAnalysis.clarkeGradSubdiff (fun u ↦ P.lowerLagrangian x u s) u₂ := by
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff]
    have heq : innerSL ℝ (grad₂ (fun p ↦ P.lowerLagrangian p.1 p.2 s) x u₂) =
        fderiv ℝ (fun u ↦ P.lowerLagrangian x u s) u₂ := by
      ext du; exact inner_grad₂_eq_fderiv _ x u₂ du
    rw [heq]
    exact VariationalAnalysis.clarkeJacobian_subset_clarkeSubdiff _ u₂
      (VariationalAnalysis.fderiv_mem_clarkeJacobian hL_diff)
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hL_conv
    hL_diff.continuousAt] at hg_mem
  have hineq := hg_mem u₁
  rw [real_inner_comm] at hineq; linarith

/-- Under `IsLowerSmooth` and `HasPseudoconvexLagrangian`, every point `(x, y, u, s)` in
`\widetilde{\mathcal{F}}` satisfies `u ∈ S(x)` and `f(x, u) ≤ f(x, y)`. -/
theorem mem_lowerSolSet_of_isSVFBaseFeasible {P : BilevelProgram d l m}
    (hsm : P.IsLowerSmooth) (hpseudo : P.HasPseudoconvexLagrangian)
    {x : EuclideanSpace ℝ (Fin d)} {y u : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)} (hfea : P.IsSVFBaseFeasible x y u s) :
    u ∈ P.lowerSolSet x ∧ P.lowerObj (x, u) ≤ P.lowerObj (x, y) := by
  have hkkt : P.IsLowerKKTPair x u s :=
    (P.isKPFeasible_iff_isLowerKKTPair x u s).1 ⟨hfea.1, hfea.2.1⟩
  have hslice : DifferentiableAt ℝ (fun u' ↦ (x, u')) u :=
    differentiableAt_const x |>.prodMk differentiableAt_id
  have hf_diff : DifferentiableAt ℝ (fun u' ↦ P.lowerObj (x, u')) u :=
    ((hsm.1.differentiable one_ne_zero) (x, u)).comp u hslice
  have hg_diff : ∀ i, DifferentiableAt ℝ (fun u' ↦ P.lowerCon i (x, u')) u :=
    fun i ↦ (((hsm.2.1 i).differentiable one_ne_zero) (x, u)).comp u hslice
  have hgrad0 : grad₂ (fun p ↦ P.lowerLagrangian p.1 p.2 s) x u = 0 := by
    rw [P.grad₂_lowerLagrangian x u s hf_diff hg_diff, hfea.1]
  have hu_sol : u ∈ P.lowerSolSet x := by
    refine ⟨hkkt.1, fun y' hy' ↦ ?_⟩
    have hL := hpseudo x y' u s hy' hkkt.1 hkkt.2 (by simp [hgrad0])
    have hLu : P.lowerLagrangian x u s = P.lowerObj (x, u) := by
      rw [lowerLagrangian_def]
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ (hfea.2.1 i).2.2]
    have hLy' : P.lowerLagrangian x y' s ≤ P.lowerObj (x, y') := by
      rw [lowerLagrangian_def]
      linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hfea.2.1 i).1 (hy' i)]
    linarith
  exact ⟨hu_sol, hu_sol.2 y hfea.2.2⟩
/-- Under `IsLowerSmooth` and `HasPseudoconvexLagrangian`, every `(SVF)`-feasible point
`(x, y, u, s)` satisfies `u ∈ S(x)`, `y ∈ S(x)`, and `f(x, y) = f(x, u)`. -/
theorem mem_lowerSolSet_of_isSVFFeasible {P : BilevelProgram d l m}
    (hsm : P.IsLowerSmooth) (hpseudo : P.HasPseudoconvexLagrangian)
    {x : EuclideanSpace ℝ (Fin d)} {y u : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)} (hfea : P.IsSVFFeasible x y u s) :
    u ∈ P.lowerSolSet x ∧ y ∈ P.lowerSolSet x ∧ P.lowerObj (x, y) = P.lowerObj (x, u) := by
  obtain ⟨hu, hle⟩ := mem_lowerSolSet_of_isSVFBaseFeasible hsm hpseudo hfea.isSVFBaseFeasible
  have heq : P.lowerObj (x, y) = P.lowerObj (x, u) := le_antisymm (sub_nonpos.1 hfea.1) hle
  exact ⟨hu, ⟨hfea.2.2.2, fun y' hy' ↦ heq.trans_le (hu.2 y' hy')⟩, heq⟩

/-- Partial calmness of `(VP)` at `(x̄, ȳ)` with respect to perturbations of `f(x, y) - V(x) ≤ 0`.
-/
def IsVPPartiallyCalmAt (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) : Prop :=
  ∃ μ > (0 : ℝ), ∀ᶠ p in 𝓝 (xBar, yBar), ∀ ξ : ℝ,
    P.IsLowerFeasible p.1 p.2 → P.lowerObj p - P.lowerValue p.1 + ξ ≤ 0 →
      P.upperObj (xBar, yBar) ≤ P.upperObj p + μ * |ξ|
/-- Partial calmness of `(SVF)` at `(x̄, ȳ, ū, s̄)`: exact local penalization of
`f(x, y) - f(x, u)` over `\widetilde{\mathcal{F}}`. -/
def IsSVFPartiallyCalmAt (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ lam > (0 : ℝ), IsLocalMinOn
    (fun q : SVFPoint d l m ↦
      P.upperObj (q.1, q.2.1) + lam * (P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1)))
    P.svfBaseFeasibleSet (xBar, yBar, uBar, sBar)
/-- Definitional unfolding of `IsVPPartiallyCalmAt`. -/
theorem isVPPartiallyCalmAt_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) : P.IsVPPartiallyCalmAt xBar yBar ↔
    ∃ μ > (0 : ℝ), ∀ᶠ p in 𝓝 (xBar, yBar), ∀ ξ : ℝ,
      P.IsLowerFeasible p.1 p.2 → P.lowerObj p - P.lowerValue p.1 + ξ ≤ 0 →
        P.upperObj (xBar, yBar) ≤ P.upperObj p + μ * |ξ| := Iff.rfl
/-- Definitional unfolding of `IsSVFPartiallyCalmAt`. -/
theorem isSVFPartiallyCalmAt_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) :
    P.IsSVFPartiallyCalmAt xBar yBar uBar sBar ↔ ∃ lam > (0 : ℝ), IsLocalMinOn
      (fun q : SVFPoint d l m ↦
        P.upperObj (q.1, q.2.1) + lam * (P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1)))
      P.svfBaseFeasibleSet (xBar, yBar, uBar, sBar) := Iff.rfl
end BilevelProgram

end Papers.arxiv_2510_16818
