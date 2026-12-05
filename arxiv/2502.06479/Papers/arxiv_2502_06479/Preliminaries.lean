module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko Mäkelä,
   "On invex functions with same {\eta} in single and multivalued nonsmooth optimization with
   Clarke's subdifferential", arXiv:2502.06479, https://arxiv.org/abs/2502.06479. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Preliminaries on Locally Lipschitz Functions, Clarke Derivatives, and Generalized Jacobians

Formalization of Section 2 of Rinne, Nikulin, and Mäkelä (`arXiv:2502.06479`):
ball-neighborhood local Lipschitz continuity, global Lipschitz continuity, componentwise local
Lipschitz continuity for vector-valued maps, the `inf`-`sup` characterization of Clarke's
generalized directional derivative, Clarke's generalized gradient and its symmetry/convex/smooth
properties, and the row-wise generalized Jacobian matrix set.

## Main declarations

- `Papers.arxiv_2502_06479.IsBallLocallyLipschitzAt`,
  `Papers.arxiv_2502_06479.isBallLocallyLipschitzAt_iff_isLocallyLipschitzAt`,
  `Papers.arxiv_2502_06479.locallyLipschitz_iff_forall_isBallLocallyLipschitzAt`.
- `Papers.arxiv_2502_06479.IsGloballyLipschitz`,
  `Papers.arxiv_2502_06479.isGloballyLipschitz_iff_exists_lipschitzWith`,
  `Papers.arxiv_2502_06479.IsGloballyLipschitz.locallyLipschitz`.
- `Papers.arxiv_2502_06479.IsComponentwiseLocallyLipschitz`,
  `Papers.arxiv_2502_06479.isComponentwiseLocallyLipschitz_iff_locallyLipschitz`.
- `Papers.arxiv_2502_06479.clarkeDirDeriv_eq_iInf_iSup`,
  `Papers.arxiv_2502_06479.toReal_clarkeDirDeriv_eq_sInf_sSup_Ioo`,
  `Papers.arxiv_2502_06479.mem_clarkeGradSubdiff_iff_le_toReal_clarkeDirDeriv`,
  `Papers.arxiv_2502_06479.contDiffAt_clarkeGradSubdiff_eq_singleton`.
- `Papers.arxiv_2502_06479.generalizedJacobianSet`,
  `Papers.arxiv_2502_06479.generalizedJacobianMatrixSet`,
  `Papers.arxiv_2502_06479.transpose_mulVec_mem_iff_exists_mem_generalizedJacobianSet`.

## Source correspondence

- `main.tex` (`\label{sec2}`, lines 44–48):
  `IsBallLocallyLipschitzAt`, `isBallLocallyLipschitzAt_iff_isLocallyLipschitzAt`.
- `main.tex` (`\label{sec2}`, lines 50–53):
  `IsGloballyLipschitz`, `isGloballyLipschitz_iff_exists_lipschitzWith`.
- `main.tex` (`\label{sec2}`, lines 55–57):
  `IsComponentwiseLocallyLipschitz`, `isComponentwiseLocallyLipschitz_iff_locallyLipschitz`.
- `main.tex` (`\label{GDD}`, lines 60–64):
  `clarkeDirDeriv_eq_iInf_iSup`, `toReal_clarkeDirDeriv_eq_sInf_sSup_Ioo`.
- `main.tex` (`\label{subdif}`, lines 70–107):
  `mem_clarkeGradSubdiff_iff_le_toReal_clarkeDirDeriv`, `clarkeGradSubdiff_neg_eq`,
  `clarkeGradSubdiff_eq_convexGradSubdiff`, `contDiffAt_clarkeGradSubdiff_eq_singleton`.
- `main.tex` (`\label{sec2}`, lines 110–114):
  `generalizedJacobianSet`, `generalizedJacobianMatrixSet`,
  `transpose_mulVec_mem_iff_exists_mem_generalizedJacobianSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2502_06479

/-! ### Local and Global Lipschitz Continuity -/

section Lipschitz

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Pointwise local Lipschitz continuity on an open ball: there exist `K > 0` and `δ > 0` such
that `|f y - f z| ≤ K * ‖y - z‖` for all `y, z ∈ Metric.ball x δ`. -/
def IsBallLocallyLipschitzAt (f : E → ℝ) (x : E) : Prop :=
  ∃ K > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, |f y - f z| ≤ K * ‖y - z‖

/-- Definitional unfolding of `IsBallLocallyLipschitzAt`. -/
theorem isBallLocallyLipschitzAt_def (f : E → ℝ) (x : E) :
    IsBallLocallyLipschitzAt f x ↔
      ∃ K > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, |f y - f z| ≤ K * ‖y - z‖ := Iff.rfl

/-- Logical characterization of `IsBallLocallyLipschitzAt`. -/
@[simp, grind =] theorem isBallLocallyLipschitzAt_iff {f : E → ℝ} {x : E} :
    IsBallLocallyLipschitzAt f x ↔
      ∃ K > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, |f y - f z| ≤ K * ‖y - z‖ := Iff.rfl

/-- Equivalence between open-ball local Lipschitz continuity and
`VariationalAnalysis.IsLocallyLipschitzAt`. -/
theorem isBallLocallyLipschitzAt_iff_isLocallyLipschitzAt {f : E → ℝ} {x : E} :
    IsBallLocallyLipschitzAt f x ↔ IsLocallyLipschitzAt f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨K, hK, δ, hδ, hlip⟩
    exact ⟨K, hK.le, Metric.ball x δ, Metric.ball_mem_nhds x hδ, hlip⟩
  · rcases h with ⟨K, hK, U, hU, hlip⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), δ, hδ, fun y hy z hz ↦ ?_⟩
    exact (hlip y (hsub hy) z (hsub hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 1) (norm_nonneg _))

/-- Global `LocallyLipschitz` holds iff `IsBallLocallyLipschitzAt` holds at every point. -/
theorem locallyLipschitz_iff_forall_isBallLocallyLipschitzAt {f : E → ℝ} :
    LocallyLipschitz f ↔ ∀ x : E, IsBallLocallyLipschitzAt f x := by
  rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
  exact forall_congr' fun x ↦ isBallLocallyLipschitzAt_iff_isLocallyLipschitzAt.symm

/-- Global Lipschitz continuity of `f : E → ℝ`: there exists `K : ℝ` such that
`|f y - f z| ≤ K * ‖y - z‖` for all `y, z : E`. -/
def IsGloballyLipschitz (f : E → ℝ) : Prop :=
  ∃ K : ℝ, ∀ y z : E, |f y - f z| ≤ K * ‖y - z‖

/-- Definitional unfolding of `IsGloballyLipschitz`. -/
theorem isGloballyLipschitz_def (f : E → ℝ) :
    IsGloballyLipschitz f ↔ ∃ K : ℝ, ∀ y z : E, |f y - f z| ≤ K * ‖y - z‖ := Iff.rfl

/-- Logical characterization of `IsGloballyLipschitz`. -/
@[simp, grind =] theorem isGloballyLipschitz_iff {f : E → ℝ} :
    IsGloballyLipschitz f ↔ ∃ K : ℝ, ∀ y z : E, |f y - f z| ≤ K * ‖y - z‖ := Iff.rfl

/-- Equivalence between `IsGloballyLipschitz` and `∃ K : ℝ≥0, LipschitzWith K f`. -/
theorem isGloballyLipschitz_iff_exists_lipschitzWith {f : E → ℝ} :
    IsGloballyLipschitz f ↔ ∃ K : ℝ≥0, LipschitzWith K f := by
  refine ⟨fun ⟨K, hK⟩ ↦ ?_, fun ⟨K, hK⟩ ↦ ?_⟩
  · refine ⟨Real.toNNReal (max K 0), fun y z ↦ ?_⟩
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
    have hnonneg : 0 ≤ max K 0 := le_max_right K 0
    have hcoe : ((Real.toNNReal (max K 0) : ℝ≥0) : ℝ) = max K 0 := Real.coe_toNNReal _ hnonneg
    have hbound : |f y - f z| ≤ max K 0 * ‖y - z‖ :=
      (hK y z).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
    rw [← ENNReal.ofReal_coe_nnreal, hcoe, ← ENNReal.ofReal_mul hnonneg]
    exact ENNReal.ofReal_le_ofReal hbound
  · refine ⟨(K : ℝ), fun y z ↦ ?_⟩
    simpa [dist_eq_norm, Real.dist_eq] using hK.dist_le_mul y z

/-- Every globally Lipschitz function is locally Lipschitz. -/
theorem IsGloballyLipschitz.locallyLipschitz {f : E → ℝ} (hf : IsGloballyLipschitz f) :
    LocallyLipschitz f := by
  obtain ⟨K, hK⟩ := isGloballyLipschitz_iff_exists_lipschitzWith.1 hf
  exact hK.locallyLipschitz

/-- Componentwise local Lipschitz continuity of a family of real-valued functions `F : E → ι → ℝ`.
-/
def IsComponentwiseLocallyLipschitz {ι : Type*} (F : E → ι → ℝ) : Prop :=
  ∀ i : ι, LocallyLipschitz (fun x ↦ F x i)

/-- Definitional unfolding of `IsComponentwiseLocallyLipschitz`. -/
theorem isComponentwiseLocallyLipschitz_def {ι : Type*} (F : E → ι → ℝ) :
    IsComponentwiseLocallyLipschitz F ↔ ∀ i : ι, LocallyLipschitz (fun x ↦ F x i) := Iff.rfl

/-- Logical characterization of `IsComponentwiseLocallyLipschitz`. -/
@[simp, grind =] theorem isComponentwiseLocallyLipschitz_iff {ι : Type*} {F : E → ι → ℝ} :
    IsComponentwiseLocallyLipschitz F ↔ ∀ i : ι, LocallyLipschitz (fun x ↦ F x i) := Iff.rfl

/-- For finitely many coordinates, componentwise local Lipschitz continuity is equivalent to
`LocallyLipschitz F` in the sup-norm product space `ι → ℝ`. -/
theorem isComponentwiseLocallyLipschitz_iff_locallyLipschitz {ι : Type*} [Fintype ι]
    {F : E → ι → ℝ} : IsComponentwiseLocallyLipschitz F ↔ LocallyLipschitz F := by
  refine ⟨fun h x ↦ ?_, fun h i x ↦ ?_⟩
  · choose K U hU hlip using fun i ↦ h i x
    classical
    refine ⟨Finset.univ.sup K, ⋂ i : ι, U i, Filter.iInter_mem.2 hU, fun y hy z hz ↦ ?_⟩
    rw [edist_pi_def]
    refine Finset.sup_le fun i _ ↦ ?_
    have hyi : y ∈ U i := Set.mem_iInter.1 hy i
    have hzi : z ∈ U i := Set.mem_iInter.1 hz i
    calc edist (F y i) (F z i) ≤ (K i : ENNReal) * edist y z := hlip i hyi hzi
      _ ≤ ((Finset.univ.sup K : ℝ≥0) : ENNReal) * edist y z := by
          gcongr
          exact Finset.le_sup (Finset.mem_univ i)
  · obtain ⟨K, U, hU, hlip⟩ := h x
    refine ⟨K, U, hU, fun y hy z hz ↦ ?_⟩
    exact (edist_le_pi_edist (F y) (F z) i).trans (hlip hy hz)

end Lipschitz

/-! ### Clarke Generalized Directional Derivative, Subgradient, and Generalized Jacobian -/

section ClarkePrimitives

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characterization of Clarke's generalized directional derivative as the infimum over `δ > 0`
of the supremum in `EReal` of difference quotients `(f (y + t • d) - f y) / t` over
`‖y - x‖ ≤ δ` and `0 < t < δ`. -/
theorem clarkeDirDeriv_eq_iInf_iSup (f : H → ℝ) (x d : H) :
    clarkeDirDeriv f x d =
      ⨅ (δ : ℝ) (_ : 0 < δ),
        ⨆ q ∈ {q : H × ℝ | ‖q.1 - x‖ ≤ δ ∧ 0 < q.2 ∧ q.2 < δ},
          (((f (q.1 + q.2 • d) - f q.1) / q.2 : ℝ) : EReal) := by
  let u : H × ℝ → EReal := fun q ↦ (((f (q.1 + q.2 • d) - f q.1) / q.2 : ℝ) : EReal)
  let B : ℝ → Set (H × ℝ) := fun δ ↦ {q : H × ℝ | ‖q.1 - x‖ ≤ δ ∧ 0 < q.2 ∧ q.2 < δ}
  have hmem : ∀ δ > (0 : ℝ), B δ ∈ 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) := by
    intro δ hδ
    have hsub : Metric.closedBall x δ ×ˢ Set.Ioo (0 : ℝ) δ ⊆ B δ := by
      rintro ⟨y, t⟩ ⟨hy, ht⟩
      exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hy, ht.1, ht.2⟩
    exact Filter.mem_of_superset
      (Filter.prod_mem_prod (Metric.closedBall_mem_nhds x hδ) (Ioo_mem_nhdsGT hδ)) hsub
  refine le_antisymm ?_ ?_
  · refine le_iInf fun δ ↦ le_iInf fun hδ ↦ ?_
    rw [clarkeDirDeriv_def]
    refine le_of_le_of_eq ?_ (Filter.limsup_const (f := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) _)
    rw [Filter.limsup_eq, Filter.limsup_eq]
    refine sInf_le_sInf fun _ hc ↦
      Filter.Eventually.mono (Filter.inter_mem (hmem δ hδ) hc) fun q ⟨hq, hqc⟩ ↦ ?_
    exact (le_iSup₂ (f := fun q (_ : q ∈ B δ) ↦ u q) q hq).trans hqc
  · rw [clarkeDirDeriv_def, Filter.limsup_eq, le_sInf_iff]
    intro a ha
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 ha
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨δ₂, hδ₂, hIoo⟩ := Metric.mem_nhdsWithin_iff.1 hV
    let δ := min (δ₁ / 2) δ₂
    have hδ : 0 < δ := lt_min (half_pos hδ₁) hδ₂
    refine (iInf₂_le δ hδ).trans (iSup₂_le fun q hq ↦ ?_)
    have hqU : q.1 ∈ U := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖q.1 - x‖ ≤ δ := hq.1
        _ ≤ δ₁ / 2 := min_le_left _ _
        _ < δ₁ := half_lt_self hδ₁
    have hqV : q.2 ∈ V := by
      refine hIoo ⟨?_, hq.2.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq.2.1]
      exact hq.2.2.trans_le (min_le_right _ _)
    exact hUV (Set.mk_mem_prod hqU hqV)

/-- Local real-valued `sInf`-`sSup` formula for `(clarkeDirDeriv f x d).toReal` when `f` is
locally Lipschitz at `x`: there exists `δ₀ > 0` such that `(clarkeDirDeriv f x d).toReal` is
the infimum over `δ ∈ (0, δ₀)` of the finite suprema of `(f (y + t • d) - f y) / t`. -/
theorem toReal_clarkeDirDeriv_eq_sInf_sSup_Ioo {f : H → ℝ} {x : H} (hf : IsLocallyLipschitzAt f x)
    (d : H) :
    ∃ δ₀ > (0 : ℝ),
      (clarkeDirDeriv f x d).toReal =
        sInf ((fun δ : ℝ ↦
          sSup ((fun q : H × ℝ ↦ (f (q.1 + q.2 • d) - f q.1) / q.2) ''
            {q : H × ℝ | ‖q.1 - x‖ ≤ δ ∧ 0 < q.2 ∧ q.2 < δ})) '' Set.Ioo (0 : ℝ) δ₀) := by
  obtain ⟨K, hK⟩ := hf
  have hK' : IsLocallyLipschitzWithAt K f x := hK
  rcases hK with ⟨hK0, U, hU, hlip⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  let g : H × ℝ → ℝ := fun q ↦ (f (q.1 + q.2 • d) - f q.1) / q.2
  let B : ℝ → Set (H × ℝ) := fun δ ↦ {q : H × ℝ | ‖q.1 - x‖ ≤ δ ∧ 0 < q.2 ∧ q.2 < δ}
  let S : ℝ → Set ℝ := fun δ ↦ g '' B δ
  have hS_ne : ∀ δ > (0 : ℝ), (S δ).Nonempty := fun δ hδ ↦
    ⟨g (x, δ / 2), ⟨x, δ / 2⟩, ⟨by simp [hδ.le], half_pos hδ, half_lt_self hδ⟩, rfl⟩
  have hδ₀_ex : ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      ∀ q ∈ B δ, |g q| ≤ K * ‖d‖ := by
    by_cases hd : ‖d‖ = 0
    · refine ⟨r, hr, fun δ hδ q hq ↦ ?_⟩
      have hd0 : d = 0 := norm_eq_zero.1 hd
      simp [g, hd0]
    · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd)
      let δ₀ := min (r / 2) (r / (2 * ‖d‖))
      have hδ₀ : 0 < δ₀ := lt_min (half_pos hr) (div_pos hr (mul_pos two_pos hd_pos))
      refine ⟨δ₀, hδ₀, fun δ hδ q ⟨hq1, hq2, hq3⟩ ↦ ?_⟩
      have hq1_ball : q.1 ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖q.1 - x‖ ≤ δ := hq1
          _ < δ₀ := hδ.2
          _ ≤ r / 2 := min_le_left _ _
          _ < r := half_lt_self hr
      have hq2_ball : q.1 + q.2 • d ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have htri : ‖q.1 + q.2 • d - x‖ ≤ ‖q.1 - x‖ + ‖q.2 • d‖ := by
          simpa [sub_add_eq_add_sub] using norm_add_le (q.1 - x) (q.2 • d)
        have hstep : ‖q.2 • d‖ < r / 2 := by
          rw [norm_smul, Real.norm_of_nonneg hq2.le]
          calc q.2 * ‖d‖ < δ * ‖d‖ := mul_lt_mul_of_pos_right hq3 hd_pos
            _ < δ₀ * ‖d‖ := mul_lt_mul_of_pos_right hδ.2 hd_pos
            _ ≤ (r / (2 * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
            _ = r / 2 := by field_simp [hd]
        linarith [show ‖q.1 - x‖ < r / 2 by
          linarith [hq1, hδ.2, min_le_left (r / 2) (r / (2 * ‖d‖))]]
      have hlip_q : |f (q.1 + q.2 • d) - f q.1| ≤ K * ‖q.2 • d‖ := by
        simpa [add_sub_cancel_left] using hlip (q.1 + q.2 • d) (hball hq2_ball) q.1 (hball hq1_ball)
      rw [norm_smul, Real.norm_of_nonneg hq2.le] at hlip_q
      rw [abs_div, abs_of_pos hq2]
      calc |f (q.1 + q.2 • d) - f q.1| / q.2
          ≤ (K * (q.2 * ‖d‖)) / q.2 := div_le_div_of_nonneg_right hlip_q hq2.le
        _ = K * ‖d‖ := by field_simp [hq2.ne']
  obtain ⟨δ₀, hδ₀, hbound⟩ := hδ₀_ex
  refine ⟨δ₀, hδ₀, ?_⟩
  have hS_bdd : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀, BddAbove (S δ) := fun δ hδ ↦
    ⟨K * ‖d‖, by rintro _ ⟨q, hq, rfl⟩; exact (le_abs_self _).trans (hbound δ hδ q hq)⟩
  have hle : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀, (clarkeDirDeriv f x d).toReal ≤ sSup (S δ) := by
    intro δ hδ
    have h1 : clarkeDirDeriv f x d ≤ ((sSup (S δ) : ℝ) : EReal) := by
      rw [clarkeDirDeriv_eq_iInf_iSup]
      refine (iInf₂_le δ hδ.1).trans (iSup₂_le fun q hq ↦ ?_)
      exact EReal.coe_le_coe_iff.2 (le_csSup (hS_bdd δ hδ) ⟨q, hq, rfl⟩)
    rw [← hK'.coe_toReal_clarkeDirDeriv d] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have himg_ne : ((fun δ : ℝ ↦ sSup (S δ)) '' Set.Ioo (0 : ℝ) δ₀).Nonempty :=
    ⟨sSup (S (δ₀ / 2)), δ₀ / 2, ⟨half_pos hδ₀, half_lt_self hδ₀⟩, rfl⟩
  have himg_bdd : BddBelow ((fun δ : ℝ ↦ sSup (S δ)) '' Set.Ioo (0 : ℝ) δ₀) :=
    ⟨(clarkeDirDeriv f x d).toReal, by rintro _ ⟨δ, hδ, rfl⟩; exact hle δ hδ⟩
  refine le_antisymm (le_csInf himg_ne fun _ ⟨δ, hδ, h_eq⟩ ↦ h_eq ▸ hle δ hδ) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : clarkeDirDeriv f x d < (((clarkeDirDeriv f x d).toReal + ε / 2 : ℝ) : EReal) := by
    calc clarkeDirDeriv f x d
        = (((clarkeDirDeriv f x d).toReal : ℝ) : EReal) := (hK'.coe_toReal_clarkeDirDeriv d).symm
      _ < (((clarkeDirDeriv f x d).toReal + ε / 2 : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.2 (by linarith)
  have hnot : ¬ ∀ (δ : ℝ) (_ : 0 < δ),
      (((clarkeDirDeriv f x d).toReal + ε / 2 : ℝ) : EReal) ≤
        ⨆ q ∈ B δ, (((g q : ℝ) : EReal)) := by
    intro hall
    have hle_inf :
        (((clarkeDirDeriv f x d).toReal + ε / 2 : ℝ) : EReal) ≤ clarkeDirDeriv f x d := by
      calc (((clarkeDirDeriv f x d).toReal + ε / 2 : ℝ) : EReal)
          ≤ ⨅ (δ : ℝ) (_ : 0 < δ), ⨆ q ∈ B δ, (((g q : ℝ) : EReal)) :=
              le_iInf fun δ ↦ le_iInf fun hδ ↦ hall δ hδ
        _ = clarkeDirDeriv f x d := (clarkeDirDeriv_eq_iInf_iSup f x d).symm
    exact not_lt_of_ge hle_inf hlt
  push Not at hnot
  obtain ⟨δ₁, hδ₁, hlt₁⟩ := hnot
  let δ := min δ₁ (δ₀ / 2)
  have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) δ₀ :=
    ⟨lt_min hδ₁ (half_pos hδ₀), lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀)⟩
  have hsup_le : sSup (S δ) ≤ (clarkeDirDeriv f x d).toReal + ε / 2 := by
    refine csSup_le (hS_ne δ hδ_Ioo.1) ?_
    rintro _ ⟨q, hq, rfl⟩
    have hq₁ : q ∈ B δ₁ := ⟨hq.1.trans (min_le_left _ _), hq.2.1,
      hq.2.2.trans_le (min_le_left _ _)⟩
    have hq_lt : (((g q : ℝ) : EReal)) < (((clarkeDirDeriv f x d).toReal + ε / 2 : ℝ) : EReal) :=
      lt_of_le_of_lt (le_iSup₂ (f := fun q (_ : q ∈ B δ₁) ↦ (((g q : ℝ) : EReal))) q hq₁) hlt₁
    exact (EReal.coe_lt_coe_iff.1 hq_lt).le
  calc sInf ((fun δ : ℝ ↦ sSup (S δ)) '' Set.Ioo (0 : ℝ) δ₀)
      ≤ sSup (S δ) := csInf_le himg_bdd ⟨δ, hδ_Ioo, rfl⟩
    _ ≤ (clarkeDirDeriv f x d).toReal + ε / 2 := hsup_le
    _ ≤ (clarkeDirDeriv f x d).toReal + ε := by linarith

/-- Membership in `VariationalAnalysis.clarkeGradSubdiff f x` characterized via the real value of
`clarkeDirDeriv f x d` when `f` is locally Lipschitz at `x`. -/
theorem mem_clarkeGradSubdiff_iff_le_toReal_clarkeDirDeriv {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) {ξ : H} :
    ξ ∈ clarkeGradSubdiff f x ↔ ∀ d : H, ⟪ξ, d⟫_ℝ ≤ (clarkeDirDeriv f x d).toReal := by
  obtain ⟨K, hK⟩ := hf
  rw [mem_clarkeGradSubdiff_iff_forall_inner_le]
  refine forall_congr' fun d ↦ ?_
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← hK.coe_toReal_clarkeDirDeriv d] at h
    exact EReal.coe_le_coe_iff.1 h
  · rw [← hK.coe_toReal_clarkeDirDeriv d]
    exact EReal.coe_le_coe_iff.2 h

/-- Plus-minus symmetry of `clarkeGradSubdiff`: `∂ (-f)(x) = -∂ f(x)`. -/
theorem clarkeGradSubdiff_neg_eq (f : H → ℝ) (x : H) :
    clarkeGradSubdiff (-f) x = -clarkeGradSubdiff f x :=
  clarkeGradSubdiff_neg f x

/-- Agreement of `clarkeGradSubdiff` with the convex subdifferential on continuous convex functions.
-/
theorem clarkeGradSubdiff_eq_convexGradSubdiff {f : H → ℝ} {x : H}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) :
    clarkeGradSubdiff f x = {g : H | ∀ y : H, f x + ⟪g, y - x⟫_ℝ ≤ f y} :=
  clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf hcont

/-- If `f` is continuously differentiable (`C^1`) at `x`, then `∂ f(x) = {gradient f x}`. -/
theorem contDiffAt_clarkeGradSubdiff_eq_singleton [CompleteSpace H] {f : H → ℝ} {x : H}
    (hf : ContDiffAt ℝ 1 f x) :
    clarkeGradSubdiff f x = {gradient f x} := by
  have hstrict : HasStrictFDerivAt f (innerSL ℝ (gradient f x)) x := by
    convert hf.hasStrictFDerivAt_fderiv one_ne_zero using 1
    ext v
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  exact hstrict.clarkeGradSubdiff_eq_singleton

/-- The row-wise generalized Jacobian set `J(F(u))` of a family `F : H → ι → ℝ` at `u : H`,
consisting of tuples `ξ : ι → H` with `ξ i ∈ clarkeGradSubdiff (fun x ↦ F x i) u` for all `i`. -/
def generalizedJacobianSet {ι : Type*} (F : H → ι → ℝ) (u : H) : Set (ι → H) :=
  {ξ : ι → H | ∀ i : ι, ξ i ∈ clarkeGradSubdiff (fun x ↦ F x i) u}

/-- Definitional unfolding of `generalizedJacobianSet`. -/
theorem generalizedJacobianSet_def {ι : Type*} (F : H → ι → ℝ) (u : H) :
    generalizedJacobianSet F u =
      {ξ : ι → H | ∀ i : ι, ξ i ∈ clarkeGradSubdiff (fun x ↦ F x i) u} := rfl

/-- Membership characterization for `generalizedJacobianSet`. -/
@[simp, grind =] theorem mem_generalizedJacobianSet_iff {ι : Type*} {F : H → ι → ℝ} {u : H}
    {ξ : ι → H} :
    ξ ∈ generalizedJacobianSet F u ↔ ∀ i : ι, ξ i ∈ clarkeGradSubdiff (fun x ↦ F x i) u := Iff.rfl

/-- Matrix representation of the generalized Jacobian set `J(F(u))` for
`F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ`: matrices `M : Matrix (Fin p) (Fin n) ℝ` whose `i`-th
row belongs to `clarkeGradSubdiff (fun x ↦ F x i) u`. -/
def generalizedJacobianMatrixSet {p n : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : Set (Matrix (Fin p) (Fin n) ℝ) :=
  {M : Matrix (Fin p) (Fin n) ℝ |
    ∀ i : Fin p, WithLp.toLp 2 (M i) ∈ clarkeGradSubdiff (fun x ↦ F x i) u}

/-- Definitional unfolding of `generalizedJacobianMatrixSet`. -/
theorem generalizedJacobianMatrixSet_def {p n : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    generalizedJacobianMatrixSet F u =
      {M : Matrix (Fin p) (Fin n) ℝ |
        ∀ i : Fin p, WithLp.toLp 2 (M i) ∈ clarkeGradSubdiff (fun x ↦ F x i) u} := rfl

/-- Membership characterization for `generalizedJacobianMatrixSet`. -/
@[simp, grind =] theorem mem_generalizedJacobianMatrixSet_iff {p n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin p) (Fin n) ℝ} :
    M ∈ generalizedJacobianMatrixSet F u ↔
      ∀ i : Fin p, WithLp.toLp 2 (M i) ∈ clarkeGradSubdiff (fun x ↦ F x i) u := Iff.rfl

/-- Equivalence between `Mᵀ *ᵥ lam` for `M ∈ generalizedJacobianMatrixSet F u` and linear
combinations `∑ i, lam i • ξ i` for `ξ ∈ generalizedJacobianSet F u`. -/
theorem transpose_mulVec_mem_iff_exists_mem_generalizedJacobianSet {p n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {lam : Fin p → ℝ} {v : EuclideanSpace ℝ (Fin n)} :
    (∃ M ∈ generalizedJacobianMatrixSet F u, Mᵀ *ᵥ lam = v.ofLp) ↔
      ∃ ξ ∈ generalizedJacobianSet F u, ∑ i : Fin p, lam i • ξ i = v := by
  refine ⟨fun ⟨M, hM, hmul⟩ ↦ ?_, fun ⟨ξ, hξ, hsum⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ WithLp.toLp 2 (M i), hM, ?_⟩
    ext j
    have hj := congr_fun hmul j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
  · refine ⟨Matrix.of fun i j ↦ (ξ i).ofLp j, ?_, ?_⟩
    · intro i
      have hi : WithLp.toLp 2 (Matrix.of (fun r c ↦ (ξ r).ofLp c) i) = ξ i := by ext j; rfl
      rw [mem_generalizedJacobianSet_iff] at hξ
      rw [hi]
      exact hξ i
    · ext j
      have hj := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp j) hsum
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hj

end ClarkePrimitives

end Papers.arxiv_2502_06479
