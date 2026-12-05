module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Gagneux, Mathurin Massias, and Emmanuel
   Soubies, "Proximal Operators of Sorted Nonconvex Penalties", arXiv:2506.15315 (v1),
   https://arxiv.org/abs/2506.15315v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15315.Basic
public import Papers.arxiv_2506_15315.PAV
public import Papers.arxiv_2506_15315.ScalarNonconvex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv

/-!
# Nonconvex Block Objectives and Largest-Local-Minimizer Pooling Rule

Formalization of the separable sorted penalty kernel bridge, the nonconvex isotonic proximal
problem `(P_p)`, scalar block objectives `F_B` and their
variance decomposition, the
largest-local-minimizer block-pooling rule `nonconvChi`, and the
Appendix G block-merging inequalities.

## Main declarations

* `Papers.arxiv_2506_15315.separableKernel`,
  `Papers.arxiv_2506_15315.isSortedPenaltyKernel_separableKernel`
* `Papers.arxiv_2506_15315.nonconvProxObj`,
  `Papers.arxiv_2506_15315.localMinSet`,
  `Papers.arxiv_2506_15315.globalMinSet`
* `Papers.arxiv_2506_15315.blockNonconvObj`,
  `Papers.arxiv_2506_15315.blockNonconvDeriv`
* `Papers.arxiv_2506_15315.nonconvChi`,
  `Papers.arxiv_2506_15315.nonconvChi_merge_le_max`,
  `Papers.arxiv_2506_15315.nonconvChi_merge_bracket`,
  `Papers.arxiv_2506_15315.isPoolBracketRule_nonconvChi`

## Source correspondence

Read against `TSP_clean.tex` (`arXiv:2506.15315v1`):

* `\label{problem:prox_nonconvex}`, `\label{eq:scalar_func_B-2}`:
  `nonconvProxObj`, `localMinSet`, `globalMinSet`, `blockNonconvObj`, `blockNonconvDeriv`.
* `\label{equation:ell_q_chi}`, `\label{lem:bloc_above_max_subbloc}`:
  `nonconvChi`, `nonconvChi_merge_bracket`, `nonconvChi_merge_le_max`,
  `isPoolBracketRule_nonconvChi`.

## Formalization Notes

At the horizontal-inflection boundary `blockAvg y B = localThreshold ψ₀ (blockAvg lam B)` with
`0 < inflectionPoint ψ₀ (blockAvg lam B)`, `0` is the unique local minimizer of `F_B`, so
`nonconvChi` uses strict `<` so that `nonconvChi` always returns the largest local minimizer of
`F_B` on `[0, ∞)`.
-/

public section

open Filter Finset Function Set Topology

namespace Papers.arxiv_2506_15315

/-! ### 1. Separable Kernel Bridge, Problem `(P_p)`, and Block Objective `F_B` -/

section KernelAndBlockObjective

variable {p : ℕ}

/-- Separable sorted penalty kernel `(z, λ) ↦ λ * ψ₀(z)` induced by a scalar penalty `ψ₀`. -/
noncomputable def separableKernel (ψ₀ : ℝ → ℝ) (z lam : ℝ) : ℝ := lam * ψ₀ z

@[simp] theorem separableKernel_apply (ψ₀ : ℝ → ℝ) (z lam : ℝ) :
    separableKernel ψ₀ z lam = lam * ψ₀ z := by rw [separableKernel]

/-- Any `IsNonconvexScalarPenalty` induces `IsSortedPenaltyKernel` via `separableKernel`. -/
theorem isSortedPenaltyKernel_separableKernel {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) :
    IsSortedPenaltyKernel (separableKernel ψ₀) where
  zero_right _ _ := zero_mul _
  continuousOn _ _ := continuousOn_const.mul hψ.continuousOn
  monotoneOn _ hlam _ ha _ hb hab := mul_le_mul_of_nonneg_left (hψ.monotoneOn ha hb hab) hlam.le
  concaveOn _ hlam := hψ.concaveOn.smul hlam.le
  map_zero _ _ := by simp [separableKernel, hψ.map_zero]
  contDiffOn_Ioi _ _ := contDiffOn_const.mul hψ.contDiffOn_Ioi
  exists_deriv_limit_zero lam hlam := by
    have hne_bot : derivZeroLim ψ₀ ≠ ⊥ := fun h ↦
      not_le_of_gt EReal.bot_lt_zero (h ▸ derivZeroLim_nonneg hψ)
    refine ⟨(lam : EReal) * derivZeroLim ψ₀,
      EReal.mul_nonneg (EReal.coe_nonneg.mpr hlam.le) (derivZeroLim_nonneg hψ), ?_⟩
    have hcongr : (fun z ↦ ((deriv (fun t ↦ lam * ψ₀ t) z : ℝ) : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun z ↦ ((lam * deriv ψ₀ z : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      rw [deriv_const_mul lam (hψ.differentiableAt_of_pos hz)]
    refine Filter.Tendsto.congr' hcongr.symm ?_
    rcases eq_or_ne (derivZeroLim ψ₀) ⊤ with htop | hntop
    · rw [htop, EReal.coe_mul_top_of_pos hlam, EReal.tendsto_nhds_top_iff_real]; intro M
      filter_upwards [(EReal.tendsto_nhds_top_iff_real.mp (htop ▸ tendsto_derivZeroLim hψ))
        (M / lam)] with z hz
      rw [EReal.coe_lt_coe_iff] at hz ⊢; rwa [div_lt_iff₀ hlam, mul_comm] at hz
    · have ht : Tendsto (deriv ψ₀) (𝓝[>] 0) (𝓝 (derivZeroLim ψ₀).toReal) := by
        rw [← EReal.tendsto_coe, EReal.coe_toReal hntop hne_bot]; exact tendsto_derivZeroLim hψ
      rw [← EReal.coe_toReal hntop hne_bot, ← EReal.coe_mul, EReal.tendsto_coe]
      exact ht.const_mul lam
  deriv_mono_lam z hz l₁ _ l₂ _ hle := by
    change deriv (fun t ↦ l₁ * ψ₀ t) z ≤ deriv (fun t ↦ l₂ * ψ₀ t) z
    rw [deriv_const_mul l₁ (hψ.differentiableAt_of_pos hz),
      deriv_const_mul l₂ (hψ.differentiableAt_of_pos hz)]
    exact mul_le_mul_of_nonneg_right hle (hψ.deriv_pos_of_pos hz).le

/-- Objective of the nonconvex isotonic proximal problem `(P_p)`:
`(1 / 2) * ‖x - y‖ ^ 2 + ∑ i, lam i * ψ₀ (x i)`. -/
noncomputable def nonconvProxObj (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - y‖ ^ 2 + ∑ i : Fin p, lam i * ψ₀ (x i)

theorem nonconvProxObj_def (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ) (y x : EuclideanSpace ℝ (Fin p)) :
    nonconvProxObj ψ₀ lam y x = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 + ∑ i : Fin p, lam i * ψ₀ (x i) := by
  rw [nonconvProxObj]

/-- `nonconvProxObj` coincides with `unsortedProxObj (separableKernel ψ₀) lam 1`. -/
theorem nonconvProxObj_eq_unsortedProxObj (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y x : EuclideanSpace ℝ (Fin p)) :
    nonconvProxObj ψ₀ lam y x = unsortedProxObj (separableKernel ψ₀) lam 1 y x := by
  rw [nonconvProxObj_def, unsortedProxObj_def, norm_sub_rev x y]
  simp only [separableKernel_apply, mul_one]; ring

/-- Coordinatewise decomposition of `nonconvProxObj` into `scalarProxObj` terms. -/
theorem nonconvProxObj_eq_sum_scalarProxObj (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y x : EuclideanSpace ℝ (Fin p)) :
    nonconvProxObj ψ₀ lam y x = ∑ i : Fin p, scalarProxObj ψ₀ (lam i) (y i) (x i) := by
  rw [nonconvProxObj_def, EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [scalarProxObj_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Set `ℒ_p` of local minimizers of `nonconvProxObj ψ₀ lam y` on `nonnegAntitoneCone p`. -/
def localMinSet (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin p)) :=
  {u ∈ nonnegAntitoneCone p | IsLocalMinOn (nonconvProxObj ψ₀ lam y) (nonnegAntitoneCone p) u}

theorem localMinSet_def (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    localMinSet ψ₀ lam y =
      {u ∈ nonnegAntitoneCone p |
        IsLocalMinOn (nonconvProxObj ψ₀ lam y) (nonnegAntitoneCone p) u} := by rw [localMinSet]

theorem mem_localMinSet_def {ψ₀ : ℝ → ℝ} {lam : Fin p → ℝ} {y u : EuclideanSpace ℝ (Fin p)} :
    u ∈ localMinSet ψ₀ lam y ↔
      u ∈ nonnegAntitoneCone p ∧
        IsLocalMinOn (nonconvProxObj ψ₀ lam y) (nonnegAntitoneCone p) u := by
  rw [localMinSet_def]; rfl

/-- Set of global minimizers of `nonconvProxObj ψ₀ lam y` on `nonnegAntitoneCone p`. -/
def globalMinSet (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin p)) :=
  {u ∈ nonnegAntitoneCone p | IsMinOn (nonconvProxObj ψ₀ lam y) (nonnegAntitoneCone p) u}

theorem globalMinSet_def (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    globalMinSet ψ₀ lam y =
      {u ∈ nonnegAntitoneCone p |
        IsMinOn (nonconvProxObj ψ₀ lam y) (nonnegAntitoneCone p) u} := by rw [globalMinSet]

@[simp] theorem mem_globalMinSet_iff {ψ₀ : ℝ → ℝ} {lam : Fin p → ℝ}
    {y u : EuclideanSpace ℝ (Fin p)} :
    u ∈ globalMinSet ψ₀ lam y ↔
      u ∈ nonnegAntitoneCone p ∧ IsMinOn (nonconvProxObj ψ₀ lam y) (nonnegAntitoneCone p) u := by
  rw [globalMinSet_def]; rfl

/-- Every global minimizer of `(P_p)` is a local minimizer (`globalMinSet ⊆ localMinSet`). -/
theorem globalMinSet_subset_localMinSet (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : globalMinSet ψ₀ lam y ⊆ localMinSet ψ₀ lam y := by
  rw [globalMinSet_def, localMinSet_def]; exact fun _ ⟨hu, hmin⟩ ↦ ⟨hu, hmin.isLocalMinOn⟩

/-- For `y ∈ nonnegAntitoneCone p`, the global minimizers of `(P_p)` coincide with the proximal
points of `sortedPenalty (separableKernel ψ₀) lam` (at `η = 1`) lying in `nonnegAntitoneCone p`. -/
theorem proxMapReal_inter_cone_eq_globalMinSet (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ nonnegAntitoneCone p) :
    proxMapReal (sortedPenalty (separableKernel ψ₀) lam) 1 y ∩ nonnegAntitoneCone p =
      globalMinSet ψ₀ lam y := by
  rw [proxMapReal_sortedPenalty_inter_cone zero_lt_one hy, globalMinSet_def,
    show nonconvProxObj ψ₀ lam y = unsortedProxObj (separableKernel ψ₀) lam 1 y from
      funext (nonconvProxObj_eq_unsortedProxObj ψ₀ lam y)]

/-- Existence of a global minimizer of `(P_p)` when `y ∈ nonnegAntitoneCone p`. -/
theorem globalMinSet_nonempty {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ nonnegAntitoneCone p) : (globalMinSet ψ₀ lam y).Nonempty := by
  obtain ⟨x, hx⟩ := proxMapReal_sortedPenalty_nonempty
    (isSortedPenaltyKernel_separableKernel hψ) hlam zero_lt_one y
  have hmem := exists_mem_cone_of_mem_proxMapReal zero_lt_one hy hx
  rw [show unsortedProxObj (separableKernel ψ₀) lam 1 y = nonconvProxObj ψ₀ lam y from
    funext fun z ↦ (nonconvProxObj_eq_unsortedProxObj ψ₀ lam y z).symm, ← globalMinSet_def] at hmem
  exact ⟨WithLp.toLp 2 (sortedAbs x), hmem⟩

/-- Scalar block objective `F_B(z) = ∑ i ∈ B, ((1/2) * (y_i - z)^2 + λ_i * ψ₀(z))`. -/
noncomputable def blockNonconvObj (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ) (B : Block p) (z : ℝ) : ℝ :=
  ∑ i ∈ B.finset, ((1 / 2 : ℝ) * (y i - z) ^ 2 + lam i * ψ₀ z)

theorem blockNonconvObj_def (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ) (B : Block p) (z : ℝ) :
    blockNonconvObj ψ₀ lam y B z =
      ∑ i ∈ B.finset, ((1 / 2 : ℝ) * (y i - z) ^ 2 + lam i * ψ₀ z) := by rw [blockNonconvObj]

/-- Expression of `blockNonconvObj` as a sum of `scalarProxObj` terms over `B.finset`. -/
theorem blockNonconvObj_eq_sum_scalarProxObj (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ)
    (B : Block p) (z : ℝ) :
    blockNonconvObj ψ₀ lam y B z = ∑ i ∈ B.finset, scalarProxObj ψ₀ (lam i) (y i) z := by
  rw [blockNonconvObj_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [scalarProxObj_eq]; ring

/-- Derivative `f_B(z) = ∑ i ∈ B, (z - y_i + λ_i * ψ₀'(z))` of `blockNonconvObj` on `(0, ∞)`. -/
noncomputable def blockNonconvDeriv (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ) (B : Block p) (z : ℝ) : ℝ :=
  ∑ i ∈ B.finset, (z - y i + lam i * deriv ψ₀ z)

theorem blockNonconvDeriv_def (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ) (B : Block p) (z : ℝ) :
    blockNonconvDeriv ψ₀ lam y B z = ∑ i ∈ B.finset, (z - y i + lam i * deriv ψ₀ z) := by
  rw [blockNonconvDeriv]

/-- Variance-decomposition identity reducing `blockNonconvObj` to `|B| * scalarProxObj` plus a
`z`-independent constant. -/
theorem blockNonconvObj_eq_card_mul_scalarProxObj_add (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ)
    (B : Block p) (z : ℝ) :
    blockNonconvObj ψ₀ lam y B z =
      (B.finset.card : ℝ) * scalarProxObj ψ₀ (blockAvg lam B) (blockAvg y B) z +
        (1 / 2 : ℝ) * (∑ i ∈ B.finset, (y i) ^ 2 - (B.finset.card : ℝ) * (blockAvg y B) ^ 2) := by
  have hexp : blockNonconvObj ψ₀ lam y B z =
      (1 / 2 : ℝ) * ∑ i ∈ B.finset, (y i) ^ 2 - z * ∑ i ∈ B.finset, y i +
        (1 / 2 : ℝ) * (B.finset.card : ℝ) * z ^ 2 + (∑ i ∈ B.finset, lam i) * ψ₀ z := by
    rw [blockNonconvObj_def]
    have h1 : ∀ i : Fin p, (1 / 2 : ℝ) * (y i - z) ^ 2 + lam i * ψ₀ z =
        (1 / 2 : ℝ) * (y i) ^ 2 - z * y i + (1 / 2 : ℝ) * z ^ 2 + lam i * ψ₀ z := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hexp, sum_eq_card_mul_blockAvg y B, sum_eq_card_mul_blockAvg lam B, scalarProxObj_eq]; ring

/-- Differences of `blockNonconvObj` equal `|B|` times differences of `scalarProxObj`. -/
theorem blockNonconvObj_sub_eq (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ) (B : Block p) (z₁ z₂ : ℝ) :
    blockNonconvObj ψ₀ lam y B z₁ - blockNonconvObj ψ₀ lam y B z₂ =
      (B.finset.card : ℝ) * (scalarProxObj ψ₀ (blockAvg lam B) (blockAvg y B) z₁ -
        scalarProxObj ψ₀ (blockAvg lam B) (blockAvg y B) z₂) := by
  rw [blockNonconvObj_eq_card_mul_scalarProxObj_add ψ₀ lam y B z₁,
    blockNonconvObj_eq_card_mul_scalarProxObj_add ψ₀ lam y B z₂]; ring

/-- `blockNonconvDeriv` equals `|B|` times `scalarProxDeriv` at the block averages. -/
theorem blockNonconvDeriv_eq_card_mul_scalarProxDeriv (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ)
    (B : Block p) (z : ℝ) :
    blockNonconvDeriv ψ₀ lam y B z =
      (B.finset.card : ℝ) * scalarProxDeriv ψ₀ (blockAvg lam B) (blockAvg y B) z := by
  rw [blockNonconvDeriv_def, scalarProxDeriv_eq]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul, sum_eq_card_mul_blockAvg]; ring

/-- On `(0, ∞)`, `blockNonconvObj` has derivative `blockNonconvDeriv`. -/
theorem hasDerivAt_blockNonconvObj {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    (lam y : Fin p → ℝ) (B : Block p) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (blockNonconvObj ψ₀ lam y B) (blockNonconvDeriv ψ₀ lam y B z) z := by
  have hd := ((hasDerivAt_scalarProxObj hψ (blockAvg lam B) (blockAvg y B) hz).const_mul
    (B.finset.card : ℝ)).add_const
    ((1 / 2 : ℝ) * (∑ i ∈ B.finset, (y i) ^ 2 - (B.finset.card : ℝ) * (blockAvg y B) ^ 2))
  rw [← blockNonconvDeriv_eq_card_mul_scalarProxDeriv] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
    blockNonconvObj_eq_card_mul_scalarProxObj_add ψ₀ lam y B u)

/-- For `z > 0`, `deriv (blockNonconvObj ψ₀ lam y B) z = blockNonconvDeriv ψ₀ lam y B z`. -/
theorem deriv_blockNonconvObj_eq {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    (lam y : Fin p → ℝ) (B : Block p) {z : ℝ} (hz : 0 < z) :
    deriv (blockNonconvObj ψ₀ lam y B) z = blockNonconvDeriv ψ₀ lam y B z :=
  (hasDerivAt_blockNonconvObj hψ lam y B hz).deriv

/-- `blockNonconvObj` is continuous on `[0, ∞)`. -/
theorem continuousOn_blockNonconvObj {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    (lam y : Fin p → ℝ) (B : Block p) : ContinuousOn (blockNonconvObj ψ₀ lam y B) (Set.Ici 0) :=
  ((continuousOn_const.mul (continuousOn_scalarProxObj hψ _ _)).add continuousOn_const).congr
    fun z _ ↦ blockNonconvObj_eq_card_mul_scalarProxObj_add ψ₀ lam y B z

/-- Additivity of `blockNonconvObj` across merged adjacent blocks. -/
theorem blockNonconvObj_merge (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ) (B₁ B₂ : Block p)
    (hadj : B₁.hi + 1 = B₂.lo) (z : ℝ) :
    blockNonconvObj ψ₀ lam y (B₁.merge B₂ hadj) z =
      blockNonconvObj ψ₀ lam y B₁ z + blockNonconvObj ψ₀ lam y B₂ z := by
  rw [blockNonconvObj_def, B₁.finset_merge B₂ hadj,
    Finset.sum_union (B₁.disjoint_finset_of_adj B₂ hadj), ← blockNonconvObj_def,
    ← blockNonconvObj_def]

/-- Additivity of `blockNonconvDeriv` across merged adjacent blocks. -/
theorem blockNonconvDeriv_merge (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ) (B₁ B₂ : Block p)
    (hadj : B₁.hi + 1 = B₂.lo) (z : ℝ) :
    blockNonconvDeriv ψ₀ lam y (B₁.merge B₂ hadj) z =
      blockNonconvDeriv ψ₀ lam y B₁ z + blockNonconvDeriv ψ₀ lam y B₂ z := by
  rw [blockNonconvDeriv_def, B₁.finset_merge B₂ hadj,
    Finset.sum_union (B₁.disjoint_finset_of_adj B₂ hadj), ← blockNonconvDeriv_def,
    ← blockNonconvDeriv_def]

end KernelAndBlockObjective

/-! ### 2. Block-Pooling Rule `nonconvChi` and Appendix G Pooling Lemmas -/

section NonconvChiAndPooling

variable {p : ℕ}

/-- Comparison of `blockNonconvObj` reduces to comparison of `scalarProxObj` at the block
averages. -/
theorem blockNonconvObj_le_iff {ψ₀ : ℝ → ℝ} {lam y : Fin p → ℝ} {B : Block p} {z₁ z₂ : ℝ} :
    blockNonconvObj ψ₀ lam y B z₁ ≤ blockNonconvObj ψ₀ lam y B z₂ ↔
      scalarProxObj ψ₀ (blockAvg lam B) (blockAvg y B) z₁ ≤
        scalarProxObj ψ₀ (blockAvg lam B) (blockAvg y B) z₂ := by
  have hc : (0 : ℝ) < B.finset.card := by exact_mod_cast B.card_pos
  rw [← sub_nonpos, blockNonconvObj_sub_eq, mul_nonpos_iff,
    or_iff_left (fun h ↦ not_le_of_gt hc h.1), and_iff_right hc.le, sub_nonpos]

/-- Strict comparison of `blockNonconvObj` reduces to strict comparison of `scalarProxObj` at the
block averages. -/
theorem blockNonconvObj_lt_iff {ψ₀ : ℝ → ℝ} {lam y : Fin p → ℝ} {B : Block p} {z₁ z₂ : ℝ} :
    blockNonconvObj ψ₀ lam y B z₁ < blockNonconvObj ψ₀ lam y B z₂ ↔
      scalarProxObj ψ₀ (blockAvg lam B) (blockAvg y B) z₁ <
        scalarProxObj ψ₀ (blockAvg lam B) (blockAvg y B) z₂ := by
  rw [← not_le, blockNonconvObj_le_iff, not_le]

/-- Local optimality for `blockNonconvObj` coincides with local optimality for `scalarProxObj` at
the block averages. -/
theorem isLocalMinOn_blockNonconvObj_iff_scalarProxObj {ψ₀ : ℝ → ℝ} {lam y : Fin p → ℝ}
    {B : Block p} {s : Set ℝ} {z : ℝ} :
    IsLocalMinOn (blockNonconvObj ψ₀ lam y B) s z ↔
      IsLocalMinOn (scalarProxObj ψ₀ (blockAvg lam B) (blockAvg y B)) s z := by
  simp only [IsLocalMinOn, IsMinFilter, blockNonconvObj_le_iff]

/-- Monotonicity of `inflectionPoint ψ₀` extended to `[0, ∞)`. -/
theorem inflectionPoint_mono_Ici {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) :
    MonotoneOn (inflectionPoint ψ₀) (Set.Ici 0) := by
  intro l₁ hl₁ l₂ hl₂ hle
  rcases (mem_Ici.mp hl₁).eq_or_lt with rfl | hpos₁
  · rw [inflectionPoint_zero]; exact inflectionPoint_nonneg ψ₀ l₂
  · exact inflectionPoint_mono hψ hpos₁ (hpos₁.trans_le hle) hle

/-- Block-pooling rule `χ(B)` returning the largest local minimizer of `blockNonconvObj` on
`[0, ∞)`. -/
noncomputable def nonconvChi (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ) (B : Block p) : ℝ :=
  if 0 < blockAvg lam B then
    if localThreshold ψ₀ (blockAvg lam B) < blockAvg y B then
      posLocalMin ψ₀ (blockAvg lam B) (blockAvg y B)
    else 0
  else max (blockAvg y B) 0

theorem nonconvChi_def (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ) (B : Block p) :
    nonconvChi ψ₀ lam y B =
      if 0 < blockAvg lam B then
        if localThreshold ψ₀ (blockAvg lam B) < blockAvg y B then
          posLocalMin ψ₀ (blockAvg lam B) (blockAvg y B)
        else 0
      else max (blockAvg y B) 0 := by rw [nonconvChi]

/-- `nonconvChi` is always nonnegative. -/
theorem nonconvChi_nonneg {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    (lam y : Fin p → ℝ) (B : Block p) : 0 ≤ nonconvChi ψ₀ lam y B := by
  rw [nonconvChi_def]; split_ifs with hlam hgt
  · exact (posLocalMin_pos hψ hlam hgt).le
  · exact le_rfl
  · exact le_max_right _ _

/-- `blockNonconvObj ψ₀ lam y B` is strictly increasing on `[nonconvChi ψ₀ lam y B, ∞)`. -/
theorem strictMonoOn_blockNonconvObj_Ici_nonconvChi {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    (y : Fin p → ℝ) (B : Block p) :
    StrictMonoOn (blockNonconvObj ψ₀ lam y B) (Set.Ici (nonconvChi ψ₀ lam y B)) := by
  intro a ha b hb hab; rw [blockNonconvObj_lt_iff]
  rcases (blockAvg_nonneg B fun i _ ↦ hlam_nn i).eq_or_lt with h0 | hpos
  · have hχ : nonconvChi ψ₀ lam y B = max (blockAvg y B) 0 := by simp [nonconvChi_def, ← h0]
    rw [hχ] at ha hb; have ha_ge : blockAvg y B ≤ a := (le_max_left _ _).trans ha
    simp only [scalarProxObj_eq, ← h0, zero_mul, add_zero]; nlinarith
  · by_cases hgt : localThreshold ψ₀ (blockAvg lam B) < blockAvg y B
    · have hχ : nonconvChi ψ₀ lam y B = posLocalMin ψ₀ (blockAvg lam B) (blockAvg y B) := by
        simp [nonconvChi_def, hpos, hgt]
      rw [hχ] at ha hb; set r := posLocalMin ψ₀ (blockAvg lam B) (blockAvg y B)
      have hr_gt_m := inflectionPoint_lt_posLocalMin hψ hpos hgt
      have hr_pos := posLocalMin_pos hψ hpos hgt
      refine strictMonoOn_of_deriv_pos (convex_Ici r)
        ((continuousOn_scalarProxObj hψ _ _).mono fun u hu ↦ hr_pos.le.trans hu) ?_ ha hb hab
      rw [interior_Ici]; intro u (hu : r < u); have hu_pos := hr_pos.trans hu
      rw [deriv_scalarProxObj_eq hψ _ _ hu_pos, ← scalarProxDeriv_posLocalMin_eq_zero hψ hpos hgt]
      exact scalarProxDeriv_strictMonoOn_Ici hψ hpos _ ⟨hr_gt_m.le, hr_pos⟩
        ⟨(hr_gt_m.trans hu).le, hu_pos⟩ hu
    · have hχ : nonconvChi ψ₀ lam y B = 0 := by simp [nonconvChi_def, hpos, hgt]
      rw [hχ] at ha hb
      exact strictMonoOn_scalarProxObj_of_le_localThreshold hψ hpos (not_lt.mp hgt) ha hb hab

/-- When `0 < nonconvChi ψ₀ lam y B`, `inflectionPoint ψ₀ (blockAvg lam B) < nonconvChi` and
`blockNonconvDeriv` vanishes at `nonconvChi`. -/
theorem inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    {B : Block p} (hχ : 0 < nonconvChi ψ₀ lam y B) :
    inflectionPoint ψ₀ (blockAvg lam B) < nonconvChi ψ₀ lam y B ∧
      blockNonconvDeriv ψ₀ lam y B (nonconvChi ψ₀ lam y B) = 0 := by
  rcases (blockAvg_nonneg B fun i _ ↦ hlam_nn i).eq_or_lt with h0 | hpos
  · have hχ_eq : nonconvChi ψ₀ lam y B = max (blockAvg y B) 0 := by simp [nonconvChi_def, ← h0]
    have hy_pos : 0 < blockAvg y B := by
      by_contra hle; push Not at hle; rw [hχ_eq, max_eq_right hle] at hχ; exact lt_irrefl 0 hχ
    rw [hχ_eq, max_eq_left hy_pos.le, blockNonconvDeriv_eq_card_mul_scalarProxDeriv,
      scalarProxDeriv_eq, ← h0]
    exact ⟨by simp [hy_pos], by ring⟩
  · by_cases hgt : localThreshold ψ₀ (blockAvg lam B) < blockAvg y B
    · have hχ_eq : nonconvChi ψ₀ lam y B = posLocalMin ψ₀ (blockAvg lam B) (blockAvg y B) := by
        simp [nonconvChi_def, hpos, hgt]
      rw [hχ_eq, blockNonconvDeriv_eq_card_mul_scalarProxDeriv,
        scalarProxDeriv_posLocalMin_eq_zero hψ hpos hgt, mul_zero]
      exact ⟨inflectionPoint_lt_posLocalMin hψ hpos hgt, rfl⟩
    · simp [nonconvChi_def, hpos, hgt] at hχ

/-- When `0 < nonconvChi ψ₀ lam y B`, `blockNonconvObj` is strictly decreasing on
`[inflectionPoint ψ₀ (blockAvg lam B), nonconvChi ψ₀ lam y B]`. -/
theorem strictAntiOn_blockNonconvObj_Icc_inflectionPoint_nonconvChi {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    {B : Block p} (hχ : 0 < nonconvChi ψ₀ lam y B) :
    StrictAntiOn (blockNonconvObj ψ₀ lam y B)
      (Set.Icc (inflectionPoint ψ₀ (blockAvg lam B)) (nonconvChi ψ₀ lam y B)) := by
  obtain ⟨hm_lt, hderiv0⟩ := inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn hχ
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ((continuousOn_blockNonconvObj hψ lam y B).mono
    fun u hu ↦ (inflectionPoint_nonneg ψ₀ _).trans hu.1) ?_
  rw [interior_Icc]; intro u hu; have hu_pos : 0 < u := (inflectionPoint_nonneg ψ₀ _).trans_lt hu.1
  rw [deriv_blockNonconvObj_eq hψ lam y B hu_pos]
  have hc : (0 : ℝ) < B.finset.card := by exact_mod_cast B.card_pos
  rw [blockNonconvDeriv_eq_card_mul_scalarProxDeriv] at hderiv0 ⊢
  have hs0 := (mul_eq_zero.mp hderiv0).resolve_left hc.ne'
  refine mul_neg_of_pos_of_neg hc ?_
  rcases (blockAvg_nonneg B fun i _ ↦ hlam_nn i).eq_or_lt with h0 | hpos
  · simp only [scalarProxDeriv_eq, ← h0, zero_mul, add_zero] at hs0 ⊢; linarith [hu.2]
  · rw [← hs0]
    exact scalarProxDeriv_strictMonoOn_Ici hψ hpos _ ⟨hu.1.le, hu_pos⟩ ⟨hm_lt.le, hχ⟩ hu.2

/-- `nonconvChi ψ₀ lam y B` is always a local minimizer of `blockNonconvObj` on `[0, ∞)`. -/
theorem isLocalMinOn_blockNonconvObj_nonconvChi {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i) (y : Fin p → ℝ) (B : Block p) :
    IsLocalMinOn (blockNonconvObj ψ₀ lam y B) (Set.Ici 0) (nonconvChi ψ₀ lam y B) := by
  rcases (nonconvChi_nonneg hψ lam y B).eq_or_lt with h0 | hpos
  · have hmono := strictMonoOn_blockNonconvObj_Ici_nonconvChi hψ hlam_nn y B
    rw [← h0] at hmono ⊢
    exact (show IsMinOn (blockNonconvObj ψ₀ lam y B) (Set.Ici 0) 0 from
      fun z hz ↦ hmono.monotoneOn self_mem_Ici hz hz).isLocalMinOn
  · obtain ⟨hm_lt, _⟩ := inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn hpos
    have hanti := strictAntiOn_blockNonconvObj_Icc_inflectionPoint_nonconvChi hψ hlam_nn hpos
    have hmono := strictMonoOn_blockNonconvObj_Ici_nonconvChi hψ hlam_nn y B
    refine (IsMinOn.isLocalMin (s := Set.Ici (inflectionPoint ψ₀ (blockAvg lam B)))
      (fun z hz ↦ ?_) (Ici_mem_nhds hm_lt)).isLocalMinOn (Set.Ici 0)
    rcases le_or_gt z (nonconvChi ψ₀ lam y B) with hle | hgt
    · exact hanti.antitoneOn ⟨hz, hle⟩ ⟨hm_lt.le, le_rfl⟩ hle
    · exact hmono.monotoneOn self_mem_Ici hgt.le hgt.le

/-- Uniqueness of `nonconvChi` as the root of `blockNonconvDeriv` strictly above
`inflectionPoint ψ₀ (blockAvg lam B)`. -/
theorem eq_nonconvChi_of_blockNonconvDeriv_eq_zero {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    {B : Block p} {z : ℝ} (hz0 : 0 < z) (hzm : inflectionPoint ψ₀ (blockAvg lam B) < z)
    (hderiv : blockNonconvDeriv ψ₀ lam y B z = 0) : z = nonconvChi ψ₀ lam y B := by
  have hc : (0 : ℝ) < B.finset.card := by exact_mod_cast B.card_pos
  rw [blockNonconvDeriv_eq_card_mul_scalarProxDeriv] at hderiv
  have hs0 := (mul_eq_zero.mp hderiv).resolve_left hc.ne'
  rcases (blockAvg_nonneg B fun i _ ↦ hlam_nn i).eq_or_lt with h0 | hpos
  · simp only [scalarProxDeriv_eq, ← h0, zero_mul, add_zero] at hs0
    simp [nonconvChi_def, ← h0, show blockAvg y B = z by linarith, max_eq_left hz0.le]
  · have hy_eq : blockAvg y B = z + blockAvg lam B * deriv ψ₀ z := by
      rw [scalarProxDeriv_eq] at hs0; linarith
    have hgt : localThreshold ψ₀ (blockAvg lam B) < blockAvg y B :=
      hy_eq ▸ gt_localThreshold_of_gt_inflectionPoint hψ hpos hzm
    simp only [nonconvChi_def, hpos, hgt, ↓reduceIte]
    exact eq_posLocalMin_of_scalarProxDeriv_eq_zero hψ hpos hzm.le hz0 hs0

/-- Classification of local minimizers of `blockNonconvObj` on `[0, ∞)`: any local minimizer is
either `0` (when `0` is a local minimizer) or `nonconvChi ψ₀ lam y B`. -/
theorem isLocalMinOn_blockNonconvObj_iff_eq_zero_or_nonconvChi {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    (B : Block p) (z : ℝ) :
    (z ∈ Set.Ici (0 : ℝ) ∧ IsLocalMinOn (blockNonconvObj ψ₀ lam y B) (Set.Ici 0) z) ↔
      (z = 0 ∧ IsLocalMinOn (blockNonconvObj ψ₀ lam y B) (Set.Ici 0) 0) ∨
        z = nonconvChi ψ₀ lam y B := by
  constructor
  · rintro ⟨hz_nn, hmin⟩
    rcases (mem_Ici.mp hz_nn).eq_or_lt with rfl | hz_pos
    · exact Or.inl ⟨rfl, hmin⟩
    · right
      rcases (blockAvg_nonneg B fun i _ ↦ hlam_nn i).eq_or_lt with h0 | hpos
      · exact eq_nonconvChi_of_blockNonconvDeriv_eq_zero hψ hlam_nn hz_pos
          (by simp [← h0, hz_pos])
          ((hmin.isLocalMin (Ici_mem_nhds hz_pos)).hasDerivAt_eq_zero
            (hasDerivAt_blockNonconvObj hψ lam y B hz_pos))
      · have hmin_s := isLocalMinOn_blockNonconvObj_iff_scalarProxObj.mp hmin
        have hgt : localThreshold ψ₀ (blockAvg lam B) < blockAvg y B := by
          by_contra hle; push Not at hle
          obtain ⟨δ, hδ_pos, hδ⟩ :=
            Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmin_s)
          let u := max (z / 2) (z - δ / 2)
          have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          have hu_lt : u < z := max_lt (by linarith) (by linarith)
          exact not_lt_of_ge (hδ (by
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            linarith [le_max_right (z / 2) (z - δ / 2)]) hu_pos.le)
            (strictMonoOn_scalarProxObj_of_le_localThreshold hψ hpos hle hu_pos.le hz_pos.le hu_lt)
        have hiff := (isLocalMinOn_scalarProxObj_iff hψ hpos).mp ⟨hz_pos.le, hmin_s⟩
        simp only [nonconvChi_def, hpos, hgt, ↓reduceIte]
        rcases hiff with ⟨hle, _⟩ | ⟨_, _, rfl | hr⟩ | ⟨_, _, hr⟩
        · exact absurd hle (not_le_of_gt hgt)
        · exact absurd rfl hz_pos.ne'
        · exact hr
        · exact hr
  · rintro (⟨rfl, h0⟩ | rfl)
    · exact ⟨self_mem_Ici, h0⟩
    · exact ⟨nonconvChi_nonneg hψ lam y B, isLocalMinOn_blockNonconvObj_nonconvChi hψ hlam_nn y B⟩

/-- When `nonconvChi ψ₀ lam y B = 0`, `blockNonconvObj` is strictly increasing on `[0, ∞)` and
`blockNonconvDeriv` is nonnegative on `(0, ∞)`. -/
theorem strictMonoOn_and_deriv_nonneg_of_nonconvChi_eq_zero {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    {B : Block p} (hχ : nonconvChi ψ₀ lam y B = 0) :
    StrictMonoOn (blockNonconvObj ψ₀ lam y B) (Set.Ici 0) ∧
      ∀ z > 0, 0 ≤ blockNonconvDeriv ψ₀ lam y B z := by
  have hmono : StrictMonoOn (blockNonconvObj ψ₀ lam y B) (Set.Ici 0) := by
    simpa only [hχ] using strictMonoOn_blockNonconvObj_Ici_nonconvChi hψ hlam_nn y B
  refine ⟨hmono, fun z hz ↦ ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_blockNonconvObj hψ lam y B hz)).mono_left (nhdsGT_le_nhdsNE z)) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u (hu : z < u)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmono.monotoneOn hz.le (hz.trans hu).le hu.le))
    (sub_pos.mpr hu).le

private lemma blockNonconvDeriv_neg_of_lt_nonconvChi {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    {B : Block p} {z : ℝ} (hz0 : 0 < z) (hzm : inflectionPoint ψ₀ (blockAvg lam B) ≤ z)
    (hlt : z < nonconvChi ψ₀ lam y B) : blockNonconvDeriv ψ₀ lam y B z < 0 := by
  have hχ_pos : 0 < nonconvChi ψ₀ lam y B := hz0.trans hlt
  obtain ⟨hm_lt, hderiv0⟩ :=
    inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn hχ_pos
  have hc : (0 : ℝ) < B.finset.card := by exact_mod_cast B.card_pos
  rw [blockNonconvDeriv_eq_card_mul_scalarProxDeriv] at hderiv0 ⊢
  have hs0 := (mul_eq_zero.mp hderiv0).resolve_left hc.ne'
  refine mul_neg_of_pos_of_neg hc ?_
  rcases (blockAvg_nonneg B fun i _ ↦ hlam_nn i).eq_or_lt with h0 | hpos
  · simp only [scalarProxDeriv_eq, ← h0, zero_mul, add_zero] at hs0 ⊢; linarith
  · rw [← hs0]; exact scalarProxDeriv_strictMonoOn_Ici hψ hpos _ ⟨hzm, hz0⟩ ⟨hm_lt.le, hχ_pos⟩ hlt

private lemma blockNonconvDeriv_pos_of_gt_nonconvChi {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    {B : Block p} {z : ℝ} (hχ_pos : 0 < nonconvChi ψ₀ lam y B)
    (hgt : nonconvChi ψ₀ lam y B < z) : 0 < blockNonconvDeriv ψ₀ lam y B z := by
  obtain ⟨hm_lt, hderiv0⟩ :=
    inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn hχ_pos
  have hc : (0 : ℝ) < B.finset.card := by exact_mod_cast B.card_pos
  rw [blockNonconvDeriv_eq_card_mul_scalarProxDeriv] at hderiv0 ⊢
  have hs0 := (mul_eq_zero.mp hderiv0).resolve_left hc.ne'
  refine mul_pos hc ?_
  rcases (blockAvg_nonneg B fun i _ ↦ hlam_nn i).eq_or_lt with h0 | hpos
  · simp only [scalarProxDeriv_eq, ← h0, zero_mul, add_zero] at hs0 ⊢; linarith
  · rw [← hs0]; exact scalarProxDeriv_strictMonoOn_Ici hψ hpos _ ⟨hm_lt.le, hχ_pos⟩
      ⟨(hm_lt.trans hgt).le, hχ_pos.trans hgt⟩ hgt

/-- Appendix G, `\label{lem:bloc_above_max_subbloc}`: the pooled value `nonconvChi` on a merged
block never exceeds the maximum of the two sub-block pooled values. -/
theorem nonconvChi_merge_le_max {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i) (y : Fin p → ℝ) (B₁ B₂ : Block p)
    (hadj : B₁.hi + 1 = B₂.lo) :
    nonconvChi ψ₀ lam y (B₁.merge B₂ hadj) ≤
      max (nonconvChi ψ₀ lam y B₁) (nonconvChi ψ₀ lam y B₂) := by
  set M := B₁.merge B₂ hadj; by_contra hgt; push Not at hgt
  let m := max (nonconvChi ψ₀ lam y B₁) (nonconvChi ψ₀ lam y B₂)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (isLocalMinOn_blockNonconvObj_nonconvChi hψ hlam_nn y M))
  let u := max m (nonconvChi ψ₀ lam y M - δ / 2)
  have hu_ge : m ≤ u := le_max_left _ _
  have hu_lt : u < nonconvChi ψ₀ lam y M := max_lt hgt (by linarith)
  have hge := hδ (by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right m (nonconvChi ψ₀ lam y M - δ / 2)])
    (((nonconvChi_nonneg hψ lam y B₁).trans (le_max_left _ _)).trans hu_ge)
  have hlt₁ := strictMonoOn_blockNonconvObj_Ici_nonconvChi hψ hlam_nn y B₁
    ((le_max_left _ _).trans hu_ge) ((le_max_left _ _).trans hgt.le) hu_lt
  have hlt₂ := strictMonoOn_blockNonconvObj_Ici_nonconvChi hψ hlam_nn y B₂
    ((le_max_right _ _).trans hu_ge) ((le_max_right _ _).trans hgt.le) hu_lt
  rw [blockNonconvObj_merge ψ₀ lam y B₁ B₂ hadj, blockNonconvObj_merge ψ₀ lam y B₁ B₂ hadj] at hge
  linarith

/-- Strict lower-bracketing when merging a positive block `B₁` with `B₂` of strictly larger
`nonconvChi` value. -/
theorem nonconvChi_lt_merge_of_pos_of_lt {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i)
    {B₁ B₂ : Block p} (hadj : B₁.hi + 1 = B₂.lo) (hpos₁ : 0 < nonconvChi ψ₀ lam y B₁)
    (hlt : nonconvChi ψ₀ lam y B₁ < nonconvChi ψ₀ lam y B₂) :
    nonconvChi ψ₀ lam y B₁ < nonconvChi ψ₀ lam y (B₁.merge B₂ hadj) := by
  set M := B₁.merge B₂ hadj; set r₁ := nonconvChi ψ₀ lam y B₁
  obtain ⟨hm₁_lt, hderiv₁⟩ :=
    inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn hpos₁
  have hlam₂_le : blockAvg lam B₂ ≤ blockAvg lam B₁ := blockAvg_antitone_le hlam_anti (by omega)
  have hlam₂_nn : 0 ≤ blockAvg lam B₂ := blockAvg_nonneg B₂ fun i _ ↦ hlam_nn i
  have hf₂_neg : blockNonconvDeriv ψ₀ lam y B₂ r₁ < 0 :=
    blockNonconvDeriv_neg_of_lt_nonconvChi hψ hlam_nn hpos₁
      ((inflectionPoint_mono_Ici hψ hlam₂_nn (hlam₂_nn.trans hlam₂_le) hlam₂_le).trans hm₁_lt.le)
      hlt
  have hfM_neg : blockNonconvDeriv ψ₀ lam y M r₁ < 0 := by
    rw [blockNonconvDeriv_merge, hderiv₁, zero_add]; exact hf₂_neg
  have hχM_pos : 0 < nonconvChi ψ₀ lam y M := by
    rcases (nonconvChi_nonneg hψ lam y M).eq_or_lt with h0 | hposM
    · linarith [(strictMonoOn_and_deriv_nonneg_of_nonconvChi_eq_zero hψ hlam_nn h0.symm).2 r₁ hpos₁]
    · exact hposM
  by_contra hge; push Not at hge; rcases hge.eq_or_lt with heq | hgt_M
  · obtain ⟨_, hderivM⟩ := inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn hχM_pos
    rw [heq] at hderivM; linarith
  · linarith [blockNonconvDeriv_pos_of_gt_nonconvChi hψ hlam_nn hχM_pos hgt_M]

/-- Appendix G, `\label{lemma:merge}`: merging two adjacent blocks in violated order
`nonconvChi B₁ ≤ nonconvChi B₂` brackets the merged `nonconvChi` value between them. -/
theorem nonconvChi_merge_bracket {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i)
    (B₁ B₂ : Block p) (hadj : B₁.hi + 1 = B₂.lo)
    (hle : nonconvChi ψ₀ lam y B₁ ≤ nonconvChi ψ₀ lam y B₂) :
    nonconvChi ψ₀ lam y B₁ ≤ nonconvChi ψ₀ lam y (B₁.merge B₂ hadj) ∧
      nonconvChi ψ₀ lam y (B₁.merge B₂ hadj) ≤ nonconvChi ψ₀ lam y B₂ := by
  refine ⟨?_, (nonconvChi_merge_le_max hψ hlam_nn y B₁ B₂ hadj).trans (max_eq_right hle).le⟩
  rcases (nonconvChi_nonneg hψ lam y B₁).eq_or_lt with h0 | hpos₁
  · rw [← h0]; exact nonconvChi_nonneg hψ lam y _
  · rcases hle.eq_or_lt with heq | hlt
    · obtain ⟨hm₁_lt, hderiv₁⟩ :=
        inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn hpos₁
      obtain ⟨_, hderiv₂⟩ :=
        inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn (heq ▸ hpos₁)
      have hlam_bds := blockAvg_merge_bounds hlam_anti B₁ B₂ hadj
      have hlamM_nn : 0 ≤ blockAvg lam (B₁.merge B₂ hadj) := blockAvg_nonneg _ fun i _ ↦ hlam_nn i
      have hmM_lt := (inflectionPoint_mono_Ici hψ hlamM_nn (hlamM_nn.trans hlam_bds.2)
        hlam_bds.2).trans_lt hm₁_lt
      refine (eq_nonconvChi_of_blockNonconvDeriv_eq_zero hψ hlam_nn hpos₁ hmM_lt ?_).le
      rw [blockNonconvDeriv_merge, hderiv₁, heq, hderiv₂, add_zero]
    · exact (nonconvChi_lt_merge_of_pos_of_lt hψ hlam_anti hlam_nn hadj hpos₁ hlt).le

/-- If the merged block's `nonconvChi` value equals the left sub-block's value, it is bounded above
by the right sub-block's value. -/
theorem nonconvChi_merge_le_right_of_eq_left {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i)
    (B₁ B₂ : Block p) (hadj : B₁.hi + 1 = B₂.lo)
    (heq : nonconvChi ψ₀ lam y B₁ = nonconvChi ψ₀ lam y (B₁.merge B₂ hadj)) :
    nonconvChi ψ₀ lam y (B₁.merge B₂ hadj) ≤ nonconvChi ψ₀ lam y B₂ := by
  rcases (nonconvChi_nonneg hψ lam y B₁).eq_or_lt with h0 | hpos₁
  · rw [← heq, ← h0]; exact nonconvChi_nonneg hψ lam y B₂
  · obtain ⟨hm₁_lt, hderiv₁⟩ :=
      inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn hpos₁
    obtain ⟨_, hderivM⟩ :=
      inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn (heq ▸ hpos₁)
    rw [← heq, blockNonconvDeriv_merge, hderiv₁, zero_add] at hderivM
    have hlam₂_le : blockAvg lam B₂ ≤ blockAvg lam B₁ := blockAvg_antitone_le hlam_anti (by omega)
    have hlam₂_nn : 0 ≤ blockAvg lam B₂ := blockAvg_nonneg B₂ fun i _ ↦ hlam_nn i
    have hm₂_lt := (inflectionPoint_mono_Ici hψ hlam₂_nn (hlam₂_nn.trans hlam₂_le)
      hlam₂_le).trans_lt hm₁_lt
    rw [← heq]
    exact (eq_nonconvChi_of_blockNonconvDeriv_eq_zero hψ hlam_nn hpos₁ hm₂_lt hderivM).le

/-- Under `IsNonconvexScalarPenalty ψ₀` and nonincreasing nonnegative weights `lam`, `nonconvChi`
satisfies `IsPoolBracketRule`. -/
theorem isPoolBracketRule_nonconvChi {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i) (y : Fin p → ℝ) :
    IsPoolBracketRule (nonconvChi ψ₀ lam y) where
  merge_bracket B₁ B₂ hadj hle := nonconvChi_merge_bracket hψ hlam_anti hlam_nn B₁ B₂ hadj hle
  merge_le_max B₁ B₂ hadj := nonconvChi_merge_le_max hψ hlam_nn y B₁ B₂ hadj
  merge_le_right_of_eq_left B₁ B₂ hadj heq :=
    nonconvChi_merge_le_right_of_eq_left hψ hlam_anti hlam_nn B₁ B₂ hadj heq

end NonconvChiAndPooling

end Papers.arxiv_2506_15315
