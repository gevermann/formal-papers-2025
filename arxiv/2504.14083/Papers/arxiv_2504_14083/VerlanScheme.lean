module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Molesky, Pengning Chao, Alessio Amaolo, and Alejandro W. Rodriguez,
"Inferring Structure via Duality for Photonic Inverse Design", arXiv:2504.14083 (staged source),
https://arxiv.org/abs/2504.14083. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_14083.ScatteringAndSubsetSum
public import Papers.arxiv_2504_14083.SionDuality

import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Proposal Observations and the Verlan Scrape-Contract-Expand Scheme

Formalization of Section `Proposal and Outlook` (Observations `(Oa)`--`(Oc)`) and Subsection
`\S Verlan Scheme` (`arXiv:2504.14083`, *Inferring Structure via Duality for Photonic Inverse
Design*).

## Main declarations

- **Observation `(Oa)` (`withObjS`)**: `Optimization.CompactQCQP.withObjS`,
  `Optimization.CompactQCQP.lagrangian_withObjS_eq_add`,
  `Optimization.CompactQCQP.sionFun_withObjS_eq_add`,
  `Optimization.CompactQCQP.sionSet_withObjS_eq`,
  `Optimization.CompactQCQP.isStronglyDual_withObjS_of_posSemidef`,
  `Optimization.CompactQCQP.exists_objS_isStronglyDual_of_posSemidef`,
  `Optimization.CompactQCQP.isStronglyDual_withObjS_of_mem_feasibleSet_boundary`,
  `Optimization.CompactQCQP.exists_objS_isStronglyDual_of_mem_feasibleSet_boundary`.
- **Observation `(Ob)`**:
  `Optimization.CompactQCQP.dualVal_le_eval_add_kappaQuad_of_isMaxOn_sionFun`,
  `Optimization.CompactQCQP.dualVal_le_primalVal_add_dist`,
  `Optimization.CompactQCQP.frontier_kappaSet_nonempty`,
  `Optimization.CompactQCQP.exists_kappaQuad_eval_le_mul_infDist_frontier`,
  `Optimization.CompactQCQP.violation_bound_infDist_frontier`,
  `Optimization.CompactQCQP.mem_feasibleSet_of_tendsto_kappaQuad_zero`.
- **Observation `(Oc)`**: `Optimization.CompactQCQP.mem_feasibleSet_of_scattering_eq`,
  `Optimization.CompactQCQP.mem_feasibleSet_of_scattering_support_eq`,
  `Optimization.CompactQCQP.scattering_sol_sub_bound`,
  `Optimization.CompactQCQP.continuousOn_scatteringSol`, `Optimization.CompactQCQP.scatteringCon`,
  `Optimization.CompactQCQP.contractQCQP`,
  `Optimization.CompactQCQP.kappaSet_contract_subset_closedBall`,
  `Optimization.CompactQCQP.sionSet_contract_subset_closedBall`,
  `Optimization.CompactQCQP.kappaSet_mul_contract_subset_closedBall`.
- **Verlan protocols**: `Optimization.CompactQCQP.sionFun_eq_eval_of_linear_of_mem_sionSet`,
  `Optimization.CompactQCQP.isMaxOn_obj_of_isMaxOn_sionFun_of_linear`,
  `Optimization.CompactQCQP.mem_frontier_sionSet_of_isMaxOn_obj`,
  `Optimization.CompactQCQP.scrapeObjStep`, `Optimization.CompactQCQP.scrapeConvexStep`,
  `Optimization.CompactQCQP.re_inner_sub_nonneg_of_isMaxOn_sionFun`,
  `Optimization.CompactQCQP.scrape_norm_sq_add_le`, `Optimization.CompactQCQP.scrape_norm_le`,
  `Optimization.CompactQCQP.scrapeTraj`, `Optimization.CompactQCQP.scrapeTraj_monotone_norm`,
  `Optimization.CompactQCQP.scrapeTraj_tendsto_zero_diff`,
  `Optimization.CompactQCQP.verlanBoundary_strongDuality_and_inference`,
  `Optimization.CompactQCQP.verlanWitnessQCQP`,
  `Optimization.CompactQCQP.verlanWitnessQCQP_scrape_and_contract`.

## Source correspondence

- `arXiv:2504.14083` (`verlan.tex`): `(Oa)` (lines 484--487), `(Ob)` (lines 489--492),
  `(Oc)` (lines 494--500), and `\S Verlan Scheme` `(Pa)`--`(Pc)` (lines 515--567).

## Formalization Notes

- **Observation `(Oa)` (lines 485--488)**: False when $\bm{A}_o \not\succeq \bm{0}$ and
  $F_{\mathtt{P}} \cap \partial F_{\bm{\kappa}} = \emptyset$ (`Errata.lean`); proved here for
  $\bm{A}_o \succeq \bm{0}$ and $F_{\mathtt{P}} \cap \{f_{\bm{\kappa}} = 0\} \neq \emptyset$.
- **Observation `(Oc)` (line 496)**: Requires $0 \le c_j$ (printed $c_j \le 0$) and Hermitian
  witness alignment (`errataObsOcQCQP_scattering_not_feasible`).
- **Scrape proof (lines 549--556)**: Line 549 needs $\bm{s}_o \neq \bm{A}_o \bm{x}$; line 550
  uses $f_o$ instead of $\mathcal{S}$ for $\bm{A}_o \neq \bm{0}$; line 555 writes
  $\bm{y}^{(\delta)}$ for $\bm{r}^{(n)} - \bm{r}^{(o)}$. Cancellation of
  `(P.withObjS r).sionFun` yields unconditional scrape monotonicity.
-/

@[expose] public section

namespace Papers.arxiv_2504_14083

open Filter Set Topology
open scoped ComplexOrder _root_.Matrix

noncomputable section

namespace Optimization

namespace CompactQCQP

section Helpers

private lemma exists_pos_smul_kappa_mem_dualCone {J n : Type*} [Fintype J] [Fintype n]
    (P : CompactQCQP J n) : ∃ t : ℝ, 0 < t ∧ t • P.κ ∈ P.dualCone := by
  let f : ℝ → selfAdjoint (Matrix n n ℂ) := fun ε ↦ ⟨ε • P.obj.A + P.kappaQuad.A,
    Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
        P.obj.isHermitian.eq, P.kappaQuad.isHermitian.eq]⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk ((continuous_id.smul continuous_const).add continuous_const) _
  have hopen := IsOpen.preimage hf_cont Matrix.isOpen_setOfPred_posDef_selfAdjoint
  have hf0 : (0 : ℝ) ∈ f ⁻¹' {A : selfAdjoint (Matrix n n ℂ) | (A : Matrix n n ℂ).PosDef} := by
    simpa [f] using P.posDef_kappaMatrix
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hf0)
  let t : ℝ := (δ / 2)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (half_pos hδ_pos)
  refine ⟨t, ht_pos, ⟨fun j ↦ mul_nonneg ht_pos.le (P.κ_nonneg j), ?_⟩⟩
  have hEq : P.obj.A + (P.compositeQuad (t • P.κ)).A = t • (f (δ / 2) : Matrix n n ℂ) := by
    rw [P.compositeQuad_smul, ComplexQuad.A_smul, ← P.kappaQuad_def]
    dsimp only [f, t]
    rw [smul_add, smul_smul, inv_mul_cancel₀ (half_pos hδ_pos).ne', one_smul]
  exact hEq ▸ ((hball (by simp [abs_of_pos hδ_pos, hδ_pos]) :
    (f (δ / 2) : Matrix n n ℂ).PosDef).smul ht_pos).posSemidef

private lemma sphere_posDef_min_bound {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : EuclideanSpace ℂ n,
      m * ‖x‖ ^ 2 ≤ (star x.ofLp ⬝ᵥ A *ᵥ x.ofLp).re := by
  classical
  let q : ComplexQuad n := ⟨0, -A, hA.isHermitian.neg, 0⟩
  have hq_eval (v : EuclideanSpace ℂ n) : q.eval v = (star v.ofLp ⬝ᵥ A *ᵥ v.ofLp).re := by
    simp [q, ComplexQuad.eval_def, Matrix.neg_mulVec, dotProduct_neg]
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℂ n) 1).Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    refine ⟨WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else 0), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp [apply_ite]
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).exists_isMinOn
    hsphere_ne q.continuous_eval.continuousOn
  have hv₀_ne : v₀.ofLp ≠ 0 := fun h ↦ by
    have hv0 : v₀ = 0 := by ext i; exact congrFun h i
    rw [hv0, Metric.mem_sphere, dist_self] at hv₀_mem; linarith
  refine ⟨q.eval v₀, hq_eval v₀ ▸ (RCLike.pos_iff.mp (hA.dotProduct_mulVec_pos hv₀_ne)).1,
    fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hv_ge : q.eval v₀ ≤ q.eval (‖x‖⁻¹ • x) := hv₀_min (by simp [norm_smul, hnorm_pos.ne'])
    have hsm : ‖x‖⁻¹ • x.ofLp = ((‖x‖⁻¹ : ℝ) : ℂ) • x.ofLp := by
      ext i; simp [Complex.real_smul]
    rw [hq_eval, hq_eval, WithLp.ofLp_smul, hsm, star_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul] at hv_ge
    have h1 := mul_le_mul_of_nonneg_right hv_ge (sq_nonneg ‖x‖)
    rw [← hq_eval v₀] at h1
    have h2 : (‖x‖⁻¹ * ‖x‖⁻¹) * (star x.ofLp ⬝ᵥ A *ᵥ x.ofLp).re * ‖x‖ ^ 2 =
        (star x.ofLp ⬝ᵥ A *ᵥ x.ofLp).re := by field_simp [hnorm_pos.ne']
    linarith

private lemma re_inner_apply_le {n : Type*} [Fintype n]
    (T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
    (M : Matrix n n ℂ) (hT : ∀ x, T x = WithLp.toLp 2 (M *ᵥ x.ofLp))
    (u v : EuclideanSpace ℂ n) :
    |(star u.ofLp ⬝ᵥ M *ᵥ v.ofLp).re| ≤ ‖T‖ * ‖u‖ * ‖v‖ := by
  have hinner : star u.ofLp ⬝ᵥ M *ᵥ v.ofLp = inner ℂ u (T v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hT]
  have h1 := (Complex.abs_re_le_norm _).trans (hinner ▸ norm_inner_le_norm u (T v))
  exact (h1.trans (mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg u))).trans_eq (by ring)

private lemma re_star_dotProduct_matrix_bound {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    |(star x.ofLp ⬝ᵥ M *ᵥ x.ofLp).re| ≤
      ‖(let _ := Classical.decEq n; (Matrix.toEuclideanLin M).toContinuousLinearMap)‖ *
        ‖x‖ ^ 2 := by
  classical
  exact (re_inner_apply_le (Matrix.toEuclideanLin M).toContinuousLinearMap M
    (fun _ ↦ rfl) x x).trans_eq (by ring)

private lemma re_star_dotProduct_conj {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) (u v : n → ℂ) :
    (star u ⬝ᵥ M *ᵥ v).re = (star v ⬝ᵥ Mᴴ *ᵥ u).re := by
  have hconj : star (star v ⬝ᵥ Mᴴ *ᵥ u) = star u ⬝ᵥ M *ᵥ v := by
    rw [Matrix.star_dotProduct, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      star_star, Matrix.dotProduct_mulVec]
  rw [← hconj, Complex.star_def, Complex.conj_re]

private lemma re_star_dotProduct_sub_eq_norm {n : Type*} [Fintype n]
    (u v : EuclideanSpace ℂ n) :
    2 * (star u.ofLp ⬝ᵥ v.ofLp).re = ‖u + v‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, WithLp.ofLp_add, Pi.add_apply, Pi.star_apply, Complex.re_sum,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma re_star_smul_dotProduct {n : Type*} [Fintype n]
    (γ : ℝ) (u v : EuclideanSpace ℂ n) :
    (star (γ • u).ofLp ⬝ᵥ v.ofLp).re = γ * (star u.ofLp ⬝ᵥ v.ofLp).re := by
  rw [WithLp.ofLp_smul, show γ • u.ofLp = (γ : ℂ) • u.ofLp by ext i; simp [Complex.real_smul],
    star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul,
    Complex.re_ofReal_mul]

private lemma mem_kappaSet_and_eval_eq_zero_of_mem_frontier {J n : Type*} [Fintype J] [Fintype n]
    (P : CompactQCQP J n) {x : EuclideanSpace ℂ n} (hx : x ∈ frontier P.kappaSet) :
    x ∈ P.kappaSet ∧ P.kappaQuad.eval x = 0 := by
  have hx_mem : x ∈ P.kappaSet := by
    have hc := hx.1; rwa [P.isClosed_kappaSet.closure_eq] at hc
  refine ⟨hx_mem, ?_⟩
  have hk_nonneg : 0 ≤ P.kappaQuad.eval x := hx_mem
  by_contra hne
  exact hx.2 (interior_maximal (fun _ hy ↦ le_of_lt hy)
    (isOpen_Ioi.preimage P.kappaQuad.continuous_eval) (lt_of_le_of_ne hk_nonneg (Ne.symm hne)))

end Helpers
/-! ### 1. Objective Modification `withObjS` and Observation `(Oa)` -/
section ObjectiveModification
variable {J n : Type*} [Fintype J] [Fintype n]

/-- Replace `P.obj.s` with `r` while preserving `obj.A`, `obj.c`, `con`, and `κ`. -/
def withObjS (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) : CompactQCQP J n where
  obj := ⟨r, P.obj.A, P.obj.isHermitian, P.obj.c⟩
  con := P.con
  κ := P.κ
  κ_nonneg := P.κ_nonneg
  feasible_nonempty := P.feasible_nonempty
  compact_kappa := P.compact_kappa

lemma withObjS_def (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) :
    P.withObjS r = ⟨⟨r, P.obj.A, P.obj.isHermitian, P.obj.c⟩, P.con, P.κ, P.κ_nonneg,
      P.feasible_nonempty, P.compact_kappa⟩ := rfl

@[simp, grind =] lemma obj_withObjS (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) :
    (P.withObjS r).obj = ⟨r, P.obj.A, P.obj.isHermitian, P.obj.c⟩ := rfl
@[simp, grind =] lemma con_withObjS (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) :
    (P.withObjS r).con = P.con := rfl
@[simp, grind =] lemma κ_withObjS (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) :
    (P.withObjS r).κ = P.κ := rfl
@[simp] lemma feasibleSet_withObjS (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) :
    (P.withObjS r).feasibleSet = P.feasibleSet := by ext x; simp [feasibleSet_def]
@[simp] lemma convexHullFeasible_withObjS (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) :
    (P.withObjS r).convexHullFeasible = P.convexHullFeasible := by
  rw [convexHullFeasible_def, convexHullFeasible_def, feasibleSet_withObjS]
@[simp] lemma compositeQuad_withObjS (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) (φ : J → ℝ) :
    (P.withObjS r).compositeQuad φ = P.compositeQuad φ := by simp [compositeQuad_def]
@[simp] lemma kappaQuad_withObjS (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) :
    (P.withObjS r).kappaQuad = P.kappaQuad := by simp [kappaQuad_def]
@[simp] lemma kappaSet_withObjS (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) :
    (P.withObjS r).kappaSet = P.kappaSet := by simp [kappaSet_def]
@[simp] lemma dualCone_withObjS (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) :
    (P.withObjS r).dualCone = P.dualCone := by ext φ; simp [dualCone_def]
@[simp] lemma strictDualCone_withObjS (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) :
    (P.withObjS r).strictDualCone = P.strictDualCone := by ext φ; simp [strictDualCone_def]
@[simp] lemma recessionCone_withObjS (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) :
    (P.withObjS r).recessionCone = P.recessionCone := by ext φ; simp [recessionCone_def]

/-- Exact shift formula for the Lagrangian under `withObjS`. -/
theorem lagrangian_withObjS_eq_add (P : CompactQCQP J n) (r : EuclideanSpace ℂ n)
    (φ : J → ℝ) (x : EuclideanSpace ℂ n) :
    (P.withObjS r).lagrangian φ x =
      P.lagrangian φ x + 2 * (star (r - P.obj.s).ofLp ⬝ᵥ x.ofLp).re := by
  rw [lagrangian_def, lagrangian_def, ComplexQuad.eval_def, ComplexQuad.eval_def, obj_withObjS,
    con_withObjS, WithLp.ofLp_sub, star_sub, sub_dotProduct, Complex.sub_re]
  ring

/-- Exact decomposition of `(P.withObjS r).lagrangian` into `(P.withObjS 0).lagrangian` plus
`2 * Re[r† x]`. -/
theorem lagrangian_withObjS_eq_add_zero (P : CompactQCQP J n) (r : EuclideanSpace ℂ n)
    (φ : J → ℝ) (x : EuclideanSpace ℂ n) :
    (P.withObjS r).lagrangian φ x =
      (P.withObjS 0).lagrangian φ x + 2 * (star r.ofLp ⬝ᵥ x.ofLp).re := by
  rw [lagrangian_def, lagrangian_def, ComplexQuad.eval_def, ComplexQuad.eval_def]
  simp [obj_withObjS]; ring

private lemma ereal_iInf_add_real {α : Type*} (s : Set α) (f : α → ℝ) (a : ℝ) :
    (⨅ φ ∈ s, ((f φ + a : ℝ) : EReal)) = (a : EReal) + ⨅ φ ∈ s, (f φ : EReal) := by
  refine le_antisymm ?_ ?_
  · have hsub : (⨅ φ ∈ s, ((f φ + a : ℝ) : EReal)) - (a : EReal) ≤ ⨅ φ ∈ s, (f φ : EReal) := by
      refine le_iInf₂ fun φ hφ ↦ ?_
      rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a)) (Or.inl (EReal.coe_ne_top a)),
        ← EReal.coe_add]
      exact iInf₂_le (f := fun x _ ↦ ((f x + a : ℝ) : EReal)) φ hφ
    rwa [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a)) (Or.inl (EReal.coe_ne_top a)),
      add_comm] at hsub
  · refine le_iInf₂ fun φ hφ ↦ ?_
    rw [EReal.coe_add, add_comm (f φ : EReal)]
    exact add_le_add le_rfl (iInf₂_le (f := fun x _ ↦ (f x : EReal)) φ hφ)

/-- Exact shift formula for the Sion function under `withObjS`. -/
theorem sionFun_withObjS_eq_add (P : CompactQCQP J n) (r : EuclideanSpace ℂ n)
    (x : EuclideanSpace ℂ n) :
    (P.withObjS r).sionFun x =
      ((2 * (star (r - P.obj.s).ofLp ⬝ᵥ x.ofLp).re : ℝ) : EReal) + P.sionFun x := by
  rw [sionFun_def, sionFun_def, dualCone_withObjS]
  simp_rw [P.lagrangian_withObjS_eq_add r]
  exact ereal_iInf_add_real P.dualCone (fun φ ↦ P.lagrangian φ x)
    (2 * (star (r - P.obj.s).ofLp ⬝ᵥ x.ofLp).re)

/-- Exact decomposition of `(P.withObjS r).sionFun` relative to `P.withObjS 0`. -/
theorem sionFun_withObjS_eq_add_zero (P : CompactQCQP J n) (r : EuclideanSpace ℂ n)
    (x : EuclideanSpace ℂ n) :
    (P.withObjS r).sionFun x =
      ((2 * (star r.ofLp ⬝ᵥ x.ofLp).re : ℝ) : EReal) + (P.withObjS 0).sionFun x := by
  rw [sionFun_def, sionFun_def, dualCone_withObjS, dualCone_withObjS]
  simp_rw [P.lagrangian_withObjS_eq_add_zero r]
  exact ereal_iInf_add_real P.dualCone (fun φ ↦ (P.withObjS 0).lagrangian φ x)
    (2 * (star r.ofLp ⬝ᵥ x.ofLp).re)

/-- Invariance of the Sion set under linear objective perturbations: changing `obj.s` leaves
`P.sionSet` unchanged. -/
@[simp]
theorem sionSet_withObjS_eq (P : CompactQCQP J n) (r : EuclideanSpace ℂ n) :
    (P.withObjS r).sionSet = P.sionSet := by
  have hadd_bot : ∀ (c : ℝ) (z : EReal), (c : EReal) + z = ⊥ ↔ z = ⊥ := fun c z ↦ by
    cases z using EReal.rec with
    | bot => simp
    | coe b => rw [← EReal.coe_add]; exact iff_of_false (EReal.coe_ne_bot _) (EReal.coe_ne_bot _)
    | top => simp
  ext x; rw [mem_sionSet_iff, mem_sionSet_iff, kappaSet_withObjS, sionFun_withObjS_eq_add]
  exact and_congr_right fun _ ↦ not_congr (hadd_bot _ _)

private lemma isStronglyDual_of_isMaxOn_univ_lagrangian
    (P : CompactQCQP J n) {φ : J → ℝ} (hφ : φ ∈ P.dualCone) {x₀ : EuclideanSpace ℂ n}
    (hx₀ : x₀ ∈ P.feasibleSet) (hmax : IsMaxOn (P.lagrangian φ) Set.univ x₀)
    (hlag : P.lagrangian φ x₀ = P.obj.eval x₀) : P.IsStronglyDual := by
  have hdual_le : P.dualVal ≤ P.primalVal := by
    have h1 : P.dualVal ≤ (P.dualFun φ : EReal) := by rw [dualVal_def]; exact iInf₂_le φ hφ
    have h2 : P.dualFun φ ≤ P.lagrangian φ x₀ := by
      rw [dualFun_def]; refine csSup_le (P.kappaSet_nonempty.image _) ?_
      rintro _ ⟨y, _, rfl⟩; exact hmax (Set.mem_univ y)
    have h4 : (P.obj.eval x₀ : EReal) ≤ P.primalVal := by
      rw [primalVal_def]; exact le_iSup₂_of_le x₀ hx₀ le_rfl
    exact h1.trans ((EReal.coe_le_coe_iff.mpr h2).trans (hlag ▸ h4))
  rw [isStronglyDual_iff]; exact le_antisymm hdual_le P.primalVal_le_dualVal

/-- Strong duality via linear objective shift (positive semidefinite objective case): if
`P.obj.A.PosSemidef` and `x₀ ∈ P.feasibleSet`, setting `r = WithLp.toLp 2 (P.obj.A *ᵥ x₀.ofLp)`
makes `P.withObjS r` strongly dual. -/
theorem isStronglyDual_withObjS_of_posSemidef (P : CompactQCQP J n) (hA : P.obj.A.PosSemidef)
    {x₀ : EuclideanSpace ℂ n} (hx₀ : x₀ ∈ P.feasibleSet) :
    (P.withObjS (WithLp.toLp 2 (P.obj.A *ᵥ x₀.ofLp))).IsStronglyDual := by
  let r : EuclideanSpace ℂ n := WithLp.toLp 2 (P.obj.A *ᵥ x₀.ofLp)
  let P' := P.withObjS r
  have h0_mem : (0 : J → ℝ) ∈ P'.dualCone :=
    ⟨fun _ ↦ le_rfl, by simpa [P', compositeQuad_zero, ComplexQuad.A_zero] using hA⟩
  exact P'.isStronglyDual_of_isMaxOn_univ_lagrangian h0_mem ((P.feasibleSet_withObjS r).symm ▸ hx₀)
    ((P'.isMaxOn_univ_lagrangian_iff h0_mem x₀).mpr (by simp [P', r])) (by simp [lagrangian_def])

/-- Existence form of `isStronglyDual_withObjS_of_posSemidef`. -/
theorem exists_objS_isStronglyDual_of_posSemidef (P : CompactQCQP J n)
    (hA : P.obj.A.PosSemidef) :
    ∃ r : EuclideanSpace ℂ n, (P.withObjS r).IsStronglyDual :=
  let ⟨x₀, hx₀⟩ := P.feasibleSet_nonempty
  ⟨WithLp.toLp 2 (P.obj.A *ᵥ x₀.ofLp), P.isStronglyDual_withObjS_of_posSemidef hA hx₀⟩

/-- When `P.obj.IsLinear` (`P.obj.A = 0`), setting `r = 0` yields strong duality. -/
theorem isStronglyDual_withObjS_zero_of_isLinear (P : CompactQCQP J n)
    (hlin : P.obj.IsLinear) :
    (P.withObjS 0).IsStronglyDual := by
  obtain ⟨x₀, hx₀⟩ := P.feasibleSet_nonempty
  have hA : P.obj.A = 0 := (ComplexQuad.isLinear_iff P.obj).mp hlin
  have hr0 : WithLp.toLp 2 (P.obj.A *ᵥ x₀.ofLp) = 0 := by simp [hA]
  simpa only [hr0] using P.isStronglyDual_withObjS_of_posSemidef
    (hA ▸ Matrix.PosSemidef.zero) hx₀

/-- Strong duality via linear objective shift (boundary-feasible case for arbitrary `obj.A`): if
`x₀ ∈ P.feasibleSet` satisfies `P.kappaQuad.eval x₀ = 0` and `0 ≤ t` satisfies
`(P.obj.A + t • P.kappaQuad.A).PosSemidef`, then setting
`r = WithLp.toLp 2 ((P.obj.A + t • P.kappaQuad.A) *ᵥ x₀.ofLp) - t • P.kappaQuad.s` makes
`P.withObjS r` strongly dual. -/
theorem isStronglyDual_withObjS_of_mem_feasibleSet_boundary (P : CompactQCQP J n)
    {x₀ : EuclideanSpace ℂ n} (hx₀ : x₀ ∈ P.feasibleSet) (hx₀_zero : P.kappaQuad.eval x₀ = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht_psd : (P.obj.A + t • P.kappaQuad.A).PosSemidef) :
    let r : EuclideanSpace ℂ n :=
      WithLp.toLp 2 ((P.obj.A + t • P.kappaQuad.A) *ᵥ x₀.ofLp) - t • P.kappaQuad.s
    (P.withObjS r).IsStronglyDual := by
  intro r; let P' := P.withObjS r
  have htk_mem : t • P'.κ ∈ P'.dualCone := ⟨fun j ↦ mul_nonneg ht (P'.κ_nonneg j), by
    rw [κ_withObjS, compositeQuad_withObjS, compositeQuad_smul, ComplexQuad.A_smul,
      ← kappaQuad_def]
    exact ht_psd⟩
  have hstat : (P'.obj.A + (P'.compositeQuad (t • P'.κ)).A) *ᵥ x₀.ofLp =
      (P'.obj.s + (P'.compositeQuad (t • P'.κ)).s).ofLp := by
    rw [κ_withObjS, compositeQuad_withObjS, compositeQuad_smul, ComplexQuad.A_smul,
      ComplexQuad.s_smul, ← kappaQuad_def]
    simp only [P', obj_withObjS, r, WithLp.ofLp_toLp, sub_add_cancel]
  refine P'.isStronglyDual_of_isMaxOn_univ_lagrangian htk_mem
    ((P.feasibleSet_withObjS r).symm ▸ hx₀) ((P'.isMaxOn_univ_lagrangian_iff htk_mem x₀).mpr hstat)
    ?_
  rw [P'.lagrangian_eq_eval]; dsimp only [P']
  rw [P.compositeQuad_withObjS, κ_withObjS, P.compositeQuad_smul, ComplexQuad.eval_add,
    ComplexQuad.eval_smul, ← kappaQuad_def, hx₀_zero, mul_zero, add_zero]

/-- Existence form of `isStronglyDual_withObjS_of_mem_feasibleSet_boundary`. -/
theorem exists_objS_isStronglyDual_of_mem_feasibleSet_boundary (P : CompactQCQP J n)
    (hb : ∃ x₀ ∈ P.feasibleSet, P.kappaQuad.eval x₀ = 0) :
    ∃ r : EuclideanSpace ℂ n, (P.withObjS r).IsStronglyDual := by
  obtain ⟨x₀, hx₀, hx₀_zero⟩ := hb
  obtain ⟨t, ht_pos, ht_mem⟩ := P.exists_pos_smul_kappa_mem_dualCone
  have hpsd : (P.obj.A + t • P.kappaQuad.A).PosSemidef := by
    simpa [P.compositeQuad_smul, ComplexQuad.A_smul, P.kappaQuad_def] using ht_mem.2
  exact ⟨_, P.isStronglyDual_withObjS_of_mem_feasibleSet_boundary hx₀ hx₀_zero ht_pos.le hpsd⟩

end ObjectiveModification

/-! ### 2. Observation `(Ob)` — Boundary Proximity, Violation Decay, and Gap Bounds -/

section BoundaryProximity

variable {J n : Type*} [Fintype J] [Fintype n]

/-- **Duality-gap upper bound at any Sion maximizer**: if `t • P.κ ∈ P.dualCone` and
`xStar ∈ P.kappaSet` maximizes `P.sionFun` on `P.kappaSet`, then
`P.dualVal ≤ ((P.obj.eval xStar + t * P.kappaQuad.eval xStar : ℝ) : EReal)`. -/
theorem dualVal_le_eval_add_kappaQuad_of_isMaxOn_sionFun (P : CompactQCQP J n)
    {t : ℝ} (ht_mem : t • P.κ ∈ P.dualCone) {xStar : EuclideanSpace ℂ n}
    (hx_mem : xStar ∈ P.kappaSet) (hx_max : IsMaxOn P.sionFun P.kappaSet xStar) :
    P.dualVal ≤ ((P.obj.eval xStar + t * P.kappaQuad.eval xStar : ℝ) : EReal) := by
  have hsion_eq : P.sionFun xStar = P.sionVal := by
    rw [P.sionVal_def]
    exact le_antisymm (le_iSup₂_of_le xStar hx_mem le_rfl) (iSup₂_le fun x hx ↦ hx_max hx)
  calc P.dualVal
      = P.sionFun xStar := P.sionVal_eq_dualVal.symm.trans hsion_eq.symm
    _ ≤ (P.lagrangian (t • P.κ) xStar : EReal) := by
        rw [P.sionFun_def]; exact iInf₂_le (t • P.κ) ht_mem
    _ = ((P.obj.eval xStar + t * P.kappaQuad.eval xStar : ℝ) : EReal) := by
        rw [P.lagrangian_eq_eval, P.compositeQuad_smul, ComplexQuad.eval_add,
          ComplexQuad.eval_smul, ← P.kappaQuad_def]

/-- Unconditional existence of `t > 0` certifying
`P.dualVal ≤ ((P.obj.eval xStar + t * P.kappaQuad.eval xStar : ℝ) : EReal)`. -/
theorem exists_dualVal_le_eval_add_kappaQuad (P : CompactQCQP J n) :
    ∃ t : ℝ, 0 < t ∧ t • P.κ ∈ P.dualCone ∧
      ∀ ⦃xStar : EuclideanSpace ℂ n⦄, xStar ∈ P.kappaSet → IsMaxOn P.sionFun P.kappaSet xStar →
        P.dualVal ≤ ((P.obj.eval xStar + t * P.kappaQuad.eval xStar : ℝ) : EReal) :=
  let ⟨t, ht_pos, hmem⟩ := P.exists_pos_smul_kappa_mem_dualCone
  ⟨t, ht_pos, hmem, fun _ hx_mem hx_max ↦
    P.dualVal_le_eval_add_kappaQuad_of_isMaxOn_sionFun hmem hx_mem hx_max⟩

private lemma exists_lipschitz_eval_on_closedBall (q : ComplexQuad n) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℂ n) R,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℂ n) R, |q.eval x - q.eval y| ≤ L * ‖x - y‖ := by
  classical
  let T := (Matrix.toEuclideanLin q.A).toContinuousLinearMap
  have hT (v : EuclideanSpace ℂ n) : T v = WithLp.toLp 2 (q.A *ᵥ v.ofLp) := rfl
  refine ⟨2 * ‖q.s‖ + 2 * max R 0 * ‖T‖, by positivity, fun x hx y hy ↦ ?_⟩
  have hxR : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hx).trans (le_max_left R 0)
  have hyR : ‖y‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hy).trans (le_max_left R 0)
  have hdiff : q.eval x - q.eval y =
      2 * (star q.s.ofLp ⬝ᵥ (x - y).ofLp).re -
        ((star (x - y).ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re +
          (star y.ofLp ⬝ᵥ q.A *ᵥ (x - y).ofLp).re) := by
    rw [ComplexQuad.eval_def, ComplexQuad.eval_def, WithLp.ofLp_sub, dotProduct_sub, star_sub,
      sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, Complex.sub_re, Complex.sub_re,
      Complex.sub_re]; ring
  have hinner_s : star q.s.ofLp ⬝ᵥ (x - y).ofLp = inner ℂ q.s (x - y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hlin : |2 * (star q.s.ofLp ⬝ᵥ (x - y).ofLp).re| ≤ 2 * ‖q.s‖ * ‖x - y‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (hinner_s ▸ norm_inner_le_norm q.s (x - y))) (by norm_num)
  have hq1 : |(star (x - y).ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re| ≤ max R 0 * ‖T‖ * ‖x - y‖ :=
    ((re_inner_apply_le T q.A hT (x - y) x).trans
      (mul_le_mul_of_nonneg_left hxR (by positivity))).trans_eq (by ring)
  have hq2 : |(star y.ofLp ⬝ᵥ q.A *ᵥ (x - y).ofLp).re| ≤ max R 0 * ‖T‖ * ‖x - y‖ :=
    ((re_inner_apply_le T q.A hT y (x - y)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyR (norm_nonneg T))
        (norm_nonneg _))).trans_eq (by ring)
  have habs1 := abs_sub (2 * (star q.s.ofLp ⬝ᵥ (x - y).ofLp).re)
    ((star (x - y).ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re + (star y.ofLp ⬝ᵥ q.A *ᵥ (x - y).ofLp).re)
  have habs2 := abs_add_le (star (x - y).ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re
    (star y.ofLp ⬝ᵥ q.A *ᵥ (x - y).ofLp).re
  rw [hdiff, add_mul, mul_assoc 2 (max R 0) ‖T‖, mul_assoc 2 (max R 0 * ‖T‖) ‖x - y‖]; linarith

/-- On `P.kappaSet`, any `ComplexQuad n` is Lipschitz. -/
theorem exists_lipschitz_eval_kappaSet (P : CompactQCQP J n) (q : ComplexQuad n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ P.kappaSet, ∀ y ∈ P.kappaSet, |q.eval x - q.eval y| ≤ L * ‖x - y‖ := by
  obtain ⟨R, hR⟩ := P.isCompact_kappaSet.isBounded.subset_closedBall (0 : EuclideanSpace ℂ n)
  obtain ⟨L, hL_nonneg, hLip⟩ := exists_lipschitz_eval_on_closedBall q R
  exact ⟨L, hL_nonneg, fun x hx y hy ↦ hLip x (hR hx) y (hR hy)⟩

/-- Duality-gap bound via distance to a feasible point: for any `xStar ∈ P.kappaSet` maximizing
`P.sionFun` on `P.kappaSet` and `x_f ∈ P.feasibleSet`, there exist `t > 0` and `L ≥ 0` bounding
`P.dualVal - P.primalVal` by `L * ‖xStar - x_f‖ + t * P.kappaQuad.eval xStar`. -/
theorem dualVal_le_primalVal_add_dist (P : CompactQCQP J n) :
    ∃ t L : ℝ, 0 < t ∧ 0 ≤ L ∧
      ∀ ⦃xStar x_f : EuclideanSpace ℂ n⦄,
        xStar ∈ P.kappaSet → IsMaxOn P.sionFun P.kappaSet xStar → x_f ∈ P.feasibleSet →
        P.dualVal ≤ P.primalVal +
          ((L * ‖xStar - x_f‖ + t * P.kappaQuad.eval xStar : ℝ) : EReal) := by
  obtain ⟨t, ht_pos, _, hbound⟩ := P.exists_dualVal_le_eval_add_kappaQuad
  obtain ⟨L, hL_nonneg, hLip⟩ := P.exists_lipschitz_eval_kappaSet P.obj
  refine ⟨t, L, ht_pos, hL_nonneg, fun xStar x_f hxStar hx_max hxf ↦ ?_⟩
  have h1 := hbound hxStar hx_max
  have hdiff : P.obj.eval xStar ≤ P.obj.eval x_f + L * ‖xStar - x_f‖ := by
    have hle := (le_abs_self (P.obj.eval xStar - P.obj.eval x_f)).trans
      (hLip xStar hxStar x_f (P.feasibleSet_subset_kappaSet hxf))
    linarith
  have hprimal : (P.obj.eval x_f : EReal) ≤ P.primalVal := by
    rw [P.primalVal_def]; exact le_iSup₂_of_le x_f hxf le_rfl
  calc P.dualVal
      ≤ ((P.obj.eval xStar + t * P.kappaQuad.eval xStar : ℝ) : EReal) := h1
    _ ≤ ((P.obj.eval x_f + (L * ‖xStar - x_f‖ + t * P.kappaQuad.eval xStar) : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (by linarith)
    _ = (P.obj.eval x_f : EReal) +
          ((L * ‖xStar - x_f‖ + t * P.kappaQuad.eval xStar : ℝ) : EReal) := EReal.coe_add _ _
    _ ≤ P.primalVal + ((L * ‖xStar - x_f‖ + t * P.kappaQuad.eval xStar : ℝ) : EReal) :=
        add_le_add_left hprimal _

/-- Whenever `n` is nonempty, `frontier P.kappaSet` is nonempty. -/
theorem frontier_kappaSet_nonempty [Nonempty n] (P : CompactQCQP J n) :
    (frontier P.kappaSet).Nonempty := by
  classical
  by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have huniv : P.kappaSet = Set.univ :=
    (isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr h_empty)).resolve_left
      P.kappaSet_nonempty.ne_empty
  have : Nontrivial (EuclideanSpace ℂ n) := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    refine ⟨⟨0, WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else 0), fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : EuclideanSpace ℂ n ↦ v.ofLp i₀) h; simp at h0
  exact not_compactSpace_iff.mpr (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℂ n))
    ⟨huniv ▸ P.isCompact_kappaSet⟩

/-- When `n` is nonempty, `P.kappaQuad.eval x` on `P.kappaSet` is linearly bounded by the
distance from `x` to `frontier P.kappaSet`. -/
theorem exists_kappaQuad_eval_le_mul_infDist_frontier [Nonempty n] (P : CompactQCQP J n) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ P.kappaSet, P.kappaQuad.eval x ≤ L * Metric.infDist x (frontier P.kappaSet) := by
  obtain ⟨L, hL_nonneg, hLip⟩ := P.exists_lipschitz_eval_kappaSet P.kappaQuad
  refine ⟨L, hL_nonneg, fun x hx ↦ ?_⟩
  have hy_sub : ∀ y ∈ frontier P.kappaSet, P.kappaQuad.eval x ≤ L * dist x y := fun y hy ↦ by
    obtain ⟨hy_mem, hy_zero⟩ := mem_kappaSet_and_eval_eq_zero_of_mem_frontier P hy
    have h1 := (le_abs_self (P.kappaQuad.eval x - P.kappaQuad.eval y)).trans (hLip x hx y hy_mem)
    rw [hy_zero, sub_zero] at h1; rwa [dist_eq_norm]
  have hfront_ne := P.frontier_kappaSet_nonempty
  by_cases hL0 : L = 0
  · subst hL0; obtain ⟨y₀, hy₀⟩ := hfront_ne; simpa using hy_sub y₀ hy₀
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    have hle_div : P.kappaQuad.eval x / L ≤ Metric.infDist x (frontier P.kappaSet) :=
      (Metric.le_infDist hfront_ne).mpr fun y hy ↦
        (div_le_iff₀ hL_pos).mpr (by simpa [mul_comm] using hy_sub y hy)
    exact ((div_le_iff₀ hL_pos).mp hle_div).trans_eq (mul_comm _ _)

/-- Boundary-distance violation bound: every constraint violation at `xStar ∈ P.sionSet` shrinks
linearly in `Metric.infDist xStar (frontier P.kappaSet)`. -/
theorem violation_bound_infDist_frontier [DecidableEq n] [Nonempty n] (P : CompactQCQP J n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ⦃xStar : EuclideanSpace ℂ n⦄, xStar ∈ P.sionSet →
      ∀ (j : J) {r : ℝ}, (P.con j).eval xStar = -r →
        r ≤ (|⨅ i : n, (P.con j).isHermitian.eigenvalues i| /
              (⨅ i : n, P.posDef_kappaMatrix.isHermitian.eigenvalues i)) *
            (L * Metric.infDist xStar (frontier P.kappaSet)) := by
  obtain ⟨L, hL_nonneg, hdist⟩ := P.exists_kappaQuad_eval_le_mul_infDist_frontier
  refine ⟨L, hL_nonneg, fun xStar hxStar j r hr_eq ↦ ?_⟩
  have hviol := P.violation_bound_eigenvalues_of_mem_sionSet hxStar j P.κ_nonneg
    P.posDef_kappaMatrix hr_eq (rfl : P.kappaQuad.eval xStar = P.kappaQuad.eval xStar)
  have hcoeff_nonneg : 0 ≤ |⨅ i : n, (P.con j).isHermitian.eigenvalues i| /
      (⨅ i : n, P.posDef_kappaMatrix.isHermitian.eigenvalues i) := by
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min P.posDef_kappaMatrix.isHermitian.eigenvalues
    exact div_nonneg (abs_nonneg _)
      (lt_of_lt_of_le (P.posDef_kappaMatrix.eigenvalues_pos i₀) (le_ciInf fun i ↦ hi₀ i)).le
  exact hviol.trans (mul_le_mul_of_nonneg_left (hdist xStar hxStar.1) hcoeff_nonneg)

/-- **Asymptotic feasibility near `∂F_κ`**: any convergent sequence `x : ℕ → EuclideanSpace ℂ n`
inside `P.sionSet` along which `P.kappaQuad.eval (x k) → 0` has its limit in `P.feasibleSet`. -/
theorem mem_feasibleSet_of_tendsto_kappaQuad_zero (P : CompactQCQP J n)
    {x : ℕ → EuclideanSpace ℂ n} {xLim : EuclideanSpace ℂ n}
    (hx_sion : ∀ k, x k ∈ P.sionSet) (hx_tend : Tendsto x atTop (𝓝 xLim))
    (hk_zero : Tendsto (fun k ↦ P.kappaQuad.eval (x k)) atTop (𝓝 0)) :
    xLim ∈ P.feasibleSet := by
  classical
  by_cases hn : IsEmpty n
  · have : Subsingleton (EuclideanSpace ℂ n) := ⟨fun a b ↦ by ext i; exact hn.elim i⟩
    obtain ⟨x₀, hx₀⟩ := P.feasibleSet_nonempty; rwa [Subsingleton.elim xLim x₀]
  · rw [not_isEmpty_iff] at hn; rw [P.mem_feasibleSet_iff]; intro j
    obtain ⟨m, hm_pos, hm⟩ := sphere_posDef_min_bound P.posDef_kappaMatrix
    obtain ⟨M_j, hM_j⟩ :
        ∃ μ : ℝ, ∀ v : EuclideanSpace ℂ n,
          μ * ‖v‖ ^ 2 ≤ (star v.ofLp ⬝ᵥ (P.con j).A *ᵥ v.ofLp).re := by
      refine ⟨-‖(Matrix.toEuclideanLin (P.con j).A).toContinuousLinearMap‖, fun v ↦ ?_⟩
      linarith [(neg_abs_le _).trans' (neg_le_neg (re_star_dotProduct_matrix_bound (P.con j).A v))]
    have hbound : ∀ k, -(P.con j).eval (x k) ≤ (|M_j| / m) * P.kappaQuad.eval (x k) := fun k ↦
      P.violation_bound_of_mem_sionSet (hx_sion k) j P.κ_nonneg
        (hr_eq := show (P.con j).eval (x k) = -(-(P.con j).eval (x k)) by ring)
        (hs_eq := rfl) hm_pos hm hM_j
    have hlim_neg : Tendsto (fun k ↦ -(P.con j).eval (x k)) atTop (𝓝 (-(P.con j).eval xLim)) :=
      ((P.con j).continuous_eval.neg.continuousAt.tendsto).comp hx_tend
    have hlim_rhs : Tendsto (fun k ↦ (|M_j| / m) * P.kappaQuad.eval (x k)) atTop
        (𝓝 ((|M_j| / m) * 0)) := tendsto_const_nhds.mul hk_zero
    rw [mul_zero] at hlim_rhs
    linarith [le_of_tendsto_of_tendsto hlim_neg hlim_rhs (Eventually.of_forall hbound)]

end BoundaryProximity

/-! ### 3. Observation `(Oc)` — Scattering Feasibility, Continuity, and Contraction -/

section ScatteringConDef

variable {J n : Type*} [Fintype n]

/-- Family of scattering constraints parameterized by `U`, witnesses `Q`, and offsets `c`. -/
def scatteringCon (s : EuclideanSpace ℂ n) (U : Matrix n n ℂ)
    (Q : J → Matrix n n ℂ) (c : J → ℝ) (j : J) : ComplexQuad n :=
  ComplexQuad.ofScattering s (Q j) U (c j)

lemma scatteringCon_def (s : EuclideanSpace ℂ n) (U : Matrix n n ℂ)
    (Q : J → Matrix n n ℂ) (c : J → ℝ) (j : J) :
    scatteringCon s U Q c j = ComplexQuad.ofScattering s (Q j) U (c j) := rfl

@[simp, grind =]
lemma scatteringCon_apply (s : EuclideanSpace ℂ n) (U : Matrix n n ℂ)
    (Q : J → Matrix n n ℂ) (c : J → ℝ) (j : J) :
    scatteringCon s U Q c j = ComplexQuad.ofScattering s (Q j) U (c j) := rfl

end ScatteringConDef

section ScatteringContraction

variable {J n : Type*} [Fintype J] [Fintype n]

/-- Feasibility of global scattering solutions: if every constraint `j` is either linear and
satisfied at `x`, or `ComplexQuad.ofScattering s Q_j (X_full_inv - G₀) c_j` with `Q_j.IsHermitian`
and `0 ≤ c_j`, then `(X_full_inv - G₀) *ᵥ x = s` implies `x ∈ P.feasibleSet`. -/
theorem mem_feasibleSet_of_scattering_eq (P : CompactQCQP J n) (s : EuclideanSpace ℂ n)
    (X_full_inv G₀ : Matrix n n ℂ) (x : EuclideanSpace ℂ n)
    (hCon : ∀ j,
      ((P.con j).IsLinear ∧ 0 ≤ (P.con j).eval x) ∨
      (∃ Q : Matrix n n ℂ, Q.IsHermitian ∧
        P.con j = ComplexQuad.ofScattering s Q (X_full_inv - G₀) (P.con j).c ∧
        0 ≤ (P.con j).c))
    (hSol : (X_full_inv - G₀) *ᵥ x.ofLp = s.ofLp) :
    x ∈ P.feasibleSet := by
  rw [P.mem_feasibleSet_iff]; intro j
  rcases hCon j with ⟨_, hlin⟩ | ⟨Q, hQ, hEq, hc⟩
  · exact hlin
  · rw [hEq, ComplexQuad.eval_ofScattering, Matrix.re_star_dotProduct_hermSymm_mulVec,
      ← Matrix.mulVec_mulVec, hSol, re_star_dotProduct_conj Q, hQ.eq]
    linarith

/-- Feasibility of diagonal support-restricted scattering solutions: when nonlinear witnesses are
real diagonal matrices `Matrix.diagonal (fun k ↦ (d j k : ℂ))`, requiring
`(X_full_inv - G₀) *ᵥ x.ofLp = s.ofLp` on `{k | x.ofLp k ≠ 0}` yields feasibility whenever
`0 ≤ (P.con j).c`. -/
theorem mem_feasibleSet_of_scattering_support_eq [DecidableEq n] (P : CompactQCQP J n)
    (s : EuclideanSpace ℂ n) (X_full_inv G₀ : Matrix n n ℂ) (x : EuclideanSpace ℂ n)
    (hCon : ∀ j,
      ((P.con j).IsLinear ∧ 0 ≤ (P.con j).eval x) ∨
      (∃ d : n → ℝ,
        P.con j = ComplexQuad.ofScattering s (Matrix.diagonal fun k ↦ (d k : ℂ))
          (X_full_inv - G₀) (P.con j).c ∧ 0 ≤ (P.con j).c))
    (hSol : ∀ k, x.ofLp k ≠ 0 → ((X_full_inv - G₀) *ᵥ x.ofLp) k = s.ofLp k) :
    x ∈ P.feasibleSet := by
  rw [P.mem_feasibleSet_iff]; intro j
  rcases hCon j with ⟨_, hlin⟩ | ⟨d, hEq, hc⟩
  · exact hlin
  · let Q : Matrix n n ℂ := Matrix.diagonal fun k ↦ (d k : ℂ)
    have hQ : Q.IsHermitian := by
      rw [Matrix.IsHermitian]; ext a b; by_cases hab : a = b <;> simp [Q, hab, Ne.symm]
    have heq_dot : star x.ofLp ⬝ᵥ Q *ᵥ ((X_full_inv - G₀) *ᵥ x.ofLp) =
        star x.ofLp ⬝ᵥ Q *ᵥ s.ofLp := by
      simp only [dotProduct, Q, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hxk : x.ofLp k = 0; · simp [hxk]
      · rw [hSol k hxk]
    rw [hEq, ComplexQuad.eval_ofScattering, Matrix.re_star_dotProduct_hermSymm_mulVec,
      ← Matrix.mulVec_mulVec, heq_dot, re_star_dotProduct_conj Q, hQ.eq]
    linarith

/-- **Perturbation bound for scattering solutions**: if `U₁ *ᵥ x₁ = s` and `U₂ *ᵥ x₂ = s` with
`IsUnit U₂`, then `x₂ - x₁ = U₂⁻¹ *ᵥ ((U₁ - U₂) *ᵥ x₁)` and
`‖x₂ - x₁‖ ≤ ‖U₂⁻¹‖ * ‖U₂ - U₁‖ * ‖x₁‖`. -/
theorem scattering_sol_sub_bound [DecidableEq n] (U₁ U₂ : Matrix n n ℂ)
    (s x₁ x₂ : EuclideanSpace ℂ n) (hU₂ : IsUnit U₂)
    (hx₁ : U₁ *ᵥ x₁.ofLp = s.ofLp) (hx₂ : U₂ *ᵥ x₂.ofLp = s.ofLp) :
    x₂ - x₁ = WithLp.toLp 2 (U₂⁻¹ *ᵥ ((U₁ - U₂) *ᵥ x₁.ofLp)) ∧
      ‖x₂ - x₁‖ ≤
        ‖(Matrix.toEuclideanLin U₂⁻¹).toContinuousLinearMap‖ *
          ‖(Matrix.toEuclideanLin (U₂ - U₁)).toContinuousLinearMap‖ * ‖x₁‖ := by
  have hdet : IsUnit U₂.det := (Matrix.isUnit_iff_isUnit_det U₂).mp hU₂
  have hmul : U₂ *ᵥ (x₂.ofLp - x₁.ofLp) = (U₁ - U₂) *ᵥ x₁.ofLp := by
    rw [Matrix.mulVec_sub, hx₂, ← hx₁, Matrix.sub_mulVec]
  have hvec : x₂ - x₁ = WithLp.toLp 2 (U₂⁻¹ *ᵥ ((U₁ - U₂) *ᵥ x₁.ofLp)) := by
    ext i
    have hstep := congrArg (fun v : n → ℂ ↦ (U₂⁻¹ *ᵥ v) i) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U₂ hdet, Matrix.one_mulVec] at hstep
    exact hstep
  let Tinv := (Matrix.toEuclideanLin U₂⁻¹).toContinuousLinearMap
  let Tdiff := (Matrix.toEuclideanLin (U₂ - U₁)).toContinuousLinearMap
  have hdiff_eq : x₂ - x₁ = -(Tinv (Tdiff x₁)) := by
    rw [hvec]; ext i
    change (U₂⁻¹ *ᵥ ((U₁ - U₂) *ᵥ x₁.ofLp)) i = -(U₂⁻¹ *ᵥ ((U₂ - U₁) *ᵥ x₁.ofLp)) i
    have heq : (U₁ - U₂) *ᵥ x₁.ofLp = -((U₂ - U₁) *ᵥ x₁.ofLp) := by
      rw [← Matrix.neg_mulVec, neg_sub]
    rw [heq, Matrix.mulVec_neg, Pi.neg_apply]
  refine ⟨hvec, ?_⟩
  rw [hdiff_eq, norm_neg]
  exact (Tinv.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (Tdiff.le_opNorm x₁) (norm_nonneg Tinv)).trans_eq (by ring))

/-- **Continuity of the scattering solution map**: `U ↦ WithLp.toLp 2 (U⁻¹ *ᵥ s.ofLp)` is
continuous on `{U | IsUnit U}`. -/
theorem continuousOn_scatteringSol [DecidableEq n] (s : EuclideanSpace ℂ n) :
    ContinuousOn (fun U : Matrix n n ℂ ↦ WithLp.toLp 2 (U⁻¹ *ᵥ s.ofLp)) {U | IsUnit U} := by
  intro U hU
  have hinv : ContinuousAt (fun M : Matrix n n ℂ ↦ M⁻¹) U :=
    ContinuousAt.matrix_inv continuousAt_id ((Matrix.isUnit_iff_isUnit_det U).mp hU).ne_zero
  have hmul : ContinuousAt (fun M : Matrix n n ℂ ↦ M⁻¹ *ᵥ s.ofLp) U :=
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (hinv.prodMk continuousAt_const)
  exact ((PiLp.continuous_toLp 2 (fun _ : n ↦ ℂ)).continuousAt.comp hmul).continuousWithinAt

/-- Positive definiteness of `Matrix.hermSymm (Q * (α • 1 - M))` when `Q.PosDef` and `2 * α`
dominates the `Matrix.hermSymm (Q * M)` quadratic form on nonzero vectors. -/
lemma hermSymm_posDef_of_posDef_sub_bound [DecidableEq n] {Q : Matrix n n ℂ}
    (hQ : Q.PosDef) {M : Matrix n n ℂ} {α : ℝ}
    (hsmall : ∀ v : EuclideanSpace ℂ n, v ≠ 0 →
      (star v.ofLp ⬝ᵥ Matrix.hermSymm (Q * M) *ᵥ v.ofLp).re <
        2 * α * (star v.ofLp ⬝ᵥ Q *ᵥ v.ofLp).re) :
    (Matrix.hermSymm (Q * (α • (1 : Matrix n n ℂ) - M))).PosDef := by
  have hEq : Matrix.hermSymm (Q * (α • (1 : Matrix n n ℂ) - M)) =
      (2 * α) • Q - Matrix.hermSymm (Q * M) := by
    have hsm : α • (1 : Matrix n n ℂ) = (α : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [Matrix.mul_sub, Matrix.hermSymm_sub, hsm, Matrix.mul_smul, Matrix.mul_one,
      show ((α : ℂ) • Q) = α • Q by ext i j; simp [Complex.real_smul],
      Matrix.hermSymm_smul, Matrix.hermSymm_def, hQ.isHermitian.eq, ← two_smul ℝ Q, smul_smul,
      mul_comm α 2]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_hermSymm _) fun v hv ↦ ?_
  rw [RCLike.pos_iff]
  refine ⟨?_, (Matrix.isHermitian_hermSymm _).im_star_dotProduct_mulVec_self v⟩
  change 0 < (star v ⬝ᵥ (Matrix.hermSymm (Q * (α • (1 : Matrix n n ℂ) - M))) *ᵥ v).re
  rw [hEq, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  have hsm : ((2 * α) • Q) *ᵥ v = ((2 * α : ℝ) : ℂ) • (Q *ᵥ v) := by
    rw [show (2 * α) • Q = ((2 * α : ℝ) : ℂ) • Q by ext i j; simp [Complex.real_smul],
      Matrix.smul_mulVec]
  rw [hsm, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hlt := hsmall (WithLp.toLp 2 v) fun h ↦ hv (congrArg WithLp.ofLp h)
  change (star v ⬝ᵥ Matrix.hermSymm (Q * M) *ᵥ v).re < 2 * α * (star v ⬝ᵥ Q *ᵥ v).re at hlt
  linarith

private lemma ofScattering_subset_closedBall_of_posDef [Nonempty n] (s : EuclideanSpace ℂ n)
    (Q_κ P_pos G₀ : Matrix n n ℂ) (c_κ : ℝ) (hQP : (Matrix.hermSymm (Q_κ * P_pos)).PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≥ α₀,
      (ComplexQuad.ofScattering s Q_κ (α • P_pos - G₀) c_κ).feasibleSet ⊆
        Metric.closedBall (0 : EuclideanSpace ℂ n) ε := by
  classical
  obtain ⟨m, hm_pos, hm⟩ := sphere_posDef_min_bound hQP
  let T_G := (Matrix.toEuclideanLin (Matrix.hermSymm (Q_κ * G₀))).toContinuousLinearMap
  let T_Q := (Matrix.toEuclideanLin Q_κᴴ).toContinuousLinearMap
  let M_G : ℝ := ‖T_G‖; let K_s : ℝ := ‖T_Q‖ * ‖s‖
  let α₀ : ℝ := (M_G + (2 * K_s * ε + |c_κ|) / ε ^ 2 + 1) / m
  have hα₀_pos : 0 < α₀ := div_pos (by positivity) hm_pos
  refine ⟨α₀, hα₀_pos, fun α hα x hx ↦ ?_⟩
  have hden_ge : (2 * K_s * ε + |c_κ|) / ε ^ 2 + 1 ≤ α * m - M_G := by
    have h1 : M_G + (2 * K_s * ε + |c_κ|) / ε ^ 2 + 1 ≤ α * m :=
      (show M_G + (2 * K_s * ε + |c_κ|) / ε ^ 2 + 1 = α₀ * m by
        dsimp only [α₀]; field_simp).symm ▸ mul_le_mul_of_nonneg_right hα hm_pos.le
    linarith
  have hden_pos : 0 < α * m - M_G := lt_of_lt_of_le (by positivity) hden_ge
  rw [ComplexQuad.mem_feasibleSet_iff, ComplexQuad.eval_ofScattering] at hx
  have hEq : Matrix.hermSymm (Q_κ * (α • P_pos - G₀)) =
      α • Matrix.hermSymm (Q_κ * P_pos) - Matrix.hermSymm (Q_κ * G₀) := by
    rw [Matrix.mul_sub, Matrix.hermSymm_sub, Matrix.mul_smul, Matrix.hermSymm_smul]
  have hquad_eq :
      (star x.ofLp ⬝ᵥ Matrix.hermSymm (Q_κ * (α • P_pos - G₀)) *ᵥ x.ofLp).re =
        α * (star x.ofLp ⬝ᵥ Matrix.hermSymm (Q_κ * P_pos) *ᵥ x.ofLp).re -
          (star x.ofLp ⬝ᵥ Matrix.hermSymm (Q_κ * G₀) *ᵥ x.ofLp).re := by
    have hsm_mat : α • Matrix.hermSymm (Q_κ * P_pos) =
        (α : ℂ) • Matrix.hermSymm (Q_κ * P_pos) := by
      ext i j; simp [Complex.real_smul]; ring
    rw [hEq, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hsm_mat, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hMG : (star x.ofLp ⬝ᵥ Matrix.hermSymm (Q_κ * G₀) *ᵥ x.ofLp).re ≤ M_G * ‖x‖ ^ 2 :=
    (le_abs_self _).trans (re_star_dotProduct_matrix_bound (Matrix.hermSymm (Q_κ * G₀)) x)
  have hlin : (star s.ofLp ⬝ᵥ Q_κ *ᵥ x.ofLp).re ≤ K_s * ‖x‖ := by
    rw [re_star_dotProduct_conj]
    exact ((le_abs_self _).trans (re_inner_apply_le T_Q Q_κᴴ (fun _ ↦ rfl) x s)).trans_eq
      (by dsimp only [K_s]; ring)
  rw [hquad_eq] at hx
  have h1 := mul_le_mul_of_nonneg_left (hm x) (lt_of_lt_of_le hα₀_pos hα).le
  have hquad : (α * m - M_G) * ‖x‖ ^ 2 ≤ 2 * K_s * ‖x‖ + c_κ := by nlinarith
  rw [Metric.mem_closedBall, dist_zero_right]; by_contra! hgt
  have hquad' : (α * m - M_G) * ‖x‖ ^ 2 ≤ (2 * K_s + |c_κ| / ε) * ‖x‖ := by
    have h1' : |c_κ| = (|c_κ| / ε) * ε := by field_simp
    have h2' : (|c_κ| / ε) * ε ≤ (|c_κ| / ε) * ‖x‖ :=
      mul_le_mul_of_nonneg_left hgt.le (div_nonneg (abs_nonneg c_κ) hε.le)
    linarith [le_abs_self c_κ]
  have hdiv : (α * m - M_G) * ‖x‖ ≤ 2 * K_s + |c_κ| / ε := by nlinarith [hε.trans hgt]
  have hdiv2 : (α * m - M_G) * ε < 2 * K_s + |c_κ| / ε :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hgt hden_pos) hdiv
  have h3 : 2 * K_s + |c_κ| / ε + ε ≤ (α * m - M_G) * ε :=
    (show ((2 * K_s * ε + |c_κ|) / ε ^ 2 + 1) * ε = 2 * K_s + |c_κ| / ε + ε by field_simp) ▸
      mul_le_mul_of_nonneg_right hden_ge hε.le
  linarith

/-- Matrix quadratic part of the `κ`-weighted sum of `scatteringCon s U Q c`. -/
lemma A_scatteringCon_sum (s : EuclideanSpace ℂ n) (U : Matrix n n ℂ)
    (Q : J → Matrix n n ℂ) (c κ : J → ℝ) :
    (∑ j, κ j • scatteringCon s U Q c j).A = Matrix.hermSymm ((∑ j, κ j • Q j) * U) := by
  classical
  simp only [ComplexQuad.A_sum, scatteringCon_apply, ComplexQuad.A_ofScattering, ComplexQuad.A_smul]
  have hherm_sum : ∀ (t : Finset J) (g : J → Matrix n n ℂ),
      ∑ j ∈ t, κ j • Matrix.hermSymm (g j) = Matrix.hermSymm (∑ j ∈ t, κ j • g j) := by
    intro t g; induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha, ih]
  rw [hherm_sum, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.smul_mul]

/-- Contracted scattering `CompactQCQP J n` obtained by setting `V⁻¹ = α • 1` when `0 ≤ c j`,
`(∑ j, κ j • Q j).PosDef`, and `α` dominates `G₀`. -/
def contractQCQP [DecidableEq n] (obj : ComplexQuad n) (s : EuclideanSpace ℂ n)
    (G₀ : Matrix n n ℂ) (Q : J → Matrix n n ℂ) (c κ : J → ℝ)
    (hκ : ∀ j, 0 ≤ κ j) (hc : ∀ j, 0 ≤ c j) (hQκ : (∑ j, κ j • Q j).PosDef)
    {α : ℝ} (hα_dom : ∀ v : EuclideanSpace ℂ n, v ≠ 0 →
      (star v.ofLp ⬝ᵥ Matrix.hermSymm ((∑ j, κ j • Q j) * G₀) *ᵥ v.ofLp).re <
        2 * α * (star v.ofLp ⬝ᵥ (∑ j, κ j • Q j) *ᵥ v.ofLp).re) :
    CompactQCQP J n where
  obj := obj
  con := scatteringCon s (α • (1 : Matrix n n ℂ) - G₀) Q c
  κ := κ
  κ_nonneg := hκ
  feasible_nonempty := ⟨0, Set.mem_iInter.mpr fun j ↦ by
    simp [ComplexQuad.mem_feasibleSet_iff, ComplexQuad.eval_ofScattering, hc j]⟩
  compact_kappa := ComplexQuad.isCompact_feasibleSet_of_posDef
    ((A_scatteringCon_sum s (α • (1 : Matrix n n ℂ) - G₀) Q c κ).symm ▸
      hermSymm_posDef_of_posDef_sub_bound hQκ hα_dom)

/-- Contraction of `ComplexQuad.ofScattering` feasible domains as `α • 1 - G₀` grows (`α → ∞`).
-/
theorem kappaSet_contract_subset_closedBall [DecidableEq n] [Nonempty n] (s : EuclideanSpace ℂ n)
    (G₀ Q_κ : Matrix n n ℂ) (c_κ : ℝ) (hQκ : Q_κ.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≥ α₀,
      (ComplexQuad.ofScattering s Q_κ (α • (1 : Matrix n n ℂ) - G₀) c_κ).feasibleSet ⊆
        Metric.closedBall (0 : EuclideanSpace ℂ n) ε := by
  have hQ1 : (Matrix.hermSymm (Q_κ * (1 : Matrix n n ℂ))).PosDef := by
    rw [Matrix.mul_one, Matrix.hermSymm_def, hQκ.isHermitian.eq, ← two_smul ℝ Q_κ]
    exact hQκ.smul (by norm_num : (0 : ℝ) < 2)
  exact ofScattering_subset_closedBall_of_posDef s Q_κ 1 G₀ c_κ hQ1 hε

/-- Uniform contraction of `Pα.sionSet`, `Pα.convexHullFeasible`, and `Pα.feasibleSet` inside
`Metric.closedBall 0 ε` for `Pα = contractQCQP ...` as `α → ∞`. -/
theorem sionSet_contract_subset_closedBall [DecidableEq n] [Nonempty n] (obj : ComplexQuad n)
    (s : EuclideanSpace ℂ n) (G₀ : Matrix n n ℂ) (Q : J → Matrix n n ℂ) (c κ : J → ℝ)
    (hκ : ∀ j, 0 ≤ κ j) (hc : ∀ j, 0 ≤ c j) (hQκ : (∑ j, κ j • Q j).PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ α ≥ α₀,
        ∀ hdom : (∀ v : EuclideanSpace ℂ n, v ≠ 0 →
          (star v.ofLp ⬝ᵥ Matrix.hermSymm ((∑ j, κ j • Q j) * G₀) *ᵥ v.ofLp).re <
            2 * α * (star v.ofLp ⬝ᵥ (∑ j, κ j • Q j) *ᵥ v.ofLp).re),
          let Pα := contractQCQP obj s G₀ Q c κ hκ hc hQκ hdom
          Pα.sionSet ⊆ Metric.closedBall (0 : EuclideanSpace ℂ n) ε ∧
          Pα.convexHullFeasible ⊆ Metric.closedBall (0 : EuclideanSpace ℂ n) ε ∧
          Pα.feasibleSet ⊆ Metric.closedBall (0 : EuclideanSpace ℂ n) ε := by
  obtain ⟨α₀, hα₀_pos, hsub⟩ :=
    kappaSet_contract_subset_closedBall s G₀ (∑ j, κ j • Q j) (∑ j, κ j * c j) hQκ hε
  refine ⟨α₀, hα₀_pos, fun α hα hdom ↦ ?_⟩
  dsimp only; set Pα := contractQCQP obj s G₀ Q c κ hκ hc hQκ hdom
  have hkap : Pα.kappaSet ⊆ Metric.closedBall (0 : EuclideanSpace ℂ n) ε := by
    have hEq : Pα.kappaQuad = ComplexQuad.ofScattering s (∑ j, κ j • Q j)
        (α • (1 : Matrix n n ℂ) - G₀) (∑ j, κ j * c j) := by
      rw [kappaQuad_def, compositeQuad_def]
      ext1
      · rw [ComplexQuad.s_sum]
        simp only [Pα, contractQCQP, scatteringCon_apply, ComplexQuad.s_smul,
          ComplexQuad.s_ofScattering]
        ext k
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          Complex.real_smul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Matrix.sum_apply, Matrix.smul_apply, star_sum, star_mul', Complex.star_def,
          Complex.conj_ofReal, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
      · exact A_scatteringCon_sum s (α • (1 : Matrix n n ℂ) - G₀) Q c κ
      · simp [Pα, contractQCQP, scatteringCon_apply]
    rw [kappaSet_def, hEq]; exact hsub α hα
  exact ⟨fun _ hx ↦ hkap hx.1, Pα.convexHullFeasible_subset_kappaSet.trans hkap,
    Pα.feasibleSet_subset_kappaSet.trans hkap⟩

/-- Multiplicative contraction of scattering feasible domains: when
`(Matrix.hermSymm (Q_κ * X_full_inv)).PosDef`, scaling the inverse potential operator by `t⁻¹`
shrinks `(ComplexQuad.ofScattering s Q_κ (t⁻¹ • X_full_inv - G₀) c_κ).feasibleSet` inside
`Metric.closedBall 0 ε` for all `0 < t ≤ t₀`. -/
theorem kappaSet_mul_contract_subset_closedBall [Nonempty n] (s : EuclideanSpace ℂ n)
    (Q_κ X_full_inv G₀ : Matrix n n ℂ) (c_κ : ℝ)
    (hQX : (Matrix.hermSymm (Q_κ * X_full_inv)).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioc 0 t₀,
      (ComplexQuad.ofScattering s Q_κ (t⁻¹ • X_full_inv - G₀) c_κ).feasibleSet ⊆
        Metric.closedBall (0 : EuclideanSpace ℂ n) ε := by
  obtain ⟨α₀, hα₀_pos, hsub⟩ :=
    ofScattering_subset_closedBall_of_posDef s Q_κ X_full_inv G₀ c_κ hQX hε
  exact ⟨α₀⁻¹, inv_pos.mpr hα₀_pos, fun t ⟨ht_pos, ht_le⟩ ↦
    hsub t⁻¹ ((le_inv_comm₀ ht_pos hα₀_pos).mp ht_le)⟩

end ScatteringContraction

/-! ### 4. Verlan Protocols `(Pa)`--`(Pc)` and Scrape Monotonicity -/

section ScrapeSteps

variable {n : Type*}

/-- Linear scrape update `r^(n) = r^(o) + γ x_*(o)`. -/
def scrapeObjStep (γ : ℝ) (r xStar : EuclideanSpace ℂ n) : EuclideanSpace ℂ n := r + γ • xStar

lemma scrapeObjStep_def (γ : ℝ) (r xStar : EuclideanSpace ℂ n) :
    scrapeObjStep γ r xStar = r + γ • xStar := rfl

/-- Convexified scrape update `r^(n) = (1 - γ) r^(o) + γ x_*(o)`. -/
def scrapeConvexStep (γ : ℝ) (r xStar : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  (1 - γ) • r + γ • xStar

lemma scrapeConvexStep_def (γ : ℝ) (r xStar : EuclideanSpace ℂ n) :
    scrapeConvexStep γ r xStar = (1 - γ) • r + γ • xStar := rfl

end ScrapeSteps

section VerlanProtocols

variable {J n : Type*} [Fintype J] [Fintype n]

/-- Sion function coincides with a linear objective on `P.sionSet`: when `P.obj.IsLinear`,
`P.sionFun x = (P.obj.eval x : EReal)` for every `x ∈ P.sionSet`. -/
theorem sionFun_eq_eval_of_linear_of_mem_sionSet (P : CompactQCQP J n) (hlin : P.obj.IsLinear)
    {x : EuclideanSpace ℂ n} (hx : x ∈ P.sionSet) :
    P.sionFun x = (P.obj.eval x : EReal) := by
  have hA0 : P.obj.A = 0 := (ComplexQuad.isLinear_iff P.obj).mp hlin
  have h0_mem : (0 : J → ℝ) ∈ P.dualCone := ⟨fun _ ↦ le_rfl, by simp [hA0, Matrix.PosSemidef.zero]⟩
  have hnonneg : ∀ φ ∈ P.dualCone, 0 ≤ (P.compositeQuad φ).eval x := by
    intro φ hφ; by_contra! hneg
    have hbot : P.sionFun x = ⊥ := by
      rw [P.sionFun_def, eq_bot_iff, le_bot_iff, iInf_eq_bot]
      intro b hb; induction b using EReal.rec with
      | bot => exact absurd hb (lt_irrefl _)
      | top => exact ⟨0, by simp [h0_mem, EReal.coe_lt_top]⟩
      | coe r =>
        let t : ℝ := max 0 ((r - P.obj.eval x - 1) / (P.compositeQuad φ).eval x)
        have ht_mem : t • φ ∈ P.dualCone := ⟨fun j ↦ mul_nonneg (le_max_left 0 _) (hφ.1 j), by
          rw [hA0, zero_add, P.compositeQuad_smul, ComplexQuad.A_smul]
          exact (show (P.compositeQuad φ).A.PosSemidef by simpa [hA0] using hφ.2).smul
            (le_max_left 0 _)⟩
        have hlt : P.lagrangian (t • φ) x < r := by
          rw [P.lagrangian_eq_eval, P.compositeQuad_smul, ComplexQuad.eval_add,
            ComplexQuad.eval_smul]
          have hmul : t * (P.compositeQuad φ).eval x ≤ r - P.obj.eval x - 1 :=
            (mul_le_mul_of_nonpos_right (le_max_right 0 _) hneg.le).trans_eq
              (div_mul_cancel₀ (r - P.obj.eval x - 1) hneg.ne)
          linarith
        exact ⟨t • φ, by simp [ht_mem, EReal.coe_lt_coe_iff.mpr hlt]⟩
    exact hx.2 hbot
  refine le_antisymm ?_ ?_
  · rw [P.sionFun_def]; exact iInf₂_le_of_le 0 h0_mem (by simp [P.lagrangian_def])
  · rw [P.sionFun_def]; refine le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [P.lagrangian_eq_eval, ComplexQuad.eval_add]; linarith [hnonneg φ hφ]

private lemma isMaxOn_sionFun_mem_sionSet (P : CompactQCQP J n) {xStar : EuclideanSpace ℂ n}
    (hx_mem : xStar ∈ P.kappaSet) (hx_max : IsMaxOn P.sionFun P.kappaSet xStar) :
    xStar ∈ P.sionSet := by
  refine ⟨hx_mem, fun hbot ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := P.feasibleSet_nonempty
  have hx₀_sion : x₀ ∈ P.sionSet :=
    P.convexHullFeasible_subset_sionSet (P.feasibleSet_subset_convexHullFeasible hx₀)
  have hle := hx_max hx₀_sion.1
  rw [hbot] at hle; exact hx₀_sion.2 (le_bot_iff.mp hle)

/-- When `P.obj.IsLinear`, every `sionFun` maximizer `xStar` on `P.kappaSet` lies in `P.sionSet`
and maximizes `P.obj.eval` over `P.sionSet`. -/
theorem isMaxOn_obj_of_isMaxOn_sionFun_of_linear (P : CompactQCQP J n) (hlin : P.obj.IsLinear)
    {xStar : EuclideanSpace ℂ n} (hx_mem : xStar ∈ P.kappaSet)
    (hx_max : IsMaxOn P.sionFun P.kappaSet xStar) :
    xStar ∈ P.sionSet ∧ IsMaxOn P.obj.eval P.sionSet xStar := by
  have hxStar_sion := P.isMaxOn_sionFun_mem_sionSet hx_mem hx_max
  refine ⟨hxStar_sion, fun y hy ↦ ?_⟩
  have hle : P.sionFun y ≤ P.sionFun xStar := hx_max hy.1
  rw [P.sionFun_eq_eval_of_linear_of_mem_sionSet hlin hy,
    P.sionFun_eq_eval_of_linear_of_mem_sionSet hlin hxStar_sion, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Boundary localization of objective maxima on `P.sionSet`: if `x` maximizes `P.obj.eval` on
`P.sionSet` and `P.obj.s.ofLp - P.obj.A *ᵥ x.ofLp ≠ 0`, then `x ∈ frontier P.sionSet`. -/
theorem mem_frontier_sionSet_of_isMaxOn_obj (P : CompactQCQP J n) {x : EuclideanSpace ℂ n}
    (hx : x ∈ P.sionSet) (hmax : IsMaxOn P.obj.eval P.sionSet x)
    (hgrad : P.obj.s.ofLp - P.obj.A *ᵥ x.ofLp ≠ 0) :
    x ∈ frontier P.sionSet := by
  refine ⟨subset_closure hx, fun hx_int ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 (P.obj.s.ofLp - P.obj.A *ᵥ x.ofLp)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h ↦ hgrad (congrArg WithLp.ofLp h)
  let Q : ℝ := (star v.ofLp ⬝ᵥ P.obj.A *ᵥ v.ofLp).re
  let t : ℝ := min (r / (2 * ‖v‖)) (‖v‖ ^ 2 / (|Q| + 1))
  have ht_pos : 0 < t := lt_min (div_pos hr_pos (by positivity))
    (div_pos (sq_pos_of_pos hv_pos) (by positivity))
  have hball : x + t • v ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hv_pos.le).trans_lt
      (by have : (r / (2 * ‖v‖)) * ‖v‖ = r / 2 := by field_simp
          linarith [half_lt_self hr_pos])
  have hle : P.obj.eval (x + t • v) ≤ P.obj.eval x := hmax (hr_ball hball)
  have heval : P.obj.eval (x + t • v) - P.obj.eval x = 2 * t * ‖v‖ ^ 2 - t ^ 2 * Q := by
    have hsm : t • v.ofLp = (t : ℂ) • v.ofLp := by ext i; simp [Complex.real_smul]
    have hsym : (star x.ofLp ⬝ᵥ P.obj.A *ᵥ v.ofLp).re =
        (star v.ofLp ⬝ᵥ P.obj.A *ᵥ x.ofLp).re := by
      rw [re_star_dotProduct_conj, P.obj.isHermitian.eq]
    have hconj_sv : (star P.obj.s.ofLp ⬝ᵥ v.ofLp).re = (star v.ofLp ⬝ᵥ P.obj.s.ofLp).re := by
      have hconj : star (star v.ofLp ⬝ᵥ P.obj.s.ofLp) = star P.obj.s.ofLp ⬝ᵥ v.ofLp := by
        rw [Matrix.star_dotProduct, star_star, dotProduct_comm]
      rw [← hconj, Complex.star_def, Complex.conj_re]
    have hnorm : (star v.ofLp ⬝ᵥ P.obj.s.ofLp).re =
        (star v.ofLp ⬝ᵥ P.obj.A *ᵥ x.ofLp).re + ‖v‖ ^ 2 := by
      have hs : (star v.ofLp ⬝ᵥ P.obj.s.ofLp).re - (star v.ofLp ⬝ᵥ P.obj.A *ᵥ x.ofLp).re =
          ‖v‖ ^ 2 := by
        rw [← Complex.sub_re, ← dotProduct_sub]
        have hv2 : star v.ofLp ⬝ᵥ v.ofLp = inner ℂ v v := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rw [hv2, inner_self_eq_norm_sq_to_K]; norm_cast
      linarith
    rw [ComplexQuad.eval_def, ComplexQuad.eval_def, WithLp.ofLp_add, WithLp.ofLp_smul, hsm,
      star_add, star_smul, Complex.star_def, Complex.conj_ofReal, dotProduct_add, dotProduct_smul,
      Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, hconj_sv, Matrix.mulVec_add,
      Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, Complex.add_re,
      Complex.add_re, Complex.add_re]
    simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hsym, hnorm]; dsimp only [Q]; ring
  have htQ : t * |Q| < ‖v‖ ^ 2 :=
    (mul_lt_mul_of_pos_left (lt_add_one |Q|) ht_pos).trans_le
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity)))
  have htQ' : t * Q ≤ t * |Q| := mul_le_mul_of_nonneg_left (le_abs_self Q) ht_pos.le
  nlinarith

/-- Strict norm condition `‖WithLp.toLp 2 (P.obj.A *ᵥ x.ofLp)‖ < ‖P.obj.s‖` places any
maximizer of `P.obj.eval` on `frontier P.sionSet`. -/
theorem mem_frontier_sionSet_of_isMaxOn_obj_of_norm_lt (P : CompactQCQP J n)
    {x : EuclideanSpace ℂ n} (hx : x ∈ P.sionSet) (hmax : IsMaxOn P.obj.eval P.sionSet x)
    (hlt : ‖WithLp.toLp 2 (P.obj.A *ᵥ x.ofLp)‖ < ‖P.obj.s‖) :
    x ∈ frontier P.sionSet := by
  refine P.mem_frontier_sionSet_of_isMaxOn_obj hx hmax fun h0 ↦ ?_
  have heq : P.obj.s = WithLp.toLp 2 (P.obj.A *ᵥ x.ofLp) := by
    ext i; exact sub_eq_zero.mp (congrFun h0 i)
  rw [heq] at hlt; exact lt_irrefl _ hlt

private lemma sionFun_zero_toReal_add (P : CompactQCQP J n) (r : EuclideanSpace ℂ n)
    {x : EuclideanSpace ℂ n} (hx : x ∈ P.sionSet) :
    (P.withObjS r).sionFun x =
      ((2 * (star r.ofLp ⬝ᵥ x.ofLp).re + ((P.withObjS 0).sionFun x).toReal : ℝ) : EReal) := by
  have hx0 : x ∈ (P.withObjS 0).sionSet := (P.sionSet_withObjS_eq 0).symm ▸ hx
  have hne_top : (P.withObjS 0).sionFun x ≠ ⊤ := by
    obtain ⟨φ₀, hφ₀⟩ := (P.withObjS 0).dualCone_nonempty
    have hle : (P.withObjS 0).sionFun x ≤ ((P.withObjS 0).lagrangian φ₀ x : EReal) := by
      rw [sionFun_def]; exact iInf₂_le φ₀ hφ₀
    exact (lt_of_le_of_lt hle (EReal.coe_lt_top _)).ne
  rw [P.sionFun_withObjS_eq_add_zero r x]
  conv_lhs => rhs; rw [← EReal.coe_toReal hne_top hx0.2]
  rw [← EReal.coe_add]

/-- Monotonicity of the real inner product under linear objective perturbations: for any `P` and
two objective linear parts `r₁, r₂`, Sion maximizers `x₁, x₂` on `P.kappaSet` satisfy
`0 ≤ Re[(r₂ - r₁)† (x₂ - x₁)]`. -/
theorem re_inner_sub_nonneg_of_isMaxOn_sionFun (P : CompactQCQP J n)
    {r₁ r₂ x₁ x₂ : EuclideanSpace ℂ n}
    (hx₁_mem : x₁ ∈ P.kappaSet) (hx₁_max : IsMaxOn (P.withObjS r₁).sionFun P.kappaSet x₁)
    (hx₂_mem : x₂ ∈ P.kappaSet) (hx₂_max : IsMaxOn (P.withObjS r₂).sionFun P.kappaSet x₂) :
    0 ≤ (star (r₂ - r₁).ofLp ⬝ᵥ (x₂ - x₁).ofLp).re := by
  have hx₁_sion : x₁ ∈ P.sionSet :=
    P.sionSet_withObjS_eq r₁ ▸ (P.withObjS r₁).isMaxOn_sionFun_mem_sionSet (by simpa using hx₁_mem)
      hx₁_max
  have hx₂_sion : x₂ ∈ P.sionSet :=
    P.sionSet_withObjS_eq r₂ ▸ (P.withObjS r₂).isMaxOn_sionFun_mem_sionSet (by simpa using hx₂_mem)
      hx₂_max
  have hle₁ : (P.withObjS r₁).sionFun x₂ ≤ (P.withObjS r₁).sionFun x₁ :=
    hx₁_max (by simpa using hx₂_mem : x₂ ∈ (P.withObjS r₁).kappaSet)
  have hle₂ : (P.withObjS r₂).sionFun x₁ ≤ (P.withObjS r₂).sionFun x₂ :=
    hx₂_max (by simpa using hx₁_mem : x₁ ∈ (P.withObjS r₂).kappaSet)
  rw [P.sionFun_zero_toReal_add r₁ hx₁_sion, P.sionFun_zero_toReal_add r₁ hx₂_sion,
    EReal.coe_le_coe_iff] at hle₁
  rw [P.sionFun_zero_toReal_add r₂ hx₁_sion, P.sionFun_zero_toReal_add r₂ hx₂_sion,
    EReal.coe_le_coe_iff] at hle₂
  simp_rw [WithLp.ofLp_sub]
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, Complex.sub_re,
    Complex.sub_re, Complex.sub_re]
  linarith

/-- Squared-norm growth along a linear scrape step: under `r₂ = scrapeObjStep γ r₁ x₁` with
`0 < γ`, `‖x₁‖ ^ 2 + ‖x₂ - x₁‖ ^ 2 ≤ ‖x₂‖ ^ 2`. -/
theorem scrape_norm_sq_add_le (P : CompactQCQP J n) {γ : ℝ} (hγ : 0 < γ)
    {r₁ x₁ x₂ : EuclideanSpace ℂ n}
    (hx₁_mem : x₁ ∈ P.kappaSet) (hx₁_max : IsMaxOn (P.withObjS r₁).sionFun P.kappaSet x₁)
    (hx₂_mem : x₂ ∈ P.kappaSet)
    (hx₂_max : IsMaxOn (P.withObjS (scrapeObjStep γ r₁ x₁)).sionFun P.kappaSet x₂) :
    ‖x₁‖ ^ 2 + ‖x₂ - x₁‖ ^ 2 ≤ ‖x₂‖ ^ 2 := by
  have hinner := P.re_inner_sub_nonneg_of_isMaxOn_sionFun hx₁_mem hx₁_max hx₂_mem hx₂_max
  have hr_eq : scrapeObjStep γ r₁ x₁ - r₁ = γ • x₁ := by rw [scrapeObjStep_def, add_sub_cancel_left]
  rw [hr_eq, re_star_smul_dotProduct] at hinner
  have hcross : 0 ≤ 2 * (star x₁.ofLp ⬝ᵥ (x₂ - x₁).ofLp).re :=
    mul_nonneg (by norm_num) (nonneg_of_mul_nonneg_right hinner hγ)
  have hsplit : x₂ = x₁ + (x₂ - x₁) := by abel
  have hnorm_id := re_star_dotProduct_sub_eq_norm x₁ (x₂ - x₁)
  rw [← hsplit] at hnorm_id; linarith

/-- Scrape norm monotonicity `‖x₁‖ ≤ ‖x₂‖` (with strict growth `‖x₁‖ < ‖x₂‖` if `x₂ ≠ x₁`). -/
theorem scrape_norm_le (P : CompactQCQP J n) {γ : ℝ} (hγ : 0 < γ)
    {r₁ x₁ x₂ : EuclideanSpace ℂ n}
    (hx₁_mem : x₁ ∈ P.kappaSet) (hx₁_max : IsMaxOn (P.withObjS r₁).sionFun P.kappaSet x₁)
    (hx₂_mem : x₂ ∈ P.kappaSet)
    (hx₂_max : IsMaxOn (P.withObjS (scrapeObjStep γ r₁ x₁)).sionFun P.kappaSet x₂) :
    ‖x₁‖ ≤ ‖x₂‖ ∧ (x₂ ≠ x₁ → ‖x₁‖ < ‖x₂‖) := by
  have hsq := P.scrape_norm_sq_add_le hγ hx₁_mem hx₁_max hx₂_mem hx₂_max
  refine ⟨?_, fun hne ↦ ?_⟩
  · have hle : ‖x₁‖ ^ 2 ≤ ‖x₂‖ ^ 2 := by linarith [sq_nonneg ‖x₂ - x₁‖]
    nlinarith [norm_nonneg x₁, norm_nonneg x₂]
  · have hlt : ‖x₁‖ ^ 2 < ‖x₂‖ ^ 2 := by linarith [sq_pos_of_pos (norm_sub_pos_iff.mpr hne)]
    nlinarith [norm_nonneg x₁, norm_nonneg x₂]

/-- Inner-product condition for the convexified scrape step `scrapeConvexStep γ r₁ x₁`. -/
theorem scrapeConvexStep_inner_nonneg (P : CompactQCQP J n) {γ : ℝ} (hγ : 0 < γ)
    {r₁ x₁ x₂ : EuclideanSpace ℂ n}
    (hx₁_mem : x₁ ∈ P.kappaSet) (hx₁_max : IsMaxOn (P.withObjS r₁).sionFun P.kappaSet x₁)
    (hx₂_mem : x₂ ∈ P.kappaSet)
    (hx₂_max : IsMaxOn (P.withObjS (scrapeConvexStep γ r₁ x₁)).sionFun P.kappaSet x₂) :
    0 ≤ (star (x₁ - r₁).ofLp ⬝ᵥ (x₂ - x₁).ofLp).re := by
  have hinner := P.re_inner_sub_nonneg_of_isMaxOn_sionFun hx₁_mem hx₁_max hx₂_mem hx₂_max
  have hdiff : scrapeConvexStep γ r₁ x₁ - r₁ = γ • (x₁ - r₁) := by
    rw [scrapeConvexStep_def, sub_smul, one_smul, smul_sub]; abel
  rw [hdiff, re_star_smul_dotProduct] at hinner
  exact nonneg_of_mul_nonneg_right hinner hγ

/-- Sequential scrape trajectory `(r_k, x_k)` starting at `r₀` with step size `γ`. -/
noncomputable def scrapeTraj (P : CompactQCQP J n) (r₀ : EuclideanSpace ℂ n) (γ : ℝ) :
    ℕ → EuclideanSpace ℂ n × EuclideanSpace ℂ n
  | 0 => (r₀, ((P.withObjS r₀).exists_isMax_sionFun).choose)
  | k + 1 =>
    let prev := scrapeTraj P r₀ γ k
    let rNext := scrapeObjStep γ prev.1 prev.2
    (rNext, ((P.withObjS rNext).exists_isMax_sionFun).choose)

lemma scrapeTraj_zero (P : CompactQCQP J n) (r₀ : EuclideanSpace ℂ n) (γ : ℝ) :
    scrapeTraj P r₀ γ 0 = (r₀, ((P.withObjS r₀).exists_isMax_sionFun).choose) := rfl

lemma scrapeTraj_succ (P : CompactQCQP J n) (r₀ : EuclideanSpace ℂ n) (γ : ℝ) (k : ℕ) :
    scrapeTraj P r₀ γ (k + 1) =
      (scrapeObjStep γ (scrapeTraj P r₀ γ k).1 (scrapeTraj P r₀ γ k).2,
        ((P.withObjS (scrapeObjStep γ (scrapeTraj P r₀ γ k).1
          (scrapeTraj P r₀ γ k).2)).exists_isMax_sionFun).choose) := rfl

private lemma scrapeTraj_spec (P : CompactQCQP J n) (r₀ : EuclideanSpace ℂ n) (γ : ℝ) (k : ℕ) :
    (scrapeTraj P r₀ γ k).2 ∈ P.kappaSet ∧
      IsMaxOn (P.withObjS (scrapeTraj P r₀ γ k).1).sionFun P.kappaSet
        (scrapeTraj P r₀ γ k).2 := by
  have hchoose (r' : EuclideanSpace ℂ n) :
      ((P.withObjS r').exists_isMax_sionFun).choose ∈ P.kappaSet ∧
        IsMaxOn (P.withObjS r').sionFun P.kappaSet ((P.withObjS r').exists_isMax_sionFun).choose :=
    let h := ((P.withObjS r').exists_isMax_sionFun).choose_spec
    ⟨by simpa using h.1, fun x hx ↦ by
      rw [h.2, sionVal_def, kappaSet_withObjS]
      exact le_iSup₂ (f := fun y _ ↦ (P.withObjS r').sionFun y) x hx⟩
  cases k with
  | zero => exact hchoose r₀
  | succ m => exact hchoose _

/-- Every iterate of `scrapeTraj` belongs to `P.sionSet`. -/
theorem scrapeTraj_mem_sionSet (P : CompactQCQP J n) (r₀ : EuclideanSpace ℂ n) (γ : ℝ)
    (k : ℕ) : (scrapeTraj P r₀ γ k).2 ∈ P.sionSet := by
  obtain ⟨hx_mem, hx_max⟩ := P.scrapeTraj_spec r₀ γ k
  rw [← P.sionSet_withObjS_eq (scrapeTraj P r₀ γ k).1]
  exact (P.withObjS _).isMaxOn_sionFun_mem_sionSet (by simpa using hx_mem) hx_max

/-- Monotonicity of solution norms along any scrape trajectory with `0 < γ`. -/
theorem scrapeTraj_monotone_norm (P : CompactQCQP J n) (r₀ : EuclideanSpace ℂ n)
    {γ : ℝ} (hγ : 0 < γ) :
    Monotone (fun k ↦ ‖(scrapeTraj P r₀ γ k).2‖) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  obtain ⟨hx₁_mem, hx₁_max⟩ := P.scrapeTraj_spec r₀ γ k
  obtain ⟨hx₂_mem, hx₂_max⟩ := P.scrapeTraj_spec r₀ γ (k + 1)
  have hr_eq : (scrapeTraj P r₀ γ (k + 1)).1 =
      scrapeObjStep γ (scrapeTraj P r₀ γ k).1 (scrapeTraj P r₀ γ k).2 := rfl
  rw [hr_eq] at hx₂_max
  exact (P.scrape_norm_le hγ hx₁_mem hx₁_max hx₂_mem hx₂_max).1

/-- Asymptotic step shrinkage along any scrape trajectory with `0 < γ`: `‖x_{k+1} - x_k‖ → 0`. -/
theorem scrapeTraj_tendsto_zero_diff (P : CompactQCQP J n) (r₀ : EuclideanSpace ℂ n)
    {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun k ↦ ‖(scrapeTraj P r₀ γ (k + 1)).2 - (scrapeTraj P r₀ γ k).2‖)
      atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := P.isCompact_kappaSet.isBounded.subset_closedBall (0 : EuclideanSpace ℂ n)
  have hsq_sum : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ‖(scrapeTraj P r₀ γ (k + 1)).2 - (scrapeTraj P r₀ γ k).2‖ ^ 2 ≤
        ‖(scrapeTraj P r₀ γ N).2‖ ^ 2 - ‖(scrapeTraj P r₀ γ 0).2‖ ^ 2 := by
    intro N; induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      obtain ⟨hx₁_mem, hx₁_max⟩ := P.scrapeTraj_spec r₀ γ k
      obtain ⟨hx₂_mem, hx₂_max⟩ := P.scrapeTraj_spec r₀ γ (k + 1)
      have hr_eq : (scrapeTraj P r₀ γ (k + 1)).1 =
          scrapeObjStep γ (scrapeTraj P r₀ γ k).1 (scrapeTraj P r₀ γ k).2 := rfl
      rw [hr_eq] at hx₂_max
      linarith [P.scrape_norm_sq_add_le hγ hx₁_mem hx₁_max hx₂_mem hx₂_max]
  have hnorm_bound : ∀ N : ℕ, ‖(scrapeTraj P r₀ γ N).2‖ ≤ max R 0 := fun N ↦
    (mem_closedBall_zero_iff.mp (hR (P.scrapeTraj_spec r₀ γ N).1)).trans (le_max_left R 0)
  have hsumm : Summable (fun k ↦
      ‖(scrapeTraj P r₀ γ (k + 1)).2 - (scrapeTraj P r₀ γ k).2‖ ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := (max R 0) ^ 2) fun N ↦ ?_
    have h1 := hsq_sum N
    have h2 : ‖(scrapeTraj P r₀ γ N).2‖ ^ 2 ≤ (max R 0) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (scrapeTraj P r₀ γ N).2, le_max_right R 0])
        (hnorm_bound N)
    linarith [sq_nonneg ‖(scrapeTraj P r₀ γ 0).2‖]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsumm.tendsto_atTop_zero (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdist := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg ((scrapeTraj P r₀ γ (k + 1)).2 - (scrapeTraj P r₀ γ k).2)]

/-- **Verlan boundary termination certificate**: when `P_V` reaches a Sion maximizer
`xStar ∈ frontier P_V.kappaSet`, `P_V` is strongly dual, `xStar ∈ P_V.feasibleSet`, and
`Matrix.inferredScattering G₀ e_i xStar` reproduces `xStar` from `e_i`. -/
theorem verlanBoundary_strongDuality_and_inference [DecidableEq n] (P_V : CompactQCQP J n)
    (G₀ : Matrix n n ℂ) (e_i xStar : EuclideanSpace ℂ n)
    (hx_front : xStar ∈ frontier P_V.kappaSet) (hx_max : IsMaxOn P_V.sionFun P_V.kappaSet xStar)
    (hden : ∀ k, (G₀ *ᵥ xStar.ofLp) k + e_i.ofLp k = 0 → xStar.ofLp k = 0) :
    P_V.IsStronglyDual ∧
      xStar ∈ P_V.feasibleSet ∧
      Matrix.inferredScattering G₀ e_i xStar *ᵥ (G₀ *ᵥ xStar.ofLp + e_i.ofLp) = xStar.ofLp := by
  obtain ⟨hx_mem, hx_zero⟩ := mem_kappaSet_and_eval_eq_zero_of_mem_frontier P_V hx_front
  have hx_sion := P_V.isMaxOn_sionFun_mem_sionSet hx_mem hx_max
  have hfeas : xStar ∈ P_V.feasibleSet := by
    have hmem : xStar ∈ {y ∈ P_V.sionSet | P_V.kappaQuad.eval y = 0} := ⟨hx_sion, hx_zero⟩
    rw [P_V.sionSet_inter_kappaZero_eq_feasibleSet_inter_kappaZero] at hmem; exact hmem.1
  exact ⟨P_V.isStronglyDual_of_isMaxOn_sionFun_frontier hx_front hx_max, hfeas,
    Matrix.inferredScattering_mulVec_add G₀ e_i xStar hden⟩

end VerlanProtocols

/-! ### 5. Concrete Non-Degenerate `Fin 2` Verlan Witness -/

section ConcreteWitness

private lemma complexQuad_ofScat_ball_A (α : ℝ) :
    (ComplexQuad.ofScattering (0 : EuclideanSpace ℂ (Fin 2)) ((1 / 2 : ℂ) • 1)
      (α • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1).A = α • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [ComplexQuad.A_ofScattering, Matrix.hermSymm_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring

/-- Concrete non-degenerate `CompactQCQP (Fin 5) (Fin 2)` parametric in contraction factor
`α > 0`: `1 - α ‖x‖² ≥ 0`, `9 |x₁|² - 9 Re(x₁) + 2 ≥ 0`, `Re(x₁) ≤ 1/2`, `Im(x₁) = 0`. -/
def verlanWitnessQCQP {α : ℝ} (hα : 0 < α) (r : EuclideanSpace ℂ (Fin 2)) :
    CompactQCQP (Fin 5) (Fin 2) where
  obj := ⟨r, 0, Matrix.isHermitian_zero, 0⟩
  con
    | 0 => ComplexQuad.ofScattering 0 ((1 / 2 : ℂ) • 1) (α • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1
    | 1 => ⟨WithLp.toLp 2 ![0, (-9 / 2 : ℝ)], Matrix.diagonal ![0, -9], by
        refine Matrix.IsHermitian.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp, 2⟩
    | 2 => ⟨WithLp.toLp 2 ![0, (-1 / 4 : ℝ)], 0, Matrix.isHermitian_zero, 1 / 4⟩
    | 3 => ⟨WithLp.toLp 2 ![0, Complex.I / 2], 0, Matrix.isHermitian_zero, 0⟩
    | 4 => ⟨WithLp.toLp 2 ![0, -Complex.I / 2], 0, Matrix.isHermitian_zero, 0⟩
  κ := ![1, 0, 0, 0, 0]
  κ_nonneg j := by fin_cases j <;> norm_num
  feasible_nonempty := ⟨0, Set.mem_iInter.mpr fun j ↦ by
    fin_cases j <;> simp [ComplexQuad.mem_feasibleSet_iff, ComplexQuad.eval_def]⟩
  compact_kappa := ComplexQuad.isCompact_feasibleSet_of_posDef (by
    rw [ComplexQuad.A_sum, Fin.sum_univ_five]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul, zero_smul, ComplexQuad.A_zero, add_zero, complexQuad_ofScat_ball_A]
    exact Matrix.PosDef.one.smul hα)

private lemma verlanWitness_con0_A {α : ℝ} (hα : 0 < α) (r : EuclideanSpace ℂ (Fin 2)) :
    ((verlanWitnessQCQP hα r).con 0).A = α • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  complexQuad_ofScat_ball_A α

private lemma verlanWitness_con0_eval {α : ℝ} (hα : 0 < α) (r x : EuclideanSpace ℂ (Fin 2)) :
    ((verlanWitnessQCQP hα r).con 0).eval x =
      1 - α * ((x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2 +
        ((x.ofLp 1).re ^ 2 + (x.ofLp 1).im ^ 2)) := by
  have hsm : α • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (α : ℂ) • 1 := by
    ext i j; simp [Complex.real_smul]
  rw [ComplexQuad.eval_def]
  change 2 * (star (ComplexQuad.ofScattering 0 ((1 / 2 : ℂ) • 1)
    (α • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1).s.ofLp ⬝ᵥ x.ofLp).re -
    (star x.ofLp ⬝ᵥ ((verlanWitnessQCQP hα r).con 0).A *ᵥ x.ofLp).re + 1 = _
  rw [ComplexQuad.s_ofScattering, verlanWitness_con0_A, hsm, WithLp.ofLp_zero, Matrix.mulVec_zero,
    star_zero, zero_dotProduct, Complex.zero_re, mul_zero, zero_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply, Complex.star_def,
    Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma verlanWitness_con1_eval {α : ℝ} (hα : 0 < α) (r x : EuclideanSpace ℂ (Fin 2)) :
    ((verlanWitnessQCQP hα r).con 1).eval x =
      9 * ((x.ofLp 1).re ^ 2 + (x.ofLp 1).im ^ 2) - 9 * (x.ofLp 1).re + 2 := by
  rw [ComplexQuad.eval_def]
  simp [verlanWitnessQCQP, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re,
    map_ofNat]; ring

private lemma verlanWitness_con2_eval {α : ℝ} (hα : 0 < α) (r x : EuclideanSpace ℂ (Fin 2)) :
    ((verlanWitnessQCQP hα r).con 2).eval x = 1 / 4 - (1 / 2 : ℝ) * (x.ofLp 1).re := by
  rw [ComplexQuad.eval_def]
  simp [verlanWitnessQCQP, dotProduct, Fin.sum_univ_two, Complex.mul_re, map_ofNat]; ring

private lemma verlanWitness_con3_eval {α : ℝ} (hα : 0 < α) (r x : EuclideanSpace ℂ (Fin 2)) :
    ((verlanWitnessQCQP hα r).con 3).eval x = (x.ofLp 1).im := by
  rw [ComplexQuad.eval_def]
  simp [verlanWitnessQCQP, dotProduct, Fin.sum_univ_two, Complex.mul_re, map_div₀, map_ofNat,
    Complex.conj_I]; ring

private lemma verlanWitness_con4_eval {α : ℝ} (hα : 0 < α) (r x : EuclideanSpace ℂ (Fin 2)) :
    ((verlanWitnessQCQP hα r).con 4).eval x = -(x.ofLp 1).im := by
  rw [ComplexQuad.eval_def]
  simp [verlanWitnessQCQP, dotProduct, Fin.sum_univ_two, Complex.mul_re, map_div₀, map_neg,
    map_ofNat, Complex.conj_I]

private lemma verlanWitness_mem_kappaSet_iff {α : ℝ} (hα : 0 < α) (r x : EuclideanSpace ℂ (Fin 2)) :
    x ∈ (verlanWitnessQCQP hα r).kappaSet ↔
      α * ((x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2 +
        ((x.ofLp 1).re ^ 2 + (x.ofLp 1).im ^ 2)) ≤ 1 := by
  have hkap : (verlanWitnessQCQP hα r).kappaQuad = (verlanWitnessQCQP hα r).con 0 := by
    rw [kappaQuad_def, compositeQuad_def, Fin.sum_univ_five]; simp [verlanWitnessQCQP]
  rw [mem_kappaSet_iff, hkap, verlanWitness_con0_eval]
  constructor <;> intro h <;> linarith

private lemma verlanWitness_obj_eval {α : ℝ} (hα : 0 < α) (r x : EuclideanSpace ℂ (Fin 2)) :
    (verlanWitnessQCQP hα r).obj.eval x =
      2 * ((r.ofLp 0).re * (x.ofLp 0).re + (r.ofLp 0).im * (x.ofLp 0).im +
        (r.ofLp 1).re * (x.ofLp 1).re + (r.ofLp 1).im * (x.ofLp 1).im) := by
  rw [ComplexQuad.eval_def]
  simp [verlanWitnessQCQP, dotProduct, Fin.sum_univ_two, Complex.mul_re]; ring

private lemma verlanWitness_feasible_re1_bound (r x : EuclideanSpace ℂ (Fin 2))
    (hx : x ∈ (verlanWitnessQCQP zero_lt_one r).feasibleSet) :
    (x.ofLp 1).im = 0 ∧ (x.ofLp 1).re ≤ 1 / 3 := by
  rw [mem_feasibleSet_iff] at hx
  have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
  rw [verlanWitness_con1_eval] at h1; rw [verlanWitness_con2_eval] at h2
  rw [verlanWitness_con3_eval] at h3; rw [verlanWitness_con4_eval] at h4
  have him : (x.ofLp 1).im = 0 := by linarith
  rw [him] at h1; refine ⟨him, ?_⟩
  by_contra! hgt; nlinarith [show (x.ofLp 1).re ≤ 1 / 2 by linarith]

private lemma verlanWitness_not_isStronglyDual :
    ¬ (verlanWitnessQCQP zero_lt_one (WithLp.toLp 2 ![(1 / 10 : ℂ), 1])).IsStronglyDual := by
  let r₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 / 10 : ℂ), 1]
  let P₀ := verlanWitnessQCQP zero_lt_one r₀
  have hprimal : P₀.primalVal ≤ ((13 / 15 : ℝ) : EReal) := by
    rw [primalVal_def]; refine iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_
    have hx_kap := P₀.feasibleSet_subset_kappaSet hx
    rw [verlanWitness_mem_kappaSet_iff] at hx_kap
    have hx0_le : (x.ofLp 0).re ≤ 1 := by
      nlinarith [sq_nonneg (x.ofLp 0).im, sq_nonneg (x.ofLp 1).re, sq_nonneg (x.ofLp 1).im]
    obtain ⟨_, hx1_re⟩ := verlanWitness_feasible_re1_bound r₀ x hx
    rw [verlanWitness_obj_eval]; simp [r₀]; linarith
  let xS : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, (1 / 2 : ℂ)]
  have hxS_kap : xS ∈ P₀.kappaSet := by
    rw [verlanWitness_mem_kappaSet_iff]; simp [xS]; norm_num
  have hxS_dual : (1 : EReal) ≤ P₀.sionFun xS := by
    rw [sionFun_def]; refine le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [mem_dualCone_iff] at hφ
    have hre1 : 0 ≤ (star ![0, 1] ⬝ᵥ (P₀.compositeQuad φ).A *ᵥ ![0, 1]).re :=
      (by simpa [P₀, verlanWitnessQCQP] using hφ.2 :
        ((P₀.compositeQuad φ).A).PosSemidef).re_dotProduct_nonneg ![0, 1]
    have hA_diag : (P₀.compositeQuad φ).A = Matrix.diagonal
        ![((φ 0 : ℝ) : ℂ), ((φ 0 - 9 * φ 1 : ℝ) : ℂ)] := by
      rw [A_compositeQuad, Fin.sum_univ_five, verlanWitness_con0_A]
      change _ + φ 1 • Matrix.diagonal ![0, -9] + φ 2 • (0 : Matrix (Fin 2) (Fin 2) ℂ) +
        φ 3 • 0 + φ 4 • 0 = _
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]; ring
    rw [hA_diag] at hre1; simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two] at hre1
    rw [lagrangian_def, Fin.sum_univ_five, verlanWitness_obj_eval, verlanWitness_con0_eval,
      verlanWitness_con1_eval, verlanWitness_con2_eval, verlanWitness_con3_eval,
      verlanWitness_con4_eval]
    simp only [r₀, xS, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.zero_re, Complex.zero_im,
      Complex.one_re, Complex.one_im]
    norm_num; nlinarith [hφ.1 0, hφ.1 1]
  have hdual_ge : (1 : EReal) ≤ P₀.dualVal :=
    hxS_dual.trans (P₀.sionVal_eq_dualVal ▸ P₀.sionVal_def ▸ le_iSup₂_of_le xS hxS_kap le_rfl)
  rw [isStronglyDual_iff]; intro heq; rw [heq] at hdual_ge
  exact (hdual_ge.trans hprimal).not_gt (EReal.coe_lt_coe_iff.mpr (by norm_num))

private lemma verlanWitness_shifted_isStronglyDual :
    (verlanWitnessQCQP zero_lt_one (WithLp.toLp 2 ![(35 / 2 : ℂ), 6])).IsStronglyDual := by
  let r₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(35 / 2 : ℂ), 6]
  let P₁ := verlanWitnessQCQP zero_lt_one r₁
  let x₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(35 / 37 : ℂ), (12 / 37 : ℂ)]
  have hx₁_feas : x₁ ∈ P₁.feasibleSet := by
    rw [mem_feasibleSet_iff]; intro j
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl
    · rw [verlanWitness_con0_eval]; simp [x₁]; norm_num
    · rw [verlanWitness_con1_eval]; simp [x₁]; norm_num
    · rw [verlanWitness_con2_eval]; simp [x₁]; norm_num
    · rw [verlanWitness_con3_eval]; simp [x₁]
    · rw [verlanWitness_con4_eval]; simp [x₁]
  let φ₁ : Fin 5 → ℝ := ![37 / 2, 0, 0, 0, 0]
  have hφ₁_mem : φ₁ ∈ P₁.dualCone := by
    rw [mem_dualCone_iff]; refine ⟨fun j ↦ by fin_cases j <;> norm_num [φ₁], ?_⟩
    rw [show P₁.obj.A = 0 from rfl, zero_add, A_compositeQuad, Fin.sum_univ_five,
      verlanWitness_con0_A]
    simp only [φ₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_smul, add_zero, one_smul]
    exact Matrix.PosDef.posSemidef (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 37 / 2))
  have hdual_le : P₁.dualVal ≤ (37 : EReal) := by
    rw [dualVal_def]; refine iInf₂_le_of_le φ₁ hφ₁_mem (EReal.coe_le_coe_iff.mpr ?_)
    rw [dualFun_def]; refine csSup_le (P₁.kappaSet_nonempty.image _) ?_
    rintro _ ⟨x, _, rfl⟩; dsimp only
    rw [lagrangian_def, Fin.sum_univ_five, verlanWitness_obj_eval, verlanWitness_con0_eval]
    simp [φ₁, r₁]; nlinarith [sq_nonneg ((x.ofLp 0).re - 35 / 37), sq_nonneg (x.ofLp 0).im,
      sq_nonneg ((x.ofLp 1).re - 12 / 37), sq_nonneg (x.ofLp 1).im]
  have hprimal_ge : (37 : EReal) ≤ P₁.primalVal := by
    rw [primalVal_def]
    have hev : P₁.obj.eval x₁ = 37 := by rw [verlanWitness_obj_eval]; simp [r₁, x₁]; norm_num
    exact le_iSup₂_of_le x₁ hx₁_feas (EReal.coe_le_coe_iff.mpr hev.ge)
  rw [isStronglyDual_iff]; exact le_antisymm (hdual_le.trans hprimal_ge) P₁.primalVal_le_dualVal

private lemma verlanWitness_contract_isStronglyDual_and_ball :
    let P_c := verlanWitnessQCQP (show (0 : ℝ) < 16 by norm_num)
      (WithLp.toLp 2 ![(1 / 10 : ℂ), 1])
    P_c.IsStronglyDual ∧
      P_c.kappaSet ⊆ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) (1 / 4) := by
  intro P_c
  have hPc_ball : P_c.kappaSet ⊆ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) (1 / 4) := by
    intro x hx; rw [verlanWitness_mem_kappaSet_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Fin.isValue, Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg x]
  have hkap_sub_feas : ∀ x ∈ P_c.kappaSet, (x.ofLp 1).im = 0 → x ∈ P_c.feasibleSet := by
    intro x hx him; have hx' := (verlanWitness_mem_kappaSet_iff _ _ _).mp hx
    have hx1_hi : (x.ofLp 1).re ≤ 1 / 4 := by
      by_contra! hgt
      nlinarith [sq_nonneg (x.ofLp 0).re, sq_nonneg (x.ofLp 0).im, sq_nonneg (x.ofLp 1).im]
    have hkap0 : P_c.kappaQuad = P_c.con 0 := by
      rw [kappaQuad_def, compositeQuad_def, Fin.sum_univ_five]; simp [P_c, verlanWitnessQCQP]
    rw [mem_feasibleSet_iff]; intro j
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl
    · exact hkap0 ▸ hx
    · rw [verlanWitness_con1_eval, him]; nlinarith [sq_nonneg ((x.ofLp 1).re - 1 / 4)]
    · rw [verlanWitness_con2_eval]; linarith
    · rw [verlanWitness_con3_eval, him]
    · rw [verlanWitness_con4_eval, him, neg_zero]
  obtain ⟨x_opt, hx_opt_mem, hx_opt_max⟩ := P_c.isCompact_kappaSet.exists_isMaxOn
    P_c.kappaSet_nonempty P_c.obj.continuous_eval.continuousOn
  let x_proj : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![x_opt.ofLp 0, ((x_opt.ofLp 1).re : ℂ)]
  have hx_proj_kap : x_proj ∈ P_c.kappaSet := by
    rw [verlanWitness_mem_kappaSet_iff] at hx_opt_mem ⊢
    simp [x_proj]; nlinarith [sq_nonneg (x_opt.ofLp 1).im]
  have hx_proj_feas := hkap_sub_feas x_proj hx_proj_kap (by simp [x_proj])
  have hobj_eq (x : EuclideanSpace ℂ (Fin 2)) :
      P_c.obj.eval x = 1 / 5 * (x.ofLp 0).re + 2 * (x.ofLp 1).re := by
    rw [verlanWitness_obj_eval]; simp; ring
  have hdual_le_primal : P_c.dualVal ≤ P_c.primalVal := by
    let φc : Fin 5 → ℝ := ![0, 0, 0, 0, 0]
    have hφc : φc ∈ P_c.dualCone := by
      rw [mem_dualCone_iff]; refine ⟨fun j ↦ by fin_cases j <;> norm_num [φc], ?_⟩
      rw [show P_c.obj.A = 0 from rfl, zero_add, A_compositeQuad, Fin.sum_univ_five]
      simp [φc, Matrix.PosSemidef.zero]
    have h1 : P_c.dualVal ≤ (P_c.dualFun φc : EReal) := by rw [dualVal_def]; exact iInf₂_le φc hφc
    have h2 : P_c.dualFun φc ≤ P_c.obj.eval x_proj := by
      rw [dualFun_def]; refine csSup_le (P_c.kappaSet_nonempty.image _) ?_
      rintro _ ⟨y, hy, rfl⟩; dsimp only
      rw [lagrangian_def, Fin.sum_univ_five]; simp only [φc, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
      exact (hx_opt_max hy).trans_eq (by rw [hobj_eq, hobj_eq]; simp [x_proj])
    have h3 : (P_c.obj.eval x_proj : EReal) ≤ P_c.primalVal := by
      rw [primalVal_def]; exact le_iSup₂_of_le x_proj hx_proj_feas le_rfl
    exact h1.trans ((EReal.coe_le_coe_iff.mpr h2).trans h3)
  exact ⟨(P_c.isStronglyDual_iff).mpr (le_antisymm hdual_le_primal P_c.primalVal_le_dualVal),
    hPc_ball⟩

/-- **Concrete `Fin 2` Verlan witness (`verlanWitnessQCQP`)**:
1. At `α = 1`, `r₀ = ![1 / 10, 1]` has a strict duality gap (`¬ IsStronglyDual`) with an
   interior Sion maximizer outside `feasibleSet`.
2. Shifting to `r₁ = ![35 / 2, 6]` closes the duality gap (`IsStronglyDual`) at the feasible
   boundary point `![35 / 37, 12 / 37] ∈ frontier kappaSet`.
3. Contracting to `α = 16` collapses `kappaSet` inside `closedBall 0 (1 / 4)` and closes the
   duality gap (`IsStronglyDual`) at `r₀` without changing `r₀`. -/
theorem verlanWitnessQCQP_scrape_and_contract :
    let r₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 / 10 : ℂ), 1]
    let r₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(35 / 2 : ℂ), 6]
    let P₀ := verlanWitnessQCQP zero_lt_one r₀
    let P₁ := verlanWitnessQCQP zero_lt_one r₁
    let P_c := verlanWitnessQCQP (show (0 : ℝ) < 16 by norm_num) r₀
    ¬ P₀.IsStronglyDual ∧ P₁ = P₀.withObjS r₁ ∧ P₁.sionSet = P₀.sionSet ∧
      P₁.IsStronglyDual ∧ P_c.IsStronglyDual ∧
      P_c.kappaSet ⊆ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) (1 / 4) :=
  ⟨verlanWitness_not_isStronglyDual, rfl,
    (verlanWitnessQCQP zero_lt_one _).sionSet_withObjS_eq _,
    verlanWitness_shifted_isStronglyDual,
    verlanWitness_contract_isStronglyDual_and_ball.1,
    verlanWitness_contract_isStronglyDual_and_ball.2⟩
end ConcreteWitness
end CompactQCQP
end Optimization
end
end Papers.arxiv_2504_14083
