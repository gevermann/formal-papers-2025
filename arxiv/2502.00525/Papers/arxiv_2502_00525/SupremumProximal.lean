module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Rivera, Pedro Pérez-Aros,
   Emilio Vilches, "A Projected Variable Smoothing for Weakly Convex Optimization and Supremum
   Functions", arXiv:2502.00525, https://arxiv.org/abs/2502.00525. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2502_00525.SupremumEnvelope

import PaperLib.Optimization.QuasiFejer.Averaged
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Proximity Operators of Supremum Functions of Weakly Convex Quadratics and Affines

Formalizes Sections 5.1, 5.2, and Appendix A.3 of López-Rivera, Pérez-Aros, and Vilches
(`arXiv:2502.00525`):

- **Probability simplex**: uses the canonical carrier `Convex.probSimplex (Fin N)` (`\Delta_N`)
  in `EuclideanSpace ℝ (Fin N)`.
- **Supremum of weakly convex quadratic functions (Section 5.1)**: `quadSupFun`
  (`\eqref{sup_w_1}`), weak convexity with parameter `2` (`isWeaklyConvex_quadSupFun`), auxiliary
  maximization objective `quadAuxObj` (`\eqref{prob_aux_w}`), proximal formula
  (Proposition 5.1), zero-coordinate maximizer
  `isMaxOn_quadAuxObj_single_of_zero`, and strict concavity / uniqueness
  (`strictConcaveOn_quadAuxObj`, `existsUnique_isMaxOn_quadAuxObj`).
- **Closed-form solution of the auxiliary simplex problem (Proposition 5.2, Appendix A.3)**:
  `sortedPrefix`, `exists_quadAuxThreshold`, `quadAuxThreshold` (`\eqref{def_k_w}`), `quadAuxSol`
  (`\eqref{sol_prob_aux_w}`), feasibility `quadAuxSol_mem_probSimplex`, and unique global
  optimality `quadAuxSol_isUniqueMaxOn_quadAuxObj`.
- **Supremum of weakly convex affine-quadratic functions (Section 5.2)**: `affMatrixOp`,
  `affQuadSupFun` (`\eqref{fun_sup_weak}`), weak convexity with parameter `2\sigma`
  (`isWeaklyConvex_affQuadSupFun`), Krasnosel'ski\v{\i}--Mann iteration (`affQuadProxY`,
  `affQuadProxStep`, `affQuadProxCSeq`, `affQuadProxYSeq`), fixed-point characterization
  `mem_activeEnvSet_affQuad_iff_fixedPoint` (`\eqref{carac_c}`), and strong convergence to
  `\mathrm{prox}_{\mu f}(x)` (`tendsto_affQuadProxYSeq_proximalMap`, Proposition 5.3).

## Source correspondence

- Section 5.1: `\eqref{sup_w_1}`, Proposition 5.1,
  `\eqref{prob_aux_w}`, zero-entry / strict concavity remark, Proposition 5.2 and Appendix A.3.
- Section 5.2: `\eqref{fun_sup_weak}`, Proposition 5.3,
  `\eqref{carac_c}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2502_00525

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
open Set Filter Topology PaperLib

public section

noncomputable section

/-! ### Private `EReal`, continuity, Moreau, and Euclidean helpers -/

private lemma coe_ciSup_eq_iSup {ι : Type*} [Nonempty ι] {u : ι → ℝ}
    (hbdd : BddAbove (Set.range u)) : ((⨆ i, u i : ℝ) : EReal) = ⨆ i, (u i : EReal) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.coe_le_coe_iff.2 (le_ciSup hbdd i))
  obtain ⟨M, hM⟩ := hbdd
  have hleM : (⨆ i, (u i : EReal)) ≤ (M : EReal) :=
    iSup_le fun i ↦ EReal.coe_le_coe_iff.2 (hM ⟨i, rfl⟩)
  cases hs : ⨆ i, (u i : EReal) with
  | bot =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hle := le_iSup (fun i ↦ (u i : EReal)) i₀; rw [hs] at hle
    exact absurd (le_bot_iff.1 hle) (EReal.coe_ne_bot _)
  | top => rw [hs] at hleM; exact absurd (top_le_iff.1 hleM) (EReal.coe_ne_top M)
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact ciSup_le fun i ↦ by
      have hle := le_iSup (fun j ↦ (u j : EReal)) i; rwa [hs, EReal.coe_le_coe_iff] at hle

private lemma sSup_const_image {E : Type*} {C : Set E} (hC : C.Nonempty) (r : ℝ) :
    sSup ((fun _ : E ↦ r) '' C) = r := by
  have himg : (fun _ : E ↦ r) '' C = {r} := by
    ext x; simp only [mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ let ⟨c, hc⟩ := hC; ⟨c, hc, hx.symm⟩⟩
  rw [himg, csSup_singleton]

private lemma isProper_coe_real {H : Type*} [Nonempty H] (f : H → ℝ) :
    TauCeti.IsProper (fun x ↦ (f x : EReal)) :=
  TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨Classical.arbitrary H, EReal.coe_ne_top _⟩⟩

private lemma contOn_finset_sum {X ι : Type*} [TopologicalSpace X] {t : Set X} (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cont_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  continuousOn_univ.1 (contOn_finset_sum s f fun i hi ↦ (hf i hi).continuousOn)

private lemma cont_finset_sup' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hse : s.Nonempty
    · rw [show (fun x ↦ (insert a s).sup' hs (fun i ↦ f i x)) =
        fun x ↦ max (f a x) (s.sup' hse (fun i ↦ f i x)) by
        ext x; exact Finset.sup'_insert hse (fun i ↦ f i x)]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hse fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hse
      simpa using hf a (Finset.mem_insert_self a ∅)

private lemma piLp_norm_sq_eq_sum {H : Type*} [NormedAddCommGroup H] {N : ℕ}
    (x : PiLp 2 (fun _ : Fin N ↦ H)) : ‖x‖ ^ 2 = ∑ i : Fin N, ‖x i‖ ^ 2 := by
  simpa using PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ H) x

private lemma norm_sq_convex_comb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y ξ : H) {a b : ℝ} (hab : a + b = 1) :
    ‖a • x + b • y - ξ‖ ^ 2 = a * ‖x - ξ‖ ^ 2 + b * ‖y - ξ‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have hlin : a • x + b • y - ξ = a • (x - ξ) + b • (y - ξ) := by
    calc a • x + b • y - ξ = a • x + b • y - (a + b) • ξ := by rw [hab, one_smul]
      _ = a • (x - ξ) + b • (y - ξ) := by module
  have hsub := norm_sub_sq_real (x - ξ) (y - ξ)
  rw [show (x - ξ) - (y - ξ) = x - y by abel] at hsub
  rw [hlin, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  linear_combination (a * ‖x - ξ‖ ^ 2 + b * ‖y - ξ‖ ^ 2) * hab + a * b * hsub

private lemma tendsto_of_tendsto_toWeakSpace_euclidean {N : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin N)} {c : EuclideanSpace ℝ (Fin N)}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin N)) (u k))
      atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin N)) c))) :
    Tendsto u atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcoord : ∀ i : Fin N, Tendsto (fun k ↦ ‖u k i - c i‖ ^ 2) atTop (𝓝 0) := fun i ↦ by
    have hev : Tendsto (fun k ↦ u k i) atTop (𝓝 (c i)) := by
      simpa using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw)
        (EuclideanSpace.proj i)
    simpa using ((hev.sub_const (c i)).norm).pow 2
  have hsum : ∀ s : Finset (Fin N), Tendsto (fun k ↦ ∑ i ∈ s, ‖u k i - c i‖ ^ 2) atTop (𝓝 0) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp only [Finset.sum_insert ha]; simpa using (hcoord a).add ih
  have hsq : Tendsto (fun k ↦ ‖u k - c‖ ^ 2) atTop (𝓝 0) := by
    rw [show (fun k ↦ ‖u k - c‖ ^ 2) = fun k ↦ ∑ i : Fin N, ‖u k i - c i‖ ^ 2 from
      funext fun k ↦ piLp_norm_sq_eq_sum (u k - c)]
    exact hsum Finset.univ
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private lemma single_apply_eq {N : ℕ} (i j : Fin N) (r : ℝ) :
    (EuclideanSpace.single i r : EuclideanSpace ℝ (Fin N)) j = if j = i then r else 0 := by
  change (Pi.single i r : Fin N → ℝ) j = _; rw [Pi.single_apply]

private lemma moreauEnvelope_and_proximalMap_of_isMin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ρ : ℝ} {f : H → ℝ}
    (hlsc : LowerSemicontinuous (fun z ↦ (f z : EReal)))
    (hwc : NonsmoothOptimization.IsWeaklyConvex ρ f)
    {μ : ℝ≥0} (hμ0 : 0 < μ) (h1ρμ : 0 < 1 - ρ * (μ : ℝ)) {x yStar : H} {val : ℝ}
    (hval : f yStar + ‖x - yStar‖ ^ 2 / (2 * (μ : ℝ)) = val)
    (hge : ∀ y : H, val ≤ f y + ‖x - y‖ ^ 2 / (2 * (μ : ℝ))) :
    TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) μ x = val ∧
      TauCeti.proximalMap (fun z ↦ (f z : EReal)) μ x = yStar := by
  have hmy : TauCeti.moreauYosida (fun z ↦ (f z : EReal)) μ x = (val : EReal) := by
    rw [TauCeti.moreauYosida_eq_iInf]
    refine le_antisymm ((iInf_le _ yStar).trans_eq ?_) (le_iInf fun y ↦ ?_)
    · rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hμ0, dist_eq_norm, ← EReal.coe_add, hval]
    · rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hμ0, dist_eq_norm, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact hge y
  have hprop := isProper_coe_real f
  have hwcE := NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc
  have henv : TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) μ x = val := by
    have hcoe := NonsmoothOptimization.coe_moreauEnvelope_eq_moreauYosida_of_isErealWeaklyConvex
      hprop hlsc hwcE hμ0 h1ρμ x
    rw [hmy, EReal.coe_eq_coe_iff] at hcoe; exact hcoe
  have hres : yStar ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) μ x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida]
    exact ⟨edist_ne_top x yStar, by
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hμ0, dist_eq_norm, ← EReal.coe_add, hval,
        hmy]⟩
  exact ⟨henv,
    ((NonsmoothOptimization.eq_proximalMap_iff_mem_moreauYosidaResolvent_of_isErealWeaklyConvex
      hprop hlsc hwcE hμ0 h1ρμ).2 hres).symm⟩

/-! ### Probability Simplex Helper -/

section ProbabilitySimplex

/-- Every canonical basis vector `EuclideanSpace.single i 1` belongs to
`Convex.probSimplex (Fin N)`. -/
theorem single_mem_probSimplex {N : ℕ} (i : Fin N) :
    EuclideanSpace.single i (1 : ℝ) ∈ Convex.probSimplex (Fin N) := by
  rw [Convex.mem_probSimplex_iff]
  refine ⟨fun j ↦ ?_, by simp⟩
  rw [single_apply_eq]; split_ifs <;> norm_num

private lemma nonempty_probSimplex (N : ℕ) [NeZero N] :
    (Convex.probSimplex (Fin N)).Nonempty :=
  ⟨EuclideanSpace.single 0 1, single_mem_probSimplex 0⟩

end ProbabilitySimplex

/-! ### Section 5.1: Supremum of Weakly Convex Quadratic Functions -/

section QuadSupDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- The supremum of weakly convex quadratic functions
`f(x) = \sup_{p \in \Delta_N} (-\sum_{i=1}^N p_i \|x_i - \xi_i\|^2)` on `H^N`
(Section 5.1, `\eqref{sup_w_1}`). -/
def quadSupFun {N : ℕ} (ξ : PiLp 2 (fun _ : Fin N ↦ H))
    (x : PiLp 2 (fun _ : Fin N ↦ H)) : ℝ :=
  ⨆ p : Convex.probSimplex (Fin N), -(∑ i : Fin N, p.1 i * ‖x i - ξ i‖ ^ 2)

/-- Definitional unfolding of `quadSupFun`. -/
theorem quadSupFun_def {N : ℕ} (ξ x : PiLp 2 (fun _ : Fin N ↦ H)) :
    quadSupFun ξ x =
      ⨆ p : Convex.probSimplex (Fin N), -(∑ i : Fin N, p.1 i * ‖x i - ξ i‖ ^ 2) := by rfl

/-- Evaluation simp lemma for `quadSupFun`. -/
@[simp]
theorem quadSupFun_apply {N : ℕ} (ξ x : PiLp 2 (fun _ : Fin N ↦ H)) :
    quadSupFun ξ x =
      ⨆ p : Convex.probSimplex (Fin N), -(∑ i : Fin N, p.1 i * ‖x i - ξ i‖ ^ 2) := by rfl

/-- Equivalence `\eqref{sup_w_1}`: `quadSupFun ξ x = \max_{1 \le i \le N} (-\|x_i - \xi_i\|^2)`. -/
theorem quadSupFun_eq_sup' {N : ℕ} [NeZero N] (ξ x : PiLp 2 (fun _ : Fin N ↦ H)) :
    quadSupFun ξ x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -‖x i - ξ i‖ ^ 2) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -‖x i - ξ i‖ ^ 2)
  have hle : ∀ p : Convex.probSimplex (Fin N),
      -(∑ i : Fin N, p.1 i * ‖x i - ξ i‖ ^ 2) ≤ M := fun p ↦ by
    have hp := Convex.mem_probSimplex_iff.1 p.2
    calc -(∑ i : Fin N, p.1 i * ‖x i - ξ i‖ ^ 2)
        = ∑ i : Fin N, p.1 i * (-‖x i - ξ i‖ ^ 2) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : Fin N, p.1 i * M := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun j ↦ -‖x j - ξ j‖ ^ 2) (Finset.mem_univ i)) (hp.1 i)
      _ = (∑ i : Fin N, p.1 i) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hp.2, one_mul]
  have hbdd : BddAbove (Set.range fun p : Convex.probSimplex (Fin N) ↦
      -(∑ i : Fin N, p.1 i * ‖x i - ξ i‖ ^ 2)) :=
    ⟨M, by rintro _ ⟨p, rfl⟩; exact hle p⟩
  have : Nonempty (Convex.probSimplex (Fin N)) := (nonempty_probSimplex N).to_subtype
  refine le_antisymm (ciSup_le hle) (Finset.sup'_le _ _ fun i _ ↦ ?_)
  have hval : -(∑ j : Fin N, (EuclideanSpace.single i (1 : ℝ)) j * ‖x j - ξ j‖ ^ 2) =
      -‖x i - ξ i‖ ^ 2 := by simp
  rw [← hval, quadSupFun_apply]
  exact le_ciSup hbdd ⟨EuclideanSpace.single i 1, single_mem_probSimplex i⟩

/-- Continuity of `quadSupFun ξ`. -/
theorem continuous_quadSupFun {N : ℕ} [NeZero N] (ξ : PiLp 2 (fun _ : Fin N ↦ H)) :
    Continuous (quadSupFun ξ) := by
  have heq : quadSupFun ξ =
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -‖x i - ξ i‖ ^ 2) :=
    funext fun x ↦ quadSupFun_eq_sup' ξ x
  rw [heq]
  exact cont_finset_sup' Finset.univ Finset.univ_nonempty _ fun i _ ↦
    ((((PiLp.continuous_apply 2 (fun _ : Fin N ↦ H) i).sub continuous_const).norm).pow 2).neg

/-- Lower semicontinuity of `quadSupFun ξ`. -/
theorem lowerSemicontinuous_quadSupFun {N : ℕ} [NeZero N] (ξ : PiLp 2 (fun _ : Fin N ↦ H)) :
    LowerSemicontinuous (quadSupFun ξ) :=
  (continuous_quadSupFun ξ).lowerSemicontinuous

/-- The auxiliary simplex objective
`\phi(p) = \sum_{i=1}^N \frac{p_i}{2 \mu p_i - 1} \alpha_i` from `\eqref{prob_aux_w}`. -/
def quadAuxObj {N : ℕ} (μ : ℝ) (α : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, (p i / (2 * μ * p i - 1)) * α i

/-- Definitional unfolding of `quadAuxObj`. -/
theorem quadAuxObj_def {N : ℕ} (μ : ℝ) (α : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin N)) :
    quadAuxObj μ α p = ∑ i : Fin N, (p i / (2 * μ * p i - 1)) * α i := by rfl

/-- Evaluation simp lemma for `quadAuxObj`. -/
@[simp]
theorem quadAuxObj_apply {N : ℕ} (μ : ℝ) (α : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin N)) :
    quadAuxObj μ α p = ∑ i : Fin N, (p i / (2 * μ * p i - 1)) * α i := by rfl

private def quadMember {N : ℕ} (ξ : PiLp 2 (fun _ : Fin N ↦ H))
    (p : EuclideanSpace ℝ (Fin N)) (x : PiLp 2 (fun _ : Fin N ↦ H)) : ℝ :=
  -(∑ i : Fin N, p i * ‖x i - ξ i‖ ^ 2)

private lemma lsc_quadMember {N : ℕ} (ξ : PiLp 2 (fun _ : Fin N ↦ H))
    (p : EuclideanSpace ℝ (Fin N)) :
    LowerSemicontinuous (fun z ↦ (quadMember ξ p z : EReal)) :=
  (continuous_coe_real_ereal.comp
    (cont_finset_sum Finset.univ _ fun i _ ↦ continuous_const.mul
      ((((PiLp.continuous_apply 2 (fun _ : Fin N ↦ H) i).sub continuous_const).norm).pow 2)).neg
    ).lowerSemicontinuous

private lemma coe_quadSupFun_eq_familySup {N : ℕ} [NeZero N]
    (ξ x : PiLp 2 (fun _ : Fin N ↦ H)) :
    (quadSupFun ξ x : EReal) =
      familySup (Convex.probSimplex (Fin N)) (fun p y ↦ (quadMember ξ p y : EReal)) x := by
  have : Nonempty (Convex.probSimplex (Fin N)) := (nonempty_probSimplex N).to_subtype
  have hbdd : BddAbove (Set.range fun p : Convex.probSimplex (Fin N) ↦ quadMember ξ p.1 x) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; simp only [quadMember, Left.neg_nonpos_iff]
           exact Finset.sum_nonneg fun i _ ↦
             mul_nonneg ((Convex.mem_probSimplex_iff.1 p.2).1 i) (sq_nonneg _)⟩
  rw [quadSupFun_apply, familySup_apply]
  exact coe_ciSup_eq_iSup hbdd

end QuadSupDefs

section QuadSupProp51

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isWeaklyConvex_quadMember {N : ℕ} (ξ : PiLp 2 (fun _ : Fin N ↦ H))
    {p : EuclideanSpace ℝ (Fin N)} (hp : p ∈ Convex.probSimplex (Fin N)) :
    NonsmoothOptimization.IsWeaklyConvex 2 (quadMember ξ p) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [quadMember, smul_eq_mul, piLp_norm_sq_eq_sum]
  have hterm : ∀ i : Fin N,
      -(p i * ‖(a • x + b • y) i - ξ i‖ ^ 2) + ‖(a • x + b • y) i‖ ^ 2 ≤
        a * (-(p i * ‖x i - ξ i‖ ^ 2) + ‖x i‖ ^ 2) +
          b * (-(p i * ‖y i - ξ i‖ ^ 2) + ‖y i‖ ^ 2) := fun i ↦ by
    have h1 := norm_sq_convex_comb (x i) (y i) (ξ i) hab
    have h2 := norm_sq_convex_comb (x i) (y i) (0 : H) hab; simp only [sub_zero] at h2
    change -(p i * ‖a • x i + b • y i - ξ i‖ ^ 2) + ‖a • x i + b • y i‖ ^ 2 ≤ _
    rw [h1, h2]
    have hnn : 0 ≤ a * b * ‖x i - y i‖ ^ 2 := by positivity
    nlinarith [Convex.coord_le_one_of_mem_probSimplex hp i]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum; linarith

/-- **Weak convexity of `quadSupFun`** (Proposition 5.1):
`quadSupFun ξ` is `2`-weakly convex on `H^N`. -/
theorem isWeaklyConvex_quadSupFun {N : ℕ} [NeZero N] (ξ : PiLp 2 (fun _ : Fin N ↦ H)) :
    NonsmoothOptimization.IsWeaklyConvex 2 (quadSupFun ξ) := by
  rw [← NonsmoothOptimization.isErealWeaklyConvex_coe_iff]
  have heq : (fun z ↦ (quadSupFun ξ z : EReal)) =
      familySup (Convex.probSimplex (Fin N)) (fun p y ↦ (quadMember ξ p y : EReal)) :=
    funext fun z ↦ coe_quadSupFun_eq_familySup ξ z
  rw [heq]
  have hres := isErealWeaklyConvex_familySup (E := EuclideanSpace ℝ (Fin N))
    (H := PiLp 2 (fun _ : Fin N ↦ H)) (nonempty_probSimplex N) (ρ := fun _ ↦ (2 : ℝ))
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ isProper_coe_real _) (fun p _ ↦ lsc_quadMember ξ p)
    (fun p hp ↦ NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2
      (isWeaklyConvex_quadMember ξ hp))
    (by rw [← heq]; exact isProper_coe_real _) ⟨2, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  simpa [sSup_const_image (nonempty_probSimplex N) (2 : ℝ)] using hres.2.2.1

/-- **Attainment of `\eqref{prob_aux_w}`** (Proposition 5.1):
for `0 < μ < 1 / 2`, `quadAuxObj μ α` attains its maximum on `Convex.probSimplex (Fin N)`. -/
theorem exists_isMaxOn_quadAuxObj {N : ℕ} [NeZero N] {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    (α : Fin N → ℝ) :
    ∃ p ∈ Convex.probSimplex (Fin N), IsMaxOn (quadAuxObj μ α) (Convex.probSimplex (Fin N)) p := by
  have hcont : ContinuousOn (quadAuxObj μ α) (Convex.probSimplex (Fin N)) :=
    contOn_finset_sum Finset.univ _ fun i _ ↦
      ContinuousOn.mul (ContinuousOn.div (EuclideanSpace.proj i).continuous.continuousOn
        ((continuousOn_const.mul (EuclideanSpace.proj i).continuous.continuousOn).sub
          continuousOn_const) fun p hp ↦
        (show 2 * μ * p i - 1 < 0 by nlinarith [Convex.coord_le_one_of_mem_probSimplex hp i]).ne)
        continuousOn_const
  exact (Convex.isCompact_probSimplex (Fin N)).exists_isMaxOn (nonempty_probSimplex N) hcont

private lemma quadMember_moreau_and_prox [CompleteSpace H] {N : ℕ}
    (ξ : PiLp 2 (fun _ : Fin N ↦ H)) {μ : ℝ≥0} (hμ0 : 0 < μ) (hμ1 : (μ : ℝ) < 1 / 2)
    {p : EuclideanSpace ℝ (Fin N)} (hp : p ∈ Convex.probSimplex (Fin N))
    (x : PiLp 2 (fun _ : Fin N ↦ H)) :
    let yStar : PiLp 2 (fun _ : Fin N ↦ H) := WithLp.toLp 2 fun i : Fin N ↦
      (1 - 2 * (μ : ℝ) * p i)⁻¹ • (x i - (2 * (μ : ℝ) * p i) • ξ i)
    TauCeti.moreauEnvelope (fun z ↦ (quadMember ξ p z : EReal)) μ x =
        quadAuxObj (μ : ℝ) (fun i ↦ ‖x i - ξ i‖ ^ 2) p ∧
      TauCeti.proximalMap (fun z ↦ (quadMember ξ p z : EReal)) μ x = yStar := by
  intro yStar
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ0
  have h1m_pos : ∀ i : Fin N, 0 < 1 - 2 * (μ : ℝ) * p i := fun i ↦ by
    nlinarith [Convex.coord_le_one_of_mem_probSimplex hp i]
  have hdecomp : ∀ y : PiLp 2 (fun _ : Fin N ↦ H),
      quadMember ξ p y + ‖x - y‖ ^ 2 / (2 * (μ : ℝ)) =
        (∑ i : Fin N, ((1 - 2 * (μ : ℝ) * p i) / (2 * (μ : ℝ))) * ‖y i - yStar i‖ ^ 2) +
          quadAuxObj (μ : ℝ) (fun i ↦ ‖x i - ξ i‖ ^ 2) p := fun y ↦ by
    rw [quadMember, quadAuxObj_apply, piLp_norm_sq_eq_sum (x - y), Finset.sum_div,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1m := h1m_pos i
    have hcoeff1 : -p i + (2 * (μ : ℝ))⁻¹ = (1 - 2 * (μ : ℝ) * p i) / (2 * (μ : ℝ)) := by
      field_simp [hμ_pos.ne']; ring
    have hsq := TauCeti.mul_norm_sq_add_mul_norm_sub_sq (a := -p i) (b := (2 * (μ : ℝ))⁻¹)
      (by rw [hcoeff1]; exact (div_pos h1m (by positivity)).ne') (x i - ξ i) (y i - ξ i)
    have hcoeff2 : (2 * (μ : ℝ))⁻¹ / (-p i + (2 * (μ : ℝ))⁻¹) = (1 - 2 * (μ : ℝ) * p i)⁻¹ := by
      rw [hcoeff1]; field_simp [hμ_pos.ne', h1m.ne']
    have hcoeff3 : (-p i) * (2 * (μ : ℝ))⁻¹ / (-p i + (2 * (μ : ℝ))⁻¹) =
        p i / (2 * (μ : ℝ) * p i - 1) := by
      rw [hcoeff1, show 2 * (μ : ℝ) * p i - 1 = -(1 - 2 * (μ : ℝ) * p i) by ring]
      field_simp [hμ_pos.ne', h1m.ne']
    have hcenter : (y i - ξ i) - (1 - 2 * (μ : ℝ) * p i)⁻¹ • (x i - ξ i) = y i - yStar i := by
      have hξ : ξ i = (1 - 2 * (μ : ℝ) * p i)⁻¹ • ((1 - 2 * (μ : ℝ) * p i) • ξ i) := by
        rw [smul_smul, inv_mul_cancel₀ h1m.ne', one_smul]
      change (y i - ξ i) - (1 - 2 * (μ : ℝ) * p i)⁻¹ • (x i - ξ i) =
        y i - (1 - 2 * (μ : ℝ) * p i)⁻¹ • (x i - (2 * (μ : ℝ) * p i) • ξ i)
      calc (y i - ξ i) - (1 - 2 * (μ : ℝ) * p i)⁻¹ • (x i - ξ i)
          = y i - ((1 - 2 * (μ : ℝ) * p i)⁻¹ • ((1 - 2 * (μ : ℝ) * p i) • ξ i) +
              (1 - 2 * (μ : ℝ) * p i)⁻¹ • (x i - ξ i)) := by nth_rw 1 [hξ]; abel
        _ = y i - (1 - 2 * (μ : ℝ) * p i)⁻¹ • ((1 - 2 * (μ : ℝ) * p i) • ξ i + (x i - ξ i)) := by
            rw [← smul_add]
        _ = _ := by congr 2; module
    rw [show (x i - ξ i) - (y i - ξ i) = x i - y i by abel, hcoeff2, hcoeff3, hcoeff1,
      hcenter] at hsq
    simp only [PiLp.sub_apply]; rw [div_eq_inv_mul (‖x i - y i‖ ^ 2) (2 * (μ : ℝ))]; linarith [hsq]
  refine moreauEnvelope_and_proximalMap_of_isMin (lsc_quadMember ξ p)
    (isWeaklyConvex_quadMember ξ hp) hμ0 (by linarith) (by rw [hdecomp yStar]; simp) fun y ↦ ?_
  rw [hdecomp y]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (div_nonneg (h1m_pos i).le (mul_nonneg zero_le_two hμ_pos.le))
      (sq_nonneg ‖y i - yStar i‖)]

/-- **Proposition 5.1**: for `0 < μ < 1 / 2`, `x ∈ H^N`, and any
maximizer `pBar ∈ Convex.probSimplex (Fin N)` of `quadAuxObj μ (fun i ↦ ‖x i - ξ i‖ ^ 2)` on
`Convex.probSimplex (Fin N)`, the `i`-th coordinate of `\mathrm{prox}_{\mu f}(x)` equals
`(1 - 2 \mu \bar{p}_i)^{-1} (x_i - 2 \mu \bar{p}_i \xi_i)`. -/
theorem proximalMap_quadSupFun_eq [CompleteSpace H] {N : ℕ} [NeZero N]
    (ξ : PiLp 2 (fun _ : Fin N ↦ H)) {μ : ℝ≥0} (hμ0 : 0 < μ) (hμ1 : (μ : ℝ) < 1 / 2)
    (x : PiLp 2 (fun _ : Fin N ↦ H)) {pBar : EuclideanSpace ℝ (Fin N)}
    (hpBar : pBar ∈ Convex.probSimplex (Fin N))
    (hmax : IsMaxOn (quadAuxObj (μ : ℝ) (fun i ↦ ‖x i - ξ i‖ ^ 2))
      (Convex.probSimplex (Fin N)) pBar) :
    ∀ i : Fin N,
      (TauCeti.proximalMap (fun z ↦ (quadSupFun ξ z : EReal)) μ x) i =
        (1 - 2 * (μ : ℝ) * pBar i)⁻¹ • (x i - (2 * (μ : ℝ) * pBar i) • ξ i) := by
  let g : EuclideanSpace ℝ (Fin N) → PiLp 2 (fun _ : Fin N ↦ H) → EReal :=
    fun p z ↦ (quadMember ξ p z : EReal)
  have hf_eq : (fun z ↦ (quadSupFun ξ z : EReal)) = familySup (Convex.probSimplex (Fin N)) g :=
    funext fun z ↦ coe_quadSupFun_eq_familySup ξ z
  have hprop_c : ∀ p ∈ Convex.probSimplex (Fin N), TauCeti.IsProper (g p) :=
    fun _ _ ↦ isProper_coe_real _
  have hlsc : ∀ p ∈ Convex.probSimplex (Fin N), LowerSemicontinuous (g p) :=
    fun p _ ↦ lsc_quadMember ξ p
  have hwc : ∀ p ∈ Convex.probSimplex (Fin N),
      NonsmoothOptimization.IsErealWeaklyConvex 2 (g p) := fun p hp ↦
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 (isWeaklyConvex_quadMember ξ hp)
  have hprop : TauCeti.IsProper (familySup (Convex.probSimplex (Fin N)) g) := by
    rw [← hf_eq]; exact isProper_coe_real _
  have hbdd : BddAbove
      ((fun _ : EuclideanSpace ℝ (Fin N) ↦ (2 : ℝ)) '' Convex.probSimplex (Fin N)) :=
    ⟨2, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hconc : ∀ z : PiLp 2 (fun _ : Fin N ↦ H), ∀ p₁ ∈ Convex.probSimplex (Fin N),
      ∀ p₂ ∈ Convex.probSimplex (Fin N),
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (a : EReal) * g p₁ z + (b : EReal) * g p₂ z ≤ g (a • p₁ + b • p₂) z := by
    intro z p₁ _ p₂ _ a b _ _ _
    simp only [g, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, quadMember,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact le_of_eq (by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]; ring)
  have hρμ : sSup ((fun _ : EuclideanSpace ℝ (Fin N) ↦ (2 : ℝ)) ''
      Convex.probSimplex (Fin N)) * (μ : ℝ) < 1 :=
    by rw [sSup_const_image (nonempty_probSimplex N) (2 : ℝ)]; linarith
  obtain ⟨hsup_env, hbdd_env⟩ := moreauEnvelope_familySup_eq_iSup (nonempty_probSimplex N)
    (Convex.convex_probSimplex (Fin N)) (fun _ _ ↦ by norm_num) hprop_c hlsc hwc hprop hbdd
    hconc hμ0 hρμ x
  have hact : pBar ∈ activeEnvSet (Convex.probSimplex (Fin N)) g μ x := by
    have : Nonempty (Convex.probSimplex (Fin N)) := (nonempty_probSimplex N).to_subtype
    rw [mem_activeEnvSet_iff, hsup_env]
    refine ⟨hpBar, le_antisymm (ciSup_le fun p ↦ ?_) (le_ciSup hbdd_env ⟨pBar, hpBar⟩)⟩
    rw [(quadMember_moreau_and_prox ξ hμ0 hμ1 p.2 x).1,
      (quadMember_moreau_and_prox ξ hμ0 hμ1 hpBar x).1]
    exact hmax p.2
  rw [hf_eq, proximalMap_familySup_eq hprop_c hlsc hwc hprop hbdd hμ0 hρμ hact,
    (quadMember_moreau_and_prox ξ hμ0 hμ1 hpBar x).2]
  intro i; rfl

end QuadSupProp51

section QuadAuxProperties

/-- Zero-coordinate remark (Section 5.1): if `α i = 0`, `α ≥ 0`, and `0 < μ < 1 / 2`, then
`EuclideanSpace.single i 1` maximizes `quadAuxObj μ α` on `Convex.probSimplex (Fin N)`. -/
theorem isMaxOn_quadAuxObj_single_of_zero {N : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) {i : Fin N} (hi : α i = 0) :
    IsMaxOn (quadAuxObj μ α) (Convex.probSimplex (Fin N)) (EuclideanSpace.single i 1) := by
  intro p hp; change quadAuxObj μ α p ≤ quadAuxObj μ α (EuclideanSpace.single i 1)
  have hsingle : quadAuxObj μ α (EuclideanSpace.single i 1) = 0 := by
    rw [quadAuxObj_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [single_apply_eq]; by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  rw [hsingle, quadAuxObj_apply]; refine Finset.sum_nonpos fun j _ ↦ ?_
  have hden : 2 * μ * p j - 1 < 0 := by nlinarith [Convex.coord_le_one_of_mem_probSimplex hp j]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonneg_of_nonpos ((Convex.mem_probSimplex_iff.1 hp).1 j) hden.le) (hα j)

private lemma scalar_quadAux_strict_concave {μ : ℝ} (t₁ t₂ : ℝ) {a b : ℝ}
    (hμ0 : 0 < μ) (ht₁ : 2 * μ * t₁ < 1) (ht₂ : 2 * μ * t₂ < 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * (t₁ / (2 * μ * t₁ - 1)) + b * (t₂ / (2 * μ * t₂ - 1)) ≤
      (a * t₁ + b * t₂) / (2 * μ * (a * t₁ + b * t₂) - 1) ∧
    (t₁ ≠ t₂ →
      a * (t₁ / (2 * μ * t₁ - 1)) + b * (t₂ / (2 * μ * t₂ - 1)) <
        (a * t₁ + b * t₂) / (2 * μ * (a * t₁ + b * t₂) - 1)) := by
  set u₁ : ℝ := 1 - 2 * μ * t₁; set u₂ : ℝ := 1 - 2 * μ * t₂
  have hu₁ : 0 < u₁ := sub_pos.2 ht₁; have hu₂ : 0 < u₂ := sub_pos.2 ht₂
  have hu_comb : 1 - 2 * μ * (a * t₁ + b * t₂) = a * u₁ + b * u₂ := by
    dsimp only [u₁, u₂]; linear_combination -hab
  have hu_pos : 0 < a * u₁ + b * u₂ := by positivity
  have hid : (a * t₁ + b * t₂) / (2 * μ * (a * t₁ + b * t₂) - 1) -
      (a * (t₁ / (2 * μ * t₁ - 1)) + b * (t₂ / (2 * μ * t₂ - 1))) =
      2 * μ * a * b * (t₁ - t₂) ^ 2 / (u₁ * u₂ * (a * u₁ + b * u₂)) := by
    rw [show 2 * μ * t₁ - 1 = -u₁ by dsimp only [u₁]; ring,
      show 2 * μ * t₂ - 1 = -u₂ by dsimp only [u₂]; ring,
      show 2 * μ * (a * t₁ + b * t₂) - 1 = -(a * u₁ + b * u₂) by linarith [hu_comb]]
    field_simp [hu₁.ne', hu₂.ne', hu_pos.ne']
    dsimp only [u₁, u₂]; rw [show a = 1 - b by linarith]; ring
  refine ⟨?_, fun hne ↦ ?_⟩
  · have hnn : 0 ≤ 2 * μ * a * b * (t₁ - t₂) ^ 2 / (u₁ * u₂ * (a * u₁ + b * u₂)) := by positivity
    linarith
  · have hsq : 0 < (t₁ - t₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
    have hpos : 0 < 2 * μ * a * b * (t₁ - t₂) ^ 2 / (u₁ * u₂ * (a * u₁ + b * u₂)) := by positivity
    linarith

/-- **Strict concavity of `quadAuxObj`** (Section 5.1): if `α i > 0` for all `i` and
`0 < μ < 1 / 2`, then `quadAuxObj μ α` is strictly concave on `Convex.probSimplex (Fin N)`. -/
theorem strictConcaveOn_quadAuxObj {N : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) :
    StrictConcaveOn ℝ (Convex.probSimplex (Fin N)) (quadAuxObj μ α) := by
  refine ⟨Convex.convex_probSimplex (Fin N), fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, p i ≠ q i := by
    by_contra! hall; exact hpq (by ext i; exact hall i)
  simp only [quadAuxObj_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have h1 := (scalar_quadAux_strict_concave (p i) (q i) hμ0
      (by nlinarith [Convex.coord_le_one_of_mem_probSimplex hp i])
      (by nlinarith [Convex.coord_le_one_of_mem_probSimplex hq i]) ha hb hab).1
    linarith [mul_le_mul_of_nonneg_right h1 (hα i).le]
  · have h1 := (scalar_quadAux_strict_concave (p i₀) (q i₀) hμ0
      (by nlinarith [Convex.coord_le_one_of_mem_probSimplex hp i₀])
      (by nlinarith [Convex.coord_le_one_of_mem_probSimplex hq i₀]) ha hb hab).2 hi₀
    linarith [mul_lt_mul_of_pos_right h1 (hα i₀)]

/-- **Unique maximizer of `\eqref{prob_aux_w}`** (Section 5.1): if `α i > 0` for all `i` and
`0 < μ < 1 / 2`, then `quadAuxObj μ α` has a unique maximizer on `Convex.probSimplex (Fin N)`. -/
theorem existsUnique_isMaxOn_quadAuxObj {N : ℕ} [NeZero N] {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) :
    ∃! p : EuclideanSpace ℝ (Fin N),
      p ∈ Convex.probSimplex (Fin N) ∧ IsMaxOn (quadAuxObj μ α) (Convex.probSimplex (Fin N)) p := by
  obtain ⟨p, hp, hmax⟩ := exists_isMaxOn_quadAuxObj hμ0 hμ1 α
  refine ⟨p, ⟨hp, hmax⟩, fun q ⟨hq, hqmax⟩ ↦ ?_⟩; by_contra hne
  have hsc := (strictConcaveOn_quadAuxObj hμ0 hμ1 hα).2 hq hp hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hle1 : quadAuxObj μ α ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p) ≤ quadAuxObj μ α p :=
    hmax (Convex.convex_probSimplex (Fin N) hq hp (by norm_num) (by norm_num) (by norm_num))
  have heq : quadAuxObj μ α q = quadAuxObj μ α p := le_antisymm (hmax hq) (hqmax hp)
  simp only [smul_eq_mul] at hsc; linarith

/-! ### Proposition 5.2 and Appendix A.3: Closed-Form Simplex Solution -/

/-- The sorted prefix set `I_i = \{\ell_1, \ldots, \ell_i\}` (in 0-based indexing,
`\{j : (\ell^{-1}(j)) < i\}`) for a permutation `ℓ` of `Fin N` (Proposition 5.2). -/
def sortedPrefix {N : ℕ} (ℓ : Equiv.Perm (Fin N)) (i : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ (ℓ.symm j).1 < i

/-- Definitional unfolding of `sortedPrefix`. -/
theorem sortedPrefix_def {N : ℕ} (ℓ : Equiv.Perm (Fin N)) (i : ℕ) :
    sortedPrefix ℓ i = Finset.univ.filter fun j ↦ (ℓ.symm j).1 < i := by rfl

/-- Membership characterization of `sortedPrefix`. -/
@[simp]
theorem mem_sortedPrefix_iff {N : ℕ} {ℓ : Equiv.Perm (Fin N)} {i : ℕ} {j : Fin N} :
    j ∈ sortedPrefix ℓ i ↔ (ℓ.symm j).1 < i := by simp [sortedPrefix_def]

/-- `sortedPrefix ℓ 0` is empty (`I_0 = \emptyset`). -/
@[simp]
theorem sortedPrefix_zero {N : ℕ} (ℓ : Equiv.Perm (Fin N)) : sortedPrefix ℓ 0 = ∅ := by
  ext j; simp

/-- Cardinality of `sortedPrefix ℓ i` is `i` whenever `i ≤ N`. -/
theorem card_sortedPrefix {N : ℕ} (ℓ : Equiv.Perm (Fin N)) {i : ℕ} (hi : i ≤ N) :
    (sortedPrefix ℓ i).card = i := by
  have heq : sortedPrefix ℓ i = (Finset.range i).attach.image fun r ↦
      ℓ ⟨r.1, lt_of_lt_of_le (Finset.mem_range.1 r.2) hi⟩ := by
    ext j
    simp only [mem_sortedPrefix_iff, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun hj ↦ ⟨(ℓ.symm j).1, Finset.mem_range.2 hj, by simp⟩,
      fun ⟨r, hr, h⟩ ↦ h ▸ by simpa using Finset.mem_range.1 hr⟩
  rw [heq, Finset.card_image_of_injective _ fun r₁ r₂ h ↦
    Subtype.ext (congrArg Fin.val (ℓ.injective h))]; simp

/-- Cardinality of `(sortedPrefix ℓ i)ᶜ` is `N - i` whenever `i ≤ N`. -/
theorem card_compl_sortedPrefix {N : ℕ} (ℓ : Equiv.Perm (Fin N)) {i : ℕ} (hi : i ≤ N) :
    (sortedPrefix ℓ i)ᶜ.card = N - i := by
  rw [Finset.card_compl, Fintype.card_fin, card_sortedPrefix ℓ hi]

/-- Existence of the threshold index in `\eqref{def_k_w}` (witnessed by `i = N - 1`,
Appendix A.3). -/
theorem exists_quadAuxThreshold {N : ℕ} [NeZero N] {μ : ℝ} (hμ0 : 0 < μ)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (ℓ : Equiv.Perm (Fin N)) :
    ∃ i : ℕ, ∃ hi : i < N,
      ((N - i : ℝ) - 2 * μ) * Real.sqrt (α (ℓ ⟨i, hi⟩)) <
        ∑ j ∈ (sortedPrefix ℓ i)ᶜ, Real.sqrt (α j) := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hi : N - 1 < N := Nat.sub_lt hN_pos Nat.one_pos
  refine ⟨N - 1, hi, ?_⟩
  have hcompl : (sortedPrefix ℓ (N - 1))ᶜ = {ℓ ⟨N - 1, hi⟩} := by
    ext j; simp only [Finset.mem_compl, mem_sortedPrefix_iff, not_lt, Finset.mem_singleton]
    refine ⟨fun h ↦ (ℓ.symm_apply_eq).1 (Fin.ext (by dsimp only; have := (ℓ.symm j).2; omega)),
      fun h ↦ by subst h; simp⟩
  rw [hcompl, Finset.sum_singleton, show ((N : ℝ) - ((N - 1 : ℕ) : ℝ)) = 1 by
    rw [Nat.cast_sub hN_pos, Nat.cast_one]; ring]
  nlinarith [Real.sqrt_pos.2 (hα (ℓ ⟨N - 1, hi⟩))]

/-- The threshold index `k` from `\eqref{def_k_w}` (Proposition 5.2). -/
def quadAuxThreshold {N : ℕ} (μ : ℝ) (α : Fin N → ℝ) (ℓ : Equiv.Perm (Fin N)) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, ∃ hi : i < N,
      ((N - i : ℝ) - 2 * μ) * Real.sqrt (α (ℓ ⟨i, hi⟩)) <
        ∑ j ∈ (sortedPrefix ℓ i)ᶜ, Real.sqrt (α j)
    then Nat.find h else 0

/-- Definitional unfolding of `quadAuxThreshold`. -/
theorem quadAuxThreshold_def {N : ℕ} (μ : ℝ) (α : Fin N → ℝ) (ℓ : Equiv.Perm (Fin N)) :
    quadAuxThreshold μ α ℓ = by
      classical
      exact if h : ∃ i : ℕ, ∃ hi : i < N,
          ((N - i : ℝ) - 2 * μ) * Real.sqrt (α (ℓ ⟨i, hi⟩)) <
            ∑ j ∈ (sortedPrefix ℓ i)ᶜ, Real.sqrt (α j)
        then Nat.find h else 0 := by rfl

private lemma quadAuxThreshold_eq_find {N : ℕ} [NeZero N] {μ : ℝ} (hμ0 : 0 < μ)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (ℓ : Equiv.Perm (Fin N)) :
    quadAuxThreshold μ α ℓ = Nat.find (exists_quadAuxThreshold hμ0 hα ℓ) := by
  classical
  rw [quadAuxThreshold_def]; split_ifs with h
  · rfl
  · exact absurd (exists_quadAuxThreshold hμ0 hα ℓ) h

/-- Upper bound `quadAuxThreshold μ α ℓ < N`. -/
theorem quadAuxThreshold_lt {N : ℕ} [NeZero N] {μ : ℝ} (hμ0 : 0 < μ)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (ℓ : Equiv.Perm (Fin N)) :
    quadAuxThreshold μ α ℓ < N := by
  classical
  rw [quadAuxThreshold_eq_find hμ0 hα ℓ]
  exact (Nat.find_spec (exists_quadAuxThreshold hμ0 hα ℓ)).1

/-- Threshold inequality satisfied by `k = quadAuxThreshold μ α ℓ`. -/
theorem quadAuxThreshold_spec {N : ℕ} [NeZero N] {μ : ℝ} (hμ0 : 0 < μ)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (ℓ : Equiv.Perm (Fin N)) :
    ((N - quadAuxThreshold μ α ℓ : ℝ) - 2 * μ) *
        Real.sqrt (α (ℓ ⟨quadAuxThreshold μ α ℓ, quadAuxThreshold_lt hμ0 hα ℓ⟩)) <
      ∑ j ∈ (sortedPrefix ℓ (quadAuxThreshold μ α ℓ))ᶜ, Real.sqrt (α j) := by
  classical
  have hex := exists_quadAuxThreshold hμ0 hα ℓ
  have heq : quadAuxThreshold μ α ℓ = Nat.find hex := quadAuxThreshold_eq_find hμ0 hα ℓ
  rw [show (⟨quadAuxThreshold μ α ℓ, quadAuxThreshold_lt hμ0 hα ℓ⟩ : Fin N) =
    ⟨Nat.find hex, (Nat.find_spec hex).1⟩ from Fin.ext heq]
  simpa only [heq] using (Nat.find_spec hex).2

/-- Minimality of `quadAuxThreshold μ α ℓ`: every smaller index violates the strict inequality. -/
theorem quadAuxThreshold_min {N : ℕ} [NeZero N] {μ : ℝ} (hμ0 : 0 < μ)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (ℓ : Equiv.Perm (Fin N))
    {i : ℕ} (hi_lt : i < quadAuxThreshold μ α ℓ) (hi : i < N) :
    ∑ j ∈ (sortedPrefix ℓ i)ᶜ, Real.sqrt (α j) ≤
      ((N - i : ℝ) - 2 * μ) * Real.sqrt (α (ℓ ⟨i, hi⟩)) := by
  classical
  rw [quadAuxThreshold_eq_find hμ0 hα ℓ] at hi_lt
  have hmin := Nat.find_min (exists_quadAuxThreshold hμ0 hα ℓ) hi_lt
  push Not at hmin; exact hmin hi

/-- The closed-form solution `\bar{p}` from `\eqref{sol_prob_aux_w}` (Proposition 5.2). -/
def quadAuxSol {N : ℕ} (μ : ℝ) (α : Fin N → ℝ) (ℓ : Equiv.Perm (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  let k := quadAuxThreshold μ α ℓ
  WithLp.toLp 2 fun i : Fin N ↦
    if i ∈ sortedPrefix ℓ k then 0
    else (1 / (2 * μ)) *
      (1 - (((N - k : ℝ) - 2 * μ) * Real.sqrt (α i)) /
        ∑ j ∈ (sortedPrefix ℓ k)ᶜ, Real.sqrt (α j))

/-- Definitional unfolding of `quadAuxSol`. -/
theorem quadAuxSol_def {N : ℕ} (μ : ℝ) (α : Fin N → ℝ) (ℓ : Equiv.Perm (Fin N)) :
    quadAuxSol μ α ℓ =
      let k := quadAuxThreshold μ α ℓ
      WithLp.toLp 2 fun i : Fin N ↦
        if i ∈ sortedPrefix ℓ k then 0
        else (1 / (2 * μ)) *
          (1 - (((N - k : ℝ) - 2 * μ) * Real.sqrt (α i)) /
            ∑ j ∈ (sortedPrefix ℓ k)ᶜ, Real.sqrt (α j)) := by rfl

/-- Coordinate evaluation of `quadAuxSol`. -/
@[simp]
theorem quadAuxSol_apply {N : ℕ} (μ : ℝ) (α : Fin N → ℝ) (ℓ : Equiv.Perm (Fin N)) (i : Fin N) :
    quadAuxSol μ α ℓ i =
      if i ∈ sortedPrefix ℓ (quadAuxThreshold μ α ℓ) then 0
      else (1 / (2 * μ)) *
        (1 - (((N - quadAuxThreshold μ α ℓ : ℝ) - 2 * μ) * Real.sqrt (α i)) /
          ∑ j ∈ (sortedPrefix ℓ (quadAuxThreshold μ α ℓ))ᶜ, Real.sqrt (α j)) := by rfl

/-- Feasibility of `quadAuxSol` in `Convex.probSimplex (Fin N)` (Proposition 5.2, Appendix A.3). -/
theorem quadAuxSol_mem_probSimplex {N : ℕ} [NeZero N] {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) {ℓ : Equiv.Perm (Fin N)} (hℓ : Antitone (α ∘ ℓ)) :
    quadAuxSol μ α ℓ ∈ Convex.probSimplex (Fin N) := by
  set k : ℕ := quadAuxThreshold μ α ℓ
  have hk_lt : k < N := quadAuxThreshold_lt hμ0 hα ℓ
  have hk_spec := quadAuxThreshold_spec hμ0 hα ℓ
  set S : ℝ := ∑ j ∈ (sortedPrefix ℓ k)ᶜ, Real.sqrt (α j)
  have hS_pos : 0 < S :=
    Finset.sum_pos' (fun _ _ ↦ Real.sqrt_nonneg _) ⟨ℓ ⟨k, hk_lt⟩, by simp, Real.sqrt_pos.2 (hα _)⟩
  have hNk_pos : 0 < ((N : ℝ) - (k : ℝ)) - 2 * μ := by
    have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show k + 1 ≤ N from hk_lt)
    linarith
  rw [Convex.mem_probSimplex_iff]; refine ⟨fun i ↦ ?_, ?_⟩
  · rw [quadAuxSol_apply]; split_ifs with hi
    · exact le_rfl
    · have hi_ge : (⟨k, hk_lt⟩ : Fin N) ≤ ℓ.symm i :=
        Fin.mk_le_mk.2 (not_lt.1 (by simpa [k] using hi))
      have hα_le : α i ≤ α (ℓ ⟨k, hk_lt⟩) := by simpa [Function.comp] using hℓ hi_ge
      have hdiv_lt : (((N : ℝ) - (k : ℝ)) - 2 * μ) * Real.sqrt (α i) / S < 1 :=
        (div_lt_one hS_pos).2
          ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hα_le) hNk_pos.le).trans_lt hk_spec)
      exact mul_nonneg (by positivity) (by linarith)
  · have hsplit : ∑ i : Fin N, quadAuxSol μ α ℓ i = ∑ i ∈ (sortedPrefix ℓ k)ᶜ,
        (1 / (2 * μ)) * (1 - (((N - k : ℝ) - 2 * μ) * Real.sqrt (α i)) / S) := by
      rw [← Finset.sum_add_sum_compl (sortedPrefix ℓ k),
        Finset.sum_eq_zero fun i hi ↦ by simp [quadAuxSol_apply, k, hi], zero_add]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [quadAuxSol_apply, k, Finset.mem_compl.1 hi, S]
    rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, card_compl_sortedPrefix ℓ hk_lt.le,
      show ∑ i ∈ (sortedPrefix ℓ k)ᶜ, (((N - k : ℝ) - 2 * μ) * Real.sqrt (α i)) / S =
        ((N - k : ℝ) - 2 * μ) by
        rw [← Finset.sum_div, ← Finset.mul_sum]; exact mul_div_cancel_right₀ _ hS_pos.ne',
      Nat.cast_sub hk_lt.le]
    field_simp [hμ0.ne']; ring

private lemma quadAuxObj_sub_le_linear {N : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    {α : Fin N → ℝ} (hα : ∀ i, 0 ≤ α i) {p q : EuclideanSpace ℝ (Fin N)}
    (hp : p ∈ Convex.probSimplex (Fin N)) (hq : q ∈ Convex.probSimplex (Fin N)) :
    quadAuxObj μ α q - quadAuxObj μ α p ≤
      ∑ i : Fin N, (-(α i / (2 * μ * p i - 1) ^ 2)) * (q i - p i) := by
  rw [quadAuxObj_apply, quadAuxObj_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set dp : ℝ := 2 * μ * p i - 1; set dq : ℝ := 2 * μ * q i - 1
  have hdp : dp < 0 := by dsimp only [dp]; nlinarith [Convex.coord_le_one_of_mem_probSimplex hp i]
  have hdq : dq < 0 := by dsimp only [dq]; nlinarith [Convex.coord_le_one_of_mem_probSimplex hq i]
  have hid : (q i / dq) * α i - (p i / dp) * α i - (-(α i / dp ^ 2)) * (q i - p i) =
      2 * μ * α i * (q i - p i) ^ 2 / (dq * dp ^ 2) := by
    field_simp [hdp.ne, hdq.ne, pow_ne_zero 2 hdp.ne]; dsimp only [dp, dq]; ring
  have hnonpos : 2 * μ * α i * (q i - p i) ^ 2 / (dq * dp ^ 2) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by have := hα i; positivity)
      (mul_nonpos_of_nonpos_of_nonneg hdq.le (sq_nonneg _))
  linarith

/-- **Proposition 5.2** (`\label{prop_prob_aux_w}`, proved in Appendix A.3 `\label{Annex-C}`):
for `0 < μ < 1 / 2`, `α i > 0` for all `i`, and a sorting permutation `ℓ` with `Antitone (α ∘ ℓ)`,
`quadAuxSol μ α ℓ` is the unique maximizer of `quadAuxObj μ α` on `Convex.probSimplex (Fin N)`. -/
theorem quadAuxSol_isUniqueMaxOn_quadAuxObj {N : ℕ} [NeZero N] {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) {α : Fin N → ℝ} (hα : ∀ i, 0 < α i)
    {ℓ : Equiv.Perm (Fin N)} (hℓ : Antitone (α ∘ ℓ)) :
    IsMaxOn (quadAuxObj μ α) (Convex.probSimplex (Fin N)) (quadAuxSol μ α ℓ) ∧
      ∀ q ∈ Convex.probSimplex (Fin N), IsMaxOn (quadAuxObj μ α) (Convex.probSimplex (Fin N)) q →
        q = quadAuxSol μ α ℓ := by
  set k : ℕ := quadAuxThreshold μ α ℓ; set pBar := quadAuxSol μ α ℓ
  have hpBar : pBar ∈ Convex.probSimplex (Fin N) := quadAuxSol_mem_probSimplex hμ0 hμ1 hα hℓ
  have hk_lt : k < N := quadAuxThreshold_lt hμ0 hα ℓ
  set S : ℝ := ∑ j ∈ (sortedPrefix ℓ k)ᶜ, Real.sqrt (α j)
  have hS_pos : 0 < S :=
    Finset.sum_pos' (fun _ _ ↦ Real.sqrt_nonneg _) ⟨ℓ ⟨k, hk_lt⟩, by simp, Real.sqrt_pos.2 (hα _)⟩
  have hNk_pos : 0 < ((N : ℝ) - (k : ℝ)) - 2 * μ := by
    have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show k + 1 ≤ N from hk_lt)
    linarith
  set τ : ℝ := -(S ^ 2 / (((N : ℝ) - (k : ℝ)) - 2 * μ) ^ 2)
  let η : Fin N → ℝ := fun i ↦ if i ∈ sortedPrefix ℓ k then τ + α i else 0
  have hη_nonneg : ∀ i : Fin N, 0 ≤ η i := fun i ↦ by
    dsimp only [η]; split_ifs with hi
    · have hk_pos : 0 < k := by have := mem_sortedPrefix_iff.1 hi; omega
      have hk1_lt : k - 1 < N := by omega
      have hmin := quadAuxThreshold_min hμ0 hα ℓ (i := k - 1) (by omega) hk1_lt
      have hcompl_split : (sortedPrefix ℓ (k - 1))ᶜ =
          insert (ℓ ⟨k - 1, hk1_lt⟩) (sortedPrefix ℓ k)ᶜ := by
        ext j; simp only [Finset.mem_compl, mem_sortedPrefix_iff, not_lt, Finset.mem_insert]
        constructor
        · intro hj; by_cases hjeq : (ℓ.symm j).1 = k - 1
          · exact Or.inl ((ℓ.symm_apply_eq).1 (Fin.ext hjeq))
          · exact Or.inr (by omega)
        · rintro (rfl | hj)
          · simp
          · omega
      have hnotmem : ℓ ⟨k - 1, hk1_lt⟩ ∉ (sortedPrefix ℓ k)ᶜ := by
        simp only [Finset.mem_compl, mem_sortedPrefix_iff, not_not, Equiv.symm_apply_apply]; omega
      rw [hcompl_split, Finset.sum_insert hnotmem,
        show ((N : ℝ) - ((k - 1 : ℕ) : ℝ)) - 2 * μ = (((N : ℝ) - (k : ℝ)) - 2 * μ) + 1 by
          rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring] at hmin
      have hS_le : S ≤ (((N : ℝ) - (k : ℝ)) - 2 * μ) * Real.sqrt (α (ℓ ⟨k - 1, hk1_lt⟩)) := by
        dsimp only [S]; linarith
      have hα_ge : α (ℓ ⟨k - 1, hk1_lt⟩) ≤ α i := by
        have hle : ℓ.symm i ≤ ⟨k - 1, hk1_lt⟩ := Fin.le_def.2 (Nat.le_pred_of_lt
          (mem_sortedPrefix_iff.1 hi))
        simpa [Function.comp] using hℓ hle
      have hsq : S ^ 2 ≤ ((((N : ℝ) - (k : ℝ)) - 2 * μ) * Real.sqrt (α i)) ^ 2 :=
        pow_le_pow_left₀ hS_pos.le
          (hS_le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hα_ge) hNk_pos.le)) 2
      rw [mul_pow, Real.sq_sqrt (hα i).le] at hsq
      have hdiv : S ^ 2 / (((N : ℝ) - (k : ℝ)) - 2 * μ) ^ 2 ≤ α i :=
        (div_le_iff₀ (sq_pos_of_pos hNk_pos)).2 (by linarith)
      dsimp only [τ]; linarith
    · exact le_rfl
  have hη_comp : ∀ i : Fin N, η i * pBar i = 0 := fun i ↦ by
    dsimp only [η, pBar]; rw [quadAuxSol_apply]; split_ifs <;> simp
  have hstat : ∀ i : Fin N, α i / (2 * μ * pBar i - 1) ^ 2 + τ - η i = 0 := fun i ↦ by
    dsimp only [η, pBar]; rw [quadAuxSol_apply]; split_ifs with hi
    · ring
    · set c : ℝ := (1 / (2 * μ)) * (1 - (((N - k : ℝ) - 2 * μ) * Real.sqrt (α i)) / S)
      have h1m : 1 - 2 * μ * c = (((N : ℝ) - (k : ℝ)) - 2 * μ) * Real.sqrt (α i) / S := by
        dsimp only [c]; field_simp [hμ0.ne', hS_pos.ne']; ring
      rw [show (2 * μ * c - 1) ^ 2 = (((N : ℝ) - (k : ℝ)) - 2 * μ) ^ 2 * α i / S ^ 2 by
        rw [show 2 * μ * c - 1 = -(1 - 2 * μ * c) by ring, neg_sq, h1m, div_pow, mul_pow,
          Real.sq_sqrt (hα i).le]]
      dsimp only [τ]; field_simp [hNk_pos.ne', hS_pos.ne', (hα i).ne']; ring
  have hmax : IsMaxOn (quadAuxObj μ α) (Convex.probSimplex (Fin N)) pBar := fun q hq ↦ by
    change quadAuxObj μ α q ≤ quadAuxObj μ α pBar
    have hq' := Convex.mem_probSimplex_iff.1 hq
    have hpBar' := Convex.mem_probSimplex_iff.1 hpBar
    have hlin := quadAuxObj_sub_le_linear hμ0 hμ1 (fun i ↦ (hα i).le) hpBar hq
    have hgrad_sum : ∑ i : Fin N, (-(α i / (2 * μ * pBar i - 1) ^ 2)) * (q i - pBar i) =
        -(∑ i : Fin N, η i * q i) := by
      have hterm : ∀ i : Fin N, (-(α i / (2 * μ * pBar i - 1) ^ 2)) * (q i - pBar i) =
          τ * (q i - pBar i) - η i * q i := fun i ↦ by
        linear_combination -(q i - pBar i) * hstat i + hη_comp i
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hq'.2, hpBar'.2, sub_self, mul_zero, zero_sub]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hη_nonneg i) (hq'.1 i)]
  refine ⟨hmax, fun q hq hqmax ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_isMaxOn_quadAuxObj hμ0 hμ1 hα
  exact (huniq q ⟨hq, hqmax⟩).trans (huniq pBar ⟨hpBar, hmax⟩).symm

end QuadAuxProperties

/-! ### Section 5.2: Supremum of Weakly Convex Affine-Quadratic Functions -/

section AffQuadSupSection

variable {n N : ℕ}

/-- The matrix operator `A : \mathbb{R}^n \to \mathbb{R}^N` with rows `a_i`, acting by
`(A y)_i = \langle a_i, y \rangle` (Section 5.2, Proposition 5.3). -/
def affMatrixOp (a : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin N ↦ ⟪a i, y⟫_ℝ
      map_add' := fun y₁ y₂ ↦ by ext i; simp [inner_add_right]
      map_smul' := fun r y ↦ by ext i; simp [inner_smul_right] }

/-- Definitional unfolding of `affMatrixOp`. -/
theorem affMatrixOp_def (a : Fin N → EuclideanSpace ℝ (Fin n)) :
    affMatrixOp a = LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin N ↦ ⟪a i, y⟫_ℝ
        map_add' := fun y₁ y₂ ↦ by ext i; simp [inner_add_right]
        map_smul' := fun r y ↦ by ext i; simp [inner_smul_right] } := by rfl

/-- Coordinate evaluation of `affMatrixOp`. -/
@[simp]
theorem affMatrixOp_apply (a : Fin N → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    affMatrixOp a y i = ⟪a i, y⟫_ℝ := by rfl

/-- Explicit formula for the adjoint `A^\top c = \sum_{i=1}^N c_i a_i` of `affMatrixOp a`. -/
theorem affMatrixOp_adjoint_apply (a : Fin N → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin N)) :
    (affMatrixOp a).adjoint c = ∑ i : Fin N, c i • a i := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [affMatrixOp_apply, real_inner_smul_left, RCLike.inner_apply, conj_trivial]; ring

/-- The supremum of weakly convex affine-quadratic functions
`f(x) = \sup_{c \in C} \sum_{i=1}^N c_i (\langle a_i, x \rangle + b_i) - \sigma \|x\|^2`
(Section 5.2, `\eqref{fun_sup_weak}`). -/
def affQuadSupFun (C : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨆ c : C, (∑ i : Fin N, c.1 i * (⟪a i, x⟫_ℝ + b i)) - σ * ‖x‖ ^ 2

/-- Definitional unfolding of `affQuadSupFun`. -/
theorem affQuadSupFun_def (C : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    affQuadSupFun C a b σ x =
      ⨆ c : C, (∑ i : Fin N, c.1 i * (⟪a i, x⟫_ℝ + b i)) - σ * ‖x‖ ^ 2 := by rfl

/-- Evaluation simp lemma for `affQuadSupFun`. -/
@[simp]
theorem affQuadSupFun_apply (C : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    affQuadSupFun C a b σ x =
      ⨆ c : C, (∑ i : Fin N, c.1 i * (⟪a i, x⟫_ℝ + b i)) - σ * ‖x‖ ^ 2 := by rfl

private def affQuadMember (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ)
    (σ : ℝ) (c : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin N, c i * (⟪a i, x⟫_ℝ + b i)) - σ * ‖x‖ ^ 2

private lemma affQuadMember_eq_inner (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (σ : ℝ) (c : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    affQuadMember a b σ c x =
      ⟪(affMatrixOp a).adjoint c, x⟫_ℝ + ⟪c, WithLp.toLp 2 b⟫_ℝ - σ * ‖x‖ ^ 2 := by
  rw [affQuadMember, affMatrixOp_adjoint_apply, sum_inner, PiLp.inner_apply,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, RCLike.inner_apply, conj_trivial]
  change c i * (⟪a i, x⟫_ℝ + b i) = c i * ⟪a i, x⟫_ℝ + b i * c i; ring

private lemma lsc_affQuadMember (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (σ : ℝ) (c : EuclideanSpace ℝ (Fin N)) :
    LowerSemicontinuous (fun z ↦ (affQuadMember a b σ c z : EReal)) :=
  (continuous_coe_real_ereal.comp
    ((cont_finset_sum Finset.univ _ fun _ _ ↦ continuous_const.mul
      ((continuous_const.inner continuous_id).add continuous_const)).sub
      (continuous_const.mul (continuous_norm.pow 2)))).lowerSemicontinuous

private lemma isWeaklyConvex_affQuadMember (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (σ : ℝ) (c : EuclideanSpace ℝ (Fin N)) :
    NonsmoothOptimization.IsWeaklyConvex (2 * σ) (affQuadMember a b σ c) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  refine ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ ?_⟩
  simp only [affQuadMember_eq_inner, smul_eq_mul, inner_add_right, inner_smul_right]
  have hlin : ⟪c, WithLp.toLp 2 b⟫_ℝ =
      s * ⟪c, WithLp.toLp 2 b⟫_ℝ + t * ⟪c, WithLp.toLp 2 b⟫_ℝ := by
    linear_combination -⟪c, WithLp.toLp 2 b⟫_ℝ * hst
  linarith

private lemma conc_affQuadMember (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ)
    (σ : ℝ) (z : EuclideanSpace ℝ (Fin n)) (d₁ d₂ : EuclideanSpace ℝ (Fin N))
    {s t : ℝ} (hst : s + t = 1) :
    (s : EReal) * (affQuadMember a b σ d₁ z : EReal) +
        (t : EReal) * (affQuadMember a b σ d₂ z : EReal) ≤
      (affQuadMember a b σ (s • d₁ + t • d₂) z : EReal) := by
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, affQuadMember,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine le_of_eq ?_
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  linear_combination -(σ * ‖z‖ ^ 2) * hst

private lemma bddAbove_affQuadMember {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC_sub : C ⊆ Convex.probSimplex (Fin N)) (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ)
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove (Set.range fun c : C ↦ affQuadMember a b σ c.1 x) := by
  refine ⟨(∑ i : Fin N, |⟪a i, x⟫_ℝ + b i|) - σ * ‖x‖ ^ 2, ?_⟩
  rintro _ ⟨c, rfl⟩; have hc := hC_sub c.2
  have hsum : ∑ i : Fin N, c.1 i * (⟪a i, x⟫_ℝ + b i) ≤ ∑ i : Fin N, |⟪a i, x⟫_ℝ + b i| :=
    Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (le_abs_self _) ((Convex.mem_probSimplex_iff.1 hc).1 i)).trans <|
        (mul_le_mul_of_nonneg_right
          (Convex.coord_le_one_of_mem_probSimplex hc i) (abs_nonneg _)).trans_eq (one_mul _)
  dsimp only [affQuadMember]; linarith

private lemma coe_affQuadSupFun_eq_familySup {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC_ne : C.Nonempty) (hC_sub : C ⊆ Convex.probSimplex (Fin N))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (affQuadSupFun C a b σ x : EReal) =
      familySup C (fun c y ↦ (affQuadMember a b σ c y : EReal)) x := by
  have : Nonempty C := hC_ne.to_subtype
  rw [affQuadSupFun_apply, familySup_apply]
  exact coe_ciSup_eq_iSup (bddAbove_affQuadMember hC_sub a b σ x)

/-- **Weak convexity of `affQuadSupFun`** (Section 5.2, `\eqref{fun_sup_weak}`):
for nonempty `C ⊆ Convex.probSimplex (Fin N)` and `σ > 0`, `affQuadSupFun C a b σ` is
`2σ`-weakly convex. -/
theorem isWeaklyConvex_affQuadSupFun {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC_ne : C.Nonempty) (hC_sub : C ⊆ Convex.probSimplex (Fin N))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    NonsmoothOptimization.IsWeaklyConvex (2 * σ) (affQuadSupFun C a b σ) := by
  rw [← NonsmoothOptimization.isErealWeaklyConvex_coe_iff]
  have heq : (fun z ↦ (affQuadSupFun C a b σ z : EReal)) =
      familySup C (fun c y ↦ (affQuadMember a b σ c y : EReal)) :=
    funext fun z ↦ coe_affQuadSupFun_eq_familySup hC_ne hC_sub a b σ z
  rw [heq]
  have hres := isErealWeaklyConvex_familySup (E := EuclideanSpace ℝ (Fin N))
    (H := EuclideanSpace ℝ (Fin n)) hC_ne (ρ := fun _ ↦ 2 * σ) (fun _ _ ↦ by linarith)
    (fun _ _ ↦ isProper_coe_real _) (fun c _ ↦ lsc_affQuadMember a b σ c)
    (fun c _ ↦ NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2
      (isWeaklyConvex_affQuadMember a b σ c))
    (by rw [← heq]; exact isProper_coe_real _) ⟨2 * σ, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  simpa [sSup_const_image hC_ne (2 * σ)] using hres.2.2.1

/-- Continuity of `affQuadSupFun C a b σ` for nonempty `C ⊆ Convex.probSimplex (Fin N)`. -/
theorem continuous_affQuadSupFun {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC_ne : C.Nonempty) (hC_sub : C ⊆ Convex.probSimplex (Fin N))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ : ℝ) :
    Continuous (affQuadSupFun C a b σ) := by
  have : Nonempty C := hC_ne.to_subtype
  let L : ℝ := ∑ i : Fin N, ‖a i‖
  let hfun : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ⨆ c : C, ∑ i : Fin N, c.1 i * (⟪a i, x⟫_ℝ + b i)
  have hbdd_h : ∀ x, BddAbove (Set.range fun c : C ↦ ∑ i : Fin N, c.1 i * (⟪a i, x⟫_ℝ + b i)) :=
    fun x ↦ ⟨∑ i : Fin N, |⟪a i, x⟫_ℝ + b i|, by
      rintro _ ⟨c, rfl⟩; have hc := hC_sub c.2
      exact Finset.sum_le_sum fun i _ ↦
        (mul_le_mul_of_nonneg_left (le_abs_self _) ((Convex.mem_probSimplex_iff.1 hc).1 i)).trans <|
          (mul_le_mul_of_nonneg_right (Convex.coord_le_one_of_mem_probSimplex hc i)
            (abs_nonneg _)).trans_eq (one_mul _)⟩
  have hdiff : ∀ x y : EuclideanSpace ℝ (Fin n), hfun x - hfun y ≤ L * ‖x - y‖ := fun x y ↦ by
    rw [sub_le_iff_le_add]; refine ciSup_le fun c ↦ ?_; have hc := hC_sub c.2
    have hsub_eq : (∑ i : Fin N, c.1 i * (⟪a i, x⟫_ℝ + b i)) -
        (∑ i : Fin N, c.1 i * (⟪a i, y⟫_ℝ + b i)) = ∑ i : Fin N, c.1 i * ⟪a i, x - y⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_sub_right]; ring
    have hle : ∑ i : Fin N, c.1 i * ⟪a i, x - y⟫_ℝ ≤ L * ‖x - y‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦
        (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _)
          ((Convex.mem_probSimplex_iff.1 hc).1 i)).trans <|
          (mul_le_mul_of_nonneg_right (Convex.coord_le_one_of_mem_probSimplex hc i)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (one_mul _)
    linarith [le_ciSup (hbdd_h y) c]
  have hlip : LipschitzWith (Real.toNNReal L) hfun := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    rw [Real.coe_toNNReal L (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), Real.dist_eq,
      dist_eq_norm, abs_le]
    have h2 := hdiff y x; rw [norm_sub_rev] at h2; exact ⟨by linarith, hdiff x y⟩
  have heq : affQuadSupFun C a b σ = fun x ↦ hfun x - σ * ‖x‖ ^ 2 := by
    ext x; rw [affQuadSupFun_apply]
    refine le_antisymm (ciSup_le fun c ↦ sub_le_sub_right (le_ciSup (hbdd_h x) c) _) ?_
    rw [sub_le_iff_le_add]; refine ciSup_le fun c ↦ ?_
    have hle := le_ciSup (bddAbove_affQuadMember hC_sub a b σ x) c
    dsimp only [affQuadMember] at hle; linarith
  rw [heq]; exact hlip.continuous.sub (continuous_const.mul (continuous_norm.pow 2))

/-- Lower semicontinuity of `affQuadSupFun C a b σ`. -/
theorem lowerSemicontinuous_affQuadSupFun {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC_ne : C.Nonempty) (hC_sub : C ⊆ Convex.probSimplex (Fin N))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ : ℝ) :
    LowerSemicontinuous (affQuadSupFun C a b σ) :=
  (continuous_affQuadSupFun hC_ne hC_sub a b σ).lowerSemicontinuous

/-- The dual-to-primal proximal map `y_c = (1 - 2 \sigma \mu)^{-1} (x - \mu A^\top c)`
from Proposition 5.3. -/
def affQuadProxY (a : Fin N → EuclideanSpace ℝ (Fin n)) (σ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 - 2 * σ * μ)⁻¹ • (x - μ • (affMatrixOp a).adjoint c)

/-- Definitional unfolding of `affQuadProxY`. -/
theorem affQuadProxY_def (a : Fin N → EuclideanSpace ℝ (Fin n)) (σ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin N)) :
    affQuadProxY a σ μ x c = (1 - 2 * σ * μ)⁻¹ • (x - μ • (affMatrixOp a).adjoint c) := by rfl

/-- The projected dual fixed-point operator `T(c) = P_C(c + \gamma (A y_c + b))`
from Proposition 5.3. -/
def affQuadProxStep (C : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ μ γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  Optimization.convexProj C (c + γ • (affMatrixOp a (affQuadProxY a σ μ x c) + WithLp.toLp 2 b))

/-- Definitional unfolding of `affQuadProxStep`. -/
theorem affQuadProxStep_def (C : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ μ γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin N)) :
    affQuadProxStep C a b σ μ γ x c =
      Optimization.convexProj C
        (c + γ • (affMatrixOp a (affQuadProxY a σ μ x c) + WithLp.toLp 2 b)) := by rfl

/-- The Krasnosel'ski\v{\i}--Mann dual sequence `(c^k)` defined by
`c^{k+1} = \alpha_k P_C(c^k + \gamma (A y^k + b)) + (1 - \alpha_k) c^k`
(Proposition 5.3). -/
def affQuadProxCSeq (C : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ μ γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (c₀ : EuclideanSpace ℝ (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => c₀
  | k + 1 =>
    α k • affQuadProxStep C a b σ μ γ x (affQuadProxCSeq C a b σ μ γ x α c₀ k) +
      (1 - α k) • affQuadProxCSeq C a b σ μ γ x α c₀ k

/-- Definitional recursion for `affQuadProxCSeq`. -/
theorem affQuadProxCSeq_def (C : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ μ γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (c₀ : EuclideanSpace ℝ (Fin N)) :
    ∀ k : ℕ, affQuadProxCSeq C a b σ μ γ x α c₀ k = match k with
      | 0 => c₀
      | m + 1 =>
        α m • affQuadProxStep C a b σ μ γ x (affQuadProxCSeq C a b σ μ γ x α c₀ m) +
          (1 - α m) • affQuadProxCSeq C a b σ μ γ x α c₀ m := by
  intro k; cases k <;> rfl

/-- Initial iterate of `affQuadProxCSeq`. -/
@[simp]
theorem affQuadProxCSeq_zero (C : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ μ γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (c₀ : EuclideanSpace ℝ (Fin N)) :
    affQuadProxCSeq C a b σ μ γ x α c₀ 0 = c₀ := by rfl

/-- Successor iterate of `affQuadProxCSeq`. -/
@[simp]
theorem affQuadProxCSeq_succ (C : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ μ γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (c₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    affQuadProxCSeq C a b σ μ γ x α c₀ (k + 1) =
      α k • affQuadProxStep C a b σ μ γ x (affQuadProxCSeq C a b σ μ γ x α c₀ k) +
        (1 - α k) • affQuadProxCSeq C a b σ μ γ x α c₀ k := by rfl

/-- The primal iterate sequence `y^k = (1 - 2 \sigma \mu)^{-1} (x - \mu A^\top c^k)`
from Proposition 5.3. -/
def affQuadProxYSeq (C : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ μ γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (c₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  affQuadProxY a σ μ x (affQuadProxCSeq C a b σ μ γ x α c₀ k)

/-- Definitional unfolding of `affQuadProxYSeq`. -/
theorem affQuadProxYSeq_def (C : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ μ γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (c₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    affQuadProxYSeq C a b σ μ γ x α c₀ k =
      affQuadProxY a σ μ x (affQuadProxCSeq C a b σ μ γ x α c₀ k) := by rfl

/-- Evaluation simp lemma for `affQuadProxYSeq`. -/
@[simp]
theorem affQuadProxYSeq_apply (C : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) (σ μ γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (c₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    affQuadProxYSeq C a b σ μ γ x α c₀ k =
      affQuadProxY a σ μ x (affQuadProxCSeq C a b σ μ γ x α c₀ k) := by rfl

private lemma affQuadProxY_sub (a : Fin N → EuclideanSpace ℝ (Fin n)) {σ μ : ℝ}
    (h1s : 1 - 2 * σ * μ ≠ 0) (x : EuclideanSpace ℝ (Fin n))
    (c₁ c₂ : EuclideanSpace ℝ (Fin N)) :
    affQuadProxY a σ μ x c₁ - affQuadProxY a σ μ x c₂ =
      -(μ / (1 - 2 * σ * μ)) • (affMatrixOp a).adjoint (c₁ - c₂) := by
  simp only [affQuadProxY_def, ← smul_sub, sub_sub_sub_cancel_left, map_sub, smul_smul,
    neg_smul, ← smul_neg, neg_sub]
  congr 1; field_simp [h1s]

private lemma affQuadMember_moreau_and_prox
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) {σ : ℝ}
    {μ : ℝ≥0} (hμ0 : 0 < μ) (hσμ : 2 * σ * (μ : ℝ) < 1)
    (x : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin N)) :
    let yc := affQuadProxY a σ (μ : ℝ) x c
    TauCeti.moreauEnvelope (fun z ↦ (affQuadMember a b σ c z : EReal)) μ x =
        ⟪c, WithLp.toLp 2 b⟫_ℝ + ‖x‖ ^ 2 / (2 * (μ : ℝ)) -
          ((1 - 2 * σ * (μ : ℝ)) / (2 * (μ : ℝ))) * ‖yc‖ ^ 2 ∧
      TauCeti.proximalMap (fun z ↦ (affQuadMember a b σ c z : EReal)) μ x = yc := by
  intro yc
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ0
  have h1s_pos : 0 < 1 - 2 * σ * (μ : ℝ) := sub_pos.2 hσμ
  set lam : ℝ := (1 - 2 * σ * (μ : ℝ)) / (2 * (μ : ℝ))
  have hlam_pos : 0 < lam := div_pos h1s_pos (by positivity)
  set v : EuclideanSpace ℝ (Fin n) := (affMatrixOp a).adjoint c
  have h2lam_yc : (2 * lam) • yc = (μ : ℝ)⁻¹ • x - v := by
    dsimp only [yc, lam, v]; rw [affQuadProxY_def, smul_smul,
      show 2 * ((1 - 2 * σ * (μ : ℝ)) / (2 * (μ : ℝ))) * (1 - 2 * σ * (μ : ℝ))⁻¹ = (μ : ℝ)⁻¹ by
        field_simp [hμ_pos.ne', h1s_pos.ne'],
      smul_sub, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
  have hdecomp : ∀ y : EuclideanSpace ℝ (Fin n),
      affQuadMember a b σ c y + ‖x - y‖ ^ 2 / (2 * (μ : ℝ)) = lam * ‖y - yc‖ ^ 2 +
        (⟪c, WithLp.toLp 2 b⟫_ℝ + ‖x‖ ^ 2 / (2 * (μ : ℝ)) - lam * ‖yc‖ ^ 2) := fun y ↦ by
    rw [affQuadMember_eq_inner, norm_sub_sq_real x y, norm_sub_sq_real y yc]
    have hinner : 2 * lam * ⟪y, yc⟫_ℝ = (μ : ℝ)⁻¹ * ⟪x, y⟫_ℝ - ⟪v, y⟫_ℝ := by
      rw [real_inner_comm yc y, ← real_inner_smul_left, h2lam_yc, inner_sub_left,
        real_inner_smul_left]
    dsimp only [v, lam] at hinner ⊢; field_simp [hμ_pos.ne'] at hinner ⊢; linarith
  refine moreauEnvelope_and_proximalMap_of_isMin (lsc_affQuadMember a b σ c)
    (isWeaklyConvex_affQuadMember a b σ c) hμ0 h1s_pos (by rw [hdecomp yc]; simp) fun y ↦ ?_
  rw [hdecomp y]; linarith [mul_nonneg hlam_pos.le (sq_nonneg ‖y - yc‖)]

private lemma affQuad_env_diff
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) {σ : ℝ}
    {μ : ℝ≥0} (hμ0 : 0 < μ) (hσμ : 2 * σ * (μ : ℝ) < 1)
    (x : EuclideanSpace ℝ (Fin n)) (c d : EuclideanSpace ℝ (Fin N)) :
    TauCeti.moreauEnvelope (fun z ↦ (affQuadMember a b σ d z : EReal)) μ x -
        TauCeti.moreauEnvelope (fun z ↦ (affQuadMember a b σ c z : EReal)) μ x =
      ⟪affMatrixOp a (affQuadProxY a σ (μ : ℝ) x c) + WithLp.toLp 2 b, d - c⟫_ℝ -
        ((1 - 2 * σ * (μ : ℝ)) / (2 * (μ : ℝ))) *
          ‖affQuadProxY a σ (μ : ℝ) x d - affQuadProxY a σ (μ : ℝ) x c‖ ^ 2 := by
  rw [(affQuadMember_moreau_and_prox a b hμ0 hσμ x d).1,
    (affQuadMember_moreau_and_prox a b hμ0 hσμ x c).1]
  set yc := affQuadProxY a σ (μ : ℝ) x c; set yd := affQuadProxY a σ (μ : ℝ) x d
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ0
  have h1s_pos : 0 < 1 - 2 * σ * (μ : ℝ) := sub_pos.2 hσμ
  have hnorm_diff : ‖yd‖ ^ 2 - ‖yc‖ ^ 2 =
      -2 * ((μ : ℝ) / (1 - 2 * σ * (μ : ℝ))) * ⟪affMatrixOp a yc, d - c⟫_ℝ + ‖yd - yc‖ ^ 2 := by
    have hexp : ‖yd‖ ^ 2 = ‖yc‖ ^ 2 + 2 * ⟪yc, yd - yc⟫_ℝ + ‖yd - yc‖ ^ 2 := by
      have := norm_add_sq_real yc (yd - yc); rwa [add_sub_cancel] at this
    nth_rw 1 [affQuadProxY_sub a h1s_pos.ne' x d c] at hexp
    rw [real_inner_smul_right, neg_mul, ContinuousLinearMap.adjoint_inner_right] at hexp; linarith
  have hinner_b :
      ⟪d, WithLp.toLp 2 b⟫_ℝ - ⟪c, WithLp.toLp 2 b⟫_ℝ = ⟪WithLp.toLp 2 b, d - c⟫_ℝ := by
    rw [← inner_sub_left, real_inner_comm]
  have hmul : ((1 - 2 * σ * (μ : ℝ)) / (2 * (μ : ℝ))) * (‖yd‖ ^ 2 - ‖yc‖ ^ 2) =
      -⟪affMatrixOp a yc, d - c⟫_ℝ +
        ((1 - 2 * σ * (μ : ℝ)) / (2 * (μ : ℝ))) * ‖yd - yc‖ ^ 2 := by
    rw [hnorm_diff]; field_simp [hμ_pos.ne', h1s_pos.ne']
  rw [inner_add_left]; linarith

private lemma affQuad_family_props {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_sub : C ⊆ Convex.probSimplex (Fin N)) (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ)
    {σ : ℝ} (hσ : 0 < σ) {μ : ℝ≥0} (hμ0 : 0 < μ) (hσμ : 2 * σ * (μ : ℝ) < 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    let f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n) → EReal :=
      fun d z ↦ (affQuadMember a b σ d z : EReal)
    (TauCeti.moreauEnvelope (familySup C f) μ x = ⨆ d : C, TauCeti.moreauEnvelope (f d.1) μ x ∧
      BddAbove (Set.range fun d : C ↦ TauCeti.moreauEnvelope (f d.1) μ x)) ∧
    (activeEnvSet C f μ x).Nonempty ∧
    ∀ c ∈ activeEnvSet C f μ x,
      TauCeti.proximalMap (familySup C f) μ x = TauCeti.proximalMap (f c) μ x := by
  intro f
  have hf_eq : (fun z ↦ (affQuadSupFun C a b σ z : EReal)) = familySup C f :=
    funext fun z ↦ coe_affQuadSupFun_eq_familySup hC_ne hC_sub a b σ z
  have hC_comp : IsCompact C :=
    (Convex.isCompact_probSimplex (Fin N)).of_isClosed_subset hC_closed hC_sub
  have hprop_c : ∀ d ∈ C, TauCeti.IsProper (f d) := fun _ _ ↦ isProper_coe_real _
  have hlsc : ∀ d ∈ C, LowerSemicontinuous (f d) := fun d _ ↦ lsc_affQuadMember a b σ d
  have hwc : ∀ d ∈ C, NonsmoothOptimization.IsErealWeaklyConvex (2 * σ) (f d) := fun d _ ↦
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 (isWeaklyConvex_affQuadMember a b σ d)
  have hprop : TauCeti.IsProper (familySup C f) := by rw [← hf_eq]; exact isProper_coe_real _
  have hbdd : BddAbove ((fun _ : EuclideanSpace ℝ (Fin N) ↦ 2 * σ) '' C) :=
    ⟨2 * σ, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hconc : ∀ z : EuclideanSpace ℝ (Fin n), ∀ d₁ ∈ C, ∀ d₂ ∈ C,
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
        (s : EReal) * f d₁ z + (t : EReal) * f d₂ z ≤ f (s • d₁ + t • d₂) z :=
    fun z d₁ _ d₂ _ s t _ _ hst ↦ conc_affQuadMember a b σ z d₁ d₂ hst
  have husc : ∀ z : EuclideanSpace ℝ (Fin n), UpperSemicontinuousOn (fun d ↦ f d z) C := fun z ↦
    (continuous_coe_real_ereal.comp ((cont_finset_sum Finset.univ _ fun i _ ↦
      (EuclideanSpace.proj i).continuous.mul continuous_const).sub
      continuous_const)).upperSemicontinuous.upperSemicontinuousOn C
  have hρμ : sSup ((fun _ : EuclideanSpace ℝ (Fin N) ↦ 2 * σ) '' C) * (μ : ℝ) < 1 := by
    rw [sSup_const_image hC_ne (2 * σ)]; exact hσμ
  exact ⟨moreauEnvelope_familySup_eq_iSup hC_ne hC_conv (fun _ _ ↦ by linarith) hprop_c hlsc hwc
      hprop hbdd hconc hμ0 hρμ x,
    exists_mem_activeEnvSet hC_ne hC_conv hC_comp (fun _ _ ↦ by linarith) hprop_c hlsc hwc hprop
      hbdd hconc husc hμ0 hρμ x,
    fun _ hc ↦ proximalMap_familySup_eq hprop_c hlsc hwc hprop hbdd hμ0 hρμ hc⟩

/-- **Fixed-point characterization `\eqref{carac_c}`** (Proposition 5.3): for nonempty closed
convex `C ⊆ Convex.probSimplex (Fin N)`, `σ > 0`,
`0 < μ < 1 / (2σ)`, `γ > 0`, and `c ∈ C`, `c` maximizes `d ↦ (f_d)_μ(x)` over `C` (equivalently
belongs to `activeEnvSet`) if and only if `c` is a fixed point of
`affQuadProxStep C a b σ μ γ x`. -/
theorem mem_activeEnvSet_affQuad_iff_fixedPoint
    {C : Set (EuclideanSpace ℝ (Fin N))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC_sub : C ⊆ Convex.probSimplex (Fin N))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ)
    {σ : ℝ} (hσ : 0 < σ) {μ : ℝ≥0} (hμ0 : 0 < μ) (hσμ : 2 * σ * (μ : ℝ) < 1)
    {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin n)) {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ C) :
    c ∈ activeEnvSet C
        (fun d z ↦ (∑ i : Fin N, d i * (⟪a i, z⟫_ℝ + b i) - σ * ‖z‖ ^ 2 : EReal)) μ x ↔
      c = affQuadProxStep C a b σ (μ : ℝ) γ x c := by
  let f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n) → EReal :=
    fun d z ↦ (affQuadMember a b σ d z : EReal)
  change c ∈ activeEnvSet C f μ x ↔ _
  obtain ⟨⟨hsup_env, hbdd_env⟩, -, -⟩ :=
    affQuad_family_props hC_ne hC_closed hC_conv hC_sub a b hσ hμ0 hσμ x
  have : Nonempty C := hC_ne.to_subtype
  have hact_iff_max : c ∈ activeEnvSet C f μ x ↔
      ∀ d ∈ C, TauCeti.moreauEnvelope (f d) μ x ≤ TauCeti.moreauEnvelope (f c) μ x := by
    rw [mem_activeEnvSet_iff, hsup_env]
    exact ⟨fun ⟨_, heq⟩ d hd ↦ heq ▸ le_ciSup hbdd_env ⟨d, hd⟩,
      fun hmax ↦ ⟨hc, le_antisymm (ciSup_le fun d ↦ hmax d.1 d.2) (le_ciSup hbdd_env ⟨c, hc⟩)⟩⟩
  rw [hact_iff_max, affQuadProxStep_def,
    Optimization.eq_convexProj_iff_inner_le_zero hC_ne hC_closed hC_conv]
  set g := affMatrixOp a (affQuadProxY a σ (μ : ℝ) x c) + WithLp.toLp 2 b
  have hproj_iff : (c ∈ C ∧ ∀ d ∈ C, ⟪c + γ • g - c, d - c⟫_ℝ ≤ 0) ↔
      ∀ d ∈ C, ⟪g, d - c⟫_ℝ ≤ 0 :=
    ⟨fun ⟨_, h⟩ d hd ↦ by
        have h' := h d hd; rw [add_sub_cancel_left, real_inner_smul_left] at h'
        exact nonpos_of_mul_nonpos_right h' hγ,
      fun h ↦ ⟨hc, fun d hd ↦ by
        rw [add_sub_cancel_left, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos hγ.le (h d hd)⟩⟩
  rw [hproj_iff]
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ0
  have h1s_pos : 0 < 1 - 2 * σ * (μ : ℝ) := sub_pos.2 hσμ
  set lam : ℝ := (1 - 2 * σ * (μ : ℝ)) / (2 * (μ : ℝ))
  have hlam_pos : 0 < lam := div_pos h1s_pos (by positivity)
  constructor
  · intro hmax d hd; by_contra! hpos
    set M : ℝ := lam * ‖affQuadProxY a σ (μ : ℝ) x d - affQuadProxY a σ (μ : ℝ) x c‖ ^ 2
    have hM_nn : 0 ≤ M := mul_nonneg hlam_pos.le (sq_nonneg _)
    set t : ℝ := min 1 (⟪g, d - c⟫_ℝ / (2 * (M + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by linarith))
    let dt := (1 - t) • c + t • d
    have hdt_mem : dt ∈ C := hC_conv hc hd (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (by ring)
    have hdt_sub : dt - c = t • (d - c) := by dsimp only [dt]; module
    have hydt_sub : affQuadProxY a σ (μ : ℝ) x dt - affQuadProxY a σ (μ : ℝ) x c =
        t • (affQuadProxY a σ (μ : ℝ) x d - affQuadProxY a σ (μ : ℝ) x c) := by
      rw [affQuadProxY_sub a h1s_pos.ne' x dt c, affQuadProxY_sub a h1s_pos.ne' x d c,
        hdt_sub, map_smul]; module
    have hdiff := affQuad_env_diff a b hμ0 hσμ x c dt
    have hle0 : TauCeti.moreauEnvelope (f dt) μ x - TauCeti.moreauEnvelope (f c) μ x ≤ 0 :=
      sub_nonpos.2 (hmax dt hdt_mem)
    rw [hdt_sub, hydt_sub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
      mul_pow] at hdiff
    have h1 : t * ⟪g, d - c⟫_ℝ ≤ t ^ 2 * M := by dsimp only [M, lam, g] at hdiff ⊢; linarith
    have h2 : ⟪g, d - c⟫_ℝ ≤ t * M := by nlinarith
    have h3 : t * (M + 1) ≤ ⟪g, d - c⟫_ℝ / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right _ _ : t ≤ _) (by linarith : 0 ≤ 2 * (M + 1))
      rw [div_mul_cancel₀ _ (by linarith)] at this; linarith
    nlinarith
  · intro hinner d hd
    have hdiff := affQuad_env_diff a b hμ0 hσμ x c d
    have hnn : 0 ≤ lam * ‖affQuadProxY a σ (μ : ℝ) x d - affQuadProxY a σ (μ : ℝ) x c‖ ^ 2 :=
      mul_nonneg hlam_pos.le (sq_nonneg _)
    have hin := hinner d hd; dsimp only [f, lam, g] at hdiff hnn hin ⊢; linarith

private lemma isNonexpansive_affQuadProxStep
    {C : Set (EuclideanSpace ℝ (Fin N))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ)
    {σ : ℝ} {μ : ℝ≥0} (hμ0 : 0 < μ) (hσμ : 2 * σ * (μ : ℝ) < 1) {γ : ℝ} (hγ : 0 < γ)
    (hγ_bound :
      γ * (μ : ℝ) * ‖(affMatrixOp a).comp (affMatrixOp a).adjoint‖ /
        (1 - 2 * σ * (μ : ℝ)) < 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsNonexpansiveOn Set.univ (affQuadProxStep C a b σ (μ : ℝ) γ x) := by
  set A := affMatrixOp a
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ0
  have h1s_pos : 0 < 1 - 2 * σ * (μ : ℝ) := sub_pos.2 hσμ
  set c₀ : ℝ := γ * (μ : ℝ) / (1 - 2 * σ * (μ : ℝ))
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos hγ hμ_pos) h1s_pos
  have hA_sq : ‖A‖ ^ 2 ≤ ‖A.comp A.adjoint‖ := by
    have hadj_le : ‖A.adjoint‖ ≤ Real.sqrt ‖A.comp A.adjoint‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦
        le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      calc ‖A.adjoint w‖ ^ 2 = ⟪A.adjoint w, A.adjoint w⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪w, (A.comp A.adjoint) w⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_left]; rfl
        _ ≤ ‖w‖ * ‖(A.comp A.adjoint) w‖ := real_inner_le_norm _ _
        _ ≤ ‖w‖ * (‖A.comp A.adjoint‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖A.comp A.adjoint‖ * ‖w‖ ^ 2 := by ring
    rw [ContinuousLinearMap.adjoint.norm_map A] at hadj_le
    exact (pow_le_pow_left₀ (norm_nonneg _) hadj_le 2).trans_eq (Real.sq_sqrt (norm_nonneg _))
  let F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun c ↦ c + γ • (A (affQuadProxY a σ (μ : ℝ) x c) + WithLp.toLp 2 b)
  have hF_nonexp : ∀ c₁ c₂ : EuclideanSpace ℝ (Fin N), ‖F c₁ - F c₂‖ ≤ ‖c₁ - c₂‖ := fun c₁ c₂ ↦ by
    set v := c₁ - c₂; set Bv := c₀ • (A (A.adjoint v))
    have hF_sub : F c₁ - F c₂ = v - Bv := by
      dsimp only [F, v, Bv, c₀]
      calc (c₁ + γ • (A (affQuadProxY a σ (μ : ℝ) x c₁) + WithLp.toLp 2 b)) -
            (c₂ + γ • (A (affQuadProxY a σ (μ : ℝ) x c₂) + WithLp.toLp 2 b))
          = (c₁ - c₂) + γ • A (affQuadProxY a σ (μ : ℝ) x c₁ - affQuadProxY a σ (μ : ℝ) x c₂) := by
            rw [map_sub]; module
        _ = (c₁ - c₂) - (γ * (μ : ℝ) / (1 - 2 * σ * (μ : ℝ))) • A (A.adjoint (c₁ - c₂)) := by
            rw [affQuadProxY_sub a h1s_pos.ne' x c₁ c₂, map_smul, smul_smul,
              show γ * -((μ : ℝ) / (1 - 2 * σ * (μ : ℝ))) =
                -(γ * (μ : ℝ) / (1 - 2 * σ * (μ : ℝ))) by ring, neg_smul, ← sub_eq_add_neg]
    have hinner_Bv : ⟪v, Bv⟫_ℝ = c₀ * ‖A.adjoint v‖ ^ 2 := by
      dsimp only [Bv]; rw [real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
        real_inner_self_eq_norm_sq]
    have hnorm_Bv_sq : ‖Bv‖ ^ 2 ≤ ⟪v, Bv⟫_ℝ := by
      have h1 : ‖Bv‖ ≤ c₀ * ‖A‖ * ‖A.adjoint v‖ := by
        dsimp only [Bv]; rw [norm_smul, Real.norm_of_nonneg hc₀_pos.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm A (A.adjoint v)) hc₀_pos.le
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hc₀_norm_lt : c₀ * ‖A.comp A.adjoint‖ < 1 := by
        dsimp only [c₀]; simpa [mul_div_right_comm] using hγ_bound
      calc ‖Bv‖ ^ 2 ≤ (c₀ * ‖A‖ ^ 2) * (c₀ * ‖A.adjoint v‖ ^ 2) := by
            linarith [show (c₀ * ‖A‖ * ‖A.adjoint v‖) ^ 2 =
              (c₀ * ‖A‖ ^ 2) * (c₀ * ‖A.adjoint v‖ ^ 2) by ring]
        _ ≤ (c₀ * ‖A.comp A.adjoint‖) * (c₀ * ‖A.adjoint v‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_sq hc₀_pos.le)
              (mul_nonneg hc₀_pos.le (sq_nonneg _))
        _ ≤ 1 * (c₀ * ‖A.adjoint v‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hc₀_norm_lt.le (mul_nonneg hc₀_pos.le (sq_nonneg _))
        _ = ⟪v, Bv⟫_ℝ := by rw [one_mul, hinner_Bv]
    rw [hF_sub]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sub_sq_real]; have hnn : 0 ≤ ⟪v, Bv⟫_ℝ := by rw [hinner_Bv]; positivity
    linarith
  rw [isNonexpansiveOn_iff]; intro c₁ _ c₂ _
  have hproj := Optimization.lipschitzWith_one_convexProj hC_ne hC_closed hC_conv
  exact (by simpa [dist_eq_norm] using hproj.dist_le_mul (F c₁) (F c₂) :
    ‖Optimization.convexProj C (F c₁) - Optimization.convexProj C (F c₂)‖ ≤ ‖F c₁ - F c₂‖).trans
    (hF_nonexp c₁ c₂)

/-- **Proposition 5.3**: for nonempty closed convex
`C ⊆ Convex.probSimplex (Fin N)`, `σ > 0`, `0 < μ < 1 / (2σ)`, `γ > 0` with
`γ μ ‖A A*‖ / (1 - 2 σ μ) < 1`, weights `α_k ∈ [0, 1]` with `∑ α_k (1 - α_k) = +∞`, and any
initial vector `c₀ ∈ ℝ^N`, the sequence `y^k = affQuadProxYSeq C a b σ μ γ x α c₀ k` converges to
`\mathrm{prox}_{\mu f}(x)`. -/
theorem tendsto_affQuadProxYSeq_proximalMap
    {C : Set (EuclideanSpace ℝ (Fin N))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC_sub : C ⊆ Convex.probSimplex (Fin N))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ)
    {σ : ℝ} (hσ : 0 < σ) {μ : ℝ≥0} (hμ0 : 0 < μ) (hσμ : 2 * σ * (μ : ℝ) < 1)
    {γ : ℝ} (hγ : 0 < γ)
    (hγ_bound :
      γ * (μ : ℝ) * ‖(affMatrixOp a).comp (affMatrixOp a).adjoint‖ /
        (1 - 2 * σ * (μ : ℝ)) < 1)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℕ → ℝ}
    (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ 1)
    (hα_div : ¬ Summable fun k ↦ α k * (1 - α k))
    (c₀ : EuclideanSpace ℝ (Fin N)) :
    Tendsto (affQuadProxYSeq C a b σ (μ : ℝ) γ x α c₀) atTop
      (𝓝 (TauCeti.proximalMap (fun z ↦ (affQuadSupFun C a b σ z : EReal)) μ x)) := by
  let f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n) → EReal :=
    fun d z ↦ (affQuadMember a b σ d z : EReal)
  have hf_eq : (fun z ↦ (affQuadSupFun C a b σ z : EReal)) = familySup C f :=
    funext fun z ↦ coe_affQuadSupFun_eq_familySup hC_ne hC_sub a b σ z
  obtain ⟨-, ⟨cInit, hcInit_act⟩, hprox_fam⟩ :=
    affQuad_family_props hC_ne hC_closed hC_conv hC_sub a b hσ hμ0 hσμ x
  let T := affQuadProxStep C a b σ (μ : ℝ) γ x
  have hT_avg : Optimization.IsAveragedOn 1 Set.univ T :=
    Optimization.isAveragedOn_one_iff.2
      (isNonexpansive_affQuadProxStep hC_ne hC_closed hC_conv a b hμ0 hσμ hγ hγ_bound x)
  have hfix : (Function.fixedPoints T).Nonempty :=
    ⟨cInit, ((mem_activeEnvSet_affQuad_iff_fixedPoint hC_ne hC_closed hC_conv hC_sub
      a b hσ hμ0 hσμ hγ x (mem_activeEnvSet_iff.1 hcInit_act).1).1 hcInit_act).symm⟩
  have hkm_eq : affQuadProxCSeq C a b σ (μ : ℝ) γ x α c₀ = krasnoselskiiMann T α c₀ := by
    funext k; induction k with
    | zero => rfl
    | succ k ih => rw [affQuadProxCSeq_succ, krasnoselskiiMann_succ, ih, add_comm]
  obtain ⟨cStar, ⟨hcStar_fix, hcStar_weak⟩, _⟩ :=
    hT_avg.existsUnique_mem_and_tendsto_toWeakSpace_krasnoselskiiMann hfix hα0
      (fun k ↦ by simpa using hα1 k) (by simpa using hα_div) c₀
  have hcStar_tendsto : Tendsto (affQuadProxCSeq C a b σ (μ : ℝ) γ x α c₀) atTop (𝓝 cStar) := by
    rw [hkm_eq]; exact tendsto_of_tendsto_toWeakSpace_euclidean hcStar_weak
  have hcStar_mem : cStar ∈ C := by
    have hT_mem : T cStar ∈ C := Optimization.convexProj_mem hC_ne hC_closed hC_conv _
    rwa [hcStar_fix] at hT_mem
  have hcStar_act : cStar ∈ activeEnvSet C f μ x :=
    (mem_activeEnvSet_affQuad_iff_fixedPoint hC_ne hC_closed hC_conv hC_sub
      a b hσ hμ0 hσμ hγ x hcStar_mem).2 hcStar_fix.symm
  have hprox_eq : TauCeti.proximalMap (fun z ↦ (affQuadSupFun C a b σ z : EReal)) μ x =
      affQuadProxY a σ (μ : ℝ) x cStar := by
    rw [hf_eq, hprox_fam cStar hcStar_act, (affQuadMember_moreau_and_prox a b hμ0 hσμ x cStar).2]
  have hy_cont : Continuous (affQuadProxY a σ (μ : ℝ) x) := by
    rw [show affQuadProxY a σ (μ : ℝ) x =
        fun c ↦ (1 - 2 * σ * (μ : ℝ))⁻¹ • (x - (μ : ℝ) • (affMatrixOp a).adjoint c) from
      funext fun c ↦ affQuadProxY_def a σ (μ : ℝ) x c]
    exact (continuous_const.sub ((affMatrixOp a).adjoint.continuous.const_smul (μ : ℝ))).const_smul
      (1 - 2 * σ * (μ : ℝ))⁻¹
  rw [hprox_eq]; exact (hy_cont.tendsto cStar).comp hcStar_tendsto

end AffQuadSupSection

end

end

end Papers.arxiv_2502_00525
