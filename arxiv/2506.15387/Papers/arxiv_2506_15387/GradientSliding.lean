module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhui Zhang, Patrick Jaillet,
   "Multi-Timescale Primal Dual Hybrid Gradient with Application to Distributed Optimization",
   arXiv:2506.15387, https://arxiv.org/abs/2506.15387. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15387.SaddlePoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Generalized Gradient Sliding Procedure

Generalized gradient sliding (`Algorithm 3`) for minimizing a sum of a
linear term, a convex function with a subgradient oracle, and a weighted sum of Bregman divergences;
generalized three-point proximal optimality (`Lemma A.1`); ergodic
convergence bound (`Lemma A.2`); explicit step-size schedules for
non-strongly-convex and strongly-convex regimes (`Corollary A.1`); and
instantiation to the multi-timescale primal mirror subproblem (`Corollary 3.1`).

## Main declarations

* `Papers.arxiv_2506_15387.gradientSlidingObj`, `Papers.arxiv_2506_15387.IsGradientSlidingSeq`,
  `Papers.arxiv_2506_15387.exists_isGradientSlidingSeq`: composite Bregman-mixture objective,
  generalized gradient sliding iterates and ergodic average, feasibility, and existence.
* `Papers.arxiv_2506_15387.bregman_sum_prox_le`: generalized three-point proximal inequality
  (`Lemma A.1`).
* `Papers.arxiv_2506_15387.gradientSliding_bound`: general weighted ergodic bound for Algorithm 3
  (`Lemma A.2`).
* `Papers.arxiv_2506_15387.gradientSliding_bound_nonstronglyConvex`,
  `Papers.arxiv_2506_15387.gradientSliding_bound_stronglyConvex`,
  `Papers.arxiv_2506_15387.gradientSliding_stronglyConvex_err_le`: explicit step-size schedules
  for `μ ≥ 0` and `μ > 0` (`Corollary A.1`).
* `Papers.arxiv_2506_15387.primalSubproblemObj`,
  `Papers.arxiv_2506_15387.SatisfiesPrimalApproxProp`,
  `Papers.arxiv_2506_15387.satisfiesPrimalApproxProp_of_isMinOn`,
  `Papers.arxiv_2506_15387.satisfiesPrimalApproxProp_of_gradientSliding_nonstronglyConvex`,
  `Papers.arxiv_2506_15387.satisfiesPrimalApproxProp_of_gradientSliding_stronglyConvex`:
  primal subproblem objective, approximate optimality condition `\eqref{eq:primal-approx-prop}`,
  exact-minimizer specialization, and `Corollary 3.1`.

## Source correspondence

Read against `arXiv:2506.15387v2` (`main_v2.tex`), Section 3.1 and
Appendix A:
* `\label{alg:CS-procedure}` (lines 1700–1718): `gradientSlidingObj`, `convexOn_gradientSlidingObj`,
  `IsGradientSlidingSeq`, `IsGradientSlidingSeq.iter_mem`, `IsGradientSlidingSeq.mem_domain`,
  `exists_isGradientSlidingSeq`.
* `\label{lm:generalized_lm5}` (lines 1724–1749): `bregman_sum_prox_le`.
* `\label{lm:modified_prop2}` (lines 1751–1775): `gradientSliding_bound`.
* `\label{cor:lambda_beta}` (lines 1781–1797): `gradientSliding_bound_nonstronglyConvex`,
  `gradientSliding_bound_stronglyConvex`, `gradientSliding_stronglyConvex_err_le`.
* `\label{eq:primal-md-obj}`, `\label{cor:cs-prop-aux}`
  (lines 310–338): `primalSubproblemObj`, `SatisfiesPrimalApproxProp`,
  `satisfiesPrimalApproxProp_of_isMinOn`,
  `satisfiesPrimalApproxProp_of_gradientSliding_nonstronglyConvex`,
  `satisfiesPrimalApproxProp_of_gradientSliding_stronglyConvex`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2506_15387

/-! ### 1. Algorithm 3: Generalized gradient sliding procedure -/

section Algorithm3

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Composite objective `Φ(u) = ⟪v, u⟫_ℝ + φ u + ∑ i ∈ s, η_i i * bregmanDivergence w u (x_i i)`
of the generalized gradient sliding procedure. -/
def gradientSlidingObj (φ : E → ℝ) (w : E → ℝ) (s : Finset ι) (η_i : ι → ℝ) (v : E)
    (x_i : ι → E) (u : E) : ℝ :=
  ⟪v, u⟫_ℝ + φ u + ∑ i ∈ s, η_i i * bregmanDivergence w u (x_i i)

/-- Defining formula of `gradientSlidingObj`. -/
@[simp, grind =]
theorem gradientSlidingObj_apply (φ : E → ℝ) (w : E → ℝ) (s : Finset ι) (η_i : ι → ℝ) (v : E)
    (x_i : ι → E) (u : E) :
    gradientSlidingObj φ w s η_i v x_i u =
      ⟪v, u⟫_ℝ + φ u + ∑ i ∈ s, η_i i * bregmanDivergence w u (x_i i) := rfl

/-- Convexity of `gradientSlidingObj φ w s η_i v x_i` on `U` when `φ` is convex on `U`, `w` is a
distance generating function on `U`, and `η_i i ≥ 0` on `s`. -/
theorem convexOn_gradientSlidingObj {U : Set E} {p : Seminorm ℝ E} {φ w : E → ℝ} {s : Finset ι}
    {η_i : ι → ℝ} (v : E) (x_i : ι → E) (hφ : ConvexOn ℝ U φ)
    (hw : IsDistanceGeneratingFun U p 1 w) (hη : ∀ i ∈ s, 0 ≤ η_i i) :
    ConvexOn ℝ U (gradientSlidingObj φ w s η_i v x_i) := by
  have hw_conv : ConvexOn ℝ U w := hw.convexOn
  have hbreg : ∀ i ∈ s, ConvexOn ℝ U (fun u ↦ η_i i * bregmanDivergence w u (x_i i)) := by
    intro i hi
    refine ⟨hw.1, fun u hu u' hu' a b ha hb hab ↦ ?_⟩
    have hw_ineq := hw_conv.2 hu hu' ha hb hab
    have hconst : (a + b) * (w (x_i i) - fderiv ℝ w (x_i i) (x_i i)) =
        w (x_i i) - fderiv ℝ w (x_i i) (x_i i) := by rw [hab, one_mul]
    have hdiff : bregmanDivergence w (a • u + b • u') (x_i i) ≤
        a * bregmanDivergence w u (x_i i) + b * bregmanDivergence w u' (x_i i) := by
      simp only [smul_eq_mul, bregmanDivergence_def, map_sub, map_add, map_smul] at hw_ineq ⊢
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (hη i hi)
    simp only [smul_eq_mul]; linarith
  have hlin := (innerSL ℝ v).convexOn hw.1
  refine ⟨hw.1, fun u hu u' hu' a b ha hb hab ↦ ?_⟩
  have h1 : ⟪v, a • u + b • u'⟫_ℝ ≤ a * ⟪v, u⟫_ℝ + b * ⟪v, u'⟫_ℝ := hlin.2 hu hu' ha hb hab
  have h2 := hφ.2 hu hu' ha hb hab
  have h3 : (∑ i ∈ s, η_i i * bregmanDivergence w (a • u + b • u') (x_i i)) ≤
      a * (∑ i ∈ s, η_i i * bregmanDivergence w u (x_i i)) +
        b * (∑ i ∈ s, η_i i * bregmanDivergence w u' (x_i i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ by
      simpa only [smul_eq_mul] using (hbreg i hi).2 hu hu' ha hb hab
  simp only [gradientSlidingObj_apply, smul_eq_mul] at h2 ⊢; linarith

/-- Trajectory `(u, uHat)` of the generalized gradient sliding procedure (`Algorithm 3`). -/
def IsGradientSlidingSeq (U : Set E) (w : E → ℝ) (φ' : E → E) (s : Finset ι) (η_i : ι → ℝ)
    (v : E) (x_i : ι → E) (xInit : E) (T : ℕ) (β lam : ℕ → ℝ) (u : ℕ → E) (uHat : E) : Prop :=
  let η := ∑ i ∈ s, η_i i
  u 0 = xInit ∧
    (∀ t ∈ Finset.Icc 1 T, u t ∈ U ∧
      ∀ y ∈ U,
        ⟪v + φ' (u (t - 1)), u t⟫_ℝ + ∑ i ∈ s, η_i i * bregmanDivergence w (u t) (x_i i) +
          (η * β t) * bregmanDivergence w (u t) (u (t - 1)) ≤
        ⟪v + φ' (u (t - 1)), y⟫_ℝ + ∑ i ∈ s, η_i i * bregmanDivergence w y (x_i i) +
          (η * β t) * bregmanDivergence w y (u (t - 1))) ∧
    uHat = (∑ t ∈ Finset.Icc 1 T, lam t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, lam t • u t

/-- Defining formula of `IsGradientSlidingSeq`. -/
theorem isGradientSlidingSeq_def (U : Set E) (w : E → ℝ) (φ' : E → E) (s : Finset ι)
    (η_i : ι → ℝ) (v : E) (x_i : ι → E) (xInit : E) (T : ℕ) (β lam : ℕ → ℝ) (u : ℕ → E)
    (uHat : E) :
    IsGradientSlidingSeq U w φ' s η_i v x_i xInit T β lam u uHat ↔
      let η := ∑ i ∈ s, η_i i
      u 0 = xInit ∧
        (∀ t ∈ Finset.Icc 1 T, u t ∈ U ∧
          ∀ y ∈ U,
            ⟪v + φ' (u (t - 1)), u t⟫_ℝ + ∑ i ∈ s, η_i i * bregmanDivergence w (u t) (x_i i) +
              (η * β t) * bregmanDivergence w (u t) (u (t - 1)) ≤
            ⟪v + φ' (u (t - 1)), y⟫_ℝ + ∑ i ∈ s, η_i i * bregmanDivergence w y (x_i i) +
              (η * β t) * bregmanDivergence w y (u (t - 1))) ∧
        uHat = (∑ t ∈ Finset.Icc 1 T, lam t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, lam t • u t := Iff.rfl

/-- Every iterate `u t` (`t ≤ T`) of a gradient sliding sequence initialized in `U` lies in `U`. -/
theorem IsGradientSlidingSeq.iter_mem {U : Set E} {w : E → ℝ} {φ' : E → E} {s : Finset ι}
    {η_i : ι → ℝ} {v : E} {x_i : ι → E} {xInit : E} {T : ℕ} {β lam : ℕ → ℝ} {u : ℕ → E}
    {uHat : E} (hgs : IsGradientSlidingSeq U w φ' s η_i v x_i xInit T β lam u uHat)
    (hxInit : xInit ∈ U) {t : ℕ} (ht : t ≤ T) : u t ∈ U := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact hgs.1.symm ▸ hxInit
  · exact (hgs.2.1 t (Finset.mem_Icc.2 ⟨ht_pos, ht⟩)).1

/-- The ergodic output `uHat` of a gradient sliding sequence belongs to the convex set `U`. -/
theorem IsGradientSlidingSeq.mem_domain {U : Set E} {w : E → ℝ} {φ' : E → E} {s : Finset ι}
    {η_i : ι → ℝ} {v : E} {x_i : ι → E} {xInit : E} {T : ℕ} {β lam : ℕ → ℝ} {u : ℕ → E}
    {uHat : E} (hgs : IsGradientSlidingSeq U w φ' s η_i v x_i xInit T β lam u uHat)
    (hU : Convex ℝ U) (hlam_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ lam t)
    (hlam_pos : 0 < ∑ t ∈ Finset.Icc 1 T, lam t) : uHat ∈ U := by
  set Λ := ∑ t ∈ Finset.Icc 1 T, lam t
  have hsum_w : ∑ t ∈ Finset.Icc 1 T, Λ⁻¹ * lam t = 1 := by
    rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hlam_pos.ne'
  rw [hgs.2.2, Finset.smul_sum]; simp_rw [← mul_smul]
  exact hU.sum_mem (fun t ht ↦ mul_nonneg (inv_nonneg.2 hlam_pos.le) (hlam_nn t ht)) hsum_w
    fun t ht ↦ (hgs.2.1 t ht).1

private lemma sum_option_insert [DecidableEq ι] (s : Finset ι) (f : Option ι → ℝ) :
    ∑ o ∈ insert none (s.image some), f o = f none + ∑ i ∈ s, f (some i) := by
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]

/-- Existence of a generalized gradient sliding trajectory `(u, uHat)` on a real Hilbert space
whenever `HasExactPrimalMirrorStep U w` holds, `∑ i ∈ s, η_i i > 0`, and `β t > 0` for
`1 ≤ t ≤ T`. -/
theorem exists_isGradientSlidingSeq [CompleteSpace E] {U : Set E} {w : E → ℝ}
    (hw : HasExactPrimalMirrorStep U w) (φ' : E → E) (s : Finset ι) {η_i : ι → ℝ}
    (hη_pos : 0 < ∑ i ∈ s, η_i i) (v : E) (x_i : ι → E) (xInit : E) (T : ℕ) {β : ℕ → ℝ}
    (hβ : ∀ t ∈ Finset.Icc 1 T, 0 < β t) (lam : ℕ → ℝ) :
    ∃ u uHat, IsGradientSlidingSeq U w φ' s η_i v x_i xInit T β lam u uHat := by
  classical
  set η : ℝ := ∑ i ∈ s, η_i i
  let sOpt : Finset (Option ι) := insert none (s.image some)
  have hstep : ∀ (k : ℕ) (uPrev : E), ∃ uNext ∈ U, ∀ y ∈ U,
      ⟪v + φ' uPrev, uNext⟫_ℝ + ∑ i ∈ s, η_i i * bregmanDivergence w uNext (x_i i) +
        (if k + 1 ∈ Finset.Icc 1 T then η * β (k + 1) else η) *
          bregmanDivergence w uNext uPrev ≤
      ⟪v + φ' uPrev, y⟫_ℝ + ∑ i ∈ s, η_i i * bregmanDivergence w y (x_i i) +
        (if k + 1 ∈ Finset.Icc 1 T then η * β (k + 1) else η) *
          bregmanDivergence w y uPrev := by
    intro k uPrev
    let w₀ : ℝ := if k + 1 ∈ Finset.Icc 1 T then η * β (k + 1) else η
    have hw₀ : 0 < w₀ := by
      dsimp only [w₀]; split_ifs with hk
      · exact mul_pos hη_pos (hβ (k + 1) hk)
      · exact hη_pos
    let α : Option ι → ℝ := fun o ↦ Option.elim o w₀ η_i
    let z : Option ι → E := fun o ↦ Option.elim o uPrev x_i
    obtain ⟨uNext, huNext, hmin⟩ := hw.exists_bregman_sum sOpt α z (by
      rw [sum_option_insert s α]; dsimp only [α, Option.elim_none, Option.elim_some]; linarith)
      (v + φ' uPrev)
    refine ⟨uNext, huNext, fun y hy ↦ ?_⟩
    have hle := hmin y hy
    rw [sum_option_insert s (fun o ↦ α o * bregmanDivergence w uNext (z o)),
      sum_option_insert s (fun o ↦ α o * bregmanDivergence w y (z o))] at hle
    dsimp only [α, z, Option.elim_none, Option.elim_some] at hle; linarith
  choose stepFn hstep_mem hstep_min using hstep
  let u : ℕ → E := Nat.rec xInit stepFn
  let uHat : E := (∑ t ∈ Finset.Icc 1 T, lam t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, lam t • u t
  refine ⟨u, uHat, rfl, fun t ht ↦ ?_, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.1 ht).1)
  refine ⟨hstep_mem k (u k), fun y hy ↦ ?_⟩
  simpa only [u, Nat.succ_sub_one, ht, ↓reduceIte] using hstep_min k (u k) y hy

end Algorithm3

/-! ### 2. Lemma A.1: Generalized three-point Bregman proximal inequality -/

section GeneralizedLemma5

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma A.1** (`\label{lm:generalized_lm5}`, generalizing Lemma 5 in Lan et al., 2020):
if `uStar ∈ U` minimizes `u ↦ q u + ∑ i ∈ s, η_i i * bregmanDivergence w u (x_i i)` on a convex
set `U` for a convex function `q` and a distance generating function `w`, then for every `u ∈ U`,
`q uStar + ∑ i ∈ s, η_i i * D_w(uStar, x_i i) ≤`
`q u + ∑ i ∈ s, η_i i * D_w(u, x_i i) - ∑ i ∈ s, η_i i * D_w(u, uStar)`. -/
theorem bregman_sum_prox_le {U : Set E} {p : Seminorm ℝ E} {q w : E → ℝ} {s : Finset ι}
    {η_i : ι → ℝ} {x_i : ι → E} {uStar u : E}
    (hq : ConvexOn ℝ U q) (hw : IsDistanceGeneratingFun U p 1 w)
    (huStar : uStar ∈ U) (hu : u ∈ U)
    (hmin : ∀ y ∈ U,
      q uStar + ∑ i ∈ s, η_i i * bregmanDivergence w uStar (x_i i) ≤
        q y + ∑ i ∈ s, η_i i * bregmanDivergence w y (x_i i)) :
    q uStar + ∑ i ∈ s, η_i i * bregmanDivergence w uStar (x_i i) ≤
      q u + ∑ i ∈ s, η_i i * bregmanDivergence w u (x_i i) -
        ∑ i ∈ s, η_i i * bregmanDivergence w u uStar := by
  let d : E := u - uStar
  let γ : ℝ → E := fun t ↦ uStar + t • d
  have hγ_deriv : HasDerivAt γ d 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add uStar
  have hterm_deriv : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ η_i i *
      (bregmanDivergence w (γ t) (x_i i) - bregmanDivergence w uStar (x_i i)))
      (η_i i * (fderiv ℝ w uStar - fderiv ℝ w (x_i i)) d) 0 := by
    intro i
    have hbd_fderiv : HasFDerivAt (fun y : E ↦ bregmanDivergence w y (x_i i))
        (fderiv ℝ w uStar - fderiv ℝ w (x_i i)) (γ 0) := by
      have hγ0 : γ 0 = uStar := by simp [γ]
      rw [hγ0]
      have h1 := (hw.2.2.1 uStar huStar).hasFDerivAt
      have h2 := ((fderiv ℝ w (x_i i)).hasFDerivAt.comp uStar
        ((hasFDerivAt_id uStar).sub_const (x_i i))).const_add (w (x_i i))
      convert h1.sub h2 using 1 <;> ext <;> simp [bregmanDivergence_def]; ring
    simpa [γ, d] using ((hbd_fderiv.comp_hasDerivAt 0 hγ_deriv).sub_const
      (bregmanDivergence w uStar (x_i i))).const_mul (η_i i)
  have hsum_deriv : HasDerivAt (fun t : ℝ ↦ ∑ i ∈ s, η_i i *
      (bregmanDivergence w (γ t) (x_i i) - bregmanDivergence w uStar (x_i i)))
      (∑ i ∈ s, η_i i * (fderiv ℝ w uStar - fderiv ℝ w (x_i i)) d) 0 :=
    (HasDerivAt.sum fun i _ ↦ hterm_deriv i).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (Finset.sum_apply t s (fun i r ↦
        η_i i * (bregmanDivergence w (γ r) (x_i i) - bregmanDivergence w uStar (x_i i)))).symm)
  have ht_tendsto : Tendsto (fun t : ℝ ↦ t⁻¹ * ∑ i ∈ s, η_i i *
      (bregmanDivergence w (γ t) (x_i i) - bregmanDivergence w uStar (x_i i)))
      (𝓝[>] 0) (𝓝 (∑ i ∈ s, η_i i * (fderiv ℝ w uStar - fderiv ℝ w (x_i i)) d)) := by
    have hs := hsum_deriv.hasDerivWithinAt (s := Ioi (0 : ℝ))
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hs
    exact hs.congr fun t ↦ by simp [slope_def_field, γ, div_eq_inv_mul]
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (q u - q uStar) + t⁻¹ * ∑ i ∈ s, η_i i *
      (bregmanDivergence w (γ t) (x_i i) - bregmanDivergence w uStar (x_i i)) := by
    refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have hcomb : γ t = (1 - t) • uStar + t • u := by
      simp only [γ, d, sub_smul, one_smul, smul_sub]; abel
    have hq_le : q (γ t) - q uStar ≤ t * (q u - q uStar) := by
      have hconv := hq.2 huStar hu (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [← hcomb] at hconv; simp only [smul_eq_mul] at hconv; linarith
    have hmin_t := hmin (γ t)
      (hcomb ▸ hw.1 huStar hu (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t))
    have hsum_eq : ∑ i ∈ s, η_i i * (bregmanDivergence w (γ t) (x_i i) -
        bregmanDivergence w uStar (x_i i)) =
        (∑ i ∈ s, η_i i * bregmanDivergence w (γ t) (x_i i)) -
          (∑ i ∈ s, η_i i * bregmanDivergence w uStar (x_i i)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hdiv := mul_le_mul_of_nonneg_left (show 0 ≤ t * (q u - q uStar) +
      ∑ i ∈ s, η_i i * (bregmanDivergence w (γ t) (x_i i) -
        bregmanDivergence w uStar (x_i i)) by linarith) (inv_nonneg.2 ht.1.le)
    rw [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hdiv; exact hdiv
  have hlim_nonneg := ge_of_tendsto (tendsto_const_nhds.add ht_tendsto) hnonneg
  have h3_sum : ∑ i ∈ s, η_i i * (fderiv ℝ w uStar - fderiv ℝ w (x_i i)) d =
      (∑ i ∈ s, η_i i * bregmanDivergence w u (x_i i)) -
        (∑ i ∈ s, η_i i * bregmanDivergence w uStar (x_i i)) -
        (∑ i ∈ s, η_i i * bregmanDivergence w u uStar) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h3 := bregmanDivergence_three_point w u uStar (x_i i)
    have hdiff : (fderiv ℝ w uStar - fderiv ℝ w (x_i i)) d =
        bregmanDivergence w u (x_i i) - bregmanDivergence w uStar (x_i i) -
          bregmanDivergence w u uStar := by
      dsimp only [d]; simp only [sub_apply] at h3 ⊢; linarith
    rw [hdiff]; ring
  linarith

end GeneralizedLemma5

/-! ### 3. Lemma A.2: Ergodic convergence bound for Algorithm 3 -/

section LemmaA2

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_Icc_succ_left {f : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, f t = f 1 + ∑ t ∈ Finset.Icc 1 (T - 1), f (t + 1) := by
  have hdecomp : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hdecomp, Finset.sum_insert (by simp)]
  congr 1
  refine Finset.sum_bij (fun t _ ↦ t - 1) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
    (fun k hk ↦ ⟨k + 1, ?_, by omega⟩) (fun t ht ↦ ?_) <;>
    simp only [Finset.mem_Icc] at * <;> first | omega | (congr 1; omega)

private lemma sum_Icc_succ_right {f : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, f t = (∑ t ∈ Finset.Icc 1 (T - 1), f t) + f T := by
  have hdecomp : Finset.Icc 1 T = insert T (Finset.Icc 1 (T - 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hdecomp, Finset.sum_insert (by simp; omega), add_comm]

private lemma one_step_gradientSliding_le {U : Set E} {p : Seminorm ℝ E} {μ M : ℝ}
    {φ w : E → ℝ} {φ' : E → E} {s : Finset ι} {η_i : ι → ℝ} {v : E} {x_i : ι → E}
    {invC β_t : ℝ} {uPrev uCur u : E}
    (hφ : IsSubgradBregmanBounded U p μ M φ φ') (hw : IsDistanceGeneratingFun U p 1 w)
    (hη_pos : 0 < ∑ i ∈ s, η_i i) (hβ_pos : 0 < β_t)
    (hinvC : ∀ x ∈ U, ∀ z ∈ U, invC * bregmanDivergence w x z ≤ (μ / 2) * (p (x - z)) ^ 2)
    (huPrev : uPrev ∈ U) (huCur : uCur ∈ U) (hu : u ∈ U)
    (hmin : ∀ y ∈ U,
      ⟪v + φ' uPrev, uCur⟫_ℝ + ∑ i ∈ s, η_i i * bregmanDivergence w uCur (x_i i) +
        ((∑ i ∈ s, η_i i) * β_t) * bregmanDivergence w uCur uPrev ≤
      ⟪v + φ' uPrev, y⟫_ℝ + ∑ i ∈ s, η_i i * bregmanDivergence w y (x_i i) +
        ((∑ i ∈ s, η_i i) * β_t) * bregmanDivergence w y uPrev) :
    gradientSlidingObj φ w s η_i v x_i uCur - gradientSlidingObj φ w s η_i v x_i u ≤
      ((∑ i ∈ s, η_i i) * β_t - invC) * bregmanDivergence w u uPrev -
        (∑ i ∈ s, η_i i) * (1 + β_t) * bregmanDivergence w u uCur +
        M ^ 2 / (2 * (∑ i ∈ s, η_i i) * β_t) := by
  classical
  set η : ℝ := ∑ i ∈ s, η_i i
  let sOpt : Finset (Option ι) := insert none (s.image some)
  let α : Option ι → ℝ := fun o ↦ Option.elim o (η * β_t) η_i
  let z : Option ι → E := fun o ↦ Option.elim o uPrev x_i
  have hexp : ∀ x : E, ∑ o ∈ sOpt, α o * bregmanDivergence w x (z o) =
      (η * β_t) * bregmanDivergence w x uPrev + ∑ i ∈ s, η_i i * bregmanDivergence w x (x_i i) :=
    fun x ↦ sum_option_insert s (fun o ↦ α o * bregmanDivergence w x (z o))
  have h3 : ⟪v + φ' uPrev, uCur⟫_ℝ + ∑ o ∈ sOpt, α o * bregmanDivergence w uCur (z o) ≤
      ⟪v + φ' uPrev, u⟫_ℝ + ∑ o ∈ sOpt, α o * bregmanDivergence w u (z o) -
        ∑ o ∈ sOpt, α o * bregmanDivergence w u uCur :=
    bregman_sum_prox_le (s := sOpt) (η_i := α) (x_i := z)
      ((innerSL ℝ (v + φ' uPrev)).convexOn hw.1) hw huCur hu fun y hy ↦ by
        rw [hexp uCur, hexp y]; linarith [hmin y hy]
  rw [hexp uCur, hexp u, ← Finset.sum_mul, sum_option_insert s α] at h3
  simp only [α, Option.elim_none, Option.elim_some] at h3
  have hφ_up := (hφ.2.2.2 uCur huCur uPrev huPrev).2
  have hφ_low := (hφ.2.2.2 u hu uPrev huPrev).1
  have hinner_diff : ⟪v + φ' uPrev, uCur⟫_ℝ - ⟪v + φ' uPrev, u⟫_ℝ =
      ⟪v, uCur⟫_ℝ - ⟪v, u⟫_ℝ + ⟪φ' uPrev, uCur - uPrev⟫_ℝ - ⟪φ' uPrev, u - uPrev⟫_ℝ := by
    rw [inner_add_left, inner_add_left, inner_sub_right, inner_sub_right]; ring
  have hηβ : 0 < η * β_t := mul_pos hη_pos hβ_pos
  have hquad_step :
      M * p (uCur - uPrev) - (η * β_t) * bregmanDivergence w uCur uPrev ≤
        M ^ 2 / (2 * η * β_t) := by
    have h1 := mul_le_mul_of_nonneg_left (hw.bregmanDivergence_ge huCur huPrev) hηβ.le
    have hsq : 0 ≤ (η * β_t * p (uCur - uPrev) - M) ^ 2 := sq_nonneg _
    rw [le_div_iff₀ (by positivity : 0 < 2 * η * β_t)]; nlinarith
  have hinvC_u := hinvC u hu uPrev huPrev
  simp only [gradientSlidingObj_apply]; linarith

/-- **Lemma A.2**: weighted ergodic convergence bound for the
generalized gradient sliding procedure (`Algorithm 3`) under `IsSubgradBregmanBounded U p μ M φ φ'`,
covering both `invC = 0` (`C = ∞` or `μ = 0`) and `invC = μ / C` with `IsBregmanQuadBounded`. -/
theorem gradientSliding_bound {U : Set E} {p : Seminorm ℝ E} {μ M : ℝ} {φ w : E → ℝ} {φ' : E → E}
    {s : Finset ι} {η_i : ι → ℝ} {v : E} {x_i : ι → E} {xInit : E} {T : ℕ} {β lam : ℕ → ℝ}
    {u : ℕ → E} {uHat : E} {invC : ℝ}
    (hφ : IsSubgradBregmanBounded U p μ M φ φ') (hw : IsDistanceGeneratingFun U p 1 w)
    (hη_nn : ∀ i ∈ s, 0 ≤ η_i i) (hη_pos : 0 < ∑ i ∈ s, η_i i) (hxInit : xInit ∈ U)
    (hT : 1 ≤ T) (hlam : ∀ t ∈ Finset.Icc 1 T, 0 < lam t) (hβ : ∀ t ∈ Finset.Icc 1 T, 0 < β t)
    (hinvC : invC = 0 ∨ ∃ C, IsBregmanQuadBounded U p C w ∧ invC = μ / C)
    (hrec : ∀ t ∈ Finset.Icc 1 (T - 1),
      lam (t + 1) * ((∑ i ∈ s, η_i i) * β (t + 1) - invC) ≤
        lam t * (1 + β t) * (∑ i ∈ s, η_i i))
    (hgs : IsGradientSlidingSeq U w φ' s η_i v x_i xInit T β lam u uHat) {uStar : E}
    (huStar : uStar ∈ U) :
    let Φ := gradientSlidingObj φ w s η_i v x_i
    let η := ∑ i ∈ s, η_i i
    (∑ t ∈ Finset.Icc 1 T, lam t) * (Φ uHat - Φ uStar) ≤
      (η * β 1 - invC) * lam 1 * bregmanDivergence w uStar (u 0) -
        η * (1 + β T) * lam T * bregmanDivergence w uStar (u T) +
        ∑ t ∈ Finset.Icc 1 T, M ^ 2 * lam t / (2 * η * β t) := by
  intro Φ η
  have hinvC_le : ∀ x ∈ U, ∀ z ∈ U, invC * bregmanDivergence w x z ≤ (μ / 2) * (p (x - z)) ^ 2 := by
    rcases hinvC with rfl | ⟨C, hC, rfl⟩
    · intro x _ z _; rw [zero_mul]; have := hφ.2.1; positivity
    · intro x hx z hz
      calc (μ / C) * bregmanDivergence w x z ≤ (μ / C) * ((C / 2) * (p (x - z)) ^ 2) :=
            mul_le_mul_of_nonneg_left (hC.2 x hx z hz) (div_nonneg hφ.2.1 hC.1.le)
        _ = (μ / 2) * (p (x - z)) ^ 2 := by field_simp [hC.1.ne']
  have hstep : ∀ t ∈ Finset.Icc 1 T, lam t * (Φ (u t) - Φ uStar) ≤
      lam t * (η * β t - invC) * bregmanDivergence w uStar (u (t - 1)) -
        η * (1 + β t) * lam t * bregmanDivergence w uStar (u t) +
        M ^ 2 * lam t / (2 * η * β t) := by
    intro t ht
    have hmul := mul_le_mul_of_nonneg_left (one_step_gradientSliding_le hφ hw hη_pos (hβ t ht)
      hinvC_le (hgs.iter_mem hxInit (Nat.le_trans (Nat.sub_le t 1) (Finset.mem_Icc.1 ht).2))
      (hgs.iter_mem hxInit (Finset.mem_Icc.1 ht).2)
      huStar (hgs.2.1 t ht).2) (hlam t ht).le
    linarith [show lam t * ((η * β t - invC) * bregmanDivergence w uStar (u (t - 1)) -
        η * (1 + β t) * bregmanDivergence w uStar (u t) + M ^ 2 / (2 * η * β t)) =
      lam t * (η * β t - invC) * bregmanDivergence w uStar (u (t - 1)) -
        η * (1 + β t) * lam t * bregmanDivergence w uStar (u t) +
        M ^ 2 * lam t / (2 * η * β t) by ring]
  have hsum_step : ∑ t ∈ Finset.Icc 1 T, lam t * (Φ (u t) - Φ uStar) ≤
      (η * β 1 - invC) * lam 1 * bregmanDivergence w uStar (u 0) -
        η * (1 + β T) * lam T * bregmanDivergence w uStar (u T) +
        ∑ t ∈ Finset.Icc 1 T, M ^ 2 * lam t / (2 * η * β t) := by
    have hsum1 := Finset.sum_le_sum hstep
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum1
    rw [sum_Icc_succ_left (f := fun t ↦ lam t * (η * β t - invC) *
          bregmanDivergence w uStar (u (t - 1))) hT,
        sum_Icc_succ_right (f := fun t ↦ η * (1 + β t) * lam t *
          bregmanDivergence w uStar (u t)) hT] at hsum1
    simp only [Nat.add_sub_cancel] at hsum1
    have hmid : ∑ t ∈ Finset.Icc 1 (T - 1),
          lam (t + 1) * (η * β (t + 1) - invC) * bregmanDivergence w uStar (u t) ≤
        ∑ t ∈ Finset.Icc 1 (T - 1),
          η * (1 + β t) * lam t * bregmanDivergence w uStar (u t) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht_le : t ≤ T := by have := (Finset.mem_Icc.1 ht).2; omega
      exact mul_le_mul_of_nonneg_right (by linarith [hrec t ht])
        (hw.bregmanDivergence_nonneg huStar (hgs.iter_mem hxInit ht_le))
    have h1_eq : lam 1 * (η * β 1 - invC) * bregmanDivergence w uStar (u (1 - 1)) =
        (η * β 1 - invC) * lam 1 * bregmanDivergence w uStar (u 0) := by
      simp only [Nat.sub_self]; ring
    linarith
  set Λ := ∑ t ∈ Finset.Icc 1 T, lam t
  have hΛ_pos : 0 < Λ :=
    Finset.sum_pos (fun t ht ↦ hlam t ht) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
  have hjensen := (convexOn_gradientSlidingObj v x_i hφ.convexOn hw hη_nn).map_sum_le
    (fun t ht ↦ mul_nonneg (inv_nonneg.2 hΛ_pos.le) (hlam t ht).le)
    (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hΛ_pos.ne')
    (fun t ht ↦ (hgs.2.1 t ht).1)
  have huHat_eq : ∑ t ∈ Finset.Icc 1 T, (Λ⁻¹ * lam t) • u t = uHat := by
    rw [hgs.2.2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [Λ]; rw [mul_smul]
  rw [huHat_eq] at hjensen; simp only [smul_eq_mul] at hjensen
  have h1 := mul_le_mul_of_nonneg_left hjensen hΛ_pos.le
  rw [Finset.mul_sum] at h1
  have h2 : ∑ t ∈ Finset.Icc 1 T, Λ * (Λ⁻¹ * lam t * Φ (u t)) =
      ∑ t ∈ Finset.Icc 1 T, lam t * Φ (u t) :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hΛ_pos.ne', one_mul]
  rw [h2] at h1
  have h1' : Λ * Φ uHat ≤ ∑ t ∈ Finset.Icc 1 T, lam t * Φ (u t) := h1
  have hsub : ∑ t ∈ Finset.Icc 1 T, lam t * (Φ (u t) - Φ uStar) =
      (∑ t ∈ Finset.Icc 1 T, lam t * Φ (u t)) - Λ * Φ uStar := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Λ]
  linarith [h1', hsub, hsum_step]

end LemmaA2

/-! ### 4. Corollary A.1: Step-size schedules for `μ ≥ 0` and `μ > 0` -/

section CorollaryA1

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_Icc_nat_cast (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (t : ℝ) = (T : ℝ) * ((T : ℝ) + 1) / 2 := by
  induction T with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_right (Nat.succ_pos n), Nat.succ_sub_one, ih]; push_cast; ring

private lemma sum_Icc_nat_cast_add_one (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ((t : ℝ) + 1) = (T : ℝ) * ((T : ℝ) + 3) / 2 := by
  rw [Finset.sum_add_distrib, sum_Icc_nat_cast, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one]; ring

/-- **Corollary A.1, Part 1** (`\label{cor:lambda_beta}`, `μ ≥ 0` regime): with `λ_t = t + 1` and
`β_t = t / 2`, Algorithm 3 achieves the `O(1 / (η T^2) + M^2 / (η T))` convergence bound. -/
theorem gradientSliding_bound_nonstronglyConvex {U : Set E} {p : Seminorm ℝ E} {μ M : ℝ}
    {φ w : E → ℝ} {φ' : E → E} {s : Finset ι} {η_i : ι → ℝ} {v : E} {x_i : ι → E}
    {xInit : E} {T : ℕ} {u : ℕ → E} {uHat : E}
    (hφ : IsSubgradBregmanBounded U p μ M φ φ') (hw : IsDistanceGeneratingFun U p 1 w)
    (hη_nn : ∀ i ∈ s, 0 ≤ η_i i) (hη_pos : 0 < ∑ i ∈ s, η_i i) (hxInit : xInit ∈ U)
    (hT : 1 ≤ T)
    (hgs : IsGradientSlidingSeq U w φ' s η_i v x_i xInit T
      (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) u uHat)
    {uStar : E} (huStar : uStar ∈ U) :
    let η := ∑ i ∈ s, η_i i
    ⟪v, uHat - uStar⟫_ℝ + φ uHat - φ uStar ≤
      (2 * η / ((T : ℝ) * ((T : ℝ) + 3))) * bregmanDivergence w uStar xInit +
        ∑ i ∈ s, η_i i * bregmanDivergence w uStar (x_i i) -
        ((((T : ℝ) + 1) * ((T : ℝ) + 2)) / ((T : ℝ) * ((T : ℝ) + 3)) * η) *
          bregmanDivergence w uStar (u T) -
        ∑ i ∈ s, η_i i * bregmanDivergence w uHat (x_i i) +
        4 * M ^ 2 / (η * ((T : ℝ) + 3)) := by
  intro η
  have hη_pos' : 0 < η := hη_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hbase := gradientSliding_bound (invC := 0) hφ hw hη_nn hη_pos hxInit hT
    (fun t ht ↦ by have : (1 : ℝ) ≤ t := Nat.one_le_cast.2 (Finset.mem_Icc.1 ht).1; linarith)
    (fun t ht ↦ by have : (1 : ℝ) ≤ t := Nat.one_le_cast.2 (Finset.mem_Icc.1 ht).1; linarith)
    (Or.inl rfl) (fun t _ ↦ by push_cast; ring_nf; exact le_rfl) hgs huStar
  dsimp only at hbase
  rw [show ∑ i ∈ s, η_i i = η from rfl, sum_Icc_nat_cast_add_one, hgs.1] at hbase
  have herr_sum : ∑ t ∈ Finset.Icc 1 T, M ^ 2 * ((t : ℝ) + 1) / (2 * η * ((t : ℝ) / 2)) ≤
      (T : ℝ) * (2 * M ^ 2 / η) := by
    refine (Finset.sum_le_sum fun t ht ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 (Finset.mem_Icc.1 ht).1
    rw [div_le_div_iff₀ (by positivity) hη_pos']
    have := mul_le_mul_of_nonneg_left (show (t : ℝ) + 1 ≤ 2 * (t : ℝ) by linarith)
      (mul_nonneg (sq_nonneg M) hη_pos'.le)
    linarith
  have hΛ_pos : (0 : ℝ) < (T : ℝ) * ((T : ℝ) + 3) / 2 := by positivity
  have hdiv := (div_le_div_iff_of_pos_right hΛ_pos).2 (by linarith [hbase, herr_sum] :
    (T : ℝ) * ((T : ℝ) + 3) / 2 *
        (gradientSlidingObj φ w s η_i v x_i uHat - gradientSlidingObj φ w s η_i v x_i uStar) ≤
      (η * ((1 : ℕ) / 2) - 0) * ((1 : ℕ) + 1) * bregmanDivergence w uStar xInit -
        η * (1 + (T : ℝ) / 2) * ((T : ℝ) + 1) * bregmanDivergence w uStar (u T) +
        (T : ℝ) * (2 * M ^ 2 / η))
  rw [mul_div_cancel_left₀ _ hΛ_pos.ne'] at hdiv
  have h1 : ((η * ((1 : ℕ) / 2) - 0) * ((1 : ℕ) + 1) * bregmanDivergence w uStar xInit -
        η * (1 + (T : ℝ) / 2) * ((T : ℝ) + 1) * bregmanDivergence w uStar (u T) +
        (T : ℝ) * (2 * M ^ 2 / η)) / ((T : ℝ) * ((T : ℝ) + 3) / 2) =
      (2 * η / ((T : ℝ) * ((T : ℝ) + 3))) * bregmanDivergence w uStar xInit -
        ((((T : ℝ) + 1) * ((T : ℝ) + 2)) / ((T : ℝ) * ((T : ℝ) + 3)) * η) *
          bregmanDivergence w uStar (u T) + 4 * M ^ 2 / (η * ((T : ℝ) + 3)) := by
    push_cast; have hT3 : (T : ℝ) + 3 ≠ 0 := by linarith
    field_simp [hT_pos.ne', hT3, hη_pos'.ne']; ring
  rw [h1] at hdiv; simp only [gradientSlidingObj_apply] at hdiv; rw [inner_sub_right]; linarith

/-- **Corollary A.1, Part 2** (`\label{cor:lambda_beta}`, `μ > 0` and `C < ∞` regime): with
`λ_t = t` and `β_t = (t + 1) μ / (2 η C) + (t - 1) / 2`, Algorithm 3 eliminates the `D(u, xInit)`
term and achieves the `O(C M^2 / (μ T))` rate. -/
theorem gradientSliding_bound_stronglyConvex {U : Set E} {p : Seminorm ℝ E} {μ M C : ℝ}
    {φ w : E → ℝ} {φ' : E → E} {s : Finset ι} {η_i : ι → ℝ} {v : E} {x_i : ι → E}
    {xInit : E} {T : ℕ} {u : ℕ → E} {uHat : E}
    (hφ : IsSubgradBregmanBounded U p μ M φ φ') (hμ : 0 < μ)
    (hw : IsDistanceGeneratingFun U p 1 w) (hC : IsBregmanQuadBounded U p C w)
    (hη_nn : ∀ i ∈ s, 0 ≤ η_i i) (hη_pos : 0 < ∑ i ∈ s, η_i i) (hxInit : xInit ∈ U)
    (hT : 1 ≤ T)
    (hgs : IsGradientSlidingSeq U w φ' s η_i v x_i xInit T
      (fun t ↦ ((t : ℝ) + 1) * μ / (2 * (∑ i ∈ s, η_i i) * C) + ((t : ℝ) - 1) / 2)
      (fun t ↦ (t : ℝ)) u uHat)
    {uStar : E} (huStar : uStar ∈ U) :
    let η := ∑ i ∈ s, η_i i
    let lam : ℕ → ℝ := fun t ↦ (t : ℝ)
    let β : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1) * μ / (2 * η * C) + ((t : ℝ) - 1) / 2
    ⟪v, uHat - uStar⟫_ℝ + φ uHat - φ uStar ≤
      ∑ i ∈ s, η_i i * bregmanDivergence w uStar (x_i i) -
        ∑ i ∈ s, η_i i * bregmanDivergence w uHat (x_i i) -
        (μ / C + η) * bregmanDivergence w uStar (u T) +
        (2 * M ^ 2 / η) / ((T : ℝ) * ((T : ℝ) + 1)) * ∑ t ∈ Finset.Icc 1 T, lam t / β t := by
  intro η lam β
  have hη_pos' : 0 < η := hη_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hC_pos : 0 < C := hC.1
  have hβ_pos : ∀ t ∈ Finset.Icc 1 T, 0 < β t := fun t ht ↦ by
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 (Finset.mem_Icc.1 ht).1; dsimp only [β]; positivity
  have hbase := gradientSliding_bound (invC := μ / C) hφ hw hη_nn hη_pos hxInit hT
    (fun t ht ↦ Nat.cast_pos.2 (Finset.mem_Icc.1 ht).1) hβ_pos (Or.inr ⟨C, hC, rfl⟩)
    (fun t _ ↦ by
      dsimp only [lam, β]; push_cast
      exact (show ((t : ℝ) + 1) * (η * (((t : ℝ) + 1 + 1) * μ / (2 * η * C) +
          ((t : ℝ) + 1 - 1) / 2) - μ / C) =
        (t : ℝ) * (1 + (((t : ℝ) + 1) * μ / (2 * η * C) + ((t : ℝ) - 1) / 2)) * η by
        field_simp [hη_pos'.ne', hC_pos.ne']; ring).le) hgs huStar
  dsimp only at hbase
  rw [show ∑ i ∈ s, η_i i = η from rfl, sum_Icc_nat_cast,
    show η * β 1 - μ / C = 0 by
      dsimp only [β]; push_cast; field_simp [hη_pos'.ne', hC_pos.ne']; ring,
    zero_mul, zero_mul, zero_sub] at hbase
  have hΛ_pos : (0 : ℝ) < (T : ℝ) * ((T : ℝ) + 1) / 2 := by positivity
  have hdiv := (div_le_div_iff_of_pos_right hΛ_pos).2 hbase
  rw [mul_div_cancel_left₀ _ hΛ_pos.ne'] at hdiv
  have hT1 : (T : ℝ) + 1 ≠ 0 := by linarith
  have hcoef : (-(η * (1 + β T) * (T : ℝ) * bregmanDivergence w uStar (u T))) /
      ((T : ℝ) * ((T : ℝ) + 1) / 2) = -(μ / C + η) * bregmanDivergence w uStar (u T) := by
    dsimp only [β]; field_simp [hT_pos.ne', hT1, hη_pos'.ne', hC_pos.ne']; ring
  have hsum_le :
      (∑ t ∈ Finset.Icc 1 T, M ^ 2 * (t : ℝ) / (2 * η * β t)) / ((T : ℝ) * ((T : ℝ) + 1) / 2) ≤
        (2 * M ^ 2 / η) / ((T : ℝ) * ((T : ℝ) + 1)) * ∑ t ∈ Finset.Icc 1 T, lam t / β t := by
    calc (∑ t ∈ Finset.Icc 1 T, M ^ 2 * (t : ℝ) / (2 * η * β t)) / ((T : ℝ) * ((T : ℝ) + 1) / 2)
        = (M ^ 2 / η) / ((T : ℝ) * ((T : ℝ) + 1)) * ∑ t ∈ Finset.Icc 1 T, lam t / β t := by
          rw [Finset.sum_div, Finset.mul_sum (s := Finset.Icc 1 T)]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only [lam]; field_simp [hT_pos.ne', hT1, hη_pos'.ne']
      _ ≤ (2 * M ^ 2 / η) / ((T : ℝ) * ((T : ℝ) + 1)) * ∑ t ∈ Finset.Icc 1 T, lam t / β t := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
            (Finset.sum_nonneg fun t ht ↦ div_nonneg (Nat.cast_nonneg t) (hβ_pos t ht).le)
          rw [div_le_div_iff₀ hη_pos' hη_pos']; nlinarith [sq_nonneg M, hη_pos']
  have h1 := (add_div (-(η * (1 + β T) * (T : ℝ) * bregmanDivergence w uStar (u T)))
    (∑ t ∈ Finset.Icc 1 T, M ^ 2 * (t : ℝ) / (2 * η * β t))
    ((T : ℝ) * ((T : ℝ) + 1) / 2)).trans (by rw [hcoef])
  rw [h1] at hdiv; simp only [gradientSlidingObj_apply] at hdiv; rw [inner_sub_right]; linarith

/-- Explicit `O(C M^2 / (μ (T + 1)))` upper bound on the residual sum in
`gradientSliding_bound_stronglyConvex` (`\label{cor:lambda_beta}`, line 1796). -/
theorem gradientSliding_stronglyConvex_err_le {μ M C η : ℝ} (hμ : 0 < μ) (hC : 0 < C)
    (hη : 0 < η) {T : ℕ} (hT : 1 ≤ T) :
    let lam : ℕ → ℝ := fun t ↦ (t : ℝ)
    let β : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1) * μ / (2 * η * C) + ((t : ℝ) - 1) / 2
    (2 * M ^ 2 / η) / ((T : ℝ) * ((T : ℝ) + 1)) * ∑ t ∈ Finset.Icc 1 T, lam t / β t ≤
      4 * C * M ^ 2 / (μ * ((T : ℝ) + 1)) := by
  intro lam β
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, lam t / β t ≤ (T : ℝ) * (2 * η * C / μ) := by
    refine (Finset.sum_le_sum fun t ht ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 (Finset.mem_Icc.1 ht).1
    have hβ_low : ((t : ℝ) + 1) * μ / (2 * η * C) ≤ β t := by dsimp only [β]; linarith
    have hβ_pos : 0 < β t := lt_of_lt_of_le (by positivity) hβ_low
    rw [div_le_div_iff₀ hβ_pos hμ]
    have hmul := mul_le_mul_of_nonneg_right hβ_low (show 0 ≤ 2 * η * C by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul; dsimp only [lam]; nlinarith
  calc (2 * M ^ 2 / η) / ((T : ℝ) * ((T : ℝ) + 1)) * ∑ t ∈ Finset.Icc 1 T, lam t / β t ≤
        (2 * M ^ 2 / η) / ((T : ℝ) * ((T : ℝ) + 1)) * ((T : ℝ) * (2 * η * C / μ)) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 4 * C * M ^ 2 / (μ * ((T : ℝ) + 1)) := by
      have hT1 : (T : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hT_pos.ne', hT1, hη.ne', hμ.ne']; ring

end CorollaryA1

/-! ### 5. Corollary 3.1: Multi-timescale primal mirror subproblem guarantee -/

section Corollary31

variable {S E : Type*} [Fintype S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)]
  [∀ s, InnerProductSpace ℝ (Y s)] [∀ s, CompleteSpace (Y s)]

/-- Primal mirror-descent subproblem objective `Φ^k(X)` (`\eqref{eq:primal-md-obj}`). -/
def primalSubproblemObj (F : E → ℝ) (w : E → ℝ) (K : ∀ s, E →L[ℝ] Y s) (yBar : PiLp 2 Y)
    (η_s : S → ℝ) (xPrev : S → E) (X : E) : ℝ :=
  F X + ⟪(blockDiagOp K).adjoint yBar, X⟫_ℝ + ∑ s : S, η_s s * bregmanDivergence w X (xPrev s)

/-- Defining formula of `primalSubproblemObj`. -/
@[simp, grind =]
theorem primalSubproblemObj_apply (F : E → ℝ) (w : E → ℝ) (K : ∀ s, E →L[ℝ] Y s) (yBar : PiLp 2 Y)
    (η_s : S → ℝ) (xPrev : S → E) (X : E) :
    primalSubproblemObj F w K yBar η_s xPrev X =
      F X + ⟪(blockDiagOp K).adjoint yBar, X⟫_ℝ +
        ∑ s : S, η_s s * bregmanDivergence w X (xPrev s) := rfl

/-- Identification of `primalSubproblemObj` with `gradientSlidingObj` over `Finset.univ`. -/
theorem primalSubproblemObj_eq_gradientSlidingObj (F : E → ℝ) (w : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    (yBar : PiLp 2 Y) (η_s : S → ℝ) (xPrev : S → E) (X : E) :
    primalSubproblemObj F w K yBar η_s xPrev X =
      gradientSlidingObj F w Finset.univ η_s ((blockDiagOp K).adjoint yBar) xPrev X := by
  simp only [primalSubproblemObj_apply, gradientSlidingObj_apply]; ring

/-- Approximate primal subproblem optimality condition (`\eqref{eq:primal-approx-prop}`). -/
def SatisfiesPrimalApproxProp (𝒳 : Set E) (F : E → ℝ) (w : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    (yBar : PiLp 2 Y) (η_s : S → ℝ) (xPrev : S → E) (invC : ℝ) (xCur xHat : E) (δ : E → ℝ) :
    Prop :=
  ∀ X ∈ 𝒳,
    primalSubproblemObj F w K yBar η_s xPrev xHat ≤
      primalSubproblemObj F w K yBar η_s xPrev X -
        (invC + ∑ s : S, η_s s) * bregmanDivergence w X xCur + δ X

/-- Defining formula of `SatisfiesPrimalApproxProp`. -/
theorem satisfiesPrimalApproxProp_def (𝒳 : Set E) (F : E → ℝ) (w : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    (yBar : PiLp 2 Y) (η_s : S → ℝ) (xPrev : S → E) (invC : ℝ) (xCur xHat : E) (δ : E → ℝ) :
    SatisfiesPrimalApproxProp 𝒳 F w K yBar η_s xPrev invC xCur xHat δ ↔
      ∀ X ∈ 𝒳,
        primalSubproblemObj F w K yBar η_s xPrev xHat ≤
          primalSubproblemObj F w K yBar η_s xPrev X -
            (invC + ∑ s : S, η_s s) * bregmanDivergence w X xCur + δ X := Iff.rfl

/-- Exact minimization of `primalSubproblemObj` (`\label{lm:generalized_lm5}`, line 321) gives
`SatisfiesPrimalApproxProp` with `xHat = xCur`, `invC = 0`, and `δ = 0`. -/
theorem satisfiesPrimalApproxProp_of_isMinOn {𝒳 : Set E} {p : Seminorm ℝ E} {F w : E → ℝ}
    (K : ∀ s, E →L[ℝ] Y s) (yBar : PiLp 2 Y) (η_s : S → ℝ) (xPrev : S → E) {xCur : E}
    (hF : ConvexOn ℝ 𝒳 F) (hw : IsDistanceGeneratingFun 𝒳 p 1 w) (hxCur : xCur ∈ 𝒳)
    (hmin : ∀ X ∈ 𝒳, primalSubproblemObj F w K yBar η_s xPrev xCur ≤
      primalSubproblemObj F w K yBar η_s xPrev X) :
    SatisfiesPrimalApproxProp 𝒳 F w K yBar η_s xPrev 0 xCur xCur (fun _ ↦ 0) := by
  intro X hX
  let q : E → ℝ := fun Z ↦ F Z + ⟪(blockDiagOp K).adjoint yBar, Z⟫_ℝ
  have h3 := bregman_sum_prox_le (q := q) (s := Finset.univ) (η_i := η_s) (x_i := xPrev)
    (hF.add ((innerSL ℝ ((blockDiagOp K).adjoint yBar)).convexOn hw.1)) hw hxCur hX
    fun Z hZ ↦ by simpa only [q, primalSubproblemObj_apply] using hmin Z hZ
  rw [show ∑ s : S, η_s s * bregmanDivergence w X xCur =
    (∑ s : S, η_s s) * bregmanDivergence w X xCur by rw [← Finset.sum_mul]] at h3
  simp only [q, primalSubproblemObj_apply, zero_add, add_zero] at h3 ⊢; linarith

/-- **Corollary 3.1, Part 1** (`\label{cor:cs-prop-aux}`, `μ ≥ 0` regime): running `T_k ≥ 1` steps
of `GS` with `λ_t = t + 1` and `β_t = t / 2` satisfies `\eqref{eq:primal-approx-prop}` with
`invC = 0` and
`δ_k(X) = (2 η_k / (T_k (T_k + 3))) (D(X, xInit) - D(X, X^k)) + 4 M^2 / (η_k (T_k + 3))`. -/
theorem satisfiesPrimalApproxProp_of_gradientSliding_nonstronglyConvex {𝒳 : Set E}
    {p : Seminorm ℝ E} {μ M : ℝ} {F w : E → ℝ} {F' : E → E} (K : ∀ s, E →L[ℝ] Y s)
    (yBar : PiLp 2 Y) {η_s : S → ℝ} (xPrev : S → E) {xInit : E} {T_k : ℕ} {u : ℕ → E} {xHat : E}
    (hF : IsSubgradBregmanBounded 𝒳 p μ M F F') (hw : IsDistanceGeneratingFun 𝒳 p 1 w)
    (hη_nn : ∀ s, 0 ≤ η_s s) (hη_pos : 0 < ∑ s : S, η_s s) (hxInit : xInit ∈ 𝒳) (hT : 1 ≤ T_k)
    (hgs : IsGradientSlidingSeq 𝒳 w F' Finset.univ η_s ((blockDiagOp K).adjoint yBar)
      xPrev xInit T_k (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) u xHat) :
    let η_k := ∑ s : S, η_s s
    SatisfiesPrimalApproxProp 𝒳 F w K yBar η_s xPrev 0 (u T_k) xHat
      (fun X ↦ (2 * η_k / ((T_k : ℝ) * ((T_k : ℝ) + 3))) *
        (bregmanDivergence w X xInit - bregmanDivergence w X (u T_k)) +
        4 * M ^ 2 / (η_k * ((T_k : ℝ) + 3))) := by
  intro η_k X hX
  have hcor := gradientSliding_bound_nonstronglyConvex hF hw (fun s _ ↦ hη_nn s) hη_pos hxInit
    hT hgs hX
  dsimp only at hcor
  have hT_pos : (0 : ℝ) < T_k := Nat.cast_pos.2 (by omega)
  have hT3 : (T_k : ℝ) + 3 ≠ 0 := by linarith
  have hcoef : (((T_k : ℝ) + 1) * ((T_k : ℝ) + 2)) / ((T_k : ℝ) * ((T_k : ℝ) + 3)) * η_k =
      η_k + 2 * η_k / ((T_k : ℝ) * ((T_k : ℝ) + 3)) := by field_simp [hT_pos.ne', hT3]; ring
  rw [hcoef] at hcor; simp only [primalSubproblemObj_apply, zero_add]
  rw [inner_sub_right] at hcor; linarith

/-- **Corollary 3.1, Part 2** (`\label{cor:cs-prop-aux}`, `μ > 0` and `C < ∞` regime): running
`T_k ≥ 1` steps of `GS` with `λ_t = t` and `β_t = (t + 1) μ / (2 η_k C) + (t - 1) / 2` satisfies
`\eqref{eq:primal-approx-prop}` with `invC = μ / C` and
`δ_k(X) = ((2 M^2 / η_k) / (T_k (T_k + 1))) ∑_{t=1}^{T_k} λ_t / β_t`. -/
theorem satisfiesPrimalApproxProp_of_gradientSliding_stronglyConvex {𝒳 : Set E}
    {p : Seminorm ℝ E} {μ M C : ℝ} {F w : E → ℝ} {F' : E → E} (K : ∀ s, E →L[ℝ] Y s)
    (yBar : PiLp 2 Y) {η_s : S → ℝ} (xPrev : S → E) {xInit : E} {T_k : ℕ} {u : ℕ → E} {xHat : E}
    (hF : IsSubgradBregmanBounded 𝒳 p μ M F F') (hμ : 0 < μ)
    (hw : IsDistanceGeneratingFun 𝒳 p 1 w) (hC : IsBregmanQuadBounded 𝒳 p C w)
    (hη_nn : ∀ s, 0 ≤ η_s s) (hη_pos : 0 < ∑ s : S, η_s s) (hxInit : xInit ∈ 𝒳) (hT : 1 ≤ T_k)
    (hgs : IsGradientSlidingSeq 𝒳 w F' Finset.univ η_s ((blockDiagOp K).adjoint yBar)
      xPrev xInit T_k
      (fun t ↦ ((t : ℝ) + 1) * μ / (2 * (∑ s : S, η_s s) * C) + ((t : ℝ) - 1) / 2)
      (fun t ↦ (t : ℝ)) u xHat) :
    let η_k := ∑ s : S, η_s s
    let lam : ℕ → ℝ := fun t ↦ (t : ℝ)
    let β : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1) * μ / (2 * η_k * C) + ((t : ℝ) - 1) / 2
    SatisfiesPrimalApproxProp 𝒳 F w K yBar η_s xPrev (μ / C) (u T_k) xHat
      (fun _ ↦ (2 * M ^ 2 / η_k) / ((T_k : ℝ) * ((T_k : ℝ) + 1)) *
        ∑ t ∈ Finset.Icc 1 T_k, lam t / β t) := by
  intro η_k lam β X hX
  have hcor := gradientSliding_bound_stronglyConvex hF hμ hw hC (fun s _ ↦ hη_nn s) hη_pos hxInit
    hT hgs hX
  dsimp only at hcor; simp only [primalSubproblemObj_apply]; rw [inner_sub_right] at hcor; linarith

end Corollary31

end Papers.arxiv_2506_15387
