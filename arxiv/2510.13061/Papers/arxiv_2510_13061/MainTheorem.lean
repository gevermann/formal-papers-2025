module

/- Source paper attribution (adapted work):
   Adapted from: Maria Girardi and Ralph Howard,
   "Continuous nowhere differentiable multivariate functions", arXiv:2510.13061,
   https://arxiv.org/abs/2510.13061.
   Copyright © 2025 Maria Girardi and Ralph Howard, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2510_13061.CurveSpace

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.TietzeExtension
import Papers.arxiv_2510_13061.HolderCalculus
import Papers.arxiv_2510_13061.Katzourakis

/-!
# Continuous Nowhere Differentiable Multivariate Functions: Main Theorem

Formalization of Section 3 (`lem:not_dense` and the Main Theorem), the concrete bounded
separated-coordinate sum of Section 2 (`thm:main_example` combined with `thm:strict_fcn`), and the
`d = 1` specialization of Section 4 (`conj:1` and `conj:2`) of Maria Girardi and Ralph Howard,
*Continuous nowhere differentiable multivariate functions* (`arXiv:2510.13061`).

All declarations in this module live in `namespace Papers.arxiv_2510_13061` and are proved
using only standard Lean axioms.

## Main declarations

- **Closed nowhere dense sets `\mathcal{F}_n^\gamma(U)`**:
  `Papers.arxiv_2510_13061.curveLipFuncSet`,
  `Papers.arxiv_2510_13061.curveLipFuncSet_def`,
  `Papers.arxiv_2510_13061.mem_curveLipFuncSet_iff`,
  `Papers.arxiv_2510_13061.mem_curveLipFuncSet_iff_extend`.
- **Closedness and nowhere denseness (`lem:not_dense`)**:
  `Papers.arxiv_2510_13061.isClosed_curveLipFuncSet`,
  `Papers.arxiv_2510_13061.isNowhereDense_curveLipFuncSet`.
- **Main theorem (`introthm`)**:
  `Papers.arxiv_2510_13061.exists_dense_isGδ_stronglyNowhereDiffOn`,
  `Papers.arxiv_2510_13061.stronglyNowhereDiffOn_mem_residual`,
  `Papers.arxiv_2510_13061.exists_stronglyNowhereDiffOn`.
- **Concrete bounded separated-coordinate sum (`thm:main_example` + `thm:strict_fcn`),
  non-vacuity, and `d = 1` conjecture verification**:
  `Papers.arxiv_2510_13061.exists_bounded_continuous_not_differentiableAt_testCurveWithOn`,
  `Papers.arxiv_2510_13061.exists_stronglyNowhereDiffOn_unitBall_fin_two`,
  `Papers.arxiv_2510_13061.isTestCurveWithOn_of_isUnitSpeedC1CurveOn_fin_one`,
  `Papers.arxiv_2510_13061.girardiHowardConjectureOne_one`,
  `Papers.arxiv_2510_13061.girardiHowardConjectureTwo_one`.

## Source correspondence

- Section 2 (`thm:main_example` + `thm:strict_fcn`, lines 536–564):
  `Papers.arxiv_2510_13061.exists_bounded_continuous_not_differentiableAt_testCurveWithOn`.
- Section 3 (`section:PfMainThm`), Definition (`eq:F_d-def`, lines 694–702):
  `Papers.arxiv_2510_13061.curveLipFuncSet`.
- Section 3, Lemma (`lem:not_dense`, lines 705–788):
  `Papers.arxiv_2510_13061.isClosed_curveLipFuncSet`,
  `Papers.arxiv_2510_13061.isNowhereDense_curveLipFuncSet`.
- Section 1 (`introthm`, lines 302–311) & Section 3 (lines 792–858):
  `Papers.arxiv_2510_13061.exists_dense_isGδ_stronglyNowhereDiffOn`,
  `Papers.arxiv_2510_13061.stronglyNowhereDiffOn_mem_residual`,
  `Papers.arxiv_2510_13061.exists_stronglyNowhereDiffOn`.
- Section 4, Conjectures (`conj:1`, `conj:2`) specialized to `d = 1`:
  `Papers.arxiv_2510_13061.girardiHowardConjectureOne_one`,
  `Papers.arxiv_2510_13061.girardiHowardConjectureTwo_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_13061

open Filter Set Topology
open scoped ContDiff ENNReal NNReal

section CurveLipFuncSet

/-- The subset `\mathcal{F}_n^\gamma(U)` of `C(closure U, ℝ)` consisting of functions `f` for
which there exists a test curve `c ∈ testCurveClass U γ n hn` satisfying the Lipschitz growth
bound `|f (c s) - f (c 0)| ≤ n * |s|` on `[-1/n, 1/n]`. -/
@[expose] noncomputable def curveLipFuncSet {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ) (n : ℕ) (hn : 0 < n) : Set C(closure U, ℝ) :=
  {f : C(closure U, ℝ) | ∃ c ∈ testCurveClass U γ n hn,
    ∀ s : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)),
      |Function.extend Subtype.val (⇑f) 0 (c s) -
        Function.extend Subtype.val (⇑f) 0
          (c ⟨0, neg_nonpos.2 (one_div_nonneg.2 (Nat.cast_nonneg n)),
            one_div_nonneg.2 (Nat.cast_nonneg n)⟩)| ≤
        (n : ℝ) * |(s : ℝ)|}

/-- Definitional unfolding of `curveLipFuncSet`. -/
theorem curveLipFuncSet_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ) (n : ℕ) (hn : 0 < n) :
    curveLipFuncSet U γ n hn =
      {f : C(closure U, ℝ) | ∃ c ∈ testCurveClass U γ n hn,
        ∀ s : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)),
          |Function.extend Subtype.val (⇑f) 0 (c s) -
            Function.extend Subtype.val (⇑f) 0
              (c ⟨0, neg_nonpos.2 (one_div_nonneg.2 (Nat.cast_nonneg n)),
                one_div_nonneg.2 (Nat.cast_nonneg n)⟩)| ≤
            (n : ℝ) * |(s : ℝ)|} := rfl

/-- Membership characterization of `curveLipFuncSet` in terms of the zero extension
`Function.extend Subtype.val (⇑f) 0`. -/
@[simp, grind =]
theorem mem_curveLipFuncSet_iff_extend {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {γ : ℝ} {n : ℕ} {hn : 0 < n} {f : C(closure U, ℝ)} :
    f ∈ curveLipFuncSet U γ n hn ↔
      ∃ c ∈ testCurveClass U γ n hn,
        ∀ s : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)),
          |Function.extend Subtype.val (⇑f) 0 (c s) -
            Function.extend Subtype.val (⇑f) 0
              (c ⟨0, neg_nonpos.2 (one_div_nonneg.2 (Nat.cast_nonneg n)),
                one_div_nonneg.2 (Nat.cast_nonneg n)⟩)| ≤
            (n : ℝ) * |(s : ℝ)| :=
  Iff.rfl

/-- Membership characterization of `curveLipFuncSet` using direct evaluation of
`f : C(closure U, ℝ)` on points of `closure U`. -/
theorem mem_curveLipFuncSet_iff {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {γ : ℝ} {n : ℕ} {hn : 0 < n} {f : C(closure U, ℝ)} :
    f ∈ curveLipFuncSet U γ n hn ↔
      ∃ (c : Analysis.IntervalCkSpace 1 (-(1 / (n : ℝ))) (1 / (n : ℝ))
        (EuclideanSpace ℝ (Fin d)))
        (hc : c ∈ testCurveClass U γ n hn),
        ∀ s : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)),
          |f ⟨c s, subset_closure (compactMarginSet_subset U n
              ((mem_testCurveClass_iff.1 hc).2.2 s))⟩ -
            f ⟨c ⟨0, neg_nonpos.2 (one_div_nonneg.2 (Nat.cast_nonneg n)),
                one_div_nonneg.2 (Nat.cast_nonneg n)⟩,
              subset_closure (compactMarginSet_subset U n
                ((mem_testCurveClass_iff.1 hc).2.2
                  ⟨0, neg_nonpos.2 (one_div_nonneg.2 (Nat.cast_nonneg n)),
                    one_div_nonneg.2 (Nat.cast_nonneg n)⟩))⟩| ≤
            (n : ℝ) * |(s : ℝ)| := by
  rw [mem_curveLipFuncSet_iff_extend]
  constructor
  · rintro ⟨c, hc, hbound⟩
    refine ⟨c, hc, fun s ↦ ?_⟩
    have hs1 := Subtype.val_injective.extend_apply (⇑f) 0
      ⟨c s, subset_closure (compactMarginSet_subset U n ((mem_testCurveClass_iff.1 hc).2.2 s))⟩
    have hs0 := Subtype.val_injective.extend_apply (⇑f) 0
      ⟨c ⟨0, neg_nonpos.2 (one_div_nonneg.2 (Nat.cast_nonneg n)),
          one_div_nonneg.2 (Nat.cast_nonneg n)⟩,
        subset_closure (compactMarginSet_subset U n
          ((mem_testCurveClass_iff.1 hc).2.2 _))⟩
    simpa only [← hs1, ← hs0] using hbound s
  · rintro ⟨c, hc, hbound⟩
    refine ⟨c, hc, fun s ↦ ?_⟩
    have hs1 := Subtype.val_injective.extend_apply (⇑f) 0
      ⟨c s, subset_closure (compactMarginSet_subset U n ((mem_testCurveClass_iff.1 hc).2.2 s))⟩
    have hs0 := Subtype.val_injective.extend_apply (⇑f) 0
      ⟨c ⟨0, neg_nonpos.2 (one_div_nonneg.2 (Nat.cast_nonneg n)),
          one_div_nonneg.2 (Nat.cast_nonneg n)⟩,
        subset_closure (compactMarginSet_subset U n
          ((mem_testCurveClass_iff.1 hc).2.2 _))⟩
    simpa only [hs1, hs0] using hbound s

end CurveLipFuncSet

section NotDense

/-- For a bounded open set `U ⊆ EuclideanSpace ℝ (Fin d)`, `0 < γ`, and `0 < n`, the set
`curveLipFuncSet U γ n hn` is closed in `C(closure U, ℝ)`. -/
theorem isClosed_curveLipFuncSet {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 0 < n) :
    IsClosed (curveLipFuncSet U γ n hn) := by
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hUbdd.isCompact_closure
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hu_lim
  choose c hc hbound using fun k ↦ mem_curveLipFuncSet_iff.1 (hu k)
  have hcomp : IsSeqCompact (testCurveClass U γ n hn) :=
    (isCompact_testCurveClass hU hUbdd hγ hn).isSeqCompact
  obtain ⟨c₀, hc₀, φ, φ_strict, hc_lim⟩ := hcomp hc
  refine mem_curveLipFuncSet_iff.2 ⟨c₀, hc₀, fun s ↦ ?_⟩
  let s₀ : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)) :=
    ⟨0, neg_nonpos.2 (one_div_nonneg.2 (Nat.cast_nonneg n)),
      one_div_nonneg.2 (Nat.cast_nonneg n)⟩
  have heval_tendsto : ∀ t : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)),
      Tendsto (fun k ↦ u (φ k) ⟨c (φ k) t, subset_closure (compactMarginSet_subset U n
          ((mem_testCurveClass_iff.1 (hc (φ k))).2.2 t))⟩) atTop
        (𝓝 (f ⟨c₀ t, subset_closure (compactMarginSet_subset U n
          ((mem_testCurveClass_iff.1 hc₀).2.2 t))⟩)) := by
    intro t
    let x : ℕ → closure U := fun k ↦
      ⟨c (φ k) t, subset_closure (compactMarginSet_subset U n
        ((mem_testCurveClass_iff.1 (hc (φ k))).2.2 t))⟩
    let x₀ : closure U :=
      ⟨c₀ t, subset_closure (compactMarginSet_subset U n
        ((mem_testCurveClass_iff.1 hc₀).2.2 t))⟩
    have hx_val : Tendsto (fun k ↦ (x k : EuclideanSpace ℝ (Fin d))) atTop (𝓝 (x₀ : _)) :=
      (Analysis.IntervalCkSpace.evalCLM t).continuous.continuousAt.tendsto.comp hc_lim
    have hx : Tendsto x atTop (𝓝 x₀) := tendsto_subtype_rng.2 hx_val
    have hfx : Tendsto (fun k ↦ |f (x k) - f x₀|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ f (x k) - f x₀) atTop (𝓝 (f x₀ - f x₀)) :=
        (f.continuous.continuousAt.tendsto.comp hx).sub tendsto_const_nhds
      simpa only [sub_self, abs_zero] using h1.abs
    have hdu : Tendsto (fun k ↦ dist (u (φ k)) f) atTop (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.1 hu_lim).comp φ_strict.tendsto_atTop
    have hsum : Tendsto (fun k ↦ dist (u (φ k)) f + |f (x k) - f x₀|) atTop (𝓝 0) := by
      simpa only [add_zero] using hdu.add hfx
    have hnorm : Tendsto (fun k ↦ |u (φ k) (x k) - f x₀|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun k ↦ ?_)
      calc |u (φ k) (x k) - f x₀|
          ≤ |u (φ k) (x k) - f (x k)| + |f (x k) - f x₀| := abs_sub_le _ _ _
        _ ≤ dist (u (φ k)) f + |f (x k) - f x₀| := by
            gcongr
            simpa only [Real.dist_eq] using
              ContinuousMap.dist_apply_le_dist (f := u (φ k)) (g := f) (x k)
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (by simpa only [Real.norm_eq_abs] using hnorm)
  have hdiff : Tendsto (fun k ↦
      |u (φ k) ⟨c (φ k) s, subset_closure (compactMarginSet_subset U n
          ((mem_testCurveClass_iff.1 (hc (φ k))).2.2 s))⟩ -
        u (φ k) ⟨c (φ k) s₀, subset_closure (compactMarginSet_subset U n
          ((mem_testCurveClass_iff.1 (hc (φ k))).2.2 s₀))⟩|) atTop
      (𝓝 |f ⟨c₀ s, subset_closure (compactMarginSet_subset U n
          ((mem_testCurveClass_iff.1 hc₀).2.2 s))⟩ -
        f ⟨c₀ s₀, subset_closure (compactMarginSet_subset U n
          ((mem_testCurveClass_iff.1 hc₀).2.2 s₀))⟩|) :=
    ((heval_tendsto s).sub (heval_tendsto s₀)).abs
  exact le_of_tendsto hdiff (Eventually.of_forall fun k ↦ hbound (φ k) s)

private lemma exists_distinct_exponents_in_Ioo {d : ℕ} {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) :
    ∃ α : Fin d → ℝ, Function.Injective α ∧ ∀ j : Fin d, α j ∈ Ioo (1 / (1 + γ)) 1 := by
  have h1γ_gt : (1 : ℝ) < 1 + γ := by linarith [hγ.1]
  have h1γ_pos : (0 : ℝ) < 1 + γ := by linarith [hγ.1]
  have hinv_lt : 1 / (1 + γ) < 1 := (div_lt_one h1γ_pos).2 h1γ_gt
  let α : Fin d → ℝ := fun j ↦
    1 / (1 + γ) + ((j : ℝ) + 1) / ((d : ℝ) + 2) * (1 - 1 / (1 + γ))
  have hα_mem : ∀ j : Fin d, α j ∈ Ioo (1 / (1 + γ)) 1 := by
    intro j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjd : (j : ℝ) < d := Nat.cast_lt.2 j.isLt
    have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    have hq_pos : 0 < ((j : ℝ) + 1) / ((d : ℝ) + 2) := by positivity
    have hq_lt : ((j : ℝ) + 1) / ((d : ℝ) + 2) < 1 := by
      rw [div_lt_one hd2]
      linarith
    have hgap : 0 < 1 - 1 / (1 + γ) := sub_pos.2 hinv_lt
    refine ⟨?_, ?_⟩
    · dsimp [α]
      linarith [mul_pos hq_pos hgap]
    · dsimp [α]
      have hmul : ((j : ℝ) + 1) / ((d : ℝ) + 2) * (1 - 1 / (1 + γ)) < 1 - 1 / (1 + γ) :=
        mul_lt_of_lt_one_left hgap hq_lt
      linarith
  have hα_inj : Function.Injective α := by
    intro i j hij
    have hgap_ne : 1 - 1 / (1 + γ) ≠ 0 := (sub_pos.2 hinv_lt).ne'
    have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
    have h1 : ((i : ℝ) + 1) / ((d : ℝ) + 2) * (1 - 1 / (1 + γ)) =
        ((j : ℝ) + 1) / ((d : ℝ) + 2) * (1 - 1 / (1 + γ)) := by
      dsimp [α] at hij
      linarith
    have h2 : ((i : ℝ) + 1) / ((d : ℝ) + 2) = ((j : ℝ) + 1) / ((d : ℝ) + 2) :=
      mul_right_cancel₀ hgap_ne h1
    have h3 : (i : ℝ) + 1 = (j : ℝ) + 1 := (div_left_inj₀ hd2_ne).1 h2
    have h4 : (i : ℕ) = (j : ℕ) := by exact_mod_cast add_right_cancel h3
    exact Fin.ext h4
  exact ⟨α, hα_inj, hα_mem⟩

/-- For a bounded open set `U ⊆ EuclideanSpace ℝ (Fin d)`, `γ ∈ Ioc 0 1`, and `0 < n`, the set
`curveLipFuncSet U γ n hn` is nowhere dense in `C(closure U, ℝ)`. -/
theorem isNowhereDense_curveLipFuncSet {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) {γ : ℝ} (hγ : γ ∈ Ioc 0 1)
    {n : ℕ} (hn : 0 < n) :
    IsNowhereDense (curveLipFuncSet U γ n hn) := by
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hUbdd.isCompact_closure
  rw [(isClosed_curveLipFuncSet hU hUbdd hγ.1 hn).isNowhereDense_iff]
  by_contra hne
  obtain ⟨h, hh⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior h hh
  have hball_sub : Metric.ball h ε ⊆ curveLipFuncSet U γ n hn := hball.trans interior_subset
  obtain ⟨h_ext, hh_ext⟩ := ContinuousMap.exists_restrict_eq isClosed_closure h
  let res : C(EuclideanSpace ℝ (Fin d), ℝ) → C(closure U, ℝ) :=
    fun g ↦ g.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hres_cont : Continuous res :=
    ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtype_val⟩
  have hh_pre : h_ext ∈ res ⁻¹' Metric.ball h (ε / 2) := by
    change h_ext.restrict (closure U) ∈ Metric.ball h (ε / 2)
    rw [hh_ext]
    exact Metric.mem_ball_self (half_pos hε)
  obtain ⟨g, hg_mem, hg_smooth⟩ := ContinuousMap.dense_setOfPred_contDiff.inter_open_nonempty
    (res ⁻¹' Metric.ball h (ε / 2)) (Metric.isOpen_ball.preimage hres_cont) ⟨h_ext, hh_pre⟩
  have hg_cd : ContDiff ℝ ∞ g := hg_smooth
  have hg_diff : Differentiable ℝ g := hg_cd.differentiable (by simp)
  let f₀ : C(closure U, ℝ) := g.restrict (closure U)
  have hf₀_dist : dist f₀ h < ε / 2 := hg_mem
  have hinv_pos : 0 < 1 / (1 + γ) := one_div_pos.2 (by linarith [hγ.1])
  obtain ⟨α, hα_inj, hα_mem⟩ := exists_distinct_exponents_in_Ioo hγ
  choose f_coord hf_coord using fun j : Fin d ↦
    exists_isPreciselyHolder_even_periodic_bounded (hinv_pos.trans (hα_mem j).1) (hα_mem j).2
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ j : Fin d, f_coord j (x j)
  have hF_cont : Continuous F :=
    continuous_sum_of_isPreciselyHolder fun j ↦ (hf_coord j).1
  let F_res : C(closure U, ℝ) := (ContinuousMap.mk F hF_cont).restrict (closure U)
  let δ : ℝ := (ε / 2) / (‖F_res‖ + 1)
  have hF_denom : 0 < ‖F_res‖ + 1 := by positivity
  have hδ_pos : 0 < δ := div_pos (half_pos hε) hF_denom
  let f_δ : C(closure U, ℝ) := f₀ + δ • F_res
  have hf_δ_ball : f_δ ∈ Metric.ball h ε := by
    rw [Metric.mem_ball]
    have hnorm_smul : ‖δ • F_res‖ < ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      dsimp [δ]
      calc (ε / 2) / (‖F_res‖ + 1) * ‖F_res‖
          = (ε / 2) * (‖F_res‖ / (‖F_res‖ + 1)) := by ring
        _ < (ε / 2) * 1 := by
            gcongr
            rw [div_lt_one hF_denom]
            linarith
        _ = ε / 2 := mul_one _
    calc dist f_δ h
        ≤ dist f_δ f₀ + dist f₀ h := dist_triangle _ _ _
      _ = ‖δ • F_res‖ + dist f₀ h := by
          dsimp only [f_δ]
          rw [dist_eq_norm, add_sub_cancel_left]
      _ < ε / 2 + ε / 2 := add_lt_add hnorm_smul hf₀_dist
      _ = ε := add_halves ε
  obtain ⟨c, hc, hbound⟩ := mem_curveLipFuncSet_iff.1 (hball_sub hf_δ_ball)
  let a : ℝ := -(1 / (n : ℝ))
  let b : ℝ := 1 / (n : ℝ)
  have h0_oo : (0 : ℝ) ∈ Ioo a b :=
    ⟨neg_lt_zero.2 (one_div_pos.2 (Nat.cast_pos.2 hn)), one_div_pos.2 (Nat.cast_pos.2 hn)⟩
  have h0_cc : (0 : ℝ) ∈ Icc a b := Ioo_subset_Icc_self h0_oo
  let c_ext : ℝ → EuclideanSpace ℝ (Fin d) := Analysis.extendIcc a b c.toContinuousMap
  have hc_ext : IsTestCurveWithOn γ a b c_ext :=
    isTestCurveWithOn_extendIcc_of_mem_testCurveClass hγ hc
  obtain ⟨j, hj⟩ := isPreciselyHolderAt_sum_comp_of_isPreciselyHolder hγ hα_inj hα_mem
    (fun j ↦ (hf_coord j).1) hc_ext h0_oo
  have hF_scaled : IsPreciselyHolderAt (α j) (Icc a b)
      (fun s ↦ δ * ((F ∘ c_ext) s)) 0 :=
    hj.const_mul hδ_pos.ne'
  have hg_comp_diff : DifferentiableAt ℝ (g ∘ c_ext) 0 :=
    (hg_diff _).comp 0 (hc_ext.hasDerivAt_of_mem_Ioo h0_oo).differentiableAt
  have hsum_prec : IsPreciselyHolderAt (α j) (Icc a b)
      (fun s ↦ (g ∘ c_ext) s + δ * ((F ∘ c_ext) s)) 0 :=
    hF_scaled.differentiableAt_add (hα_mem j).2 hg_comp_diff
  have hfreq := hsum_prec.frequently_gt (hα_mem j).2 (n : ℝ)
  obtain ⟨s, hs_gt, hs_mem⟩ := (hfreq.and_eventually self_mem_nhdsWithin).exists
  have hs_cc : s ∈ Icc a b := hs_mem.1
  have hs_ne : s ≠ 0 := hs_mem.2
  have hval_s : (g ∘ c_ext) s + δ * ((F ∘ c_ext) s) =
      f_δ ⟨c ⟨s, hs_cc⟩, subset_closure (compactMarginSet_subset U n
        ((mem_testCurveClass_iff.1 hc).2.2 ⟨s, hs_cc⟩))⟩ := by
    simp [f_δ, f₀, F_res, c_ext, hs_cc]
  have hval_0 : (g ∘ c_ext) 0 + δ * ((F ∘ c_ext) 0) =
      f_δ ⟨c ⟨0, h0_cc⟩, subset_closure (compactMarginSet_subset U n
        ((mem_testCurveClass_iff.1 hc).2.2 ⟨0, h0_cc⟩))⟩ := by
    simp [f_δ, f₀, F_res, c_ext, h0_cc]
  have hle : |(g ∘ c_ext) s + δ * ((F ∘ c_ext) s) -
      ((g ∘ c_ext) 0 + δ * ((F ∘ c_ext) 0))| ≤ (n : ℝ) * |s| := by
    rw [hval_s, hval_0]
    exact hbound ⟨s, hs_cc⟩
  have hs_abs_pos : 0 < |s| := abs_pos.2 hs_ne
  have hquot_le : |(g ∘ c_ext) s + δ * ((F ∘ c_ext) s) -
      ((g ∘ c_ext) 0 + δ * ((F ∘ c_ext) 0))| / |s - 0| ^ (1 : ℝ) ≤ (n : ℝ) := by
    rw [sub_zero, Real.rpow_one, div_le_iff₀ hs_abs_pos]
    exact hle
  exact not_lt_of_ge hquot_le hs_gt

end NotDense

section MainTheorem

private lemma exists_mem_curveLipFuncSet_of_differentiableAt_comp {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    {f : C(closure U, ℝ)} {a b : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsTestCurveOn a b c) (hmaps : MapsTo c (Icc a b) U)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    (hdiff : DifferentiableAt ℝ (Function.extend Subtype.val (⇑f) 0 ∘ c) s₀) :
    ∃ n : ℕ, f ∈ curveLipFuncSet U (1 / ((n + 1 : ℕ) : ℝ)) (n + 1) (Nat.succ_pos n) := by
  let φ : ℝ → ℝ := Function.extend Subtype.val (⇑f) 0 ∘ c
  have hφ_cont : ContinuousOn φ (Icc a b) := by
    have hc_res : Continuous (fun s : Icc a b ↦ c s) :=
      continuousOn_iff_continuous_domRestrict.1 hc.continuousOn
    have hsub_cont : Continuous (fun s : Icc a b ↦ f ⟨c s, subset_closure (hmaps s.2)⟩) :=
      f.continuous.comp (hc_res.subtype_mk _)
    rw [continuousOn_iff_continuous_domRestrict]
    refine hsub_cont.congr fun s ↦ ?_
    exact (Subtype.val_injective.extend_apply (⇑f) 0 ⟨c s, subset_closure (hmaps s.2)⟩).symm
  obtain ⟨C₀, _, hC₀_bound⟩ := hdiff.isBigO_sub.exists_pos
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.eventually_nhds_iff.1 hC₀_bound.bound
  have hs₀_cc : s₀ ∈ Icc a b := Ioo_subset_Icc_self hs₀
  obtain ⟨s_max, _, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨s₀, hs₀_cc⟩ (hφ_cont.sub continuousOn_const).abs
  let B : ℝ := |φ s_max - φ s₀|
  let M : ℝ := max C₀ (B / δ)
  have hM_bound : ∀ s ∈ Icc a b, |φ s - φ s₀| ≤ M * |s - s₀| := by
    intro s hs
    rcases lt_or_ge |s - s₀| δ with hlt | hge
    · have hdist : dist s s₀ < δ := by rwa [Real.dist_eq]
      have h1 := hδ_bound hdist
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · have h1 : |φ s - φ s₀| ≤ B := hs_max hs
      calc |φ s - φ s₀|
          ≤ B := h1
        _ = (B / δ) * δ := (div_mul_cancel₀ B hδ.ne').symm
        _ ≤ (B / δ) * |s - s₀| := mul_le_mul_of_nonneg_left hge (div_nonneg (abs_nonneg _) hδ.le)
        _ ≤ M * |s - s₀| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  obtain ⟨γ, hcγ⟩ := isTestCurveOn_iff.1 hc
  obtain ⟨hγ, hc1, ρ, _, hbound_c⟩ := isTestCurveWithOn_iff.1 hcγ
  obtain ⟨N, _, hN_maps⟩ :=
    exists_nat_mapsTo_compactMarginSet hU hUbdd hc1.lt.le hc1.continuousOn hmaps
  let r : ℝ := min (s₀ - a) (b - s₀)
  have hr : 0 < r := lt_min (sub_pos.2 hs₀.1) (sub_pos.2 hs₀.2)
  obtain ⟨n, hn_ge⟩ :=
    exists_nat_ge (max (max M ρ) (max (1 / γ) (max (1 / r) (max (N : ℝ) 2))))
  let m : ℕ := n + 1
  have hm_pos : 0 < m := Nat.succ_pos n
  have hm_real_ge : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ n
  have hM_le : M ≤ (m : ℝ) :=
    ((le_max_left M ρ).trans (le_max_left _ _)).trans (hn_ge.trans hm_real_ge)
  have hρ_le : ρ ≤ (m : ℝ) :=
    ((le_max_right M ρ).trans (le_max_left _ _)).trans (hn_ge.trans hm_real_ge)
  have hγ_inv_le : 1 / γ ≤ (m : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hn_ge.trans hm_real_ge)
  have hr_inv_le : 1 / r ≤ (m : ℝ) :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (hn_ge.trans hm_real_ge)
  have hN_le : N ≤ m := by
    have hN_real : (N : ℝ) ≤ (m : ℝ) :=
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (hn_ge.trans hm_real_ge)
    exact_mod_cast hN_real
  have h2_le : (2 : ℝ) ≤ (m : ℝ) :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (hn_ge.trans hm_real_ge)
  let γ_m : ℝ := 1 / (m : ℝ)
  have hγ_m_mem : γ_m ∈ Ioc (0 : ℝ) 1 := by
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    exact ⟨one_div_pos.2 hm_real_pos, div_le_one_of_le₀ hm_ge1 hm_real_pos.le⟩
  let a_m : ℝ := -(1 / (m : ℝ))
  let b_m : ℝ := 1 / (m : ℝ)
  have ha_m_lt : a_m < b_m := neg_lt_self (one_div_pos.2 (Nat.cast_pos.2 hm_pos))
  have hm_inv_le_r : 1 / (m : ℝ) ≤ r := (one_div_le (Nat.cast_pos.2 hm_pos) hr).2 hr_inv_le
  have hsub_Icc : Icc (a_m + s₀) (b_m + s₀) ⊆ Icc a b := by
    intro u hu
    have hsa : 1 / (m : ℝ) ≤ s₀ - a := hm_inv_le_r.trans (min_le_left _ _)
    have hsb : 1 / (m : ℝ) ≤ b - s₀ := hm_inv_le_r.trans (min_le_right _ _)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let c_shift : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ c (t + s₀)
  have hc_shift_1 : IsUnitSpeedC1CurveOn a_m b_m c_shift :=
    hc1.comp_add ha_m_lt hsub_Icc
  have hholder_m : ∀ t₁ ∈ Icc a_m b_m, ∀ t₂ ∈ Icc a_m b_m,
      ‖derivWithin c_shift (Icc a_m b_m) t₂ - derivWithin c_shift (Icc a_m b_m) t₁‖ ≤
        (m : ℝ) * |t₂ - t₁| ^ γ_m := by
    intro t₁ ht₁ t₂ ht₂
    have ht₁' : t₁ + s₀ ∈ Icc a b := hsub_Icc ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
    have ht₂' : t₂ + s₀ ∈ Icc a b := hsub_Icc ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    have hd1 := hc1.derivWithin_comp_add ha_m_lt hsub_Icc ht₁
    have hd2 := hc1.derivWithin_comp_add ha_m_lt hsub_Icc ht₂
    have hstep1 : ‖derivWithin c_shift (Icc a_m b_m) t₂ -
        derivWithin c_shift (Icc a_m b_m) t₁‖ ≤ ρ * |t₂ - t₁| ^ γ := by
      rw [hd1, hd2]
      have h := hbound_c (t₁ + s₀) ht₁' (t₂ + s₀) ht₂'
      simpa only [add_sub_add_right_eq_sub] using h
    have hlen_le_one : |t₂ - t₁| ≤ 1 := by
      have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
      have htwo : 1 / (m : ℝ) + 1 / (m : ℝ) ≤ 1 := by
        rw [← add_div, one_add_one_eq_two]
        exact (div_le_one hm_real_pos).2 h2_le
      dsimp only [a_m, b_m] at ht₁ ht₂
      rw [abs_le]
      constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2, htwo]
    have hγ_le : γ_m ≤ γ := (one_div_le (Nat.cast_pos.2 hm_pos) hγ.1).2 hγ_inv_le
    have hrpow_le : |t₂ - t₁| ^ γ ≤ |t₂ - t₁| ^ γ_m :=
      Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hlen_le_one hγ_m_mem.1.le hγ_le
    calc ‖derivWithin c_shift (Icc a_m b_m) t₂ - derivWithin c_shift (Icc a_m b_m) t₁‖
        ≤ ρ * |t₂ - t₁| ^ γ := hstep1
      _ ≤ (m : ℝ) * |t₂ - t₁| ^ γ :=
          mul_le_mul_of_nonneg_right hρ_le (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ (m : ℝ) * |t₂ - t₁| ^ γ_m :=
          mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg m)
  have hc_shift_γm : IsTestCurveWithOn γ_m a_m b_m c_shift :=
    isTestCurveWithOn_iff.2 ⟨hγ_m_mem, hc_shift_1, (m : ℝ), Nat.cast_nonneg m, hholder_m⟩
  have hK_m : MapsTo c_shift (Icc a_m b_m) (compactMarginSet U m) := by
    intro t ht
    exact hN_maps m hN_le (hsub_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  let c_tilde : Analysis.IntervalCkSpace 1 a_m b_m (EuclideanSpace ℝ (Fin d)) :=
    Analysis.IntervalCkSpace.ofContDiffOn c_shift hc_shift_1.contDiffOn
  have hc_tilde : c_tilde ∈ testCurveClass U γ_m m hm_pos :=
    ofIsTestCurveWithOn_mem_testCurveClass hm_pos hc_shift_γm hholder_m hK_m
  refine ⟨n, mem_curveLipFuncSet_iff_extend.2 ⟨c_tilde, hc_tilde, fun t ↦ ?_⟩⟩
  have ht_cc : (t : ℝ) ∈ Icc a_m b_m := t.2
  have h0_cc : (0 : ℝ) ∈ Icc a_m b_m :=
    ⟨neg_nonpos.2 (one_div_nonneg.2 (Nat.cast_nonneg m)), one_div_nonneg.2 (Nat.cast_nonneg m)⟩
  have hc_tilde_t : c_tilde t = c ((t : ℝ) + s₀) := by
    dsimp only [c_tilde]
    exact Analysis.IntervalCkSpace.ofContDiffOn_apply c_shift hc_shift_1.contDiffOn t
  have hc_tilde_0 : c_tilde ⟨0, h0_cc⟩ = c s₀ := by
    dsimp only [c_tilde]
    simpa only [c_shift, zero_add] using
      Analysis.IntervalCkSpace.ofContDiffOn_apply c_shift hc_shift_1.contDiffOn ⟨0, h0_cc⟩
  have ht_ab : (t : ℝ) + s₀ ∈ Icc a b :=
    hsub_Icc ⟨by linarith [ht_cc.1], by linarith [ht_cc.2]⟩
  calc |Function.extend Subtype.val (⇑f) 0 (c_tilde t) -
        Function.extend Subtype.val (⇑f) 0 (c_tilde ⟨0, h0_cc⟩)|
      = |φ ((t : ℝ) + s₀) - φ s₀| := by rw [hc_tilde_t, hc_tilde_0]; rfl
    _ ≤ M * |((t : ℝ) + s₀) - s₀| := hM_bound ((t : ℝ) + s₀) ht_ab
    _ = M * |(t : ℝ)| := by rw [add_sub_cancel_right]
    _ ≤ (m : ℝ) * |(t : ℝ)| := mul_le_mul_of_nonneg_right hM_le (abs_nonneg _)

/-- **Girardi–Howard Main Theorem (`introthm`)**: for every bounded open set
`U ⊆ EuclideanSpace ℝ (Fin d)`, the set of continuous functions on `closure U` that are strongly
nowhere differentiable on `U` contains a dense `Gδ` subset of `C(closure U, ℝ)`. -/
theorem exists_dense_isGδ_stronglyNowhereDiffOn {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) :
    ∃ G : Set C(closure U, ℝ), IsGδ G ∧ Dense G ∧ ∀ f ∈ G, f.IsStronglyNowhereDiffOn U := by
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hUbdd.isCompact_closure
  let F : ℕ → Set C(closure U, ℝ) :=
    fun n ↦ curveLipFuncSet U (1 / ((n + 1 : ℕ) : ℝ)) (n + 1) (Nat.succ_pos n)
  let G : Set C(closure U, ℝ) := ⋂ n : ℕ, (F n)ᶜ
  have hγ_mem : ∀ n : ℕ, (1 / ((n + 1 : ℕ) : ℝ)) ∈ Ioc (0 : ℝ) 1 := by
    intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact ⟨one_div_pos.2 hn_pos, div_le_one_of_le₀ hn_ge hn_pos.le⟩
  have hclosed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
    isClosed_curveLipFuncSet hU hUbdd (hγ_mem n).1 (Nat.succ_pos n)
  have hnd : ∀ n : ℕ, IsNowhereDense (F n) := fun n ↦
    isNowhereDense_curveLipFuncSet hU hUbdd (hγ_mem n) (Nat.succ_pos n)
  have hopen : ∀ n : ℕ, IsOpen (F n)ᶜ := fun n ↦ (hclosed n).isOpen_compl
  have hdense : ∀ n : ℕ, Dense (F n)ᶜ := fun n ↦
    (isClosed_isNowhereDense_iff_compl.1 ⟨hclosed n, hnd n⟩).2
  refine ⟨G, IsGδ.iInter_of_isOpen hopen, dense_iInter_of_isOpen hopen hdense, fun f hfG ↦ ?_⟩
  rw [ContinuousMap.isStronglyNowhereDiffOn_iff_extend,
    EuclideanSpace.isStronglyNowhereDiffOnFun_iff]
  intro a b c hc hmaps s₀ hs₀ hdiff
  obtain ⟨n, hn⟩ :=
    exists_mem_curveLipFuncSet_of_differentiableAt_comp hU hUbdd hc hmaps hs₀ hdiff
  exact (mem_iInter.1 hfG n) hn

/-- For every bounded open set `U ⊆ EuclideanSpace ℝ (Fin d)`, the set of functions in
`C(closure U, ℝ)` that are strongly nowhere differentiable on `U` is residual (comeagre) in
`C(closure U, ℝ)`. -/
theorem stronglyNowhereDiffOn_mem_residual {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) :
    {f : C(closure U, ℝ) | f.IsStronglyNowhereDiffOn U} ∈ residual C(closure U, ℝ) := by
  obtain ⟨G, hG_gdelta, hG_dense, hG_sub⟩ := exists_dense_isGδ_stronglyNowhereDiffOn hU hUbdd
  exact mem_of_superset (residual_of_dense_Gδ hG_gdelta hG_dense) hG_sub

/-- For every bounded open set `U ⊆ EuclideanSpace ℝ (Fin d)`, there exists a continuous function
`f : C(closure U, ℝ)` that is strongly nowhere differentiable on `U`. -/
theorem exists_stronglyNowhereDiffOn {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) :
    ∃ f : C(closure U, ℝ), f.IsStronglyNowhereDiffOn U := by
  obtain ⟨G, _, hG_dense, hG_sub⟩ := exists_dense_isGδ_stronglyNowhereDiffOn hU hUbdd
  obtain ⟨f, hf⟩ := hG_dense.nonempty
  exact ⟨f, hG_sub f hf⟩

end MainTheorem

section NonVacuityAndConjectures

/-- Concrete bounded continuous separated-coordinate sum (`thm:main_example` combined with
`thm:strict_fcn`): for every `d : ℕ` and `γ ∈ (0, 1]`, there exists a bounded continuous function
`f : EuclideanSpace ℝ (Fin d) → ℝ` whose composition `f ∘ c` with every `C^{1,\gamma}` test curve
`c : [a, b] → EuclideanSpace ℝ (Fin d)` is nowhere differentiable on `(a, b)`. -/
theorem exists_bounded_continuous_not_differentiableAt_testCurveWithOn (d : ℕ) {γ : ℝ}
    (hγ : γ ∈ Ioc (0 : ℝ) 1) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous f ∧ (∃ M : ℝ, ∀ x, |f x| ≤ M) ∧
        ∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
          IsTestCurveWithOn γ a b c → ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (f ∘ c) s := by
  obtain ⟨α, hα_inj, hα_mem⟩ := exists_distinct_exponents_in_Ioo hγ
  have hinv_pos : 0 < 1 / (1 + γ) := one_div_pos.2 (by linarith [hγ.1])
  choose f_coord hf_coord using fun j : Fin d ↦
    exists_isPreciselyHolder_even_periodic_bounded (hinv_pos.trans (hα_mem j).1) (hα_mem j).2
  choose M hM using fun j : Fin d ↦ (hf_coord j).2.2.2
  refine ⟨fun x ↦ ∑ j : Fin d, f_coord j (x j),
    continuous_sum_of_isPreciselyHolder fun j ↦ (hf_coord j).1,
    ⟨∑ j : Fin d, M j, fun x ↦ ?_⟩, fun a b c hc s hs ↦ ?_⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hM j (x j))
  · exact not_differentiableAt_sum_comp_of_isPreciselyHolder hγ hα_inj hα_mem
      (fun j ↦ (hf_coord j).1) hc hs

/-- Intended-domain non-vacuity on the open unit disk `U = Metric.ball 0 1 ⊆ ℝ²`: `U` is a
nonempty bounded open set, `C(closure U, ℝ)` is nontrivial, `U` contains a `C^{1,\gamma}` test
curve, the strongly nowhere differentiable functions on `U` contain a dense `Gδ` subset of
`C(closure U, ℝ)`, and in particular such a function exists. -/
theorem exists_stronglyNowhereDiffOn_unitBall_fin_two :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧ Nontrivial C(closure U, ℝ) ∧
      (∃ a b : ℝ, ∃ c : ℝ → EuclideanSpace ℝ (Fin 2),
        IsTestCurveOn a b c ∧ MapsTo c (Icc a b) U) ∧
      (∃ G : Set C(closure U, ℝ), IsGδ G ∧ Dense G ∧ ∀ f ∈ G, f.IsStronglyNowhereDiffOn U) ∧
      (∃ f : C(closure U, ℝ), f.IsStronglyNowhereDiffOn U) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hU : IsOpen U := Metric.isOpen_ball
  have hUbdd : Bornology.IsBounded U := Metric.isBounded_ball
  have hUne : U.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hcl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure U :=
    subset_closure (Metric.mem_ball_self zero_lt_one)
  have hnt : Nontrivial C(closure U, ℝ) :=
    ⟨⟨ContinuousMap.const (closure U) 0, ContinuousMap.const (closure U) 1,
      fun h ↦ zero_ne_one (DFunLike.congr_fun h ⟨0, hcl⟩)⟩⟩
  have hcurve : ∃ a b : ℝ, ∃ c : ℝ → EuclideanSpace ℝ (Fin 2),
      IsTestCurveOn a b c ∧ MapsTo c (Icc a b) U := by
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0
    refine ⟨-1 / 2, 1 / 2, unitLineCurve 0 v,
      isTestCurveOn_unitLineCurve hv (by norm_num), fun s hs ↦ ?_⟩
    rw [mem_ball_zero_iff, unitLineCurve_apply, zero_add, norm_smul,
      Real.norm_eq_abs, hv, mul_one]
    have habs : |s| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1], hs.2⟩
    linarith
  exact ⟨hU, hUbdd, hUne, hnt, hcurve, exists_dense_isGδ_stronglyNowhereDiffOn hU hUbdd,
    exists_stronglyNowhereDiffOn hU hUbdd⟩

/-- In dimension `d = 1`, every unit-speed `C^1` curve on `[a, b]` has constant derivative
(equal to `±1` everywhere), and hence is a `C^{1,1}` test curve on `[a, b]`. -/
theorem isTestCurveWithOn_of_isUnitSpeedC1CurveOn_fin_one {a b : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin 1)} (hc : IsUnitSpeedC1CurveOn a b c) :
    IsTestCurveWithOn 1 a b c := by
  let v : ℝ → ℝ := fun s ↦ (derivWithin c (Icc a b) s) 0
  have hv_cont : ContinuousOn v (Icc a b) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn hc.continuousOn_derivWithin
  have hv_abs : ∀ s ∈ Icc a b, |v s| = 1 := by
    intro s hs
    have hnorm := hc.norm_derivWithin_eq_one hs
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs] at hnorm
    exact hnorm
  have hv_const : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, v s₂ = v s₁ := by
    intro s₁ hs₁ s₂ hs₂
    by_contra hne
    have h1 : v s₁ = 1 ∨ v s₁ = -1 := (abs_eq zero_le_one).1 (hv_abs s₁ hs₁)
    have h2 : v s₂ = 1 ∨ v s₂ = -1 := (abs_eq zero_le_one).1 (hv_abs s₂ hs₂)
    have h0_mem : ∃ s ∈ Icc (min s₁ s₂) (max s₁ s₂), v s = 0 := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact False.elim (hne (h2.trans h1.symm))
      · rcases le_total s₁ s₂ with hle | hle
        · have hivt := intermediate_value_Icc' hle (hv_cont.mono (Icc_subset_Icc hs₁.1 hs₂.2))
          obtain ⟨s, hs, hvs⟩ := hivt (show (0 : ℝ) ∈ Icc (v s₂) (v s₁) by rw [h1, h2]; norm_num)
          exact ⟨s, by rwa [min_eq_left hle, max_eq_right hle], hvs⟩
        · have hivt := intermediate_value_Icc hle (hv_cont.mono (Icc_subset_Icc hs₂.1 hs₁.2))
          obtain ⟨s, hs, hvs⟩ := hivt (show (0 : ℝ) ∈ Icc (v s₂) (v s₁) by rw [h1, h2]; norm_num)
          exact ⟨s, by rwa [min_eq_right hle, max_eq_left hle], hvs⟩
      · rcases le_total s₁ s₂ with hle | hle
        · have hivt := intermediate_value_Icc hle (hv_cont.mono (Icc_subset_Icc hs₁.1 hs₂.2))
          obtain ⟨s, hs, hvs⟩ := hivt (show (0 : ℝ) ∈ Icc (v s₁) (v s₂) by rw [h1, h2]; norm_num)
          exact ⟨s, by rwa [min_eq_left hle, max_eq_right hle], hvs⟩
        · have hivt := intermediate_value_Icc' hle (hv_cont.mono (Icc_subset_Icc hs₂.1 hs₁.2))
          obtain ⟨s, hs, hvs⟩ := hivt (show (0 : ℝ) ∈ Icc (v s₁) (v s₂) by rw [h1, h2]; norm_num)
          exact ⟨s, by rwa [min_eq_right hle, max_eq_left hle], hvs⟩
      · exact False.elim (hne (h2.trans h1.symm))
    obtain ⟨s, hs, hvs⟩ := h0_mem
    have hs_cc : s ∈ Icc a b :=
      Icc_subset_Icc (le_min hs₁.1 hs₂.1) (max_le hs₁.2 hs₂.2) hs
    have habs0 := hv_abs s hs_cc
    rw [hvs, abs_zero] at habs0
    exact zero_ne_one habs0
  refine isTestCurveWithOn_iff.2 ⟨by simp, hc, 0, le_rfl, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hderiv_eq : derivWithin c (Icc a b) s₂ = derivWithin c (Icc a b) s₁ := by
    ext i
    fin_cases i
    exact hv_const s₁ hs₁ s₂ hs₂
  rw [hderiv_eq, sub_self, norm_zero, zero_mul]

/-- Girardi–Howard Conjecture 1 holds in dimension `d = 1`: there exists a continuous function on
`EuclideanSpace ℝ (Fin 1)` whose composition with every unit-speed `C^1` curve is nowhere
differentiable on `(a, b)`. -/
theorem girardiHowardConjectureOne_one : GirardiHowardConjectureOne 1 := by
  rw [girardiHowardConjectureOne_def]
  obtain ⟨f, hf_cont, _, hf_nd⟩ :=
    exists_bounded_continuous_not_differentiableAt_testCurveWithOn 1 (by simp : (1 : ℝ) ∈ Ioc 0 1)
  exact ⟨f, hf_cont, fun a b c hc s hs ↦
    hf_nd a b c (isTestCurveWithOn_of_isUnitSpeedC1CurveOn_fin_one hc) s hs⟩

/-- Girardi–Howard Conjecture 2 holds in dimension `d = 1` for every bounded open set
`U ⊆ EuclideanSpace ℝ (Fin 1)`. -/
theorem girardiHowardConjectureTwo_one (U : Set (EuclideanSpace ℝ (Fin 1))) :
    GirardiHowardConjectureTwo U := by
  rw [girardiHowardConjectureTwo_def]
  intro hU hUbdd
  obtain ⟨G, hG_gdelta, hG_dense, hG_sub⟩ := exists_dense_isGδ_stronglyNowhereDiffOn hU hUbdd
  refine ⟨G, hG_gdelta, hG_dense, fun f hfG a b c hc hmaps s hs ↦ ?_⟩
  have hc_test : IsTestCurveOn a b c :=
    isTestCurveOn_iff.2 ⟨1, isTestCurveWithOn_of_isUnitSpeedC1CurveOn_fin_one hc⟩
  exact (ContinuousMap.isStronglyNowhereDiffOn_iff_extend.1 (hG_sub f hfG))
    a b c hc_test hmaps s hs

end NonVacuityAndConjectures

end Papers.arxiv_2510_13061
