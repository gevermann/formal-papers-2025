module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debdas Ghosh, Anshika, Jen-Chih Yao, and
   Xiaopeng Zhao, "Quasi-Newton Method for Set Optimization Problems with Set-Valued Mapping Given
   by Finitely Many Vector-Valued Functions", arXiv:2501.04711, https://arxiv.org/abs/2501.04711.
   Original paper copyright (c) 2024 the author(s), licensed under CC-BY-4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2501_04711.Examples

/-!
# Compiled Counterexamples for Literal Statement Discrepancies in `Revision_Paper.tex`

This module proves six `0`-`sorry` counterexample theorems on the exact shared carriers
(`FiniteSetObj`, `ProperCone`, `stdCone`, `example6Cone`, `partitionSet`, `xiFunc`, `phiFunc`,
`QuasiNewtonRun`, `vecBfgsUpdate`, `IsRegularPoint`, `IsStationarySOP`, `IsWeakMinSOP`) for the
six literal statement discrepancies documented in `Papers/arxiv_2501_04711/README.md` under
`## Formalization Notes`:

1. **`counterexample_def36_literal_quantifier` (`Revision_Paper.tex:386, 390`)**: a globally weakly
   minimal and `(SOP)`-stationary point `xBar = 0` (`n = 1, m = 2, p = 2, K = ℝ^2_+`) where
   `ℛ(Jf^{a_j}(0)) ∩ (-interior K)` is nonempty for **every** `j ∈ [w(0)]`.
2. **`counterexample_lemma35_componentwise_posDef_example6Cone` (`Revision_Paper.tex:507, 522,
   1556`)**: componentwise symmetric positive definite matrices `B_1 = [5], B_2 = [2]` on
   `example6Cone` whose subproblem model `g(u)` is strictly concave (not `ConvexOn`) and unbounded
   below.
3. **`counterexample_prop41_phiFunc_not_continuousAt` (`Revision_Paper.tex:611-613`)**: failure of
   upper semicontinuity and continuity of `Φ` at a regular point `xBar = 0` (`Φ(0) = -1/2` while
   `Φ(x) = 0` for all `x > 0`), showing that `lowerSemicontinuousAt_phiFunc` and
   `continuousAt_phiFunc_of_isStationarySOP` / `continuousAt_phiFunc_of_eventuallyEq_partitionSet`
   are sharp.
4. **`counterexample_prop42_upper_bound_and_branch` (`Revision_Paper.tex:670-696`)**: simultaneous
   refutation of both the upper-bound denominator `q` and the arbitrary-selector quantifier
   `∀ a ∈ P_x` in literal Proposition 4.2 (`|Φ(0)| = 5` vs RHS `0` on `a = [0]` and `3/2` on
   `a = [1]`), showing `abs_phiFunc_le_sq_norm_fderiv` (with `p_min`) is sharp.
5. **`counterexample_thm53_regular_clusterPt_not_stationarySOP` (`Revision_Paper.tex:963-965,
   1025`)**: an exact `QuasiNewtonRun` with exact `vecBfgsUpdate` steps on `2`-strongly convex
   `C^∞` functions converging to a Definition 5.1 regular point `xBar = 0` that is **not**
   stationary for `(SOP)`, showing that `exists_isStationaryVOP_of_regular_clusterPt` and
   `isStationarySOP_of_partitionRegular_clusterPt` are sharp.
6. **`counterexample_thm56_fixed_eps_only_linear` (`Revision_Paper.tex:1126-1135`)**: a valid
   unit-step `QuasiNewtonRun` satisfying literal Theorem 5.6's fixed-`ε` error bound (`ε / q ≤
   1 - 2β`) for every `k ≥ 0` whose error ratio `‖x_{k+1} - xBar‖ / ‖x_k - xBar‖` is identically
   `1 / 4 > 0` (strictly linear, not Q-superlinear), showing the vanishing Dennis–Moré hypothesis
   in `eventually_unit_step_and_superlinear` is sharp.
-/

@[expose] public section

open Filter Topology Matrix
open scoped Pointwise NNReal BigOperators

namespace Papers.arxiv_2501_04711

/-! ### Shared 1D Quadratic and `stdCone 1` Helpers -/

section OneDimHelpers

theorem gerstewitz_stdCone1 (z : EuclidVec 1) :
    (stdCone 1).gerstewitz (allOnesVec 1) z = z.ofLp 0 := by
  have htop : stdCone 1 ≠ ⊤ := ProperCone.ne_top_of_isSalient (isRegular_stdCone 1).isSalient
  have he := mem_interior_allOnesVec 1
  have hz : z = (z.ofLp 0) • allOnesVec 1 := by
    ext k
    fin_cases k
    simp [allOnesVec_def]
  have h := ProperCone.gerstewitz_add_smul htop he 0 (z.ofLp 0)
  rw [hz]
  simpa [ProperCone.gerstewitz_zero htop he] using h

theorem lipschitzWith_one_gerstewitz_stdCone1 :
    LipschitzWith 1 ((stdCone 1).gerstewitz (allOnesVec 1)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [gerstewitz_stdCone1, gerstewitz_stdCone1, Real.dist_eq, dist_eq_norm, NNReal.coe_one,
    one_mul]
  have hsq : |x.ofLp 0 - y.ofLp 0| ^ 2 = ‖x - y‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    rfl
  exact ((sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq).le

/-- Scalar quadratic `x ↦ (a x₀^2 + b x₀ + c) • e₁` on `EuclidVec 1`. -/
noncomputable def quadMap1D (a b c : ℝ) (x : EuclidVec 1) : EuclidVec 1 :=
  (a * (euclidCoord 0 x) ^ 2 + b * euclidCoord 0 x + c) • allOnesVec 1

theorem contDiff_quadMap1D (a b c : ℝ) : ContDiff ℝ 2 (quadMap1D a b c) := by
  have hx : ContDiff ℝ 2 (euclidCoord (0 : Fin 1)) := (euclidCoord (0 : Fin 1)).contDiff
  exact (((contDiff_const.mul (hx.pow 2)).add (contDiff_const.mul hx)).add contDiff_const).smul
    contDiff_const

/-- Base rank-1 linear identity `(euclidCoord 0).smulRight (allOnesVec 1)` on `EuclidVec 1`. -/
noncomputable def idLin1D : EuclidVec 1 →L[ℝ] EuclidVec 1 :=
  (euclidCoord 0).smulRight (allOnesVec 1)

theorem hasFDerivAt_quadMap1D (a b c : ℝ) (x : EuclidVec 1) :
    HasFDerivAt (quadMap1D a b c) ((2 * a * x.ofLp 0 + b) • idLin1D) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have ha_pos : 0 < |a| + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclidVec 1) (div_pos hε ha_pos)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hdiff : quadMap1D a b c (x + h) - quadMap1D a b c x -
      ((2 * a * x.ofLp 0 + b) • idLin1D) h =
      (a * (h.ofLp 0) ^ 2) • allOnesVec 1 := by
    ext k
    fin_cases k
    simp only [quadMap1D, idLin1D, smul_apply,
      ContinuousLinearMap.smulRight_apply, euclidCoord_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
      WithLp.ofLp_smul, allOnesVec_ofLp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hnorm_e : ‖allOnesVec 1‖ = 1 := norm_allOnesVec_one
  have hsq_h : (h.ofLp 0) ^ 2 = ‖h‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  rw [hdiff, norm_smul, Real.norm_eq_abs, hnorm_e, mul_one, abs_mul,
    abs_of_nonneg (sq_nonneg (h.ofLp 0)), hsq_h]
  have hlt_a : (|a| + 1) * ‖h‖ ≤ ε := (le_div_iff₀' ha_pos).mp hh.le
  nlinarith [norm_nonneg h, abs_nonneg a]

theorem fderiv_quadMap1D (a b c : ℝ) (x : EuclidVec 1) :
    fderiv ℝ (quadMap1D a b c) x = (2 * a * x.ofLp 0 + b) • idLin1D :=
  (hasFDerivAt_quadMap1D a b c x).fderiv

/-- For any two-function `F : FiniteSetObj 1 1 2` under `stdCone 1`, `Min = WMin = {min(f^0, f^1)}`
so `minCard F (stdCone 1) x = 1` for every `x` and every point is regular (`IsRegularPoint`). -/
theorem coneMinSet_eq_wMinSet_and_regular_stdCone1 (F : FiniteSetObj 1 1 2) (x : EuclidVec 1) :
    coneMinSet (stdCone 1) (F.eval x) =
      {WithLp.toLp 2 (fun _ ↦ min ((F.f 0 x).ofLp 0) ((F.f 1 x).ofLp 0))} ∧
    IsRegularPoint F (stdCone 1) x := by
  have hmin_eq : ∀ y : EuclidVec 1,
      coneMinSet (stdCone 1) (F.eval y) =
        {WithLp.toLp 2 (fun _ ↦ min ((F.f 0 y).ofLp 0) ((F.f 1 y).ofLp 0))} := by
    intro y
    ext z
    rw [Set.mem_singleton_iff, mem_coneMinSet_iff]
    refine ⟨fun ⟨⟨i, hi⟩, hmin⟩ ↦ ?_, fun hz ↦ ?_⟩
    · subst hi
      ext k; fin_cases k
      simp only [Fin.zero_eta]
      fin_cases i
      · simp only [Fin.zero_eta] at hmin ⊢
        refine (min_eq_left ?_).symm
        by_contra! hlt
        have hdom : F.f 0 y - F.f 1 y ∈ stdCone 1 := by
          rw [mem_stdCone_iff]
          intro j; fin_cases j; simp; linarith
        have heq := congrArg (fun v : EuclidVec 1 ↦ v.ofLp 0) (hmin (F.f 1 y) ⟨1, rfl⟩ hdom)
        linarith
      · simp only [Fin.mk_one] at hmin ⊢
        refine (min_eq_right ?_).symm
        by_contra! hlt
        have hdom : F.f 1 y - F.f 0 y ∈ stdCone 1 := by
          rw [mem_stdCone_iff]
          intro j; fin_cases j; simp; linarith
        have heq := congrArg (fun v : EuclidVec 1 ↦ v.ofLp 0) (hmin (F.f 0 y) ⟨0, rfl⟩ hdom)
        linarith
    · subst hz
      rcases le_total ((F.f 0 y).ofLp 0) ((F.f 1 y).ofLp 0) with hle | hle
      · have heq0 : WithLp.toLp 2 (fun _ : Fin 1 ↦ min ((F.f 0 y).ofLp 0) ((F.f 1 y).ofLp 0)) =
            F.f 0 y := by ext k; fin_cases k; simp [min_eq_left hle]
        rw [heq0]
        refine ⟨⟨0, rfl⟩, fun y' ⟨j, hj⟩ hdom ↦ ?_⟩
        subst hj
        rw [mem_stdCone_iff] at hdom
        have hd0 := hdom 0
        simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg] at hd0
        ext k; fin_cases k
        fin_cases j
        · rfl
        · simp only [Fin.zero_eta, Fin.mk_one] at hd0 ⊢
          exact le_antisymm hd0 hle
      · have heq1 : WithLp.toLp 2 (fun _ : Fin 1 ↦ min ((F.f 0 y).ofLp 0) ((F.f 1 y).ofLp 0)) =
            F.f 1 y := by ext k; fin_cases k; simp [min_eq_right hle]
        rw [heq1]
        refine ⟨⟨1, rfl⟩, fun y' ⟨j, hj⟩ hdom ↦ ?_⟩
        subst hj
        rw [mem_stdCone_iff] at hdom
        have hd0 := hdom 0
        simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg] at hd0
        ext k; fin_cases k
        fin_cases j
        · simp only [Fin.zero_eta] at hd0 ⊢
          exact le_antisymm hd0 hle
        · rfl
  have hwmin_eq : coneWMinSet (stdCone 1) (F.eval x) = coneMinSet (stdCone 1) (F.eval x) := by
    refine Set.Subset.antisymm ?_
      (coneMinSet_subset_coneWMinSet (isRegular_stdCone 1).isSalient (F.eval x))
    intro z hz
    rw [mem_coneWMinSet_iff] at hz
    rcases hz with ⟨⟨i, hi⟩, hwmin⟩
    subst hi
    rw [hmin_eq x, Set.mem_singleton_iff]
    ext k; fin_cases k; simp only [Fin.zero_eta]
    fin_cases i
    · simp only [Fin.zero_eta] at hwmin ⊢
      refine (min_eq_left ?_).symm
      by_contra! hlt
      refine hwmin (F.f 1 x) ⟨1, rfl⟩ ?_
      rw [mem_interior_stdCone_iff]
      intro j; fin_cases j; simp; linarith
    · simp only [Fin.mk_one] at hwmin ⊢
      refine (min_eq_right ?_).symm
      by_contra! hlt
      refine hwmin (F.f 0 x) ⟨0, rfl⟩ ?_
      rw [mem_interior_stdCone_iff]
      intro j; fin_cases j; simp; linarith
  refine ⟨hmin_eq x, hwmin_eq.symm, Filter.Eventually.of_forall fun y ↦ ?_⟩
  simp [minCard_def, hmin_eq y, hmin_eq x]

end OneDimHelpers

/-! ### 1. Discrepancy in Definition 3.6 (`Revision_Paper.tex:386, 390`) -/

section Def36Counterexample

/-- Concrete `2`-function objective `F : ℝ^1 ⇉ ℝ^2` with `f^0(x) = (x + x^2, 2 + x + x^2)ᵀ` and
`f^1(x) = (2 - x + x^2, -x + x^2)ᵀ`. -/
noncomputable def ce1Obj : FiniteSetObj 1 2 2 :=
  mkFiniteSetObj
    (fun i j x ↦
      let t := x.ofLp 0
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => t + t ^ 2
      | ⟨0, _⟩, ⟨1, _⟩ => 2 + t + t ^ 2
      | ⟨1, _⟩, ⟨0, _⟩ => 2 - t + t ^ 2
      | ⟨1, _⟩, ⟨1, _⟩ => -t + t ^ 2)
    (fun i j ↦ by
      have hx := contDiff_euclidCoord (0 : Fin 1)
      fin_cases i <;> fin_cases j
      · exact hx.add (hx.pow 2)
      · exact (contDiff_const.add hx).add (hx.pow 2)
      · exact (contDiff_const.sub hx).add (hx.pow 2)
      · exact hx.neg.add (hx.pow 2))

/-- **Counterexample to Literal Definition 3.6 (`Revision_Paper.tex:386, 390`)**:
At `xBar = 0`, `ce1Obj` under `K = ℝ^2_+` satisfies:
1. `0` is a **global weakly minimal solution** (`IsWeakMinSOP`), hence stationary for `(SOP)`
   (`IsStationarySOP`) and for `(VOP)_{[0, 1]}` (`IsStationaryVOP`),
2. `[0, 1] ∈ partitionSet ce1Obj (stdCone 2) 0`,
3. yet for **every** `j ∈ Fin [0, 1].length`, `Set.range (fderiv ℝ (ce1Obj.f [0, 1][j]) 0)`
   has **nonempty** intersection with `-interior (stdCone 2)` (refuting the literal single-index /
   `∀ j` empty-intersection formula on lines 386 and 390). -/
theorem counterexample_def36_literal_quantifier :
    IsWeakMinSOP ce1Obj (stdCone 2) 0 ∧
      IsStationarySOP ce1Obj (stdCone 2) 0 ∧
      ([0, 1] : List (Fin 2)) ∈ partitionSet ce1Obj (stdCone 2) 0 ∧
      IsStationaryVOP ce1Obj (stdCone 2) [0, 1] 0 ∧
      ∀ j : Fin ([0, 1] : List (Fin 2)).length,
        (Set.range (fderiv ℝ (ce1Obj.f ([0, 1] : List (Fin 2))[j]) 0) ∩
          (-interior (stdCone 2 : Set (EuclidVec 2)))).Nonempty := by
  have hwmin : IsWeakMinSOP ce1Obj (stdCone 2) 0 := by
    intro x hlt
    by_cases hx : 0 ≤ x.ofLp 0
    · obtain ⟨y₀, ⟨i, hi⟩, k, hk_int, hsum⟩ := hlt ⟨0, rfl⟩
      subst hi
      rw [mem_interior_stdCone_iff] at hk_int
      have hk0 := hk_int 0
      have hc0 := congrArg (fun z : EuclidVec 2 ↦ z.ofLp 0) hsum
      fin_cases i
      · simp only [ce1Obj, WithLp.ofLp_add, Pi.add_apply, mkFiniteSetObj_ofLp, WithLp.ofLp_zero,
          Pi.zero_apply] at hc0
        nlinarith [sq_nonneg (x.ofLp 0)]
      · simp only [ce1Obj, WithLp.ofLp_add, Pi.add_apply, mkFiniteSetObj_ofLp, WithLp.ofLp_zero,
          Pi.zero_apply] at hc0
        nlinarith [sq_nonneg (x.ofLp 0 - 2⁻¹)]
    · push Not at hx
      obtain ⟨y₀, ⟨i, hi⟩, k, hk_int, hsum⟩ := hlt ⟨1, rfl⟩
      subst hi
      rw [mem_interior_stdCone_iff] at hk_int
      have hk1 := hk_int 1
      have hc1 := congrArg (fun z : EuclidVec 2 ↦ z.ofLp 1) hsum
      fin_cases i
      · simp only [ce1Obj, WithLp.ofLp_add, Pi.add_apply, mkFiniteSetObj_ofLp, WithLp.ofLp_zero,
          Pi.zero_apply] at hc1
        nlinarith [sq_nonneg (x.ofLp 0 + 2⁻¹)]
      · simp only [ce1Obj, WithLp.ofLp_add, Pi.add_apply, mkFiniteSetObj_ofLp, WithLp.ofLp_zero,
          Pi.zero_apply] at hc1
        nlinarith [sq_nonneg (x.ofLp 0)]
  have hstat : IsStationarySOP ce1Obj (stdCone 2) 0 :=
    hwmin.isStationarySOP (isRegular_stdCone 2).isSalient
  have hmin_set : coneMinSet (stdCone 2) (ce1Obj.eval 0) = {ce1Obj.f 0 0, ce1Obj.f 1 0} := by
    ext z
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, mem_coneMinSet_iff]
    refine ⟨fun ⟨⟨i, hi⟩, _⟩ ↦ by subst hi; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one],
      fun hz ↦ ?_⟩
    rcases hz with rfl | rfl
    · refine ⟨⟨0, rfl⟩, fun y' ⟨j, hj⟩ hdom ↦ ?_⟩
      subst hj
      fin_cases j
      · rfl
      · exfalso
        rw [mem_stdCone_iff] at hdom
        have h0 := hdom 0
        simp [ce1Obj] at h0
        linarith
    · refine ⟨⟨1, rfl⟩, fun y' ⟨j, hj⟩ hdom ↦ ?_⟩
      subst hj
      fin_cases j
      · exfalso
        rw [mem_stdCone_iff] at hdom
        have h1 := hdom 1
        simp [ce1Obj] at h1
        linarith
      · rfl
  have hne01 : ce1Obj.f 0 0 ≠ ce1Obj.f 1 0 := by
    intro heq
    have hc := congrArg (fun z : EuclidVec 2 ↦ z.ofLp 0) heq
    simp [ce1Obj] at hc
  have hpart01 : ([0, 1] : List (Fin 2)) ∈ partitionSet ce1Obj (stdCone 2) 0 := by
    rw [mem_partitionSet_iff]
    refine ⟨by decide, ?_, ?_, ?_⟩
    · have hw2 : minCard ce1Obj (stdCone 2) 0 = 2 := by
        rw [minCard_def, hmin_set, Set.ncard_pair hne01]
      simp [hw2]
    · intro i hi
      rw [mem_activeMinIdx_iff, hmin_set]
      fin_cases i <;> simp
    · intro r hr
      rw [hmin_set, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
  have hvop : IsStationaryVOP ce1Obj (stdCone 2) [0, 1] 0 :=
    isStationarySOP_iff_forall_isStationaryVOP.mp hstat [0, 1] hpart01
  refine ⟨hwmin, hstat, hpart01, hvop, fun j ↦ ?_⟩
  fin_cases j
  · -- For `j = 0` (`f^0`), `Df^0(0)(-e₁) = (-1, -1)ᵀ ∈ -interior(ℝ^2_+)`.
    have hf0 : HasFDerivAt (ce1Obj.f 0) ((euclidCoord 0).smulRight (allOnesVec 2)) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hnorm_e : ‖allOnesVec 2‖ ≤ 2 := by
        have hsq : ‖allOnesVec 2‖ ^ 2 ≤ 2 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [allOnesVec_def]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      filter_upwards [Metric.ball_mem_nhds (0 : EuclidVec 1) (half_pos hc)] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hd : ce1Obj.f 0 (0 + h) - ce1Obj.f 0 0 -
          ((euclidCoord 0).smulRight (allOnesVec 2)) h = (h.ofLp 0 ^ 2) • allOnesVec 2 := by
        ext k; fin_cases k <;> simp [ce1Obj]; ring
      have hsq_h : h.ofLp 0 ^ 2 = ‖h‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h.ofLp 0)), hsq_h]
      nlinarith [norm_nonneg h, norm_nonneg (allOnesVec 2)]
    refine ⟨-(allOnesVec 2), ⟨-(allOnesVec 1), ?_⟩, ?_⟩
    · change fderiv ℝ (ce1Obj.f 0) 0 (-(allOnesVec 1)) = -(allOnesVec 2)
      rw [hf0.fderiv]
      ext k; simp
    · rw [Set.mem_neg, neg_neg]
      exact mem_interior_allOnesVec 2
  · -- For `j = 1` (`f^1`), `Df^1(0)(+e₁) = (-1, -1)ᵀ ∈ -interior(ℝ^2_+)`.
    have hf1 : HasFDerivAt (ce1Obj.f 1) (-((euclidCoord 0).smulRight (allOnesVec 2))) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hnorm_e : ‖allOnesVec 2‖ ≤ 2 := by
        have hsq : ‖allOnesVec 2‖ ^ 2 ≤ 2 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [allOnesVec_def]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      filter_upwards [Metric.ball_mem_nhds (0 : EuclidVec 1) (half_pos hc)] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hd : ce1Obj.f 1 (0 + h) - ce1Obj.f 1 0 -
          (-((euclidCoord 0).smulRight (allOnesVec 2))) h = (h.ofLp 0 ^ 2) • allOnesVec 2 := by
        ext k; fin_cases k <;> simp [ce1Obj]; ring
      have hsq_h : h.ofLp 0 ^ 2 = ‖h‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h.ofLp 0)), hsq_h]
      nlinarith [norm_nonneg h, norm_nonneg (allOnesVec 2)]
    refine ⟨-(allOnesVec 2), ⟨allOnesVec 1, ?_⟩, ?_⟩
    · change fderiv ℝ (ce1Obj.f 1) 0 (allOnesVec 1) = -(allOnesVec 2)
      rw [hf1.fderiv]
      ext k; simp
    · rw [Set.mem_neg, neg_neg]
      exact mem_interior_allOnesVec 2

end Def36Counterexample

/-! ### 2. Discrepancy in Lemma 3.5 & Example 6.6 (`Revision_Paper.tex:507, 522, 1556`) -/

section Lemma35Counterexample

/-- Componentwise SPD `1 × 1` Hessian tuple `B_0 = [5], B_1 = [2]` on `ℝ^1 → ℝ^2`. -/
def ce2B : HessianApprox 1 2
  | ⟨0, _⟩ => Matrix.of fun _ _ ↦ 5
  | ⟨1, _⟩ => Matrix.of fun _ _ ↦ 2

/-- **Counterexample to Componentwise SPD Sufficiency in Lemma 3.5 (`Revision_Paper.tex:522`)**:
On Example 6.6's regular ordering cone `example6Cone` with valid interior vector `example6Dir =
(-5, -2)ᵀ ∈ interior example6Cone`:
1. every component matrix `ce2B l` (`l ∈ Fin 2`) is symmetric positive definite (`Matrix.PosDef`),
2. yet `ce2B` fails `IsKPosDef example6Cone example6Dir`, and
3. the subproblem quadratic function `g(u) = G_e(0 + (1/2) uᵀ ce2B u) = -(1/2) u_0^2` is **not
   even convex** (`¬ ConvexOn ℝ Set.univ g`) and is **unbounded below** (`∀ M, ∃ u, g u < M`). -/
theorem counterexample_lemma35_componentwise_posDef_example6Cone :
    example6Cone.IsRegular ∧
      example6Dir ∈ interior (example6Cone : Set (EuclidVec 2)) ∧
      (∀ l : Fin 2, (ce2B l).PosDef) ∧
      ¬ IsKPosDef example6Cone example6Dir ce2B ∧
      ¬ ConvexOn ℝ Set.univ
          (fun u : EuclidVec 1 ↦
            example6Cone.gerstewitz example6Dir ((2⁻¹ : ℝ) • quadEval ce2B u)) ∧
      ∀ M : ℝ, ∃ u : EuclidVec 1,
        example6Cone.gerstewitz example6Dir ((2⁻¹ : ℝ) • quadEval ce2B u) < M := by
  have hreg := isRegular_example6Cone
  have he := mem_interior_example6Dir
  have htop : example6Cone ≠ ⊤ := ProperCone.ne_top_of_isSalient hreg.isSalient
  have hpd : ∀ l : Fin 2, (ce2B l).PosDef := by
    intro l
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    fin_cases l
    · refine ⟨by ext r c; fin_cases r; fin_cases c; rfl, fun v hv ↦ ?_⟩
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by fin_cases j; exact h0)
      simp only [ce2B, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
      nlinarith [mul_self_pos.mpr hv0]
    · refine ⟨by ext r c; fin_cases r; fin_cases c; rfl, fun v hv ↦ ?_⟩
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by fin_cases j; exact h0)
      simp only [ce2B, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
      nlinarith [mul_self_pos.mpr hv0]
  have hquad_eq : ∀ u : EuclidVec 1, quadEval ce2B u = (-(u.ofLp 0 ^ 2)) • example6Dir := by
    intro u
    ext l
    fin_cases l <;>
      · simp [quadEval_ofLp, ce2B, example6Dir_ofLp, dotProduct, mulVec]
        ring
  have hg_val : ∀ u : EuclidVec 1,
      example6Cone.gerstewitz example6Dir ((2⁻¹ : ℝ) • quadEval ce2B u) =
        -(2⁻¹ * u.ofLp 0 ^ 2) := by
    intro u
    rw [hquad_eq u, smul_smul]
    have h := ProperCone.gerstewitz_add_smul htop he 0 (2⁻¹ * -(u.ofLp 0 ^ 2))
    rw [ProperCone.gerstewitz_zero htop he, zero_add, zero_add] at h
    convert h using 1
    ring
  refine ⟨hreg, he, hpd, ?_, ?_, ?_⟩
  · rintro ⟨_, ρ, hρ, hcoerc⟩
    have hc1 := hcoerc (allOnesVec 1)
    rw [coneLe_iff, hquad_eq, example6Cone, mem_polyCone2_iff] at hc1
    have hnorm1 : ‖allOnesVec 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [allOnesVec_def]
    rw [hnorm1] at hc1
    simp only [example6Dir_ofLp, allOnesVec_ofLp, one_pow, mul_one, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1
    linarith [hc1.1]
  · intro hconv
    have hmid := hconv.2 (Set.mem_univ (allOnesVec 1)) (Set.mem_univ (-(allOnesVec 1)))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    have hzero : (2⁻¹ : ℝ) • allOnesVec 1 + (2⁻¹ : ℝ) • -(allOnesVec 1) = 0 := by module
    rw [hzero] at hmid
    simp only [hg_val, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_neg,
      Pi.neg_apply, allOnesVec_ofLp] at hmid
    norm_num at hmid
  · intro M
    let t : ℝ := max 1 (|M| + 2)
    refine ⟨t • allOnesVec 1, ?_⟩
    rw [hg_val]
    simp only [WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one]
    have ht2 : |M| + 2 ≤ t := le_max_right _ _
    have hm_le : -t < M := by linarith [neg_abs_le M]
    nlinarith [abs_nonneg M]

end Lemma35Counterexample

/-! ### 3. Discrepancy in Proposition 4.1 (`Revision_Paper.tex:611-613`) -/

section Prop41Counterexample

/-- Concrete `2`-function objective `f^0(x) = 0`, `f^1(x) = x` on `ℝ^1 → ℝ^1`. -/
noncomputable def ce3Obj : FiniteSetObj 1 1 2 where
  f
    | ⟨0, _⟩ => quadMap1D 0 0 0
    | ⟨1, _⟩ => quadMap1D 0 1 0
  contDiff_two
    | ⟨0, _⟩ => contDiff_quadMap1D 0 0 0
    | ⟨1, _⟩ => contDiff_quadMap1D 0 1 0

/-- Constant unit identity Hessian approximation `B(x)^i = [1]`. -/
noncomputable def ce3B (_x : EuclidVec 1) (_i : Fin 2) : HessianApprox 1 1 :=
  scalarHessianApprox (allOnesVec 1) (Matrix.of fun _ _ ↦ 1)

/-- **Counterexample to Global Continuity in Literal Proposition 4.1
(`Revision_Paper.tex:611-613`)**:
At the regular point `xBar = 0` (`IsRegularPoint ce3Obj (stdCone 1) 0`), with constant SPD matrices
`ce3B`:
1. `Φ(0) = -1 / 2`,
2. for every `x` with `0 < x_0`, `Φ(x) = 0`, and
3. `x ↦ Φ(x)` is **not** continuous at `0` (`¬ ContinuousAt ... 0`). -/
theorem counterexample_prop41_phiFunc_not_continuousAt :
    IsRegularPoint ce3Obj (stdCone 1) 0 ∧
      (∀ i l, Continuous (fun x ↦ ce3B x i l)) ∧
      (∀ x i, IsKPosDef (stdCone 1) (allOnesVec 1) (ce3B x i)) ∧
      phiFunc ce3Obj (stdCone 1) (allOnesVec 1) (ce3B 0) 0 = -(1 / 2 : ℝ) ∧
      (∀ x : EuclidVec 1, 0 < x.ofLp 0 →
        phiFunc ce3Obj (stdCone 1) (allOnesVec 1) (ce3B x) x = 0) ∧
      ¬ ContinuousAt (fun x ↦ phiFunc ce3Obj (stdCone 1) (allOnesVec 1) (ce3B x) x) 0 := by
  have hreg0 : IsRegularPoint ce3Obj (stdCone 1) 0 :=
    (coneMinSet_eq_wMinSet_and_regular_stdCone1 ce3Obj 0).2
  have hpd1 : (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext r c; fin_cases r; fin_cases c; rfl, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by fin_cases j; exact h0)
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial, one_mul]
    exact mul_self_pos.mpr hv0
  have hB_pd : ∀ x i, IsKPosDef (stdCone 1) (allOnesVec 1) (ce3B x i) := fun _ _ ↦
    isKPosDef_scalarHessianApprox_of_posDef (interior_subset (mem_interior_allOnesVec 1)) hpd1
  -- Evaluate `Φ(0) = -1/2`.
  have hphi0 : phiFunc ce3Obj (stdCone 1) (allOnesVec 1) (ce3B 0) 0 = -(1 / 2 : ℝ) := by
    have h1_mem : ([1] : List (Fin 2)) ∈ partitionSet ce3Obj (stdCone 1) 0 := by
      have hmin0 := (coneMinSet_eq_wMinSet_and_regular_stdCone1 ce3Obj 0).1
      have hf0 : (ce3Obj.f 0 0).ofLp 0 = 0 := by simp [ce3Obj, quadMap1D]
      have hf1 : (ce3Obj.f 1 0).ofLp 0 = 0 := by simp [ce3Obj, quadMap1D]
      have hmin_z : coneMinSet (stdCone 1) (ce3Obj.eval 0) = {0} := by
        rw [hmin0, hf0, hf1, min_self]
        rfl
      rw [mem_partitionSet_iff]
      refine ⟨List.pairwise_singleton _ _, by simp [minCard_def, hmin_z], ?_, ?_⟩
      · intro i hi
        rw [List.mem_singleton.mp hi, mem_activeMinIdx_iff, hmin_z, Set.mem_singleton_iff]
        ext k; fin_cases k; simp [ce3Obj, quadMap1D]
      · intro r hr
        rw [hmin_z, Set.mem_singleton_iff] at hr
        subst hr
        refine ⟨1, List.mem_singleton.mpr rfl, ?_⟩
        ext k; fin_cases k; simp [ce3Obj, quadMap1D]
    have hxi1 : ∀ u : EuclidVec 1,
        xiFunc ce3Obj (stdCone 1) (allOnesVec 1) (ce3B 0) 0 [1] u =
          u.ofLp 0 + 2⁻¹ * (u.ofLp 0) ^ 2 := by
      intro u
      rw [xiFunc_eq_sup' (List.cons_ne_nil 1 [])]
      have hfin : ([1] : List (Fin 2)).toFinset = {1} := rfl
      simp only [hfin, Finset.sup'_singleton, gerstewitz_stdCone1]
      change (fderiv ℝ (quadMap1D 0 1 0) 0 u + (2⁻¹ : ℝ) • quadEval (ce3B 0 1) u).ofLp 0 = _
      rw [fderiv_quadMap1D]
      simp [idLin1D, ce3B, dotProduct, mulVec]
      ring
    have hxi0 : ∀ u : EuclidVec 1,
        xiFunc ce3Obj (stdCone 1) (allOnesVec 1) (ce3B 0) 0 [0] u = 2⁻¹ * (u.ofLp 0) ^ 2 := by
      intro u
      rw [xiFunc_eq_sup' (List.cons_ne_nil 0 [])]
      have hfin : ([0] : List (Fin 2)).toFinset = {0} := rfl
      simp only [hfin, Finset.sup'_singleton, gerstewitz_stdCone1]
      change (fderiv ℝ (quadMap1D 0 0 0) 0 u + (2⁻¹ : ℝ) • quadEval (ce3B 0 0) u).ofLp 0 = _
      rw [fderiv_quadMap1D]
      simp [idLin1D, ce3B, dotProduct, mulVec]
      ring
    apply le_antisymm
    · have hle := phiFunc_le_xiFunc (isRegular_stdCone 1).isSalient (mem_interior_allOnesVec 1)
        (hB_pd 0) h1_mem (-(allOnesVec 1))
      rw [hxi1] at hle
      simp only [WithLp.ofLp_neg, allOnesVec_ofLp, Pi.neg_apply] at hle
      linarith
    · obtain ⟨aBar, haBar, uBar, heq, _⟩ := exists_mem_partitionSet_eq_phiFunc
        (isRegular_stdCone 1).isSalient (mem_interior_allOnesVec 1) (hB_pd 0) 0
      rw [← heq]
      have hlen1 : aBar.length = 1 := by
        have hl := length_of_mem_partitionSet haBar
        have hmin0 := (coneMinSet_eq_wMinSet_and_regular_stdCone1 ce3Obj 0).1
        have hmin_z : coneMinSet (stdCone 1) (ce3Obj.eval 0) = {0} := by
          rw [hmin0]
          congr 1; ext k; fin_cases k
          simp [ce3Obj, quadMap1D]
        simpa [minCard_def, hmin_z] using hl
      obtain ⟨i₀, rfl⟩ := List.length_eq_one_iff.mp hlen1
      fin_cases i₀
      · simp only [Fin.zero_eta]
        rw [hxi0]; nlinarith [sq_nonneg (uBar.ofLp 0)]
      · simp only [Fin.mk_one]
        rw [hxi1]; nlinarith [sq_nonneg (uBar.ofLp 0 + 1)]
  -- Evaluate `Φ(x) = 0` for `x_0 > 0`.
  have hphi_pos : ∀ x : EuclidVec 1, 0 < x.ofLp 0 →
      phiFunc ce3Obj (stdCone 1) (allOnesVec 1) (ce3B x) x = 0 := by
    intro x hx
    have hpart_x : partitionSet ce3Obj (stdCone 1) x = {[0]} := by
      have hmin_x : coneMinSet (stdCone 1) (ce3Obj.eval x) = {0} := by
        rw [(coneMinSet_eq_wMinSet_and_regular_stdCone1 ce3Obj x).1]
        congr 1; ext k; fin_cases k
        simp [ce3Obj, quadMap1D, min_eq_left hx.le]
      ext a
      rw [Finset.mem_singleton, mem_partitionSet_iff]
      refine ⟨fun ⟨_, hlen, hsub, _⟩ ↦ ?_, fun ha ↦ ?_⟩
      · simp only [minCard_def, hmin_x, Set.ncard_singleton] at hlen
        obtain ⟨i₀, rfl⟩ := List.length_eq_one_iff.mp hlen
        have hi := mem_activeMinIdx_iff.mp (hsub i₀ List.mem_cons_self)
        rw [hmin_x, Set.mem_singleton_iff] at hi
        fin_cases i₀
        · rfl
        · have hc := congrArg (fun z : EuclidVec 1 ↦ z.ofLp 0) hi
          simp only [ce3Obj, quadMap1D, euclidCoord_apply, zero_mul, one_mul, add_zero, zero_add,
            WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one,
            WithLp.ofLp_zero, Pi.zero_apply] at hc
          linarith
      · subst ha
        refine ⟨List.pairwise_singleton _ _, by simp [minCard_def, hmin_x], ?_, ?_⟩
        · intro i hi
          rw [List.mem_singleton.mp hi, mem_activeMinIdx_iff, hmin_x, Set.mem_singleton_iff]
          ext k; fin_cases k; simp [ce3Obj, quadMap1D]
        · intro r hr
          rw [hmin_x, Set.mem_singleton_iff] at hr
          subst hr
          refine ⟨0, List.mem_singleton.mpr rfl, ?_⟩
          ext k; fin_cases k; simp [ce3Obj, quadMap1D]
    apply le_antisymm
      (phiFunc_nonpos (isRegular_stdCone 1).isSalient (mem_interior_allOnesVec 1) (hB_pd x) x)
    obtain ⟨aBar, haBar, uBar, heq, _⟩ := exists_mem_partitionSet_eq_phiFunc
      (isRegular_stdCone 1).isSalient (mem_interior_allOnesVec 1) (hB_pd x) x
    rw [hpart_x, Finset.mem_singleton] at haBar
    subst haBar
    rw [← heq, xiFunc_eq_sup' (List.cons_ne_nil 0 [])]
    have hfin : ([0] : List (Fin 2)).toFinset = {0} := rfl
    simp only [hfin, Finset.sup'_singleton, gerstewitz_stdCone1]
    change 0 ≤ (fderiv ℝ (quadMap1D 0 0 0) x uBar + (2⁻¹ : ℝ) • quadEval (ce3B x 0) uBar).ofLp 0
    rw [fderiv_quadMap1D]
    simp [ce3B, dotProduct, mulVec]
    nlinarith [sq_nonneg (uBar.ofLp 0)]
  refine ⟨hreg0, fun _ _ ↦ continuous_const, hB_pd, hphi0, hphi_pos, fun hcont ↦ ?_⟩
  let seq : ℕ → EuclidVec 1 := fun k ↦ (((k : ℝ) + 1)⁻¹) • allOnesVec 1
  have hseq_lim : Tendsto seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      h1.congr fun k ↦ by push_cast; rfl
    simpa [seq, zero_smul] using h2.smul_const (allOnesVec 1)
  have hlim1 := hcont.tendsto.comp hseq_lim
  have hcongr0 : (fun k ↦ phiFunc ce3Obj (stdCone 1) (allOnesVec 1) (ce3B (seq k)) (seq k)) =
      fun _ ↦ 0 := by
    ext k
    refine hphi_pos (seq k) ?_
    simp only [seq, WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one]
    positivity
  have hlim2 : Tendsto (fun k ↦ phiFunc ce3Obj (stdCone 1) (allOnesVec 1) (ce3B (seq k)) (seq k))
      atTop (𝓝 0) := by
    rw [hcongr0]
    exact tendsto_const_nhds
  have heq_lim : phiFunc ce3Obj (stdCone 1) (allOnesVec 1) (ce3B 0) 0 = 0 :=
    tendsto_nhds_unique hlim1 hlim2
  linarith [hphi0]

end Prop41Counterexample

/-! ### 4. Discrepancy in Proposition 4.2 (`Revision_Paper.tex:670-696`) -/

section Prop42Counterexample

/-- Hessian approximation `B^i = [1 / 10]` bounded above by `q = 1`. -/
noncomputable def ce4B (_i : Fin 2) : HessianApprox 1 1 :=
  scalarHessianApprox (allOnesVec 1) (Matrix.of fun _ _ ↦ (1 / 10 : ℝ))

/-- **Counterexample to Literal Proposition 4.2 (`Revision_Paper.tex:670-696`)**:
For `ce3Obj` (`f^0(x) = 0, f^1(x) = x`) on `K = ℝ_+`, `e = 1` (`LipschitzWith 1 (K.gerstewitz e)`),
and `ce4B^i = [1 / 10]` bounded above by `q = 1`:
1. `|Φ(0)| = 5`,
2. `[0] ∈ partitionSet ce3Obj (stdCone 1) 0` gives `(3 L / (2 q)) ‖Df^0(0)‖^2 = 0 < 5`, and
3. even the minimizing selector `[1] ∈ partitionSet ce3Obj (stdCone 1) 0` gives
   `(3 L / (2 q)) ‖Df^1(0)‖^2 = 3 / 2 < 5 = |Φ(0)|`. -/
theorem counterexample_prop42_upper_bound_and_branch :
    LipschitzWith 1 ((stdCone 1).gerstewitz (allOnesVec 1)) ∧
      (∀ i, IsKPosDef (stdCone 1) (allOnesVec 1) (ce4B i)) ∧
      (∀ i u, ConeLe (stdCone 1) (quadEval (ce4B i) u) ((1 * ‖u‖ ^ 2) • allOnesVec 1)) ∧
      |phiFunc ce3Obj (stdCone 1) (allOnesVec 1) ce4B 0| = 5 ∧
      ([0] : List (Fin 2)) ∈ partitionSet ce3Obj (stdCone 1) 0 ∧
      ([1] : List (Fin 2)) ∈ partitionSet ce3Obj (stdCone 1) 0 ∧
      (3 * (1 : ℝ)) / (2 * 1) * ‖fderiv ℝ (ce3Obj.f 0) 0‖ ^ 2 <
        |phiFunc ce3Obj (stdCone 1) (allOnesVec 1) ce4B 0| ∧
      (3 * (1 : ℝ)) / (2 * 1) * ‖fderiv ℝ (ce3Obj.f 1) 0‖ ^ 2 <
        |phiFunc ce3Obj (stdCone 1) (allOnesVec 1) ce4B 0| := by
  have hpd : (Matrix.of fun _ _ : Fin 1 ↦ (1 / 10 : ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext r c; fin_cases r; fin_cases c; rfl, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by fin_cases j; exact h0)
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
    nlinarith [mul_self_pos.mpr hv0]
  have hB_pd : ∀ i, IsKPosDef (stdCone 1) (allOnesVec 1) (ce4B i) := fun _ ↦
    isKPosDef_scalarHessianApprox_of_posDef (interior_subset (mem_interior_allOnesVec 1)) hpd
  have hupper : ∀ i u,
      ConeLe (stdCone 1) (quadEval (ce4B i) u) ((1 * ‖u‖ ^ 2) • allOnesVec 1) := by
    intro i u
    rw [coneLe_iff, mem_stdCone_iff, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one]
    intro j; fin_cases j
    simp [ce4B, dotProduct, mulVec]
    nlinarith [sq_nonneg (u.ofLp 0)]
  have hmin_z : coneMinSet (stdCone 1) (ce3Obj.eval 0) = {0} := by
    rw [(coneMinSet_eq_wMinSet_and_regular_stdCone1 ce3Obj 0).1]
    congr 1; ext k; fin_cases k; simp [ce3Obj, quadMap1D]
  have hmem0 : ([0] : List (Fin 2)) ∈ partitionSet ce3Obj (stdCone 1) 0 := by
    rw [mem_partitionSet_iff]
    refine ⟨List.pairwise_singleton _ _, by simp [minCard_def, hmin_z], ?_, ?_⟩
    · intro i hi
      rw [List.mem_singleton.mp hi, mem_activeMinIdx_iff, hmin_z, Set.mem_singleton_iff]
      ext k; fin_cases k; simp [ce3Obj, quadMap1D]
    · intro r hr
      rw [hmin_z, Set.mem_singleton_iff] at hr; subst hr
      refine ⟨0, List.mem_singleton.mpr rfl, ?_⟩
      ext k; fin_cases k; simp [ce3Obj, quadMap1D]
  have hmem1 : ([1] : List (Fin 2)) ∈ partitionSet ce3Obj (stdCone 1) 0 := by
    rw [mem_partitionSet_iff]
    refine ⟨List.pairwise_singleton _ _, by simp [minCard_def, hmin_z], ?_, ?_⟩
    · intro i hi
      rw [List.mem_singleton.mp hi, mem_activeMinIdx_iff, hmin_z, Set.mem_singleton_iff]
      ext k; fin_cases k; simp [ce3Obj, quadMap1D]
    · intro r hr
      rw [hmin_z, Set.mem_singleton_iff] at hr; subst hr
      refine ⟨1, List.mem_singleton.mpr rfl, ?_⟩
      ext k; fin_cases k; simp [ce3Obj, quadMap1D]
  have hphi_val : phiFunc ce3Obj (stdCone 1) (allOnesVec 1) ce4B 0 = -5 := by
    have hxi1 : ∀ u : EuclidVec 1,
        xiFunc ce3Obj (stdCone 1) (allOnesVec 1) ce4B 0 [1] u =
          u.ofLp 0 + (1 / 20 : ℝ) * (u.ofLp 0) ^ 2 := by
      intro u
      rw [xiFunc_eq_sup' (List.cons_ne_nil 1 [])]
      have hfin : ([1] : List (Fin 2)).toFinset = {1} := rfl
      simp only [hfin, Finset.sup'_singleton, gerstewitz_stdCone1]
      change (fderiv ℝ (quadMap1D 0 1 0) 0 u + (2⁻¹ : ℝ) • quadEval (ce4B 1) u).ofLp 0 = _
      rw [fderiv_quadMap1D]
      simp [idLin1D, ce4B, dotProduct, mulVec]
      ring
    have hxi0 : ∀ u : EuclidVec 1,
        xiFunc ce3Obj (stdCone 1) (allOnesVec 1) ce4B 0 [0] u = (1 / 20 : ℝ) * (u.ofLp 0) ^ 2 := by
      intro u
      rw [xiFunc_eq_sup' (List.cons_ne_nil 0 [])]
      have hfin : ([0] : List (Fin 2)).toFinset = {0} := rfl
      simp only [hfin, Finset.sup'_singleton, gerstewitz_stdCone1]
      change (fderiv ℝ (quadMap1D 0 0 0) 0 u + (2⁻¹ : ℝ) • quadEval (ce4B 0) u).ofLp 0 = _
      rw [fderiv_quadMap1D]
      simp [ce4B, dotProduct, mulVec]
      ring
    apply le_antisymm
    · have hle := phiFunc_le_xiFunc (isRegular_stdCone 1).isSalient (mem_interior_allOnesVec 1)
        hB_pd hmem1 ((-10 : ℝ) • allOnesVec 1)
      rw [hxi1] at hle
      simp only [WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one] at hle
      linarith
    · obtain ⟨aBar, haBar, uBar, heq, _⟩ := exists_mem_partitionSet_eq_phiFunc
        (isRegular_stdCone 1).isSalient (mem_interior_allOnesVec 1) hB_pd 0
      rw [← heq]
      have hl := length_of_mem_partitionSet haBar
      simp only [minCard_def, hmin_z, Set.ncard_singleton] at hl
      obtain ⟨i₀, rfl⟩ := List.length_eq_one_iff.mp hl
      fin_cases i₀
      · simp only [Fin.zero_eta]
        rw [hxi0]; nlinarith [sq_nonneg (uBar.ofLp 0)]
      · simp only [Fin.mk_one]
        rw [hxi1]; nlinarith [sq_nonneg (uBar.ofLp 0 + 10)]
  have habs : |phiFunc ce3Obj (stdCone 1) (allOnesVec 1) ce4B 0| = 5 := by
    rw [hphi_val]; norm_num
  have hnorm0 : ‖fderiv ℝ (ce3Obj.f 0) 0‖ = 0 := by
    change ‖fderiv ℝ (quadMap1D 0 0 0) 0‖ = 0
    rw [fderiv_quadMap1D]; simp
  have hnorm1 : ‖fderiv ℝ (ce3Obj.f 1) 0‖ ≤ 1 := by
    have hf1_eq : fderiv ℝ (ce3Obj.f 1) 0 = idLin1D := by
      change fderiv ℝ (quadMap1D 0 1 0) 0 = idLin1D
      rw [fderiv_quadMap1D]; simp
    rw [hf1_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hv : ‖idLin1D v‖ = ‖v‖ := by
      have hsq : ‖idLin1D v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
          Fin.sum_univ_one]
        simp [idLin1D]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hv, one_mul]
  refine ⟨lipschitzWith_one_gerstewitz_stdCone1, hB_pd, hupper, habs, hmem0, hmem1, ?_, ?_⟩
  · rw [habs, hnorm0]; norm_num
  · rw [habs]
    nlinarith [norm_nonneg (fderiv ℝ (ce3Obj.f 1) 0), hnorm1]

end Prop42Counterexample

/-! ### 5. Discrepancy in Theorem 5.3 (`Revision_Paper.tex:963-965, 1025`) -/

section Thm53Counterexample

/-- Concrete `2`-function strongly convex `C^∞` objective `f^0(x) = x^2`, `f^1(x) = x + x^2`. -/
noncomputable def ce5Obj : FiniteSetObj 1 1 2 where
  f
    | ⟨0, _⟩ => quadMap1D 1 0 0
    | ⟨1, _⟩ => quadMap1D 1 1 0
  contDiff_two
    | ⟨0, _⟩ => contDiff_quadMap1D 1 0 0
    | ⟨1, _⟩ => contDiff_quadMap1D 1 1 0

/-- Constant exact Hessian `B^i_k = [2]`. -/
noncomputable def ce5B (_k : ℕ) (_i : Fin 2) : HessianApprox 1 1 :=
  scalarHessianApprox (allOnesVec 1) (Matrix.of fun _ _ ↦ 2)

/-- Exact Algorithm 1 trajectory `x_k = 2^{-(k+1)}` with `β = 3/4`, `ν = 1/2`, `u_k = -x_k`,
`q_k = 1` (`t_k = 1/2`) on `ce5Obj`. -/
noncomputable def ce5Run :
    QuasiNewtonRun ce5Obj (stdCone 1) (allOnesVec 1) (3 / 4) (1 / 2) where
  x k := ((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1
  B := ce5B
  a _ := [0]
  u k := (-((2⁻¹ : ℝ) ^ (k + 1))) • allOnesVec 1
  q _ := 1
  posDef_B _ _ := by
    refine isKPosDef_scalarHessianApprox_of_posDef (interior_subset (mem_interior_allOnesVec 1)) ?_
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext r c; fin_cases r; fin_cases c; rfl, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by fin_cases j; exact h0)
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
    nlinarith [mul_self_pos.mpr hv0]
  a_mem k := by
    have hx_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
    have hmin_k : coneMinSet (stdCone 1) (ce5Obj.eval (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1)) =
        {ce5Obj.f 0 (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1)} := by
      rw [(coneMinSet_eq_wMinSet_and_regular_stdCone1 ce5Obj _).1]
      congr 1; ext j; fin_cases j
      simp only [ce5Obj, quadMap1D, euclidCoord_apply, one_mul, add_zero,
        WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one]
      exact min_eq_left (by linarith)
    rw [mem_partitionSet_iff]
    refine ⟨List.pairwise_singleton _ _, by rw [minCard_def, hmin_k, Set.ncard_singleton]; rfl,
      ?_, ?_⟩
    · intro i hi
      rw [List.mem_singleton.mp hi, mem_activeMinIdx_iff, hmin_k]; rfl
    · intro r hr
      rw [hmin_k, Set.mem_singleton_iff] at hr
      exact ⟨0, List.mem_singleton.mpr rfl, hr.symm⟩
  eq_phi k := by
    classical
    have hx_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
    have hpart :
        partitionSet ce5Obj (stdCone 1) (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1) = {[0]} := by
      have hmin_k : coneMinSet (stdCone 1) (ce5Obj.eval (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1)) =
          {ce5Obj.f 0 (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1)} := by
        rw [(coneMinSet_eq_wMinSet_and_regular_stdCone1 ce5Obj _).1]
        congr 1; ext j; fin_cases j
        simp only [ce5Obj, quadMap1D, euclidCoord_apply, one_mul, add_zero,
          WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one]
        exact min_eq_left (by linarith)
      ext a
      rw [Finset.mem_singleton, mem_partitionSet_iff]
      refine ⟨fun ⟨_, hlen, hsub, _⟩ ↦ ?_, fun ha ↦ ?_⟩
      · rw [minCard_def, hmin_k, Set.ncard_singleton] at hlen
        obtain ⟨i₀, rfl⟩ := List.length_eq_one_iff.mp hlen
        have hi := mem_activeMinIdx_iff.mp (hsub i₀ List.mem_cons_self)
        rw [hmin_k, Set.mem_singleton_iff] at hi
        fin_cases i₀
        · rfl
        · have hc := congrArg (fun z : EuclidVec 1 ↦ z.ofLp 0) hi
          simp only [ce5Obj, quadMap1D, euclidCoord_apply, one_mul, add_zero,
            WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one] at hc
          linarith
      · subst ha
        refine ⟨List.pairwise_singleton _ _,
          by rw [minCard_def, hmin_k, Set.ncard_singleton]; rfl, ?_, ?_⟩
        · intro i hi
          rw [List.mem_singleton.mp hi, mem_activeMinIdx_iff, hmin_k]; rfl
        · intro r hr
          rw [hmin_k, Set.mem_singleton_iff] at hr
          exact ⟨0, List.mem_singleton.mpr rfl, hr.symm⟩
    have hxi0 : ∀ u : EuclidVec 1,
        xiFunc ce5Obj (stdCone 1) (allOnesVec 1) (ce5B k)
          (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1) [0] u =
        2 * ((2⁻¹ : ℝ) ^ (k + 1)) * u.ofLp 0 + (u.ofLp 0) ^ 2 := by
      intro u
      rw [xiFunc_eq_sup' (List.cons_ne_nil 0 [])]
      have hfin : ([0] : List (Fin 2)).toFinset = {0} := rfl
      simp only [hfin, Finset.sup'_singleton, gerstewitz_stdCone1]
      change (fderiv ℝ (quadMap1D 1 0 0) (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1) u +
        (2⁻¹ : ℝ) • quadEval (ce5B k 0) u).ofLp 0 = _
      rw [fderiv_quadMap1D]
      simp only [idLin1D, ce5B, smul_apply,
        ContinuousLinearMap.smulRight_apply, euclidCoord_apply, quadEval_scalarHessianApprox,
        dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        allOnesVec_ofLp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      ring
    have hmin : ∀ u : EuclidVec 1,
        xiFunc ce5Obj (stdCone 1) (allOnesVec 1) (ce5B k)
          (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1) [0]
          ((-((2⁻¹ : ℝ) ^ (k + 1))) • allOnesVec 1) ≤
        xiFunc ce5Obj (stdCone 1) (allOnesVec 1) (ce5B k)
          (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1) [0] u := by
      intro u
      rw [hxi0, hxi0]
      simp only [WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one]
      nlinarith [sq_nonneg (u.ofLp 0 + (2⁻¹ : ℝ) ^ (k + 1))]
    rw [phiFunc_eq_sInf_of_partitionSet_eq_singleton hpart]
    exact le_antisymm
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact hmin u))
      (csInf_le ⟨_, by rintro _ ⟨u, rfl⟩; exact hmin u⟩ (Set.mem_range_self _))
  u_ne_zero k := by
    intro h0
    have hc := congrArg (fun z : EuclidVec 1 ↦ z.ofLp 0) h0
    simp only [WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one,
      WithLp.ofLp_zero, Pi.zero_apply, neg_eq_zero] at hc
    exact (pow_ne_zero (k + 1) (by norm_num : (2⁻¹ : ℝ) ≠ 0)) hc
  isLeast_q k := by
    have hx_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
    refine ⟨?_, fun q hq ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, pow_one]
      intro i hi
      have hi0 : i = 0 := List.mem_singleton.mp hi
      subst hi0
      rw [coneLe_iff, mem_stdCone_iff]
      intro j; fin_cases j
      change 0 ≤ (quadMap1D 1 0 0 (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1) +
        (3 / 4 * (1 / 2)) • fderiv ℝ (quadMap1D 1 0 0) (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1)
          ((-((2⁻¹ : ℝ) ^ (k + 1))) • allOnesVec 1) -
        quadMap1D 1 0 0 ((((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1) +
          (1 / 2 : ℝ) • ((-((2⁻¹ : ℝ) ^ (k + 1))) • allOnesVec 1))).ofLp 0
      rw [fderiv_quadMap1D]
      simp only [quadMap1D, idLin1D, smul_apply,
        ContinuousLinearMap.smulRight_apply, euclidCoord_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
        WithLp.ofLp_smul, allOnesVec_ofLp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_one]
      ring_nf
      exact le_rfl
    · by_contra! hq0
      have h0 : q = 0 := Nat.lt_one_iff.mp hq0
      subst h0
      rw [Set.mem_ofPred_eq, pow_zero] at hq
      have h0_arm := hq 0 List.mem_cons_self
      rw [coneLe_iff, mem_stdCone_iff] at h0_arm
      have hj0 := h0_arm 0
      change 0 ≤ (quadMap1D 1 0 0 (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1) +
        (3 / 4 * 1) • fderiv ℝ (quadMap1D 1 0 0) (((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1)
          ((-((2⁻¹ : ℝ) ^ (k + 1))) • allOnesVec 1) -
        quadMap1D 1 0 0 ((((2⁻¹ : ℝ) ^ (k + 1)) • allOnesVec 1) +
          (1 : ℝ) • ((-((2⁻¹ : ℝ) ^ (k + 1))) • allOnesVec 1))).ofLp 0 at hj0
      rw [fderiv_quadMap1D] at hj0
      simp only [quadMap1D, idLin1D, smul_apply,
        ContinuousLinearMap.smulRight_apply, euclidCoord_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
        WithLp.ofLp_smul, allOnesVec_ofLp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_one] at hj0
      nlinarith [sq_pos_of_pos hx_pos]
  x_succ k := by
    ext j; fin_cases j
    simp only [pow_one, WithLp.ofLp_add, WithLp.ofLp_smul, allOnesVec_ofLp, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_one]
    ring

/-- **Counterexample to Full `(SOP)` Stationarity in Literal Theorem 5.3
(`Revision_Paper.tex:963-965, 1025`)**:
`ce5Run` is a valid Algorithm 1 trajectory (`β = 3/4 ∈ (0, 1)`, `ν = 1/2 ∈ (0, 1)`) on `2`-strongly
convex `C^∞` functions with **exact** `vecBfgsUpdate` updates at every step, uniform coercivity
`2 > 0`, uniform matrix entry bound `2`, and limit `ce5Run.x → 0` where `0` satisfies
Definition 5.1 (`IsRegularPoint ce5Obj (stdCone 1) 0`), yet `0` is **not** stationary for `(SOP)`
(`¬ IsStationarySOP ce5Obj (stdCone 1) 0`). -/
theorem counterexample_thm53_regular_clusterPt_not_stationarySOP :
    Tendsto ce5Run.x atTop (𝓝 0) ∧
      IsRegularPoint ce5Obj (stdCone 1) 0 ∧
      (∀ k i u, ConeLe (stdCone 1) ((2 * ‖u‖ ^ 2) • allOnesVec 1) (quadEval (ce5Run.B k i) u)) ∧
      (∀ k i l r c, |ce5Run.B k i l r c| ≤ 2) ∧
      (∀ k i,
        let s_k := ce5Run.x (k + 1) - ce5Run.x k
        let y_k : Fin 1 → Fin 1 → ℝ := fun l r ↦
          (fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp l) (ce5Run.x (k + 1)) -
            fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp l) (ce5Run.x k)) (EuclideanSpace.single r 1)
        (∀ l, 0 < dotProduct (y_k l) s_k.ofLp) ∧
          ce5Run.B (k + 1) i = vecBfgsUpdate (ce5Run.B k i) s_k y_k) ∧
      ¬ IsStationarySOP ce5Obj (stdCone 1) 0 := by
  have hx_tend : Tendsto ce5Run.x atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa [ce5Run, zero_smul] using h1.smul_const (allOnesVec 1)
  have hreg0 : IsRegularPoint ce5Obj (stdCone 1) 0 :=
    (coneMinSet_eq_wMinSet_and_regular_stdCone1 ce5Obj 0).2
  have hcoerc : ∀ k i u,
      ConeLe (stdCone 1) ((2 * ‖u‖ ^ 2) • allOnesVec 1) (quadEval (ce5Run.B k i) u) := by
    intro k i u
    rw [coneLe_iff, mem_stdCone_iff, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one]
    intro j; fin_cases j
    simp [ce5Run, ce5B, dotProduct, mulVec]
    ring_nf
    exact le_rfl
  have hbdd : ∀ k i l r c, |ce5Run.B k i l r c| ≤ 2 := by
    intro k i l r c
    fin_cases l; fin_cases r; fin_cases c
    simp [ce5Run, ce5B, scalarHessianApprox_apply]
  have hbfgs : ∀ k i,
      let s_k := ce5Run.x (k + 1) - ce5Run.x k
      let y_k : Fin 1 → Fin 1 → ℝ := fun l r ↦
        (fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp l) (ce5Run.x (k + 1)) -
          fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp l) (ce5Run.x k)) (EuclideanSpace.single r 1)
      (∀ l, 0 < dotProduct (y_k l) s_k.ofLp) ∧
        ce5Run.B (k + 1) i = vecBfgsUpdate (ce5Run.B k i) s_k y_k := by
    intro k i
    have hf_coord : ∀ x : EuclidVec 1,
        fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp 0) x =
          (euclidCoord (0 : Fin 1)).comp (fderiv ℝ (ce5Obj.f i) x) := by
      intro x
      exact ((euclidCoord (0 : Fin 1)).hasFDerivAt.comp x
        (ce5Obj.differentiable i x).hasFDerivAt).fderiv
    have hy_val : (fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp 0) (ce5Run.x (k + 1)) -
          fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp 0) (ce5Run.x k)) (EuclideanSpace.single 0 1) =
        2 * ((ce5Run.x (k + 1) - ce5Run.x k).ofLp 0) := by
      rw [sub_apply, hf_coord, hf_coord]
      fin_cases i
      · change euclidCoord 0 (fderiv ℝ (quadMap1D 1 0 0) (ce5Run.x (k + 1))
            (EuclideanSpace.single 0 1)) -
          euclidCoord 0 (fderiv ℝ (quadMap1D 1 0 0) (ce5Run.x k)
            (EuclideanSpace.single 0 1)) = _
        rw [fderiv_quadMap1D, fderiv_quadMap1D]
        simp [idLin1D]
        ring
      · change euclidCoord 0 (fderiv ℝ (quadMap1D 1 1 0) (ce5Run.x (k + 1))
            (EuclideanSpace.single 0 1)) -
          euclidCoord 0 (fderiv ℝ (quadMap1D 1 1 0) (ce5Run.x k)
            (EuclideanSpace.single 0 1)) = _
        rw [fderiv_quadMap1D, fderiv_quadMap1D]
        simp [idLin1D]
        ring
    have hs0_ne : (ce5Run.x (k + 1) - ce5Run.x k).ofLp 0 ≠ 0 := by
      simp only [ce5Run, WithLp.ofLp_sub, WithLp.ofLp_smul, allOnesVec_ofLp, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, mul_one]
      have hp : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
      have hrew : (2⁻¹ : ℝ) ^ (k + 1 + 1) - (2⁻¹ : ℝ) ^ (k + 1) =
          -(2⁻¹ * (2⁻¹ : ℝ) ^ (k + 1)) := by
        ring
      rw [hrew]
      linarith
    refine ⟨fun l ↦ ?_, ?_⟩
    · fin_cases l
      simp only [dotProduct, Fin.sum_univ_one, Fin.zero_eta]
      rw [hy_val]
      nlinarith [mul_self_pos.mpr hs0_ne]
    · ext l r c
      fin_cases l; fin_cases r; fin_cases c
      simp only [ce5Run, ce5B, vecBfgsUpdate_apply, scalarHessianApprox_apply, allOnesVec_ofLp,
        one_smul, Optimization.bfgsUpdate_apply, dotProduct, mulVec, Fin.sum_univ_one,
        Matrix.of_apply]
      change 2 = 2 - 1 / ((ce5Run.x (k + 1) - ce5Run.x k).ofLp 0 *
            (2 * (ce5Run.x (k + 1) - ce5Run.x k).ofLp 0)) *
          ((2 * (ce5Run.x (k + 1) - ce5Run.x k).ofLp 0) *
            (2 * (ce5Run.x (k + 1) - ce5Run.x k).ofLp 0)) +
        1 / (((fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp 0) (ce5Run.x (k + 1)) -
            fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp 0) (ce5Run.x k)) (EuclideanSpace.single 0 1)) *
            (ce5Run.x (k + 1) - ce5Run.x k).ofLp 0) *
          (((fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp 0) (ce5Run.x (k + 1)) -
            fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp 0) (ce5Run.x k)) (EuclideanSpace.single 0 1)) *
          ((fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp 0) (ce5Run.x (k + 1)) -
            fderiv ℝ (fun z ↦ (ce5Obj.f i z).ofLp 0) (ce5Run.x k)) (EuclideanSpace.single 0 1)))
      rw [hy_val]
      field_simp [hs0_ne]
      ring
  have hnot_stat : ¬ IsStationarySOP ce5Obj (stdCone 1) 0 := by
    intro hstat
    have hmin_z : coneMinSet (stdCone 1) (ce5Obj.eval 0) = {0} := by
      rw [(coneMinSet_eq_wMinSet_and_regular_stdCone1 ce5Obj 0).1]
      congr 1; ext k; fin_cases k; simp [ce5Obj, quadMap1D]
    have hmem1 : ([1] : List (Fin 2)) ∈ partitionSet ce5Obj (stdCone 1) 0 := by
      rw [mem_partitionSet_iff]
      refine ⟨List.pairwise_singleton _ _, by simp [minCard_def, hmin_z], ?_, ?_⟩
      · intro i hi
        rw [List.mem_singleton.mp hi, mem_activeMinIdx_iff, hmin_z, Set.mem_singleton_iff]
        ext k; fin_cases k; simp [ce5Obj, quadMap1D]
      · intro r hr
        rw [hmin_z, Set.mem_singleton_iff] at hr; subst hr
        refine ⟨1, List.mem_singleton.mpr rfl, ?_⟩
        ext k; fin_cases k; simp [ce5Obj, quadMap1D]
    obtain ⟨j, hj⟩ := hstat [1] hmem1 (-(allOnesVec 1))
    fin_cases j
    apply hj
    change fderiv ℝ (quadMap1D 1 1 0) 0 (-(allOnesVec 1)) ∈
      -interior (stdCone 1 : Set (EuclidVec 1))
    rw [fderiv_quadMap1D, Set.mem_neg, mem_interior_stdCone_iff]
    intro k; fin_cases k
    simp [idLin1D]
  exact ⟨hx_tend, hreg0, hcoerc, hbdd, hbfgs, hnot_stat⟩

end Thm53Counterexample

/-! ### 6. Discrepancy in Theorem 5.6 (`Revision_Paper.tex:1126-1135`) -/

section Thm56Counterexample

/-- Single-branch quadratic objective `f^0(x) = (1 / 2) x^2` (`n = 1, m = 1, p = 1`). -/
noncomputable def ce6Obj : FiniteSetObj 1 1 1 where
  f _ := quadMap1D (1 / 2) 0 0
  contDiff_two _ := contDiff_quadMap1D (1 / 2) 0 0

/-- Constant Hessian approximation `B_k^0 = [4 / 3]` (`= 1 / (1 - 1/4)`). -/
noncomputable def ce6B (_k : ℕ) (_i : Fin 1) : HessianApprox 1 1 :=
  scalarHessianApprox (allOnesVec 1) (Matrix.of fun _ _ ↦ (4 / 3 : ℝ))

/-- Valid unit-step `QuasiNewtonRun` `x_k = (1 / 4)^k` with `β = 1/4 ∈ (0, 1/2)`,
`ν = 1/2 ∈ (0, 1)`, `u_k = -(3 / 4) (1 / 4)^k`, `q_k = 0` (`t_k = 1`). -/
noncomputable def ce6Run :
    QuasiNewtonRun ce6Obj (stdCone 1) (allOnesVec 1) (1 / 4) (1 / 2) where
  x k := ((1 / 4 : ℝ) ^ k) • allOnesVec 1
  B := ce6B
  a _ := [0]
  u k := (-((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)) • allOnesVec 1
  q _ := 0
  posDef_B _ _ := by
    refine isKPosDef_scalarHessianApprox_of_posDef (interior_subset (mem_interior_allOnesVec 1)) ?_
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext r c; fin_cases r; fin_cases c; rfl, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by fin_cases j; exact h0)
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
    nlinarith [mul_self_pos.mpr hv0]
  a_mem k := by
    rw [(partitionSet_eq_singleton_of_p_eq_one (isRegular_stdCone 1).isSalient _).1]
    exact Finset.mem_singleton_self [0]
  eq_phi k := by
    rw [(partitionSet_eq_singleton_of_p_eq_one (isRegular_stdCone 1).isSalient _).2]
    have hxi0 : ∀ u : EuclidVec 1,
        (stdCone 1).gerstewitz (allOnesVec 1)
          (fderiv ℝ (ce6Obj.f 0) (((1 / 4 : ℝ) ^ k) • allOnesVec 1) u +
            (2⁻¹ : ℝ) • quadEval (ce6B k 0) u) =
        ((1 / 4 : ℝ) ^ k) * u.ofLp 0 + (2 / 3 : ℝ) * (u.ofLp 0) ^ 2 := by
      intro u
      rw [gerstewitz_stdCone1]
      change (fderiv ℝ (quadMap1D (1 / 2) 0 0) (((1 / 4 : ℝ) ^ k) • allOnesVec 1) u +
        (2⁻¹ : ℝ) • quadEval (ce6B k 0) u).ofLp 0 = _
      rw [fderiv_quadMap1D]
      simp only [idLin1D, ce6B, smul_apply,
        ContinuousLinearMap.smulRight_apply, euclidCoord_apply, quadEval_scalarHessianApprox,
        dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        allOnesVec_ofLp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      ring
    have hlhs : xiFunc ce6Obj (stdCone 1) (allOnesVec 1) (ce6B k)
        (((1 / 4 : ℝ) ^ k) • allOnesVec 1) [0]
        ((-((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)) • allOnesVec 1) =
        (stdCone 1).gerstewitz (allOnesVec 1)
          (fderiv ℝ (ce6Obj.f 0) (((1 / 4 : ℝ) ^ k) • allOnesVec 1)
            ((-((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)) • allOnesVec 1) +
            (2⁻¹ : ℝ) • quadEval (ce6B k 0)
              ((-((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)) • allOnesVec 1)) := by
      rw [xiFunc_eq_sup' (List.cons_ne_nil 0 [])]
      have hfin : ([0] : List (Fin 1)).toFinset = {0} := rfl
      simp [hfin]
    rw [hlhs]
    have hmin : ∀ u : EuclidVec 1,
        (stdCone 1).gerstewitz (allOnesVec 1)
          (fderiv ℝ (ce6Obj.f 0) (((1 / 4 : ℝ) ^ k) • allOnesVec 1)
            ((-((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)) • allOnesVec 1) +
            (2⁻¹ : ℝ) • quadEval (ce6B k 0)
              ((-((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)) • allOnesVec 1)) ≤
        (stdCone 1).gerstewitz (allOnesVec 1)
          (fderiv ℝ (ce6Obj.f 0) (((1 / 4 : ℝ) ^ k) • allOnesVec 1) u +
            (2⁻¹ : ℝ) • quadEval (ce6B k 0) u) := by
      intro u
      rw [hxi0, hxi0]
      simp only [WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one]
      nlinarith [sq_nonneg (u.ofLp 0 + (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)]
    exact le_antisymm
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact hmin u))
      (csInf_le ⟨_, by rintro _ ⟨u, rfl⟩; exact hmin u⟩ (Set.mem_range_self _))
  u_ne_zero k := by
    intro h0
    have hc := congrArg (fun z : EuclidVec 1 ↦ z.ofLp 0) h0
    simp only [WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one,
      WithLp.ofLp_zero, Pi.zero_apply] at hc
    have hp : (0 : ℝ) < (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by positivity
    linarith
  isLeast_q k := by
    refine ⟨?_, fun q _ ↦ Nat.zero_le q⟩
    rw [Set.mem_ofPred_eq, pow_zero]
    intro i hi
    have hi0 : i = 0 := List.mem_singleton.mp hi
    subst hi0
    rw [coneLe_iff, mem_stdCone_iff]
    intro j; fin_cases j
    change 0 ≤ (quadMap1D (1 / 2) 0 0 (((1 / 4 : ℝ) ^ k) • allOnesVec 1) +
      (1 / 4 * 1) • fderiv ℝ (quadMap1D (1 / 2) 0 0) (((1 / 4 : ℝ) ^ k) • allOnesVec 1)
        ((-((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)) • allOnesVec 1) -
      quadMap1D (1 / 2) 0 0 ((((1 / 4 : ℝ) ^ k) • allOnesVec 1) +
        (1 : ℝ) • ((-((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)) • allOnesVec 1))).ofLp 0
    rw [fderiv_quadMap1D]
    simp only [quadMap1D, idLin1D, smul_apply,
      ContinuousLinearMap.smulRight_apply, euclidCoord_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
      WithLp.ofLp_smul, allOnesVec_ofLp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, zero_mul, add_zero]
    nlinarith [sq_nonneg ((1 / 4 : ℝ) ^ k)]
  x_succ k := by
    ext j; fin_cases j
    simp only [pow_zero, one_smul, pow_succ, WithLp.ofLp_add, WithLp.ofLp_smul, allOnesVec_ofLp,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    ring

/-- **Counterexample to Fixed-`ε` Superlinear Convergence in Literal Theorem 5.6
(`Revision_Paper.tex:1126-1135`)**:
On `ce6Obj` (`β = 1 / 4 ∈ (0, 1 / 2)`, `q = 4 / 3`, `p_min = 4 / 3`, `L = 1`), the fixed constant
`ε = 1 / 2 > 0` satisfies literal condition `(iii)` (`ε / q = 3 / 8 ≤ 1 / 2 = 1 - 2β`) and the
secant / Lemma 5.5 error bound `‖(D²f^0(x_k) - B_k^0) u_k‖ / ‖u_k‖ = 1 / 3 < ε` for **every** `k`,
with `ce6Run.stepLength k = 1` and `ce6Run.x → 0`, yet `‖ce6Run.x (k + 1) - 0‖ / ‖ce6Run.x k - 0‖ =
1 / 4` for all `k` (`¬ Tendsto ... (𝓝 0)` — strictly Q-linear, not Q-superlinear). -/
theorem counterexample_thm56_fixed_eps_only_linear :
    let β : ℝ := 1 / 4
    let q : ℝ := 4 / 3
    let ε : ℝ := 1 / 2
    β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      0 < ε ∧
      ε / q ≤ 1 - 2 * β ∧
      Tendsto ce6Run.x atTop (𝓝 0) ∧
      (∀ k, ce6Run.stepLength k = 1) ∧
      (∀ k,
        ‖(fderiv ℝ (fderiv ℝ (ce6Obj.f 0)) (ce6Run.x k) -
          hessianCLM (ce6Run.B k 0)) (ce6Run.u k)‖ / ‖ce6Run.u k‖ < ε) ∧
      (∀ k, ‖ce6Run.x (k + 1) - 0‖ / ‖ce6Run.x k - 0‖ = 1 / 4) ∧
      ¬ Tendsto (fun k ↦ ‖ce6Run.x (k + 1) - 0‖ / ‖ce6Run.x k - 0‖) atTop (𝓝 0) := by
  have hnorm_e : ‖allOnesVec 1‖ = 1 := norm_allOnesVec_one
  have hx_tend : Tendsto ce6Run.x atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [ce6Run, zero_smul] using h1.smul_const (allOnesVec 1)
  have hf2 : ∀ x : EuclidVec 1,
      fderiv ℝ (fderiv ℝ (ce6Obj.f 0)) x = (euclidCoord 0).smulRight idLin1D := by
    have hf1 : fderiv ℝ (ce6Obj.f 0) = (euclidCoord 0).smulRight idLin1D := by
      ext x v k; fin_cases k
      change (fderiv ℝ (quadMap1D (1 / 2) 0 0) x v).ofLp 0 = _
      rw [fderiv_quadMap1D]
      simp [idLin1D]
    intro x
    rw [hf1]
    exact ((euclidCoord 0).smulRight idLin1D).fderiv
  have hdm_lt : ∀ k : ℕ,
      ‖(fderiv ℝ (fderiv ℝ (ce6Obj.f 0)) (ce6Run.x k) -
        hessianCLM (ce6Run.B k 0)) (ce6Run.u k)‖ / ‖ce6Run.u k‖ < 1 / 2 := by
    intro k
    rw [hf2]
    let c_k : ℝ := -((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)
    have hc_ne : |c_k| ≠ 0 := by
      dsimp [c_k]
      rw [abs_neg, abs_of_pos (by positivity)]
      positivity
    have hu_norm : ‖ce6Run.u k‖ = |c_k| := by
      change ‖c_k • allOnesVec 1‖ = |c_k|
      rw [norm_smul, Real.norm_eq_abs, hnorm_e, mul_one]
    have hclm_eq : (((euclidCoord (0 : Fin 1)).smulRight idLin1D - hessianCLM (ce6Run.B k 0))
        (ce6Run.u k)) = (-(1 / 3 : ℝ) * c_k) • idLin1D := by
      ext v j; fin_cases j
      simp [idLin1D, ce6Run, ce6B, scalarHessianApprox_apply, dotProduct, mulVec, c_k]
      ring
    have hid_le : ‖idLin1D‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      have hv : ‖idLin1D v‖ = ‖v‖ := by
        have hsq : ‖idLin1D v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
            Fin.sum_univ_one]
          simp [idLin1D]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      linarith
    rw [hclm_eq, norm_smul, Real.norm_eq_abs, abs_mul, hu_norm]
    have habs_third : |-(1 / 3 : ℝ)| = 1 / 3 := by norm_num
    rw [habs_third]
    have hle_div : 1 / 3 * |c_k| * ‖idLin1D‖ / |c_k| ≤ 1 / 3 := by
      have hrew : 1 / 3 * |c_k| * ‖idLin1D‖ / |c_k| = (1 / 3) * ‖idLin1D‖ := by
        field_simp [hc_ne]
      rw [hrew]
      linarith
    linarith
  have hratio : ∀ k : ℕ, ‖ce6Run.x (k + 1) - 0‖ / ‖ce6Run.x k - 0‖ = 1 / 4 := by
    intro k
    simp only [sub_zero, ce6Run, norm_smul, Real.norm_eq_abs, hnorm_e, mul_one, pow_succ]
    have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    rw [abs_of_pos (mul_pos hp (by norm_num)), abs_of_pos hp]
    field_simp [hp.ne']
  refine ⟨by norm_num, by norm_num, by norm_num, hx_tend,
    fun _ ↦ by simp [QuasiNewtonRun.stepLength_def, ce6Run], hdm_lt, hratio, fun htend ↦ ?_⟩
  have hcongr : (fun k ↦ ‖ce6Run.x (k + 1) - 0‖ / ‖ce6Run.x k - 0‖) = fun _ ↦ (1 / 4 : ℝ) :=
    funext hratio
  rw [hcongr] at htend
  have heq : (1 / 4 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at heq

end Thm56Counterexample

end Papers.arxiv_2501_04711
