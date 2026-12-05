module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Haslebacher, Jonas Lill, Patrick
   Schnider, Simon Weber, "Query-Efficient Fixpoints of $\ell_p$-Contractions",
   arXiv:2503.16089, https://arxiv.org/abs/2503.16089, DOI:
   https://doi.org/10.46298/theoretics.26.17. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16089.Defs

import TauCeti.Analysis.Convex.L1Ball

/-!
# Contraction Clamping, Fixpoint Ball Invariance, Volume Bounds, and Iteration

Supporting results for the continuous and discrete $\ell_p$-contraction algorithms in
*Query-Efficient Fixpoints of $\ell_p$-Contractions* (Haslebacher, Lill, Schnider, Weber,
TheoretiCS 2026):

1. **Fixpoint ball invariance**: `fixpointBallRadius`, `fixpointBallRadius_pos`,
   `lpClosedBall_fixedPoint_disjoint_bisectorHalfspace`, and
   `dyadicGrid_inter_lpClosedBall_disjoint_bisectorHalfspace` — every non-$\epsilon$-approximate
   fixpoint query yields a bisector halfspace disjoint from the closed $\ell_p$-ball of radius
   $r_{\epsilon, \lambda} = (\epsilon - \epsilon \lambda) / (2 + 2\lambda)$ around $x^\star$.
2. **Volume bounds for $\ell_p$-balls**: `volume_lpClosedBall_one_eq`,
   `volume_real_lpClosedBall_one_eq`, `volume_lpClosedBall_lt_top`, `volume_lpClosedBall_ge`, and
   `volume_real_lpClosedBall_ge` showing $\mathrm{vol}(B^p(x, r)) \ge \frac{2^d}{d!} r^d$.
3. **Reduction from $\ell_\infty$ to finite $\ell_p$**: `lpNorm_le_rpow_mul_lpNorm_top`,
   `exists_finite_lp_contraction_of_top`, and `isCubeLpApproxFixpoint_top_of_le`.
4. **Dyadic grid balls and $\ell_1$ coordinate rounding**: `dyadicGrid_mono`,
   `exists_mem_dyadicGrid_inter_lpClosedBall`,
   `exists_mem_dyadicGrid_inter_lpClosedBall_fixpointBallRadius`, `roundToDyadicGrid`,
   `roundToDyadicGrid_mem`, `lpNorm_top_roundToDyadicGrid_sub_le`, and
   `roundToDyadicGrid_sign_mono`.
5. **Iterative contraction regime**: `iterContraction`, `lpNorm_sub_iterContraction_le`,
   `exists_iterContraction_isCubeLpApproxFixpoint`, `iterGridContraction`,
   `lpNorm_one_iterGridContraction_sub_cubeFixedPoint_le`, and
   `exists_iterGridContraction_isGridLpApproxFixpoint` in $O(d \log d)$ iterations when
   $\max(1/\epsilon, 1/(1 - \lambda)) \le d$.

## Main declarations

* `Papers.arxiv_2503_16089.fixpointBallRadius`,
  `Papers.arxiv_2503_16089.fixpointBallRadius_pos`,
  `Papers.arxiv_2503_16089.lpClosedBall_fixedPoint_disjoint_bisectorHalfspace`,
  `Papers.arxiv_2503_16089.dyadicGrid_inter_lpClosedBall_disjoint_bisectorHalfspace`.
* `Papers.arxiv_2503_16089.volume_lpClosedBall_one_eq`,
  `Papers.arxiv_2503_16089.volume_real_lpClosedBall_one_eq`,
  `Papers.arxiv_2503_16089.volume_lpClosedBall_lt_top`,
  `Papers.arxiv_2503_16089.volume_lpClosedBall_ge`,
  `Papers.arxiv_2503_16089.volume_real_lpClosedBall_ge`.
* `Papers.arxiv_2503_16089.lpNorm_le_rpow_mul_lpNorm_top`,
  `Papers.arxiv_2503_16089.exists_finite_lp_contraction_of_top`,
  `Papers.arxiv_2503_16089.isCubeLpApproxFixpoint_top_of_le`.
* `Papers.arxiv_2503_16089.dyadicGrid_mono`,
  `Papers.arxiv_2503_16089.exists_mem_dyadicGrid_inter_lpClosedBall`,
  `Papers.arxiv_2503_16089.exists_mem_dyadicGrid_inter_lpClosedBall_fixpointBallRadius`,
  `Papers.arxiv_2503_16089.roundToDyadicGrid`,
  `Papers.arxiv_2503_16089.roundToDyadicGrid_mem`,
  `Papers.arxiv_2503_16089.lpNorm_top_roundToDyadicGrid_sub_le`,
  `Papers.arxiv_2503_16089.roundToDyadicGrid_sign_mono`.
* `Papers.arxiv_2503_16089.iterContraction`,
  `Papers.arxiv_2503_16089.lpNorm_sub_iterContraction_le`,
  `Papers.arxiv_2503_16089.exists_iterContraction_isCubeLpApproxFixpoint`,
  `Papers.arxiv_2503_16089.iterGridContraction`,
  `Papers.arxiv_2503_16089.lpNorm_one_iterGridContraction_sub_cubeFixedPoint_le`,
  `Papers.arxiv_2503_16089.exists_iterGridContraction_isGridLpApproxFixpoint`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2503.16089`), Section 4:
Lemma 4.1 (`\label{lem:ballaroundfixpointstays}`: `fixpointBallRadius`,
`lpClosedBall_fixedPoint_disjoint_bisectorHalfspace`,
`dyadicGrid_inter_lpClosedBall_disjoint_bisectorHalfspace`);
Theorem 4.2 (`\label{thm:mainContinuous}`, lines 525–553: `volume_lpClosedBall_ge`,
`volume_real_lpClosedBall_ge`, `exists_finite_lp_contraction_of_top`, `iterContraction`,
`lpNorm_sub_iterContraction_le`, `exists_iterContraction_isCubeLpApproxFixpoint`);
Theorem 4.3 (`\label{thm:mainGridtogrid}`, lines 574–587: `dyadicGrid_mono`,
`exists_mem_dyadicGrid_inter_lpClosedBall_fixpointBallRadius`, `iterGridContraction`,
`exists_iterGridContraction_isGridLpApproxFixpoint`);
Lemma 4.4 (`\label{lemma:1-norm_rounding}`, lines 623–629: `roundToDyadicGrid`,
`roundToDyadicGrid_sign_mono`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2503_16089

/-! ### 1. Fixpoint Ball Invariance -/

section FixpointBall

/-- The invariant fixpoint ball radius
$r_{\epsilon, \lambda} = (\epsilon - \epsilon \lambda) / (2 + 2\lambda)$. -/
def fixpointBallRadius (eps lam : ℝ) : ℝ := (eps - eps * lam) / (2 + 2 * lam)

lemma fixpointBallRadius_def (eps lam : ℝ) :
    fixpointBallRadius eps lam = (eps - eps * lam) / (2 + 2 * lam) := by rfl

/-- When `0 < eps`, `lam < 1`, and `0 ≤ lam`, `fixpointBallRadius eps lam` is strictly positive. -/
lemma fixpointBallRadius_pos {eps lam : ℝ} (heps : 0 < eps) (hlam1 : lam < 1)
    (hlam0 : 0 ≤ lam) : 0 < fixpointBallRadius eps lam := by
  rw [fixpointBallRadius_def]
  have hnum : 0 < eps - eps * lam := by nlinarith
  have hden : 0 < 2 + 2 * lam := by linarith
  exact div_pos hnum hden

/-- If `x` is not an $\epsilon$-approximate fixpoint of an $\ell_p$-contraction map `f` on
`unitCube d`, then the closed $\ell_p$-ball around `cubeFixedPoint hp hf` of radius
`fixpointBallRadius eps lam` is disjoint from `bisectorHalfspace p x.1 (f x).1`. -/
theorem lpClosedBall_fixedPoint_disjoint_bisectorHalfspace
    {p : ℝ≥0∞} (hp : 1 ≤ p) {lam eps : ℝ} {d : ℕ} {f : unitCube d → unitCube d}
    (hf : IsCubeLpContraction p lam f) {x : unitCube d}
    (hx : ¬ IsCubeLpApproxFixpoint p eps f x) :
    Disjoint
      (lpClosedBall p (cubeFixedPoint hp hf : EuclideanSpace ℝ (Fin d))
        (fixpointBallRadius eps lam))
      (bisectorHalfspace p x.1 (f x).1) := by
  rw [Set.disjoint_left]
  intro z hz_ball hz_bisec
  rw [mem_lpClosedBall_iff] at hz_ball
  rw [mem_bisectorHalfspace_iff] at hz_bisec
  rw [isCubeLpApproxFixpoint_iff, not_le] at hx
  let xStar : unitCube d := cubeFixedPoint hp hf
  have hfix : f xStar = xStar := cubeFixedPoint_spec hp hf
  have hlam0 : 0 ≤ lam := hf.1
  have hlam1 : lam < 1 := hf.2.1
  have h1lam_pos : 0 < 1 + lam := by linarith
  have h1msub_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have hfx_le : lpNorm p (xStar.1 - (f x).1) ≤ lam * lpNorm p (xStar.1 - x.1) := by
    simpa only [hfix] using hf.2.2 xStar x
  have hzx_tri : lpNorm p (xStar.1 - x.1) ≤ lpNorm p (z - x.1) + fixpointBallRadius eps lam := by
    calc lpNorm p (xStar.1 - x.1)
        ≤ lpNorm p (xStar.1 - z) + lpNorm p (z - x.1) :=
          lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub hp xStar.1 z x.1
      _ = lpNorm p (z - xStar.1) + lpNorm p (z - x.1) := by rw [lpNorm_sub_comm p xStar.1 z]
      _ ≤ fixpointBallRadius eps lam + lpNorm p (z - x.1) := add_le_add hz_ball le_rfl
      _ = lpNorm p (z - x.1) + fixpointBallRadius eps lam := add_comm _ _
  have hzfx_le : lpNorm p (z - (f x).1) ≤
      lam * lpNorm p (z - x.1) + (1 + lam) * fixpointBallRadius eps lam := by
    calc lpNorm p (z - (f x).1)
        ≤ lpNorm p (z - xStar.1) + lpNorm p (xStar.1 - (f x).1) :=
          lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub hp z xStar.1 (f x).1
      _ ≤ fixpointBallRadius eps lam + lam * lpNorm p (xStar.1 - x.1) :=
          add_le_add hz_ball hfx_le
      _ ≤ fixpointBallRadius eps lam +
            lam * (lpNorm p (z - x.1) + fixpointBallRadius eps lam) := by
          gcongr
      _ = lam * lpNorm p (z - x.1) + (1 + lam) * fixpointBallRadius eps lam := by ring
  have heps_lt_mul : eps < (1 + lam) * lpNorm p (xStar.1 - x.1) := by
    calc eps < lpNorm p (x.1 - (f x).1) := hx
      _ ≤ lpNorm p (x.1 - xStar.1) + lpNorm p (xStar.1 - (f x).1) :=
          lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub hp x.1 xStar.1 (f x).1
      _ ≤ lpNorm p (xStar.1 - x.1) + lam * lpNorm p (xStar.1 - x.1) := by
          rw [lpNorm_sub_comm p x.1 xStar.1]
          exact add_le_add le_rfl hfx_le
      _ = (1 + lam) * lpNorm p (xStar.1 - x.1) := by ring
  have hzx_gt : eps / (1 + lam) - fixpointBallRadius eps lam < lpNorm p (z - x.1) := by
    have hlt : eps / (1 + lam) < lpNorm p (xStar.1 - x.1) :=
      (div_lt_iff₀' h1lam_pos).mpr heps_lt_mul
    linarith
  have hzfx_lt : lpNorm p (z - (f x).1) < lpNorm p (z - x.1) := by
    have hmul_lt :
        (1 - lam) * (eps / (1 + lam) - fixpointBallRadius eps lam) <
          (1 - lam) * lpNorm p (z - x.1) :=
      mul_lt_mul_of_pos_left hzx_gt h1msub_pos
    have hid :
        (1 + lam) * fixpointBallRadius eps lam -
            (1 - lam) * (eps / (1 + lam) - fixpointBallRadius eps lam) = 0 := by
      rw [fixpointBallRadius_def]
      field_simp [h1lam_pos.ne']
      ring
    linarith
  rw [lpNorm_sub_comm p z (f x).1, lpNorm_sub_comm p z x.1] at hzfx_lt
  exact not_le_of_gt hzfx_lt hz_bisec

/-- Grid-map version of `lpClosedBall_fixedPoint_disjoint_bisectorHalfspace`: if `x` is not an
$\epsilon$-approximate fixpoint of a grid map `f : dyadicGrid d b → unitCube d` extended by
an $\ell_p$-contraction `f'`, then the closed $\ell_p$-ball around `cubeFixedPoint hp hf'` of
radius `fixpointBallRadius eps lam` is disjoint from `bisectorHalfspace p x.1 (f x).1`. -/
theorem dyadicGrid_inter_lpClosedBall_disjoint_bisectorHalfspace
    {p : ℝ≥0∞} (hp : 1 ≤ p) {lam eps : ℝ} {d b : ℕ} {f : dyadicGrid d b → unitCube d}
    {f' : unitCube d → unitCube d} (hf' : IsCubeLpContraction p lam f')
    (hagree : ∀ g : dyadicGrid d b, f g = f' ⟨g.1, dyadicGrid_subset_unitCube d b g.2⟩)
    {x : dyadicGrid d b} (hx : ¬ IsGridLpApproxFixpoint p eps f x) :
    Disjoint (lpClosedBall p (cubeFixedPoint hp hf').1 (fixpointBallRadius eps lam))
      (bisectorHalfspace p x.1 (f x).1) := by
  let xCube : unitCube d := ⟨x.1, dyadicGrid_subset_unitCube d b x.2⟩
  have hxCube : ¬ IsCubeLpApproxFixpoint p eps f' xCube := by
    intro happrox
    apply hx
    have h1 : lpNorm p (xCube.1 - (f' xCube).1) ≤ eps := isCubeLpApproxFixpoint_iff.mp happrox
    rw [isGridLpApproxFixpoint_iff, hagree x]
    change lpNorm p (xCube.1 - (f' xCube).1) ≤ eps
    exact h1
  have hdisj := lpClosedBall_fixedPoint_disjoint_bisectorHalfspace hp hf' hxCube
  rw [hagree x]
  change Disjoint
    (lpClosedBall p (cubeFixedPoint hp hf' : EuclideanSpace ℝ (Fin d))
      (fixpointBallRadius eps lam))
    (bisectorHalfspace p xCube.1 (f' xCube).1)
  exact hdisj

end FixpointBall

/-! ### 2. Volume Bounds for $\ell_p$-Balls -/

section BallVolumes

/-- For `1 ≤ p`, the closed $\ell_1$-ball is contained in the closed $\ell_p$-ball of the same
center and radius. -/
lemma lpClosedBall_one_subset_lpClosedBall {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : lpClosedBall 1 x r ⊆ lpClosedBall p x r :=
  fun _ hy ↦
    mem_lpClosedBall_iff.mpr ((lpNorm_le_lpNorm_one hp _).trans (mem_lpClosedBall_iff.mp hy))

/-- The Lebesgue volume of a closed $\ell_1$-ball of radius `r ≥ 0` in `ℝ^d` is
`2 ^ d / d! * r ^ d`. -/
theorem volume_lpClosedBall_one_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume (lpClosedBall 1 x r) =
      ENNReal.ofReal ((2 : ℝ) ^ d / (d.factorial : ℝ) * r ^ d) := by
  have htrans : lpClosedBall 1 x r =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ y + (-x)) ⁻¹' lpClosedBall 1 0 r := by
    ext y
    simp only [Set.mem_preimage, mem_lpClosedBall_iff, sub_zero]
    rw [sub_eq_add_neg]
  rw [htrans, MeasureTheory.measure_preimage_add_right]
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume (volume : Measure (Fin d → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hball : lpClosedBall 1 (0 : EuclideanSpace ℝ (Fin d)) r =
      e ⁻¹' (r • TauCeti.l1Ball (Fin d)) := by
    ext y
    simp only [Set.mem_preimage, mem_lpClosedBall_iff, sub_zero, lpNorm_one_eq_sum_abs]
    rcases hr.eq_or_lt with rfl | hr_pos
    · have he_zero : e 0 = 0 := by ext i; rfl
      constructor
      · intro hy
        have hy_norm : lpNorm 1 y = 0 := by
          refine le_antisymm ?_ (lpNorm_nonneg 1 y)
          rw [lpNorm_one_eq_sum_abs]
          exact hy
        have hzero : y = 0 := (lpNorm_eq_zero_iff (le_rfl : (1 : ℝ≥0∞) ≤ 1)).mp hy_norm
        subst hzero
        exact ⟨0, (TauCeti.mem_l1Ball (Fin d) 0).mpr (by simp), by simp [he_zero]⟩
      · rintro ⟨z, _, hzy⟩
        have he0 : e y = 0 := by simpa using hzy.symm
        have hy0 : y = 0 := e.injective (he0.trans he_zero.symm)
        subst hy0
        simp
    · constructor
      · intro hy
        refine ⟨r⁻¹ • e y, ?_, ?_⟩
        · rw [TauCeti.mem_l1Ball]
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr_pos,
            ← Finset.mul_sum]
          rw [inv_mul_le_one₀ hr_pos]
          simpa [e] using hy
        · simp [smul_smul, hr_pos.ne']
      · rintro ⟨z, hz, hzy⟩
        rw [TauCeti.mem_l1Ball] at hz
        have heq : ∀ i, (e y) i = r * z i := fun i ↦ by
          have hfi := congrFun hzy i
          simpa [Pi.smul_apply, smul_eq_mul] using hfi.symm
        calc ∑ i : Fin d, |y.ofLp i|
            = ∑ i : Fin d, |r * z i| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simpa [e] using congrArg abs (heq i)
          _ = r * ∑ i : Fin d, |z i| := by
              simp_rw [abs_mul, abs_of_pos hr_pos, Finset.mul_sum]
          _ ≤ r * 1 := by gcongr
          _ = r := mul_one r
  have hm : MeasurableSet (r • TauCeti.l1Ball (Fin d)) :=
    ((TauCeti.isClosed_l1Ball (Fin d)).smul₀ r).measurableSet
  rw [hball, hmp.measure_preimage hm.nullMeasurableSet,
    Measure.addHaar_smul_of_nonneg volume hr, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, TauCeti.volume_l1Ball, Fintype.card_fin,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Real-valued Lebesgue volume of a closed $\ell_1$-ball of radius `r ≥ 0` in `ℝ^d`. -/
theorem volume_real_lpClosedBall_one_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    MeasureTheory.volume.real (lpClosedBall 1 x r) = (2 : ℝ) ^ d / (d.factorial : ℝ) * r ^ d := by
  rw [MeasureTheory.measureReal_def, volume_lpClosedBall_one_eq x hr,
    ENNReal.toReal_ofReal (by positivity)]

/-- Every closed $\ell_p$-ball (`1 ≤ p`) has finite Lebesgue volume. -/
theorem volume_lpClosedBall_lt_top {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : MeasureTheory.volume (lpClosedBall p x r) < ⊤ :=
  (isCompact_lpClosedBall hp x r).measure_lt_top

/-- Volume lower bound for any closed $\ell_p$-ball (`1 ≤ p`) of radius `r ≥ 0` in `ℝ^d`. -/
theorem volume_lpClosedBall_ge {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal ((2 : ℝ) ^ d / (d.factorial : ℝ) * r ^ d) ≤
      MeasureTheory.volume (lpClosedBall p x r) := by
  rw [← volume_lpClosedBall_one_eq x hr]
  exact measure_mono (lpClosedBall_one_subset_lpClosedBall hp x r)

/-- Real-valued volume lower bound for any closed $\ell_p$-ball (`1 ≤ p`) of radius `r ≥ 0`. -/
theorem volume_real_lpClosedBall_ge {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (2 : ℝ) ^ d / (d.factorial : ℝ) * r ^ d ≤ MeasureTheory.volume.real (lpClosedBall p x r) := by
  rw [← volume_real_lpClosedBall_one_eq x hr, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def]
  exact ENNReal.toReal_mono (volume_lpClosedBall_lt_top hp x r).ne
    (measure_mono (lpClosedBall_one_subset_lpClosedBall hp x r))

end BallVolumes

/-! ### 3. $\ell_p$ vs $\ell_\infty$ Bound and Reduction from $p = \infty$ -/

section TopReduction

/-- For `1 ≤ p` and `p ≠ ⊤`, `lpNorm p x ≤ d ^ (1 / p.toReal) * lpNorm ⊤ x`. -/
theorem lpNorm_le_rpow_mul_lpNorm_top {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p x ≤ (d : ℝ) ^ (1 / p.toReal) * lpNorm ⊤ x := by
  rcases Nat.eq_zero_or_pos d with rfl | _
  · have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    simp [lpNorm_zero]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hsum : ∑ i : Fin d, |x.ofLp i| ^ p.toReal ≤ (d : ℝ) * (lpNorm ⊤ x) ^ p.toReal := by
    calc ∑ i : Fin d, |x.ofLp i| ^ p.toReal
        ≤ ∑ _i : Fin d, (lpNorm ⊤ x) ^ p.toReal := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Real.rpow_le_rpow (abs_nonneg _) (abs_ofLp_le_lpNorm_top x i) hp_pos.le
      _ = (d : ℝ) * (lpNorm ⊤ x) ^ p.toReal := by simp
  rw [lpNorm_eq_sum_rpow hp hp_top x]
  calc (∑ i : Fin d, |x.ofLp i| ^ p.toReal) ^ (1 / p.toReal)
      ≤ ((d : ℝ) * (lpNorm ⊤ x) ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum (by positivity)
    _ = (d : ℝ) ^ (1 / p.toReal) * ((lpNorm ⊤ x) ^ p.toReal) ^ (1 / p.toReal) :=
        Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg (lpNorm_nonneg ⊤ x) p.toReal)
    _ = (d : ℝ) ^ (1 / p.toReal) * lpNorm ⊤ x := by
        rw [← Real.rpow_mul (lpNorm_nonneg ⊤ x), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Any $\ell_\infty$-contraction map on `unitCube d` with contraction factor `lam` is an
$\ell_p$-contraction map with contraction factor `(1 + lam) / 2` for some finite `p` (`1 ≤ p`,
`p ≠ ⊤`). -/
theorem exists_finite_lp_contraction_of_top {d : ℕ} {lam : ℝ} {f : unitCube d → unitCube d}
    (hf : IsCubeLpContraction ⊤ lam f) :
    ∃ p : ℝ≥0∞, 1 ≤ p ∧ p ≠ ⊤ ∧ IsCubeLpContraction p ((1 + lam) / 2) f := by
  have hlam0 : 0 ≤ lam := hf.1
  have hlam1 : lam < 1 := hf.2.1
  have hhalf0 : 0 ≤ (1 + lam) / 2 := by linarith
  have hhalf1 : (1 + lam) / 2 < 1 := by linarith
  have hle_half : lam ≤ (1 + lam) / 2 := by linarith
  rcases le_or_gt d 1 with hd1 | hd2
  · refine ⟨1, le_rfl, ENNReal.one_ne_top, hhalf0, hhalf1, fun x y ↦ ?_⟩
    have hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin d), lpNorm 1 z = lpNorm ⊤ z := fun z ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with rfl | rfl
      · have hz0 : z = 0 := Subsingleton.elim z 0
        subst hz0
        simp [lpNorm_zero]
      · rw [lpNorm_one_eq_sum_abs, lpNorm_top_eq_sup' Nat.one_pos]
        simp
    rw [hnorm_eq, hnorm_eq]
    calc lpNorm ⊤ ((f x).1 - (f y).1)
        ≤ lam * lpNorm ⊤ (x.1 - y.1) := hf.2.2 x y
      _ ≤ ((1 + lam) / 2) * lpNorm ⊤ (x.1 - y.1) := by
          gcongr; exact lpNorm_nonneg ⊤ _
  · rcases hlam0.eq_or_lt with rfl | hlam_pos
    · refine ⟨1, le_rfl, ENNReal.one_ne_top, hhalf0, hhalf1, fun x y ↦ ?_⟩
      have h0 : lpNorm ⊤ ((f x).1 - (f y).1) = 0 :=
        le_antisymm (by simpa using hf.2.2 x y) (lpNorm_nonneg ⊤ _)
      have hfx_eq : (f x).1 = (f y).1 :=
        sub_eq_zero.mp ((lpNorm_eq_zero_iff le_top).mp h0)
      rw [hfx_eq, sub_self, lpNorm_zero]
      exact mul_nonneg hhalf0 (lpNorm_nonneg 1 _)
    · let c : ℝ := (1 + lam) / (2 * lam)
      have hc_gt1 : 1 < c := (one_lt_div (by positivity)).mpr (by linarith)
      have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast hd2
      have hlogd_pos : 0 < Real.log d := Real.log_pos hd_gt1
      have hlogc_pos : 0 < Real.log c := Real.log_pos hc_gt1
      let pReal : ℝ := max 1 (Real.log d / Real.log c)
      have hpReal_ge1 : 1 ≤ pReal := le_max_left _ _
      have hpReal_pos : 0 < pReal := lt_of_lt_of_le zero_lt_one hpReal_ge1
      let p : ℝ≥0∞ := ENNReal.ofReal pReal
      have hp : 1 ≤ p := ENNReal.one_le_ofReal.mpr hpReal_ge1
      have hp_top : p ≠ ⊤ := ENNReal.ofReal_ne_top
      have hp_toReal : p.toReal = pReal := ENNReal.toReal_ofReal hpReal_pos.le
      have hrpow_le : (d : ℝ) ^ (1 / p.toReal) ≤ c := by
        rw [hp_toReal, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < d),
          ← Real.exp_log (lt_trans zero_lt_one hc_gt1)]
        apply Real.exp_le_exp.mpr
        have hp_ge : Real.log d / Real.log c ≤ pReal := le_max_right _ _
        calc Real.log d * (1 / pReal)
            = Real.log d / pReal := mul_one_div _ _
          _ ≤ Real.log d / (Real.log d / Real.log c) :=
              div_le_div_of_nonneg_left hlogd_pos.le (div_pos hlogd_pos hlogc_pos) hp_ge
          _ = Real.log c := by field_simp [hlogd_pos.ne', hlogc_pos.ne']
      have hfactor : (d : ℝ) ^ (1 / p.toReal) * lam ≤ (1 + lam) / 2 := by
        calc (d : ℝ) ^ (1 / p.toReal) * lam
            ≤ c * lam := mul_le_mul_of_nonneg_right hrpow_le hlam_pos.le
          _ = (1 + lam) / 2 := by dsimp only [c]; field_simp [hlam_pos.ne']
      refine ⟨p, hp, hp_top, hhalf0, hhalf1, fun x y ↦ ?_⟩
      calc lpNorm p ((f x).1 - (f y).1)
          ≤ (d : ℝ) ^ (1 / p.toReal) * lpNorm ⊤ ((f x).1 - (f y).1) :=
            lpNorm_le_rpow_mul_lpNorm_top hp hp_top _
        _ ≤ (d : ℝ) ^ (1 / p.toReal) * (lam * lpNorm ⊤ (x.1 - y.1)) := by
            gcongr; exact hf.2.2 x y
        _ = ((d : ℝ) ^ (1 / p.toReal) * lam) * lpNorm ⊤ (x.1 - y.1) := by ring
        _ ≤ ((1 + lam) / 2) * lpNorm ⊤ (x.1 - y.1) := by
            gcongr; exact lpNorm_nonneg ⊤ _
        _ ≤ ((1 + lam) / 2) * lpNorm p (x.1 - y.1) := by
            gcongr; exact lpNorm_top_le_lpNorm hp _

/-- Any $\epsilon$-approximate fixpoint in the $\ell_p$-norm (`1 ≤ p`) is also an
$\epsilon$-approximate fixpoint in the $\ell_\infty$-norm. -/
lemma isCubeLpApproxFixpoint_top_of_le {p : ℝ≥0∞} (hp : 1 ≤ p) {eps : ℝ} {d : ℕ}
    {f : unitCube d → unitCube d} {x : unitCube d}
    (hx : IsCubeLpApproxFixpoint p eps f x) :
    IsCubeLpApproxFixpoint ⊤ eps f x := by
  rw [isCubeLpApproxFixpoint_iff] at hx ⊢
  exact (lpNorm_top_le_lpNorm hp _).trans hx

end TopReduction

/-! ### 4. Grid Ball Nonemptiness, Subgrid Embedding, and $\ell_1$ Rounding -/

section GridAndRounding

/-- Monotonicity of the dyadic grid in precision `b`: coarser grids embed into finer grids. -/
lemma dyadicGrid_mono (d : ℕ) {b₀ b : ℕ} (hb : b₀ ≤ b) : dyadicGrid d b₀ ⊆ dyadicGrid d b := by
  intro x hx
  rw [mem_dyadicGrid_iff] at hx ⊢
  intro i
  obtain ⟨k, hk_le, hk_eq⟩ := hx i
  refine ⟨k * 2 ^ (b - b₀), ?_, ?_⟩
  · calc k * 2 ^ (b - b₀) ≤ 2 ^ b₀ * 2 ^ (b - b₀) := Nat.mul_le_mul_right _ hk_le
      _ = 2 ^ (b₀ + (b - b₀)) := (Nat.pow_add 2 b₀ (b - b₀)).symm
      _ = 2 ^ b := by rw [Nat.add_sub_of_le hb]
  · rw [hk_eq]
    have hpow : (2 : ℝ) ^ b = (2 : ℝ) ^ b₀ * (2 : ℝ) ^ (b - b₀) := by
      rw [← pow_add, Nat.add_sub_of_le hb]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (b - b₀) := by positivity
    push_cast
    rw [hpow]
    field_simp [h2pos.ne']

/-- If `0 < d`, `y ∈ unitCube d`, and the grid mesh satisfies `1 / (2 * 2 ^ b) ≤ r / d`, then
`dyadicGrid d b ∩ lpClosedBall p y r` is nonempty for all `1 ≤ p`. -/
lemma exists_mem_dyadicGrid_inter_lpClosedBall {p : ℝ≥0∞} (hp : 1 ≤ p) {d b : ℕ} (hd : 0 < d)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ unitCube d) {r : ℝ}
    (hstep : 1 / (2 * (2 ^ b : ℝ)) ≤ r / d) :
    (dyadicGrid d b ∩ lpClosedBall p y r).Nonempty := by
  obtain ⟨g, hg_mem, hg_dist⟩ := exists_mem_dyadicGrid_lpNorm_top_sub_le (b := b) hy
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨g, hg_mem, mem_lpClosedBall_iff.mpr ?_⟩
  calc lpNorm p (g - y)
      ≤ (d : ℝ) * lpNorm ⊤ (g - y) := lpNorm_le_card_mul_lpNorm_top hp (g - y)
    _ ≤ (d : ℝ) * (1 / (2 * (2 ^ b : ℝ))) := by gcongr
    _ ≤ (d : ℝ) * (r / d) := by gcongr
    _ = r := mul_div_cancel₀ r hd_pos.ne'

/-- When $b \ge \log_2\bigl(\frac{2d}{\epsilon} \cdot \frac{1 + \lambda}{1 - \lambda}\bigr)$,
the intersection of `dyadicGrid d b` with the closed $\ell_p$-ball around any `y ∈ unitCube d` of
radius `fixpointBallRadius eps lam` is nonempty. -/
theorem exists_mem_dyadicGrid_inter_lpClosedBall_fixpointBallRadius
    {p : ℝ≥0∞} (hp : 1 ≤ p) {d b : ℕ} (hd : 0 < d) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ unitCube d) {eps lam : ℝ} (heps : 0 < eps) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hb : Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam))) ≤ (b : ℝ)) :
    (dyadicGrid d b ∩ lpClosedBall p y (fixpointBallRadius eps lam)).Nonempty := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1lam_pos : 0 < 1 + lam := by linarith
  have h1msub_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have harg_pos : 0 < (2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam)) := by positivity
  have hpow : (2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam)) ≤ (2 ^ b : ℝ) := by
    simpa [Real.rpow_natCast] using
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) harg_pos).mp hb
  have hstep : 1 / (2 * (2 ^ b : ℝ)) ≤ fixpointBallRadius eps lam / d := by
    rw [fixpointBallRadius_def]
    have h2b_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
    have hmul : 2 * (d : ℝ) * (1 + lam) ≤ eps * (1 - lam) * (2 ^ b : ℝ) := by
      have h1 := (div_le_iff₀ (mul_pos heps h1msub_pos)).mp (by
        simpa only [div_mul_div_comm] using hpow)
      linarith
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact exists_mem_dyadicGrid_inter_lpClosedBall hp hd hy hstep

/-- Round a point `y : EuclideanSpace ℝ (Fin d)` coordinatewise to the nearest grid point in
`dyadicGrid d b`, clamped to `[0, 1]^d`. -/
def roundToDyadicGrid (d b : ℕ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    ((min (2 ^ b) (Nat.floor ((2 ^ b : ℝ) * y.ofLp i + 1 / 2)) : ℕ) : ℝ) / (2 ^ b : ℝ)

lemma roundToDyadicGrid_def (d b : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    roundToDyadicGrid d b y = WithLp.toLp 2 fun i ↦
      ((min (2 ^ b) (Nat.floor ((2 ^ b : ℝ) * y.ofLp i + 1 / 2)) : ℕ) : ℝ) / (2 ^ b : ℝ) := by rfl

lemma roundToDyadicGrid_ofLp (d b : ℕ) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (roundToDyadicGrid d b y).ofLp i =
      ((min (2 ^ b) (Nat.floor ((2 ^ b : ℝ) * y.ofLp i + 1 / 2)) : ℕ) : ℝ) / (2 ^ b : ℝ) := by rfl

/-- Every rounded point `roundToDyadicGrid d b y` belongs to `dyadicGrid d b`. -/
lemma roundToDyadicGrid_mem (d b : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    roundToDyadicGrid d b y ∈ dyadicGrid d b :=
  mem_dyadicGrid_iff.mpr fun i ↦
    ⟨min (2 ^ b) (Nat.floor ((2 ^ b : ℝ) * y.ofLp i + 1 / 2)), min_le_left _ _,
      roundToDyadicGrid_ofLp d b y i⟩

/-- Every rounded point `roundToDyadicGrid d b y` belongs to `unitCube d`. -/
lemma roundToDyadicGrid_mem_unitCube (d b : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    roundToDyadicGrid d b y ∈ unitCube d :=
  dyadicGrid_subset_unitCube d b (roundToDyadicGrid_mem d b y)

private lemma roundToDyadicGrid_floor_le {d b : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ unitCube d) (i : Fin d) :
    Nat.floor ((2 ^ b : ℝ) * y.ofLp i + 1 / 2) ≤ 2 ^ b := by
  have hyi := mem_unitCube_iff.mp hy i
  have hN_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hnonneg : 0 ≤ (2 ^ b : ℝ) * y.ofLp i + 1 / 2 := by nlinarith [hyi.1]
  have hlt : (2 ^ b : ℝ) * y.ofLp i + 1 / 2 < ((2 ^ b + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [mul_le_of_le_one_right hN_pos.le hyi.2]
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt hnonneg).mpr hlt)

/-- For `y ∈ unitCube d`, `roundToDyadicGrid d b y` lies within $\ell_\infty$-distance
`1 / (2 * 2 ^ b)` of `y`. -/
lemma lpNorm_top_roundToDyadicGrid_sub_le {d b : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ unitCube d) :
    lpNorm ⊤ (roundToDyadicGrid d b y - y) ≤ 1 / (2 * (2 ^ b : ℝ)) := by
  refine (lpNorm_top_le_iff (by positivity) (roundToDyadicGrid d b y - y)).mpr fun i ↦ ?_
  have hyi := mem_unitCube_iff.mp hy i
  have hN_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hnonneg : 0 ≤ (2 ^ b : ℝ) * y.ofLp i + 1 / 2 := by nlinarith [hyi.1]
  let k : ℕ := Nat.floor ((2 ^ b : ℝ) * y.ofLp i + 1 / 2)
  have hk_le : k ≤ 2 ^ b := roundToDyadicGrid_floor_le hy i
  have hfl_le : (k : ℝ) ≤ (2 ^ b : ℝ) * y.ofLp i + 1 / 2 := Nat.floor_le hnonneg
  have hfl_gt : (2 ^ b : ℝ) * y.ofLp i + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiff : |(k : ℝ) - (2 ^ b : ℝ) * y.ofLp i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcoord :
      (roundToDyadicGrid d b y - y).ofLp i =
        ((k : ℝ) - (2 ^ b : ℝ) * y.ofLp i) / (2 ^ b : ℝ) := by
    rw [PiLp.sub_apply, roundToDyadicGrid_ofLp, min_eq_right hk_le]
    field_simp [hN_pos.ne']
  rw [hcoord, abs_div, abs_of_pos hN_pos]
  calc |(k : ℝ) - (2 ^ b : ℝ) * y.ofLp i| / (2 ^ b : ℝ)
      ≤ (1 / 2) / (2 ^ b : ℝ) := by gcongr
    _ = 1 / (2 * (2 ^ b : ℝ)) := by ring

/-- Coordinatewise sign monotonicity for `roundToDyadicGrid`: for `y ∈ unitCube d` and
`z ∈ dyadicGrid d b`, strict coordinate signs from `roundToDyadicGrid d b y` to `z` imply the
same strict signs from `y` to `z`. -/
theorem roundToDyadicGrid_sign_mono {d b : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ unitCube d) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ dyadicGrid d b) (i : Fin d) :
    (0 < z.ofLp i - (roundToDyadicGrid d b y).ofLp i → 0 < z.ofLp i - y.ofLp i) ∧
      (z.ofLp i - (roundToDyadicGrid d b y).ofLp i < 0 → z.ofLp i - y.ofLp i < 0) := by
  have hyi := mem_unitCube_iff.mp hy i
  have hN_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hnonneg : 0 ≤ (2 ^ b : ℝ) * y.ofLp i + 1 / 2 := by nlinarith [hyi.1]
  obtain ⟨m, _, hm_eq⟩ := mem_dyadicGrid_iff.mp hz i
  let k : ℕ := Nat.floor ((2 ^ b : ℝ) * y.ofLp i + 1 / 2)
  have hk_le : k ≤ 2 ^ b := roundToDyadicGrid_floor_le hy i
  have hround_eq : (roundToDyadicGrid d b y).ofLp i = (k : ℝ) / (2 ^ b : ℝ) := by
    rw [roundToDyadicGrid_ofLp, min_eq_right hk_le]
  rw [hm_eq, hround_eq]
  constructor
  · intro hpos
    have hlt_real : (k : ℝ) / (2 ^ b : ℝ) < (m : ℝ) / (2 ^ b : ℝ) := sub_pos.mp hpos
    have hlt_nat : k < m := by exact_mod_cast (div_lt_div_iff_of_pos_right hN_pos).mp hlt_real
    have hsucc_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt_nat
    have hfl_gt : (2 ^ b : ℝ) * y.ofLp i + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hNy_lt : (2 ^ b : ℝ) * y.ofLp i < (m : ℝ) := by linarith
    exact sub_pos.mpr ((lt_div_iff₀' hN_pos).mpr hNy_lt)
  · intro hneg
    have hlt_real : (m : ℝ) / (2 ^ b : ℝ) < (k : ℝ) / (2 ^ b : ℝ) := sub_neg.mp hneg
    have hlt_nat : m < k := by exact_mod_cast (div_lt_div_iff_of_pos_right hN_pos).mp hlt_real
    have hsucc_le : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt_nat
    have hfl_le : (k : ℝ) ≤ (2 ^ b : ℝ) * y.ofLp i + 1 / 2 := Nat.floor_le hnonneg
    have hm_lt : (m : ℝ) < (2 ^ b : ℝ) * y.ofLp i := by linarith
    exact sub_neg.mpr ((div_lt_iff₀' hN_pos).mpr hm_lt)

end GridAndRounding

/-! ### 5. Iterative Contraction Regime -/

section Iteration

private lemma contraction_pow_le_inv_four_sq {d : ℕ} (hd : 0 < d) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_bd : 1 / (1 - lam) ≤ (d : ℝ)) (hlam1 : lam < 1) :
    lam ^ (2 * d * (Nat.log 2 d + 2)) ≤ 1 / (4 * (d : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1msub_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1_le_d : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_inv_le : 1 / (d : ℝ) ≤ 1 - lam :=
    (div_le_iff₀ hd_pos).mpr (by simpa [mul_comm] using (div_le_iff₀ h1msub_pos).mp hlam_bd)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
  · have hd_eq1 : d = 1 := hd1.symm
    subst hd_eq1
    have hlam_eq0 : lam = 0 := by linarith
    rw [hlam_eq0, zero_pow (by positivity)]
    norm_num
  · have hd2_nat : 2 ≤ d := hd2
    have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2_nat
      linarith
    have hlam_le_ratio : lam ≤ ((d : ℝ) - 1) / d := by
      have : ((d : ℝ) - 1) / d = 1 - 1 / (d : ℝ) := by field_simp [hd_pos.ne']
      linarith
    have hratio_pow_lt : (((d : ℝ) - 1) / d) ^ d ≤ 1 / 2 := by
      let u : ℝ := 1 / ((d : ℝ) - 1)
      have hu_ge : -2 ≤ u := le_trans (by norm_num) (by positivity : 0 ≤ u)
      have hbern : 1 + (d : ℝ) * u ≤ (1 + u) ^ d := one_add_mul_le_pow hu_ge d
      have h1u : 1 + u = (d : ℝ) / ((d : ℝ) - 1) := by
        dsimp only [u]; field_simp [hdm1_pos.ne']; ring
      have hdu : 1 < (d : ℝ) * u := by
        dsimp only [u]
        rw [mul_one_div, one_lt_div hdm1_pos]
        linarith
      have hpow_gt2 : 2 < ((d : ℝ) / ((d : ℝ) - 1)) ^ d := by
        rw [← h1u]
        linarith
      have hinv : (((d : ℝ) - 1) / d) ^ d = (((d : ℝ) / ((d : ℝ) - 1)) ^ d)⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [hinv]
      exact le_of_lt ((inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by linarith))
    have hlam_d : lam ^ d ≤ 1 / 2 :=
      (pow_le_pow_left₀ hlam0 hlam_le_ratio d).trans hratio_pow_lt
    let k : ℕ := Nat.log 2 d + 2
    have hlog_lt : d < 2 ^ (Nat.log 2 d + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
    have h2d_le : 2 * (d : ℝ) ≤ (2 ^ k : ℝ) := by
      have hnat : 2 * d ≤ 2 ^ k := by
        calc 2 * d ≤ 2 * 2 ^ (Nat.log 2 d + 1) := Nat.mul_le_mul_left 2 hlog_lt.le
          _ = 2 ^ k := by simp [k, pow_succ']
      exact_mod_cast hnat
    have h4d2_le : 4 * (d : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (2 * k)) := by
      calc 4 * (d : ℝ) ^ 2 = (2 * (d : ℝ)) ^ 2 := by ring
        _ ≤ ((2 ^ k : ℝ)) ^ 2 := by gcongr
        _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
    calc lam ^ (2 * d * k) = (lam ^ d) ^ (2 * k) := by
          rw [show 2 * d * k = d * (2 * k) by ring, pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ (2 * k) := pow_le_pow_left₀ (pow_nonneg hlam0 d) hlam_d (2 * k)
      _ = 1 / ((2 : ℝ) ^ (2 * k)) := by rw [one_div, inv_pow, one_div]
      _ ≤ 1 / (4 * (d : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) h4d2_le

/-- Picard iteration on `unitCube d`: `iterContraction f x₀ n = f^[n] x₀`. -/
def iterContraction {d : ℕ} (f : unitCube d → unitCube d) (x₀ : unitCube d) (n : ℕ) :
    unitCube d :=
  f^[n] x₀

lemma iterContraction_def {d : ℕ} (f : unitCube d → unitCube d) (x₀ : unitCube d) (n : ℕ) :
    iterContraction f x₀ n = f^[n] x₀ := by rfl

@[simp, grind =] lemma iterContraction_zero {d : ℕ} (f : unitCube d → unitCube d)
    (x₀ : unitCube d) : iterContraction f x₀ 0 = x₀ := by rfl

@[simp, grind =] lemma iterContraction_succ {d : ℕ} (f : unitCube d → unitCube d)
    (x₀ : unitCube d) (n : ℕ) :
    iterContraction f x₀ (n + 1) = f (iterContraction f x₀ n) :=
  Function.iterate_succ_apply' f n x₀

/-- The residual error of continuous Picard iteration decays geometrically:
`‖iterContraction f x₀ n - f (iterContraction f x₀ n)‖_p ≤ lam ^ n * d`. -/
theorem lpNorm_sub_iterContraction_le {p : ℝ≥0∞} (hp : 1 ≤ p) {lam : ℝ} {d : ℕ}
    {f : unitCube d → unitCube d} (hf : IsCubeLpContraction p lam f) (x₀ : unitCube d)
    (n : ℕ) :
    lpNorm p
        ((iterContraction f x₀ n : EuclideanSpace ℝ (Fin d)) -
          (f (iterContraction f x₀ n) : EuclideanSpace ℝ (Fin d))) ≤
      lam ^ n * d := by
  induction n with
  | zero =>
    rw [iterContraction_zero, pow_zero, one_mul]
    exact lpNorm_sub_le_of_mem_unitCube hp x₀.2 (f x₀).2
  | succ n ih =>
    rw [iterContraction_succ, pow_succ', mul_assoc]
    calc lpNorm p ((f (iterContraction f x₀ n)).1 - (f (f (iterContraction f x₀ n))).1)
        ≤ lam * lpNorm p ((iterContraction f x₀ n).1 - (f (iterContraction f x₀ n)).1) :=
          hf.2.2 _ _
      _ ≤ lam * (lam ^ n * d) := mul_le_mul_of_nonneg_left ih hf.1

/-- Distance from continuous Picard iterates to `cubeFixedPoint hp hf`:
`‖iterContraction f x₀ n - cubeFixedPoint hp hf‖_p ≤ lam ^ n * d`. -/
theorem lpNorm_iterContraction_sub_cubeFixedPoint_le {p : ℝ≥0∞} (hp : 1 ≤ p) {lam : ℝ} {d : ℕ}
    {f : unitCube d → unitCube d} (hf : IsCubeLpContraction p lam f) (x₀ : unitCube d)
    (n : ℕ) :
    lpNorm p
        ((iterContraction f x₀ n : EuclideanSpace ℝ (Fin d)) -
          (cubeFixedPoint hp hf : EuclideanSpace ℝ (Fin d))) ≤
      lam ^ n * d := by
  induction n with
  | zero =>
    rw [iterContraction_zero, pow_zero, one_mul]
    exact lpNorm_sub_le_of_mem_unitCube hp x₀.2 (cubeFixedPoint hp hf).2
  | succ n ih =>
    rw [iterContraction_succ, pow_succ', mul_assoc]
    calc lpNorm p ((f (iterContraction f x₀ n)).1 - (cubeFixedPoint hp hf).1)
        = lpNorm p ((f (iterContraction f x₀ n)).1 - (f (cubeFixedPoint hp hf)).1) := by
          rw [cubeFixedPoint_spec hp hf]
      _ ≤ lam * lpNorm p ((iterContraction f x₀ n).1 - (cubeFixedPoint hp hf).1) :=
          hf.2.2 _ _
      _ ≤ lam * (lam ^ n * d) := mul_le_mul_of_nonneg_left ih hf.1

/-- In the regime `max (1 / eps) (1 / (1 - lam)) ≤ d`, continuous Picard iteration finds an
$\epsilon$-approximate fixpoint within `N ≤ 4 * d * (Nat.log 2 d + 2)` steps. -/
theorem exists_iterContraction_isCubeLpApproxFixpoint {p : ℝ≥0∞} (hp : 1 ≤ p) {lam eps : ℝ}
    {d : ℕ} (hd : 0 < d) (heps : 0 < eps) {f : unitCube d → unitCube d}
    (hf : IsCubeLpContraction p lam f)
    (hmax : max (1 / eps) (1 / (1 - lam)) ≤ (d : ℝ)) (x₀ : unitCube d) :
    ∃ N ≤ 4 * d * (Nat.log 2 d + 2),
      IsCubeLpApproxFixpoint p eps f (iterContraction f x₀ N) := by
  let N : ℕ := 2 * d * (Nat.log 2 d + 2)
  have hN_le : N ≤ 4 * d * (Nat.log 2 d + 2) := by
    dsimp only [N]
    nlinarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have heps_bd : 1 / eps ≤ (d : ℝ) := (le_max_left _ _).trans hmax
  have hlam_bd : 1 / (1 - lam) ≤ (d : ℝ) := (le_max_right _ _).trans hmax
  have hinv_d : 1 / (d : ℝ) ≤ eps :=
    (div_le_iff₀ hd_pos).mpr (by simpa [mul_comm] using (div_le_iff₀ heps).mp heps_bd)
  have hpow : lam ^ N ≤ 1 / (4 * (d : ℝ) ^ 2) :=
    contraction_pow_le_inv_four_sq hd hf.1 hlam_bd hf.2.1
  refine ⟨N, hN_le, ?_⟩
  rw [isCubeLpApproxFixpoint_iff]
  calc lpNorm p ((iterContraction f x₀ N).1 - (f (iterContraction f x₀ N)).1)
      ≤ lam ^ N * d := lpNorm_sub_iterContraction_le hp hf x₀ N
    _ ≤ (1 / (4 * (d : ℝ) ^ 2)) * d := by gcongr
    _ = 1 / (4 * (d : ℝ)) := by field_simp [hd_pos.ne']
    _ ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le hd_pos (by linarith)
    _ ≤ eps := hinv_d

/-- Rounded Picard iteration on `dyadicGrid d b`: each step applies `f` and rounds back onto
`dyadicGrid d b` via `roundToDyadicGrid d b`. -/
def iterGridContraction {d b : ℕ} (f : dyadicGrid d b → unitCube d) (x₀ : dyadicGrid d b) :
    ℕ → dyadicGrid d b
  | 0 => x₀
  | n + 1 =>
    ⟨roundToDyadicGrid d b (f (iterGridContraction f x₀ n)).1,
      roundToDyadicGrid_mem d b (f (iterGridContraction f x₀ n)).1⟩

@[simp, grind =] lemma iterGridContraction_zero {d b : ℕ}
    (f : dyadicGrid d b → unitCube d) (x₀ : dyadicGrid d b) :
    iterGridContraction f x₀ 0 = x₀ := by rfl

@[simp, grind =] lemma iterGridContraction_succ {d b : ℕ}
    (f : dyadicGrid d b → unitCube d) (x₀ : dyadicGrid d b) (n : ℕ) :
    iterGridContraction f x₀ (n + 1) =
      ⟨roundToDyadicGrid d b (f (iterGridContraction f x₀ n)).1,
        roundToDyadicGrid_mem d b (f (iterGridContraction f x₀ n)).1⟩ := by rfl

/-- Error recurrence for rounded grid Picard iteration in $\ell_1$:
`‖iterGridContraction f x₀ n - cubeFixedPoint le_rfl hf'‖_1` is at most
`lam ^ n * d + (d / (2 * 2^b)) / (1 - lam)`. -/
theorem lpNorm_one_iterGridContraction_sub_cubeFixedPoint_le
    {lam : ℝ} {d b : ℕ} {f : dyadicGrid d b → unitCube d} {f' : unitCube d → unitCube d}
    (hf' : IsCubeLpContraction 1 lam f')
    (hagree : ∀ g : dyadicGrid d b, f g = f' ⟨g.1, dyadicGrid_subset_unitCube d b g.2⟩)
    (x₀ : dyadicGrid d b) (n : ℕ) :
    lpNorm 1 ((iterGridContraction f x₀ n).1 -
        (cubeFixedPoint (le_rfl : (1 : ℝ≥0∞) ≤ 1) hf').1) ≤
      lam ^ n * d + ((d : ℝ) / (2 * (2 ^ b : ℝ))) / (1 - lam) := by
  let xStar : unitCube d := cubeFixedPoint (le_rfl : (1 : ℝ≥0∞) ≤ 1) hf'
  let delta : ℝ := (d : ℝ) / (2 * (2 ^ b : ℝ))
  have h1msub_pos : 0 < 1 - lam := sub_pos.mpr hf'.2.1
  have hdelta_nonneg : 0 ≤ delta := by positivity
  induction n with
  | zero =>
    rw [iterGridContraction_zero, pow_zero, one_mul]
    have hle := lpNorm_sub_le_of_mem_unitCube (le_rfl : (1 : ℝ≥0∞) ≤ 1)
      (dyadicGrid_subset_unitCube d b x₀.2) xStar.2
    have htail : 0 ≤ delta / (1 - lam) := div_nonneg hdelta_nonneg h1msub_pos.le
    linarith
  | succ n ih =>
    let x_n := iterGridContraction f x₀ n
    let x_n1 := iterGridContraction f x₀ (n + 1)
    have hx_n1_eq : x_n1.1 = roundToDyadicGrid d b (f x_n).1 := rfl
    have hround : lpNorm 1 (x_n1.1 - (f x_n).1) ≤ delta := by
      have htop := lpNorm_top_roundToDyadicGrid_sub_le (b := b) (f x_n).2
      rw [hx_n1_eq]
      calc lpNorm 1 (roundToDyadicGrid d b (f x_n).1 - (f x_n).1)
          ≤ (d : ℝ) * lpNorm ⊤ (roundToDyadicGrid d b (f x_n).1 - (f x_n).1) :=
            lpNorm_le_card_mul_lpNorm_top (le_rfl : (1 : ℝ≥0∞) ≤ 1) _
        _ ≤ (d : ℝ) * (1 / (2 * (2 ^ b : ℝ))) := by gcongr
        _ = delta := by dsimp only [delta]; ring
    have hcontr : lpNorm 1 ((f x_n).1 - xStar.1) ≤ lam * lpNorm 1 (x_n.1 - xStar.1) := by
      rw [hagree x_n]
      have hfix : f' xStar = xStar := cubeFixedPoint_spec (le_rfl : (1 : ℝ≥0∞) ≤ 1) hf'
      calc lpNorm 1 ((f' ⟨x_n.1, dyadicGrid_subset_unitCube d b x_n.2⟩).1 - xStar.1)
          = lpNorm 1 ((f' ⟨x_n.1, dyadicGrid_subset_unitCube d b x_n.2⟩).1 - (f' xStar).1) := by
            rw [hfix]
        _ ≤ lam * lpNorm 1 (x_n.1 - xStar.1) := hf'.2.2 _ xStar
    have hgeom : delta + lam * (delta / (1 - lam)) = delta / (1 - lam) := by
      field_simp [h1msub_pos.ne']
      ring
    calc lpNorm 1 (x_n1.1 - xStar.1)
        ≤ lpNorm 1 (x_n1.1 - (f x_n).1) + lpNorm 1 ((f x_n).1 - xStar.1) :=
          lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (le_rfl : (1 : ℝ≥0∞) ≤ 1) _ _ _
      _ ≤ delta + lam * lpNorm 1 (x_n.1 - xStar.1) := add_le_add hround hcontr
      _ ≤ delta + lam * (lam ^ n * d + delta / (1 - lam)) := by
          gcongr; exact hf'.1
      _ = lam ^ (n + 1) * d + (delta + lam * (delta / (1 - lam))) := by
          rw [pow_succ']; ring
      _ = lam ^ (n + 1) * d + delta / (1 - lam) := by rw [hgeom]

/-- In the regime `max (1 / eps) (1 / (1 - lam)) ≤ d` with grid precision
$b \ge \log_2\bigl(\frac{2d}{\epsilon} \cdot \frac{1 + \lambda}{1 - \lambda}\bigr)$,
rounded grid Picard iteration finds an $\epsilon$-approximate fixpoint of `f` in $\ell_1$ within
`N ≤ 4 * d * (Nat.log 2 d + 2)` steps. -/
theorem exists_iterGridContraction_isGridLpApproxFixpoint
    {lam eps : ℝ} {d b : ℕ} (hd : 0 < d) (heps : 0 < eps) {f : dyadicGrid d b → unitCube d}
    (hf : IsGridLpContraction 1 lam f)
    (hb : Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam))) ≤ (b : ℝ))
    (hmax : max (1 / eps) (1 / (1 - lam)) ≤ (d : ℝ)) (x₀ : dyadicGrid d b) :
    ∃ N ≤ 4 * d * (Nat.log 2 d + 2),
      IsGridLpApproxFixpoint 1 eps f (iterGridContraction f x₀ N) := by
  obtain ⟨f', hf', hagree⟩ := hf
  let N : ℕ := 2 * d * (Nat.log 2 d + 2)
  have hN_le : N ≤ 4 * d * (Nat.log 2 d + 2) := by
    dsimp only [N]
    nlinarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1lam_pos : 0 < 1 + lam := by linarith [hf'.1]
  have h1msub_pos : 0 < 1 - lam := sub_pos.mpr hf'.2.1
  have heps_bd : 1 / eps ≤ (d : ℝ) := (le_max_left _ _).trans hmax
  have hlam_bd : 1 / (1 - lam) ≤ (d : ℝ) := (le_max_right _ _).trans hmax
  have hinv_d : 1 / (d : ℝ) ≤ eps :=
    (div_le_iff₀ hd_pos).mpr (by simpa [mul_comm] using (div_le_iff₀ heps).mp heps_bd)
  have hpow : lam ^ N ≤ 1 / (4 * (d : ℝ) ^ 2) :=
    contraction_pow_le_inv_four_sq hd hf'.1 hlam_bd hf'.2.1
  have harg_pos : 0 < (2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam)) := by
    have hlam0 := hf'.1
    positivity
  have h2b_ge : (2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam)) ≤ (2 ^ b : ℝ) := by
    simpa [Real.rpow_natCast] using
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) harg_pos).mp hb
  have hgrid_err : ((d : ℝ) / (2 * (2 ^ b : ℝ))) / (1 - lam) ≤ eps / (4 * (1 + lam)) := by
    have h2b_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
    have hmul : 2 * (d : ℝ) * (1 + lam) ≤ eps * (1 - lam) * (2 ^ b : ℝ) := by
      have h1 := (div_le_iff₀ (mul_pos heps h1msub_pos)).mp (by
        simpa only [div_mul_div_comm] using h2b_ge)
      linarith
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let xStar : unitCube d := cubeFixedPoint (le_rfl : (1 : ℝ≥0∞) ≤ 1) hf'
  let xN := iterGridContraction f x₀ N
  have hxN_dist :
      lpNorm 1 (xN.1 - xStar.1) ≤ lam ^ N * d + ((d : ℝ) / (2 * (2 ^ b : ℝ))) / (1 - lam) :=
    lpNorm_one_iterGridContraction_sub_cubeFixedPoint_le hf' hagree x₀ N
  have hxN_res :
      lpNorm 1 (xN.1 - (f xN).1) ≤ (1 + lam) * lpNorm 1 (xN.1 - xStar.1) := by
    rw [hagree xN]
    have hfix : f' xStar = xStar := cubeFixedPoint_spec (le_rfl : (1 : ℝ≥0∞) ≤ 1) hf'
    calc lpNorm 1 (xN.1 - (f' ⟨xN.1, dyadicGrid_subset_unitCube d b xN.2⟩).1)
        ≤ lpNorm 1 (xN.1 - xStar.1) +
            lpNorm 1 (xStar.1 - (f' ⟨xN.1, dyadicGrid_subset_unitCube d b xN.2⟩).1) :=
          lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (le_rfl : (1 : ℝ≥0∞) ≤ 1) _ _ _
      _ ≤ lpNorm 1 (xN.1 - xStar.1) + lam * lpNorm 1 (xStar.1 - xN.1) := by
          refine add_le_add le_rfl ?_
          simpa only [hfix] using hf'.2.2 xStar ⟨xN.1, dyadicGrid_subset_unitCube d b xN.2⟩
      _ = (1 + lam) * lpNorm 1 (xN.1 - xStar.1) := by
          rw [lpNorm_sub_comm 1 xStar.1 xN.1]; ring
  refine ⟨N, hN_le, ?_⟩
  rw [isGridLpApproxFixpoint_iff]
  calc lpNorm 1 (xN.1 - (f xN).1)
      ≤ (1 + lam) * lpNorm 1 (xN.1 - xStar.1) := hxN_res
    _ ≤ (1 + lam) * (lam ^ N * d + ((d : ℝ) / (2 * (2 ^ b : ℝ))) / (1 - lam)) := by
        gcongr
    _ ≤ (1 + lam) * ((1 / (4 * (d : ℝ) ^ 2)) * d + eps / (4 * (1 + lam))) := by
        gcongr
    _ = (1 + lam) / (4 * (d : ℝ)) + eps / 4 := by
        field_simp [hd_pos.ne', h1lam_pos.ne']
    _ ≤ 2 / (4 * (d : ℝ)) + eps / 4 := by
        have h1lam_le2 : 1 + lam ≤ 2 := by linarith [hf'.2.1]
        gcongr
    _ = (1 / (d : ℝ)) / 2 + eps / 4 := by ring
    _ ≤ eps / 2 + eps / 4 := by gcongr
    _ ≤ eps := by linarith

end Iteration

end Papers.arxiv_2503_16089
