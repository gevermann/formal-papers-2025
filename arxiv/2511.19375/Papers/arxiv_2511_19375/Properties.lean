module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chifeng Shen, Yuejiao Fu, Xiaoping Shi,
   Michael Chen, "Product Depth for Temporal Point Processes Observed Only Up to the First k
   Events", arXiv:2511.19375 (v1), https://arxiv.org/abs/2511.19375. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19375.RayLemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Properties of Product Depth (`arXiv:2511.19375v1`, Theorem 1)

Complete formalization of Theorem 1 (`\label{thm1}`, `main.tex:166–177`, Appendix
`main.tex:323–600`):
- Bounds `0 ≤ D(s_k; P) ≤ 1` and exact center value `D(Θ_k; P) = 1`.
- **P1** (`productDepth_eq_zero_of_mem_boundaryEventSet`,
  `continuousOn_productDepth_sdiff_origin`, `tendsto_productDepth_cobounded`): vanishing on the
  boundary $\mathbb{B}_k$, continuity on $\mathbb{S}_k \setminus \{\mathbf{s}_0\}$, and
  vanishing as $\|\mathbf{s}_k\| \to \infty$.
- **P2** (`productDepth_centralPoint_isGreatest`, `productDepth_centralPoint_eq_sSup`):
  maximality at the central point $\Theta_k$.
- **P3** (`productDepth_affine_invariance`): invariance under positive scaling and real shift
  `(s_k, s_0) ↦ (a • s_k + b, a * s_0 + b)` for `a > 0`, `b ∈ ℝ`.
- **P4** (`productDepth_ray_antitoneOn`, `productDepth_ray_monotone`): monotonic decrease along
  every ray $\Theta_k + \alpha(\mathbf{s}_k - \Theta_k)$ (`α ∈ [0, 1]`) away from $\Theta_k$.
- Combined theorem `productDepth_properties`.

## Main declarations

- `Papers.arxiv_2511_19375.productDepth_nonneg`,
  `Papers.arxiv_2511_19375.productDepth_le_one`,
  `Papers.arxiv_2511_19375.productDepth_centralPoint_eq_one`.
- `Papers.arxiv_2511_19375.productDepth_centralPoint_isGreatest`:
  Property P2 (`\label{thm1}` (ii)).
- `Papers.arxiv_2511_19375.productDepth_eq_zero_of_mem_boundaryEventSet`,
  `Papers.arxiv_2511_19375.continuousOn_productDepth_sdiff_origin`,
  `Papers.arxiv_2511_19375.tendsto_productDepth_cobounded`: Property P1 (`\label{thm1}` (i)).
- `Papers.arxiv_2511_19375.affineEventMap`,
  `Papers.arxiv_2511_19375.isPointProcessDist_map_affine`,
  `Papers.arxiv_2511_19375.productDepth_affine_invariance`: Property P3 (`\label{thm1}` (iii)).
- `Papers.arxiv_2511_19375.productDepth_ray_antitoneOn`,
  `Papers.arxiv_2511_19375.productDepth_ray_monotone`: Property P4 (`\label{thm1}` (iv)).
- `Papers.arxiv_2511_19375.productDepth_properties`: full Theorem 1.

## Source correspondence

- `main.tex` Theorem 1 (`\label{thm1}`, L166–177) and Appendix A
  (`L323–600`).

## Formalization notes

See `Papers/arxiv_2511_19375/README.md` (`## Formalization Notes`) for the verified continuity
domain refinement in Property **P1** (discontinuity within $\mathbb{S}_k$ at the corner
$\mathbf{s}_0 = (s_0, \dots, s_0)$, where `continuousOn_productDepth_sdiff_origin` establishes the
sharp continuity domain $\mathbb{S}_k \setminus \{\mathbf{s}_0\}$).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2511_19375

/-! ### Non-Negativity, Unit Upper Bound (`≤ 1`), and Center Value `1` -/

section BoundsAndCenter

/-- `condDepth s₀ P s` is non-negative everywhere whenever `expectedRelInterval s₀ P i ≥ 0`. -/
theorem condDepth_nonneg {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))}
    (hP : IsPointProcessDist s₀ P) (s : EuclideanSpace ℝ (Fin k)) :
    0 ≤ condDepth s₀ P s := by
  by_cases hm : s ∈ activeEventDomain k s₀
  · rw [mem_activeEventDomain_iff] at hm
    rw [condDepth_of_mem hm.1 hm.2]
    refine Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg ?_ _
    refine div_nonneg ((mem_orderedEventSet_iff_forall_interEventTime_nonneg s₀ s).mp hm.1 i) ?_
    exact mul_nonneg (sub_pos.mpr hm.2).le (hP.expectedRelInterval_pos i).le
  · rw [mem_activeEventDomain_iff] at hm
    rw [condDepth_of_not_mem hm]

/-- `condDepth s₀ P s ≤ 1` everywhere by weighted AM-GM (`main.tex:342–352`). -/
theorem condDepth_le_one {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) (s : EuclideanSpace ℝ (Fin k)) :
    condDepth s₀ P s ≤ 1 := by
  by_cases hm : s ∈ activeEventDomain k s₀
  · rw [mem_activeEventDomain_iff] at hm
    rw [condDepth_of_mem hm.1 hm.2]
    let w : Fin k → ℝ := fun i ↦ expectedRelInterval s₀ P i
    let z : Fin k → ℝ := fun i ↦
      interEventTime s₀ s i / ((lastEvent s - s₀) * expectedRelInterval s₀ P i)
    have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := fun i _ ↦ (hP.expectedRelInterval_pos i).le
    have hw' : ∑ i ∈ Finset.univ, w i = 1 := sum_expectedRelInterval hP
    have hz : ∀ i ∈ Finset.univ, 0 ≤ z i := fun i _ ↦
      div_nonneg ((mem_orderedEventSet_iff_forall_interEventTime_nonneg s₀ s).mp hm.1 i)
        (mul_pos (sub_pos.mpr hm.2) (hP.expectedRelInterval_pos i)).le
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw hw' hz
    have hsum : ∑ i ∈ Finset.univ, w i * z i = 1 := by
      have hterm : ∀ i : Fin k, w i * z i = interEventTime s₀ s i / (lastEvent s - s₀) := by
        intro i
        dsimp [w, z]
        have hne : expectedRelInterval s₀ P i ≠ 0 := (hP.expectedRelInterval_pos i).ne'
        field_simp [hne]
      simp_rw [hterm, ← Finset.sum_div, sum_interEventTime]
      exact div_self (sub_pos.mpr hm.2).ne'
    exact hamgm.trans_eq hsum
  · rw [mem_activeEventDomain_iff] at hm
    rw [condDepth_of_not_mem hm]
    exact zero_le_one

/-- `condDepth s₀ P (centralPoint s₀ P) = 1` (`main.tex:353`). -/
theorem condDepth_centralPoint_eq_one {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    condDepth s₀ P (centralPoint s₀ P) = 1 := by
  have hmem : centralPoint s₀ P ∈ orderedEventSet k s₀ := centralPoint_mem_orderedEventSet hP
  have hlt : s₀ < lastEvent (centralPoint s₀ P) := by
    rw [lastEvent_centralPoint_eq hP,
      expectedLastEvent_eq_start_add_durationMean s₀ (hP.memLp_duration.integrable one_le_two)]
    linarith [durationMean_pos hP]
  rw [condDepth_of_mem hmem hlt]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [interEventTime_centralPoint, lastEvent_centralPoint_eq hP,
    expectedLastEvent_eq_start_add_durationMean s₀ (hP.memLp_duration.integrable one_le_two)]
  have hdur : durationMean s₀ P ≠ 0 := (durationMean_pos hP).ne'
  have hrel : expectedRelInterval s₀ P i ≠ 0 := (hP.expectedRelInterval_pos i).ne'
  have hratio : durationMean s₀ P * expectedRelInterval s₀ P i /
      ((s₀ + durationMean s₀ P - s₀) * expectedRelInterval s₀ P i) = 1 := by
    have hsub : s₀ + durationMean s₀ P - s₀ = durationMean s₀ P := by ring
    rw [hsub]
    exact div_self (mul_ne_zero hdur hrel)
  rw [hratio, Real.one_rpow]

/-- `productDepth s₀ P s` is non-negative everywhere. -/
theorem productDepth_nonneg {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))}
    (hP : IsPointProcessDist s₀ P) (s : EuclideanSpace ℝ (Fin k)) :
    0 ≤ productDepth s₀ P s := by
  by_cases hm : s ∈ activeEventDomain k s₀
  · rw [mem_activeEventDomain_iff] at hm
    rw [productDepth_of_mem hm.1 hm.2, genProductDepth_def]
    refine mul_nonneg (Real.rpow_nonneg ?_ _) (condDepth_nonneg hP s)
    rw [marginalMahalanobisDepth_def]
    exact (mahalanobisDepth1D_pos hP.variance_pos _).le
  · rw [mem_activeEventDomain_iff] at hm
    rw [productDepth_of_not_mem hm]

/-- `productDepth s₀ P s ≤ 1` everywhere (`main.tex:335–353`). -/
theorem productDepth_le_one {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) (s : EuclideanSpace ℝ (Fin k)) :
    productDepth s₀ P s ≤ 1 := by
  by_cases hm : s ∈ activeEventDomain k s₀
  · rw [mem_activeEventDomain_iff] at hm
    rw [productDepth_of_mem hm.1 hm.2, genProductDepth_def, marginalMahalanobisDepth_def]
    have hM_eq : s₀ + durationMean s₀ P = expectedLastEvent P :=
      (expectedLastEvent_eq_start_add_durationMean s₀
        (hP.memLp_duration.integrable one_le_two)).symm
    have hM : expectedLastEvent P - s₀ = durationMean s₀ P := by rw [← hM_eq]; ring
    rw [hM_eq]
    have hexp : 0 ≤ |lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀) := by
      rw [hM]
      exact div_nonneg (abs_nonneg _) (durationMean_pos hP).le
    have hmarg : mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) (lastEvent s) ^
        (|lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀)) ≤ 1 :=
      Real.rpow_le_one (mahalanobisDepth1D_pos hP.variance_pos _).le
        (mahalanobisDepth1D_le_one hP.variance_pos _) hexp
    have hmarg_nn : 0 ≤ mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) (lastEvent s) ^
        (|lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀)) :=
      Real.rpow_nonneg (mahalanobisDepth1D_pos hP.variance_pos _).le _
    calc mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) (lastEvent s) ^
            (|lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀)) *
          condDepth s₀ P s
        ≤ mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) (lastEvent s) ^
            (|lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀)) * 1 :=
          mul_le_mul_of_nonneg_left (condDepth_le_one hP s) hmarg_nn
      _ = mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) (lastEvent s) ^
            (|lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀)) := mul_one _
      _ ≤ 1 := hmarg
  · rw [mem_activeEventDomain_iff] at hm
    rw [productDepth_of_not_mem hm]
    exact zero_le_one

/-- `productDepth s₀ P (centralPoint s₀ P) = 1` (`main.tex:339–353`). -/
theorem productDepth_centralPoint_eq_one {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    productDepth s₀ P (centralPoint s₀ P) = 1 := by
  have hmem : centralPoint s₀ P ∈ orderedEventSet k s₀ := centralPoint_mem_orderedEventSet hP
  have hM_eq : s₀ + durationMean s₀ P = expectedLastEvent P :=
    (expectedLastEvent_eq_start_add_durationMean s₀
      (hP.memLp_duration.integrable one_le_two)).symm
  have hlt : s₀ < lastEvent (centralPoint s₀ P) := by
    rw [lastEvent_centralPoint_eq hP, ← hM_eq]
    linarith [durationMean_pos hP]
  rw [productDepth_of_mem hmem hlt, genProductDepth_def, hM_eq, lastEvent_centralPoint_eq hP,
    sub_self, abs_zero, zero_div, Real.rpow_zero, one_mul, condDepth_centralPoint_eq_one hP]

end BoundsAndCenter

/-! ### Property P2: Maximality at the Center $\Theta_k$ (`\label{thm1}` (ii)) -/

section PropertyP2

/-- **Property P2 (`\label{thm1}` (ii), `main.tex:334–354`)**: the central point
$\Theta_k = \mathrm{centralPoint}\;s_0\;P$ attains the global maximum of `productDepth s₀ P`
on $\mathbb{S}_k$. -/
theorem productDepth_centralPoint_isGreatest {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    IsGreatest (productDepth s₀ P '' orderedEventSet k s₀)
      (productDepth s₀ P (centralPoint s₀ P)) := by
  refine ⟨⟨centralPoint s₀ P, centralPoint_mem_orderedEventSet hP, rfl⟩, ?_⟩
  rintro _ ⟨s, _, rfl⟩
  rw [productDepth_centralPoint_eq_one hP]
  exact productDepth_le_one hP s

/-- Supremum characterization of Property P2 (`\label{thm1}` (ii)). -/
theorem productDepth_centralPoint_eq_sSup {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    productDepth s₀ P (centralPoint s₀ P) =
      sSup (productDepth s₀ P '' orderedEventSet k s₀) :=
  (productDepth_centralPoint_isGreatest hP).csSup_eq.symm

end PropertyP2

/-! ### Property P1: Boundary Vanishing, Continuity on $\mathbb{S}_k \setminus \{\mathbf{s}_0\}$,
and Vanishing at Infinity (`\label{thm1}` (i)) -/

section PropertyP1

/-- **Property P1 (boundary vanishing, `main.tex:170, 357`)**: `productDepth s₀ P s = 0` for
every boundary point `s ∈ boundaryEventSet k s₀`. -/
theorem productDepth_eq_zero_of_mem_boundaryEventSet {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))}
    (hP : IsPointProcessDist s₀ P) {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ boundaryEventSet k s₀) :
    productDepth s₀ P s = 0 := by
  rw [mem_boundaryEventSet_iff] at hs
  by_cases hlt : s₀ < lastEvent s
  · rw [productDepth_of_mem hs.1 hlt, genProductDepth_def, condDepth_of_mem hs.1 hlt]
    obtain ⟨i, hi⟩ := hs.2
    have hprod : (∏ j : Fin k, (interEventTime s₀ s j /
        ((lastEvent s - s₀) * expectedRelInterval s₀ P j)) ^ expectedRelInterval s₀ P j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hi, zero_div, Real.zero_rpow (hP.expectedRelInterval_pos i).ne']
    rw [hprod, mul_zero]
  · exact productDepth_of_not_mem fun h ↦ hlt h.2

/-- **Property P1 (continuity on $\mathbb{S}_k \setminus \{\mathbf{s}_0\}$, `main.tex:170, 357`)**:
`productDepth s₀ P` is continuous on `orderedEventSet k s₀ \ {originEvent k s₀}`. -/
theorem continuousOn_productDepth_sdiff_origin {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    ContinuousOn (productDepth s₀ P) (orderedEventSet k s₀ \ {originEvent k s₀}) := by
  have hM_eq : s₀ + durationMean s₀ P = expectedLastEvent P :=
    (expectedLastEvent_eq_start_add_durationMean s₀
      (hP.memLp_duration.integrable one_le_two)).symm
  have heq : EqOn (productDepth s₀ P)
      (fun s ↦ mahalanobisDepth1D (s₀ + durationMean s₀ P) (durationVar s₀ P) (lastEvent s) ^
        (|lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀)) *
        ∏ i : Fin k, (interEventTime s₀ s i /
          ((lastEvent s - s₀) * expectedRelInterval s₀ P i)) ^ expectedRelInterval s₀ P i)
      (orderedEventSet k s₀ \ {originEvent k s₀}) := by
    intro s hs
    have hlt : s₀ < lastEvent s := (lastEvent_gt_start_iff_ne_origin hs.1).mpr hs.2
    rw [productDepth_of_mem hs.1 hlt, genProductDepth_def, marginalMahalanobisDepth_def,
      condDepth_of_mem hs.1 hlt, hM_eq]
  refine ContinuousOn.congr ?_ heq
  have hmah_base : Continuous (fun s : EuclideanSpace ℝ (Fin k) ↦
      mahalanobisDepth1D (s₀ + durationMean s₀ P) (durationVar s₀ P) (lastEvent s)) := by
    have hfn : (fun s : EuclideanSpace ℝ (Fin k) ↦
        mahalanobisDepth1D (s₀ + durationMean s₀ P) (durationVar s₀ P) (lastEvent s)) =
        fun s ↦ (1 + (lastEvent s - (s₀ + durationMean s₀ P)) ^ 2 / durationVar s₀ P)⁻¹ :=
      funext fun s ↦ mahalanobisDepth1D_def _ _ _
    rw [hfn]
    refine (continuous_const.add
      (((continuous_lastEvent.sub continuous_const).pow 2).div_const _)).inv₀ fun s ↦ ?_
    have hpos : 0 < 1 + (lastEvent s - (s₀ + durationMean s₀ P)) ^ 2 / durationVar s₀ P := by
      have := hP.variance_pos
      positivity
    exact hpos.ne'
  have hmarg : ContinuousOn
      (fun s : EuclideanSpace ℝ (Fin k) ↦
        mahalanobisDepth1D (s₀ + durationMean s₀ P) (durationVar s₀ P) (lastEvent s) ^
          (|lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀)))
      (orderedEventSet k s₀ \ {originEvent k s₀}) := by
    refine ContinuousOn.rpow hmah_base.continuousOn
      ((continuous_lastEvent.sub continuous_const).abs.div_const _).continuousOn fun s _ ↦ ?_
    exact Or.inl (mahalanobisDepth1D_pos hP.variance_pos _).ne'
  have hcond : ContinuousOn
      (fun s : EuclideanSpace ℝ (Fin k) ↦
        ∏ i : Fin k, (interEventTime s₀ s i /
          ((lastEvent s - s₀) * expectedRelInterval s₀ P i)) ^ expectedRelInterval s₀ P i)
      (orderedEventSet k s₀ \ {originEvent k s₀}) := by
    refine continuousOn_finsetProd Finset.univ fun i _ ↦ ?_
    refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (hP.expectedRelInterval_pos i).le
    refine (continuous_interEventTime s₀ i).continuousOn.div ?_ fun s hs ↦ ?_
    · exact ((continuous_lastEvent.sub continuous_const).mul continuous_const).continuousOn
    · have hlt : s₀ < lastEvent s := (lastEvent_gt_start_iff_ne_origin hs.1).mpr hs.2
      exact mul_ne_zero (sub_pos.mpr hlt).ne' (hP.expectedRelInterval_pos i).ne'
  exact hmarg.mul hcond

/-- **Property P1 (vanishing at infinity, `main.tex:170, 358`)**:
`productDepth s₀ P s → 0` as `‖s‖ → ∞` (along `Bornology.cobounded (EuclideanSpace ℝ (Fin k))`). -/
theorem tendsto_productDepth_cobounded {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    Tendsto (productDepth s₀ P) (Bornology.cobounded (EuclideanSpace ℝ (Fin k))) (𝓝 0) := by
  have hkpos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  have hvar : 0 < durationVar s₀ P := hP.variance_pos
  have hdur : 0 < expectedLastEvent P - s₀ := by
    rw [expectedLastEvent_eq_start_add_durationMean s₀ (hP.memLp_duration.integrable one_le_two)]
    linarith [durationMean_pos hP]
  let U : ℝ → ℝ := fun r ↦
    (1 + (r / Real.sqrt k - expectedLastEvent P) ^ 2 / durationVar s₀ P)⁻¹
  have hU_tendsto : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r / Real.sqrt k) atTop atTop :=
      Tendsto.atTop_div_const hkpos tendsto_id
    have h2 : Tendsto (fun r : ℝ ↦ r / Real.sqrt k - expectedLastEvent P) atTop atTop := by
      have h2' := h1.atTop_add (tendsto_const_nhds (x := -expectedLastEvent P))
      simpa [sub_eq_add_neg] using h2'
    have h3 : Tendsto (fun r : ℝ ↦ (r / Real.sqrt k - expectedLastEvent P) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h2
    have h4 : Tendsto
        (fun r : ℝ ↦ (r / Real.sqrt k - expectedLastEvent P) ^ 2 / durationVar s₀ P)
        atTop atTop :=
      Tendsto.atTop_div_const hvar h3
    have h5 : Tendsto
        (fun r : ℝ ↦ 1 + (r / Real.sqrt k - expectedLastEvent P) ^ 2 / durationVar s₀ P)
        atTop atTop :=
      (tendsto_const_nhds (x := (1 : ℝ))).add_atTop h4
    exact tendsto_inv_atTop_zero.comp h5
  have hnorm : Tendsto (fun s : EuclideanSpace ℝ (Fin k) ↦ ‖s‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin k))) atTop := by
    simpa [dist_zero_right] using
      Metric.tendsto_dist_right_cobounded_atTop (0 : EuclideanSpace ℝ (Fin k))
  let R : ℝ := Real.sqrt k * (|s₀| + |expectedLastEvent P| + (expectedLastEvent P - s₀) + 1)
  have hev_le : ∀ᶠ s in Bornology.cobounded (EuclideanSpace ℝ (Fin k)),
      productDepth s₀ P s ≤ U ‖s‖ := by
    filter_upwards [hnorm.eventually (eventually_gt_atTop R)] with s hsR
    by_cases hm : s ∈ activeEventDomain k s₀
    · rw [mem_activeEventDomain_iff] at hm
      have hnorm_gt : Real.sqrt k * |s₀| < ‖s‖ := by
        have hlt : Real.sqrt k * |s₀| < R := by
          dsimp [R]
          nlinarith [abs_nonneg (expectedLastEvent P), hdur]
        exact hlt.trans hsR
      have hlast_ge : ‖s‖ / Real.sqrt k ≤ lastEvent s :=
        norm_div_sqrt_le_lastEvent hm.1 hnorm_gt
      have hratio_ge : expectedLastEvent P + (expectedLastEvent P - s₀) ≤ ‖s‖ / Real.sqrt k := by
        rw [le_div_iff₀' hkpos]
        have habs : expectedLastEvent P ≤ |expectedLastEvent P| := le_abs_self _
        dsimp [R] at hsR
        nlinarith [abs_nonneg s₀]
      have hdiff_nn : 0 ≤ ‖s‖ / Real.sqrt k - expectedLastEvent P := by linarith
      have hexp_ge : 1 ≤ |lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀) := by
        rw [one_le_div hdur]
        have hsub : expectedLastEvent P - s₀ ≤ lastEvent s - expectedLastEvent P := by linarith
        exact hsub.trans (le_abs_self _)
      have hsq_le : (‖s‖ / Real.sqrt k - expectedLastEvent P) ^ 2 ≤
          (lastEvent s - expectedLastEvent P) ^ 2 := by
        have h1 : ‖s‖ / Real.sqrt k - expectedLastEvent P ≤ lastEvent s - expectedLastEvent P := by
          linarith
        nlinarith
      have hmah_le :
          mahalanobisDepth1D (s₀ + durationMean s₀ P) (durationVar s₀ P) (lastEvent s) ≤ U ‖s‖ := by
        rw [mahalanobisDepth1D_def]
        have hM : s₀ + durationMean s₀ P = expectedLastEvent P :=
          (expectedLastEvent_eq_start_add_durationMean s₀
            (hP.memLp_duration.integrable one_le_two)).symm
        rw [hM]
        dsimp [U]
        have hposU : 0 < 1 + (‖s‖ / Real.sqrt k - expectedLastEvent P) ^ 2 / durationVar s₀ P := by
          positivity
        refine inv_anti₀ hposU ?_
        linarith [div_le_div_of_nonneg_right hsq_le hvar.le]
      rw [productDepth_of_mem hm.1 hm.2, genProductDepth_def, marginalMahalanobisDepth_def]
      have hM_eq : s₀ + durationMean s₀ P = expectedLastEvent P :=
        (expectedLastEvent_eq_start_add_durationMean s₀
          (hP.memLp_duration.integrable one_le_two)).symm
      rw [hM_eq]
      have hpow_le :
          mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) (lastEvent s) ^
            (|lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀)) ≤
          mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) (lastEvent s) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge
          (mahalanobisDepth1D_pos hvar _)
          (mahalanobisDepth1D_le_one hvar _) hexp_ge
      have hpow_nn : 0 ≤ mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) (lastEvent s) ^
          (|lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀)) :=
        Real.rpow_nonneg (mahalanobisDepth1D_pos hvar _).le _
      calc mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) (lastEvent s) ^
              (|lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀)) *
            condDepth s₀ P s
          ≤ mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) (lastEvent s) ^
              (|lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀)) * 1 :=
            mul_le_mul_of_nonneg_left (condDepth_le_one hP s) hpow_nn
        _ = mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) (lastEvent s) ^
              (|lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀)) := mul_one _
        _ ≤ U ‖s‖ := by rw [hM_eq] at hmah_le; exact hpow_le.trans hmah_le
    · rw [mem_activeEventDomain_iff] at hm
      rw [productDepth_of_not_mem hm]
      dsimp [U]
      positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hU_tendsto.comp hnorm) (Eventually.of_forall (productDepth_nonneg hP)) hev_le

end PropertyP1

/-! ### Property P3: Positive Scale and Shift Invariance (`\label{thm1}` (iii)) -/

section PropertyP3

/-- Coordinatewise affine transformation `s ↦ (a * s_1 + b, ..., a * s_k + b)`. -/
def affineEventMap (k : ℕ) (a b : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ a * s i + b

/-- Definitional expansion of `affineEventMap`. -/
theorem affineEventMap_def (k : ℕ) (a b : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    affineEventMap k a b s = (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ a * s i + b := by
  rfl

/-- Coordinatewise evaluation of `affineEventMap`. -/
@[simp]
theorem affineEventMap_apply (k : ℕ) (a b : ℝ) (s : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    affineEventMap k a b s i = a * s i + b := by
  rw [affineEventMap_def]
  change ((EuclideanSpace.equiv (Fin k) ℝ) ((EuclideanSpace.equiv (Fin k) ℝ).symm
    fun j ↦ a * s j + b)) i = a * s i + b
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- `affineEventMap k a b` is continuous. -/
@[fun_prop]
theorem continuous_affineEventMap (k : ℕ) (a b : ℝ) : Continuous (affineEventMap k a b) := by
  refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i)).add continuous_const

/-- `affineEventMap k a b` is measurable. -/
@[fun_prop]
theorem measurable_affineEventMap (k : ℕ) (a b : ℝ) : Measurable (affineEventMap k a b) :=
  (continuous_affineEventMap k a b).measurable

/-- `lastEvent` transforms affinely under `affineEventMap`. -/
theorem lastEvent_affineEventMap {k : ℕ} [NeZero k] (a b : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    lastEvent (affineEventMap k a b s) = a * lastEvent s + b := by
  rw [lastEvent_apply, lastEvent_apply, affineEventMap_apply]

/-- For `0 < a`, `affineEventMap k a b s ∈ orderedEventSet k (a * s₀ + b)` iff
`s ∈ orderedEventSet k s₀`. -/
theorem affineEventMap_mem_orderedEventSet_iff {k : ℕ} {a b s₀ : ℝ} (ha : 0 < a)
    (s : EuclideanSpace ℝ (Fin k)) :
    affineEventMap k a b s ∈ orderedEventSet k (a * s₀ + b) ↔ s ∈ orderedEventSet k s₀ := by
  rw [mem_orderedEventSet_iff_forall_interEventTime_nonneg,
    mem_orderedEventSet_iff_forall_interEventTime_nonneg]
  refine forall_congr' fun i ↦ ?_
  rw [affineEventMap_def, interEventTime_affine]
  exact mul_nonneg_iff_of_pos_left ha

/-- `IsPointProcessDist` is preserved under positive scaling and shift
`(s, s₀) ↦ (a • s + b, a * s₀ + b)`. -/
theorem isPointProcessDist_map_affine {k : ℕ} [NeZero k] {s₀ a b : ℝ} (ha : 0 < a)
    {P : Measure (EuclideanSpace ℝ (Fin k))}
    (hP : IsPointProcessDist s₀ P) :
    IsPointProcessDist (a * s₀ + b) (P.map (affineEventMap k a b)) := by
  have hmT : AEMeasurable (affineEventMap k a b) P := (measurable_affineEventMap k a b).aemeasurable
  have hae_ord : ∀ᵐ s ∂(P.map (affineEventMap k a b)),
      s ∈ orderedEventSet k (a * s₀ + b) := by
    rw [ae_map_iff (p := fun s ↦ s ∈ orderedEventSet k (a * s₀ + b)) hmT
      (measurableSet_orderedEventSet k (a * s₀ + b))]
    filter_upwards [hP.ae_mem_ordered] with s hs
    exact (affineEventMap_mem_orderedEventSet_iff ha s).mpr hs
  have hae_lt : ∀ᵐ s ∂(P.map (affineEventMap k a b)), a * s₀ + b < lastEvent s := by
    have hset : MeasurableSet {s : EuclideanSpace ℝ (Fin k) | a * s₀ + b < lastEvent s} :=
      measurableSet_lt measurable_const measurable_lastEvent
    rw [ae_map_iff (p := fun s ↦ a * s₀ + b < lastEvent s) hmT hset]
    filter_upwards [hP.ae_lt_lastEvent] with s hlt
    rw [lastEvent_affineEventMap]
    linarith [mul_lt_mul_of_pos_left hlt ha]
  have hcomp_dur : (fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - (a * s₀ + b)) ∘
      affineEventMap k a b = fun s ↦ a * (lastEvent s - s₀) := by
    ext s
    simp only [Function.comp_apply, lastEvent_affineEventMap]
    ring
  have hmemLp : MemLp (fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - (a * s₀ + b)) 2
      (P.map (affineEventMap k a b)) := by
    have hf : AEStronglyMeasurable
        (fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - (a * s₀ + b))
        (P.map (affineEventMap k a b)) :=
      (continuous_lastEvent.sub continuous_const).aestronglyMeasurable
    rw [memLp_map_measure_iff hf hmT, hcomp_dur]
    exact hP.memLp_duration.const_mul a
  have hvar : durationVar (a * s₀ + b) (P.map (affineEventMap k a b)) =
      a ^ 2 * durationVar s₀ P := by
    rw [durationVar_def, durationVar_def,
      variance_map (X := fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - (a * s₀ + b))
        (continuous_lastEvent.sub continuous_const).aemeasurable hmT, hcomp_dur]
    exact variance_const_mul a (fun s ↦ lastEvent s - s₀) P
  have hrel : ∀ i : Fin k,
      expectedRelInterval (a * s₀ + b) (P.map (affineEventMap k a b)) i =
        expectedRelInterval s₀ P i := by
    intro i
    have hmeas : StronglyMeasurable fun s : EuclideanSpace ℝ (Fin k) ↦
        interEventTime (a * s₀ + b) s i / (lastEvent s - (a * s₀ + b)) :=
      ((measurable_interEventTime (a * s₀ + b) i).div
        (measurable_lastEvent.sub measurable_const)).stronglyMeasurable
    rw [expectedRelInterval_def, integral_map hmT hmeas.aestronglyMeasurable,
      expectedRelInterval_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [affineEventMap_def, interEventTime_affine, ← affineEventMap_def, lastEvent_affineEventMap]
    have hsub : a * lastEvent s + b - (a * s₀ + b) = a * (lastEvent s - s₀) := by ring
    rw [hsub, mul_div_mul_left _ _ ha.ne']
  exact
    { ae_mem_ordered := hae_ord
      ae_lt_lastEvent := hae_lt
      memLp_duration := hmemLp
      variance_pos := by rw [hvar]; exact mul_pos (sq_pos_of_pos ha) hP.variance_pos
      expectedRelInterval_pos := fun i ↦ by rw [hrel i]; exact hP.expectedRelInterval_pos i }

/-- **Property P3 (`\label{thm1}` (iii), `main.tex:361–388`)**: for all `a > 0` and `b ∈ ℝ`,
`D(a • s_k + b, a * s₀ + b; P_{a S_k + b}) = D(s_k, s₀; P_{S_k})`. -/
theorem productDepth_affine_invariance {k : ℕ} [NeZero k] {s₀ a b : ℝ} (ha : 0 < a)
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) (s : EuclideanSpace ℝ (Fin k)) :
    productDepth (a * s₀ + b) (P.map (affineEventMap k a b)) (affineEventMap k a b s) =
      productDepth s₀ P s := by
  have hP' := isPointProcessDist_map_affine (b := b) ha hP
  have hmT : AEMeasurable (affineEventMap k a b) P := (measurable_affineEventMap k a b).aemeasurable
  have hdom : affineEventMap k a b s ∈ activeEventDomain k (a * s₀ + b) ↔
      s ∈ activeEventDomain k s₀ := by
    rw [mem_activeEventDomain_iff, mem_activeEventDomain_iff,
      affineEventMap_mem_orderedEventSet_iff ha s, lastEvent_affineEventMap]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · nlinarith
    · nlinarith
  by_cases hm : s ∈ activeEventDomain k s₀
  · have hm' : affineEventMap k a b s ∈ activeEventDomain k (a * s₀ + b) := hdom.mpr hm
    rw [mem_activeEventDomain_iff] at hm hm'
    have hmean : durationMean (a * s₀ + b) (P.map (affineEventMap k a b)) =
        a * durationMean s₀ P := by
      have hmeas : StronglyMeasurable fun x : EuclideanSpace ℝ (Fin k) ↦
          lastEvent x - (a * s₀ + b) :=
        (continuous_lastEvent.sub continuous_const).stronglyMeasurable
      rw [durationMean_def, integral_map hmT hmeas.aestronglyMeasurable, durationMean_def,
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [lastEvent_affineEventMap]
      ring
    have hvar : durationVar (a * s₀ + b) (P.map (affineEventMap k a b)) =
        a ^ 2 * durationVar s₀ P := by
      have hcomp : (fun x : EuclideanSpace ℝ (Fin k) ↦ lastEvent x - (a * s₀ + b)) ∘
          affineEventMap k a b = fun x ↦ a * (lastEvent x - s₀) := by
        ext x; simp only [Function.comp_apply, lastEvent_affineEventMap]; ring
      rw [durationVar_def, durationVar_def,
        variance_map (X := fun x : EuclideanSpace ℝ (Fin k) ↦ lastEvent x - (a * s₀ + b))
          (continuous_lastEvent.sub continuous_const).aemeasurable hmT, hcomp]
      exact variance_const_mul a (fun x ↦ lastEvent x - s₀) P
    have hexpLast : expectedLastEvent (P.map (affineEventMap k a b)) =
        a * expectedLastEvent P + b := by
      rw [expectedLastEvent_eq_start_add_durationMean (a * s₀ + b)
          (hP'.memLp_duration.integrable one_le_two),
        expectedLastEvent_eq_start_add_durationMean s₀
          (hP.memLp_duration.integrable one_le_two), hmean]
      ring
    have hrel : ∀ i : Fin k,
        expectedRelInterval (a * s₀ + b) (P.map (affineEventMap k a b)) i =
          expectedRelInterval s₀ P i := by
      intro i
      have hmeas : StronglyMeasurable fun x : EuclideanSpace ℝ (Fin k) ↦
          interEventTime (a * s₀ + b) x i / (lastEvent x - (a * s₀ + b)) :=
        ((measurable_interEventTime (a * s₀ + b) i).div
          (measurable_lastEvent.sub measurable_const)).stronglyMeasurable
      rw [expectedRelInterval_def, integral_map hmT hmeas.aestronglyMeasurable,
        expectedRelInterval_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [affineEventMap_def, interEventTime_affine, ← affineEventMap_def, lastEvent_affineEventMap]
      have hsub : a * lastEvent x + b - (a * s₀ + b) = a * (lastEvent x - s₀) := by ring
      rw [hsub, mul_div_mul_left _ _ ha.ne']
    rw [productDepth_of_mem hm'.1 hm'.2, productDepth_of_mem hm.1 hm.2,
      genProductDepth_def, genProductDepth_def,
      marginalMahalanobisDepth_def, marginalMahalanobisDepth_def,
      condDepth_of_mem hm'.1 hm'.2, condDepth_of_mem hm.1 hm.2]
    have hmarg_eq :
        mahalanobisDepth1D (a * s₀ + b + durationMean (a * s₀ + b) (P.map (affineEventMap k a b)))
          (durationVar (a * s₀ + b) (P.map (affineEventMap k a b)))
          (lastEvent (affineEventMap k a b s)) =
        mahalanobisDepth1D (s₀ + durationMean s₀ P) (durationVar s₀ P) (lastEvent s) := by
      rw [mahalanobisDepth1D_def, mahalanobisDepth1D_def, hmean, hvar, lastEvent_affineEventMap]
      congr 1
      have hsq : (a * lastEvent s + b - (a * s₀ + b + a * durationMean s₀ P)) ^ 2 =
          a ^ 2 * (lastEvent s - (s₀ + durationMean s₀ P)) ^ 2 := by ring
      rw [hsq, mul_div_mul_left _ _ (sq_pos_of_pos ha).ne']
    have hexp_eq :
        |lastEvent (affineEventMap k a b s) - expectedLastEvent (P.map (affineEventMap k a b))| /
          (expectedLastEvent (P.map (affineEventMap k a b)) - (a * s₀ + b)) =
        |lastEvent s - expectedLastEvent P| / (expectedLastEvent P - s₀) := by
      rw [lastEvent_affineEventMap, hexpLast]
      have hnum : |a * lastEvent s + b - (a * expectedLastEvent P + b)| =
          a * |lastEvent s - expectedLastEvent P| := by
        have hlin : a * lastEvent s + b - (a * expectedLastEvent P + b) =
            a * (lastEvent s - expectedLastEvent P) := by ring
        rw [hlin, abs_mul, abs_of_pos ha]
      have hden : a * expectedLastEvent P + b - (a * s₀ + b) =
          a * (expectedLastEvent P - s₀) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ ha.ne']
    have hcond_eq :
        (∏ i : Fin k, (interEventTime (a * s₀ + b) (affineEventMap k a b s) i /
          ((lastEvent (affineEventMap k a b s) - (a * s₀ + b)) *
            expectedRelInterval (a * s₀ + b) (P.map (affineEventMap k a b)) i)) ^
          expectedRelInterval (a * s₀ + b) (P.map (affineEventMap k a b)) i) =
        ∏ i : Fin k, (interEventTime s₀ s i /
          ((lastEvent s - s₀) * expectedRelInterval s₀ P i)) ^ expectedRelInterval s₀ P i := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [affineEventMap_def, interEventTime_affine, ← affineEventMap_def,
        lastEvent_affineEventMap, hrel i]
      have hsub : a * lastEvent s + b - (a * s₀ + b) = a * (lastEvent s - s₀) := by ring
      rw [hsub, mul_assoc, mul_div_mul_left _ _ ha.ne']
    have hM_eq : s₀ + durationMean s₀ P = expectedLastEvent P :=
      (expectedLastEvent_eq_start_add_durationMean s₀
        (hP.memLp_duration.integrable one_le_two)).symm
    have hM'_eq : a * s₀ + b + durationMean (a * s₀ + b) (P.map (affineEventMap k a b)) =
        expectedLastEvent (P.map (affineEventMap k a b)) :=
      (expectedLastEvent_eq_start_add_durationMean (a * s₀ + b)
        (hP'.memLp_duration.integrable one_le_two)).symm
    rw [hmarg_eq, hM_eq, hM'_eq, hexp_eq, hcond_eq]
  · have hm' : ¬ affineEventMap k a b s ∈ activeEventDomain k (a * s₀ + b) :=
      fun h ↦ hm (hdom.mp h)
    rw [mem_activeEventDomain_iff] at hm hm'
    rw [productDepth_of_not_mem hm', productDepth_of_not_mem hm]

end PropertyP3

/-! ### Property P4: Ray Monotonicity Relative to $\Theta_k$ (`\label{thm1}` (iv)) -/

section PropertyP4

/-- Along the ray from `centralPoint s₀ P` through `s`, the marginal depth factor is antitone
for `α ∈ [0, 1]` (`main.tex:572–597`). -/
theorem marginalRayFactor_antitoneOn {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) (s : EuclideanSpace ℝ (Fin k)) :
    AntitoneOn
      (fun α ↦ marginalMahalanobisDepth s₀ P (lastEvent (depthRay (centralPoint s₀ P) s α)) ^
        (|lastEvent (depthRay (centralPoint s₀ P) s α) - expectedLastEvent P| /
          (expectedLastEvent P - s₀)))
      (Set.Icc (0 : ℝ) 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  let θ := centralPoint s₀ P
  let M := expectedLastEvent P
  let σSq := durationVar s₀ P
  let d := |lastEvent s - M|
  let δ := M - s₀
  have hvar : 0 < σSq := hP.variance_pos
  have hM_eq : s₀ + durationMean s₀ P = M :=
    (expectedLastEvent_eq_start_add_durationMean s₀
      (hP.memLp_duration.integrable one_le_two)).symm
  have hδ : 0 < δ := by
    dsimp [δ, M]
    rw [expectedLastEvent_eq_start_add_durationMean s₀ (hP.memLp_duration.integrable one_le_two)]
    linarith [durationMean_pos hP]
  have hray_diff : ∀ α : ℝ, lastEvent (depthRay θ s α) - M = α * (lastEvent s - M) := by
    intro α
    have h1 := lastEvent_depthRay_sub s₀ θ s α
    have hθM : lastEvent θ = M := lastEvent_centralPoint_eq hP
    calc lastEvent (depthRay θ s α) - M
        = (lastEvent (depthRay θ s α) - s₀) - (lastEvent θ - s₀) := by rw [hθM]; ring
      _ = ((1 - α) * (lastEvent θ - s₀) + α * (lastEvent s - s₀)) - (lastEvent θ - s₀) := by
          rw [h1]
      _ = α * (lastEvent s - M) := by rw [hθM]; ring
  have hbase : ∀ α : ℝ,
      marginalMahalanobisDepth s₀ P (lastEvent (depthRay θ s α)) =
        (1 + (α ^ 2 * d ^ 2) / σSq)⁻¹ := by
    intro α
    rw [marginalMahalanobisDepth_def, mahalanobisDepth1D_def, hM_eq]
    have hsq : (lastEvent (depthRay θ s α) - M) ^ 2 = α ^ 2 * d ^ 2 := by
      rw [hray_diff α, mul_pow, sq_abs]
    rw [hsq]
  have hexp : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      |lastEvent (depthRay θ s α) - M| / δ = α * d / δ := by
    intro α hα
    rw [hray_diff α, abs_mul, abs_of_nonneg hα.1]
  dsimp only
  change marginalMahalanobisDepth s₀ P (lastEvent (depthRay θ s α₂)) ^
      (|lastEvent (depthRay θ s α₂) - M| / δ) ≤
    marginalMahalanobisDepth s₀ P (lastEvent (depthRay θ s α₁)) ^
      (|lastEvent (depthRay θ s α₁) - M| / δ)
  rw [hbase α₁, hbase α₂, hexp α₁ hα₁, hexp α₂ hα₂]
  set b₁ : ℝ := (1 + (α₁ ^ 2 * d ^ 2) / σSq)⁻¹
  set b₂ : ℝ := (1 + (α₂ ^ 2 * d ^ 2) / σSq)⁻¹
  have hb₁_pos : 0 < b₁ := by dsimp [b₁]; positivity
  have hb₂_pos : 0 < b₂ := by dsimp [b₂]; positivity
  have hb₁_le_one : b₁ ≤ 1 := by
    dsimp [b₁]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (div_nonneg (by positivity) hvar.le))
  have hb₂_le_b₁ : b₂ ≤ b₁ := by
    dsimp [b₁, b₂]
    refine inv_anti₀ (by positivity) ?_
    have hsqα : α₁ ^ 2 ≤ α₂ ^ 2 := by nlinarith [hα₁.1]
    have hmul : α₁ ^ 2 * d ^ 2 ≤ α₂ ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_right hsqα (sq_nonneg d)
    linarith [div_le_div_of_nonneg_right hmul hvar.le]
  have he₁_le_e₂ : α₁ * d / δ ≤ α₂ * d / δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) hδ.le
  have he₂_nn : 0 ≤ α₂ * d / δ := div_nonneg (mul_nonneg hα₂.1 (abs_nonneg _)) hδ.le
  calc b₂ ^ (α₂ * d / δ) ≤ b₁ ^ (α₂ * d / δ) :=
        Real.rpow_le_rpow hb₂_pos.le hb₂_le_b₁ he₂_nn
    _ ≤ b₁ ^ (α₁ * d / δ) :=
        Real.rpow_le_rpow_of_exponent_ge hb₁_pos hb₁_le_one he₁_le_e₂

/-- Along the ray from `centralPoint s₀ P` through an interior point
`s ∈ orderedEventSet k s₀ \ boundaryEventSet k s₀`, `condDepth s₀ P` is antitone on `[0, 1]`
(`main.tex:531–571`, via log-derivative and Lemma 2). -/
theorem condDepth_ray_antitoneOn {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ orderedEventSet k s₀ \ boundaryEventSet k s₀) :
    AntitoneOn (fun α ↦ condDepth s₀ P (depthRay (centralPoint s₀ P) s α))
      (Set.Icc (0 : ℝ) 1) := by
  let θ := centralPoint s₀ P
  let w : Fin k → ℝ := fun i ↦ expectedRelInterval s₀ P i
  let a : Fin k → ℝ := fun i ↦ interEventTime s₀ s i
  let b : Fin k → ℝ := fun i ↦ interEventTime s₀ θ i
  have ha_pos : ∀ i : Fin k, 0 < a i := (mem_orderedEventSet_sdiff_boundary_iff.mp hs)
  have hb_pos : ∀ i : Fin k, 0 < b i :=
    mem_orderedEventSet_sdiff_boundary_iff.mp (centralPoint_mem_interior hP)
  have hw_pos : ∀ i : Fin k, 0 < w i := hP.expectedRelInterval_pos
  have hw_sum : ∑ i : Fin k, w i = 1 := sum_expectedRelInterval hP
  have hb_eq : ∀ i : Fin k, b i = durationMean s₀ P * w i := fun i ↦
    interEventTime_centralPoint s₀ P i
  have hsum_b_eq : ∑ i : Fin k, b i = durationMean s₀ P := by
    simp_rw [hb_eq, ← Finset.mul_sum, hw_sum, mul_one]
  have hsum_b_pos : 0 < ∑ i : Fin k, b i := by
    rw [hsum_b_eq]; exact durationMean_pos hP
  have hray_int : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      depthRay θ s α ∈ orderedEventSet k s₀ \ boundaryEventSet k s₀ := by
    intro α hα
    by_cases hα1 : α = 1
    · subst hα1; simpa using hs
    · exact depthRay_mem_interior_of_lt_one (centralPoint_mem_interior hP) hs.1 hα.1
        (lt_of_le_of_ne hα.2 hα1)
  have hterm_pos : ∀ i : Fin k, ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - α) * b i + α * a i := by
    intro i α hα
    by_cases hα1 : α = 1
    · subst hα1; simp [ha_pos i]
    · have h1 : 0 < (1 - α) * b i := mul_pos (sub_pos.mpr (lt_of_le_of_ne hα.2 hα1)) (hb_pos i)
      have h2 : 0 ≤ α * a i := mul_nonneg hα.1 (ha_pos i).le
      linarith
  have hsum_pos : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      0 < (1 - α) * (∑ i : Fin k, b i) + α * (∑ i : Fin k, a i) := by
    intro α hα
    have heq : (1 - α) * (∑ i : Fin k, b i) + α * (∑ i : Fin k, a i) =
        ∑ i : Fin k, ((1 - α) * b i + α * a i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [heq]
    exact Finset.sum_pos (fun i _ ↦ hterm_pos i α hα) Finset.univ_nonempty
  let g : ℝ → ℝ := fun α ↦
    (∑ i : Fin k, w i * Real.log ((1 - α) * b i + α * a i)) -
      Real.log ((1 - α) * (∑ i : Fin k, b i) + α * (∑ i : Fin k, a i)) -
      ∑ i : Fin k, w i * Real.log (w i)
  have hlog_eq : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Real.log (condDepth s₀ P (depthRay θ s α)) = g α := by
    intro α hα
    have hint := hray_int α hα
    have hlt : s₀ < lastEvent (depthRay θ s α) :=
      (lastEvent_gt_start_iff_ne_origin hint.1).mpr fun heq ↦
        hint.2 (heq ▸ originEvent_mem_boundaryEventSet s₀)
    rw [condDepth_of_mem hint.1 hlt]
    have hfac_ne : ∀ i ∈ Finset.univ,
        (interEventTime s₀ (depthRay θ s α) i /
          ((lastEvent (depthRay θ s α) - s₀) * w i)) ^ w i ≠ 0 := by
      intro i _
      refine (Real.rpow_pos_of_pos (div_pos ?_ (mul_pos (sub_pos.mpr hlt) (hw_pos i))) _).ne'
      rw [interEventTime_depthRay]
      exact hterm_pos i α hα
    rw [Real.log_prod hfac_ne]
    have hterm_log : ∀ i : Fin k,
        Real.log ((interEventTime s₀ (depthRay θ s α) i /
          ((lastEvent (depthRay θ s α) - s₀) * w i)) ^ w i) =
        w i * Real.log ((1 - α) * b i + α * a i) -
          w i * Real.log ((1 - α) * (∑ j : Fin k, b j) + α * (∑ j : Fin k, a j)) -
          w i * Real.log (w i) := by
      intro i
      rw [Real.log_rpow]
      swap
      · refine div_pos ?_ (mul_pos (sub_pos.mpr hlt) (hw_pos i))
        rw [interEventTime_depthRay]
        exact hterm_pos i α hα
      have hnum_eq : interEventTime s₀ (depthRay θ s α) i = (1 - α) * b i + α * a i :=
        interEventTime_depthRay s₀ θ s α i
      have hden_eq : lastEvent (depthRay θ s α) - s₀ =
          (1 - α) * (∑ j : Fin k, b j) + α * (∑ j : Fin k, a j) := by
        rw [lastEvent_depthRay_sub, ← sum_interEventTime s₀ θ, ← sum_interEventTime s₀ s]
      rw [hnum_eq, hden_eq,
        Real.log_div (hterm_pos i α hα).ne' (mul_pos (hsum_pos α hα) (hw_pos i)).ne',
        Real.log_mul (hsum_pos α hα).ne' (hw_pos i).ne']
      ring
    simp_rw [hterm_log, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    dsimp [g]
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    dsimp [g]
    refine ((continuousOn_finsetSum Finset.univ fun i _ ↦ ?_).sub ?_).sub continuousOn_const
    · refine continuousOn_const.mul (ContinuousOn.log ?_ fun α hα ↦ (hterm_pos i α hα).ne')
      exact (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).continuousOn
    · refine ContinuousOn.log ?_ fun α hα ↦ (hsum_pos α hα).ne'
      exact (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).continuousOn
  have hg_deriv : ∀ α ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g
        ((∑ i : Fin k, w i * ((a i - b i) / ((1 - α) * b i + α * a i))) -
          ((∑ i : Fin k, a i) - (∑ i : Fin k, b i)) /
            ((1 - α) * (∑ i : Fin k, b i) + α * (∑ i : Fin k, a i))) α := by
    intro α hα
    have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.le⟩
    dsimp [g]
    have hd1 : HasDerivAt
        (fun t : ℝ ↦ ∑ i : Fin k, w i * Real.log ((1 - t) * b i + t * a i))
        (∑ i : Fin k, w i * ((a i - b i) / ((1 - α) * b i + α * a i))) α := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * b i + t * a i) (a i - b i) α := by
        have hraw :=
          (((hasDerivAt_const α (1 : ℝ)).fun_sub (hasDerivAt_id α)).mul_const (b i)).fun_add
            ((hasDerivAt_id α).mul_const (a i))
        convert hraw using 1
        · ext t; dsimp
        · ring
      have hlog := hlin.log (hterm_pos i α hα_mem).ne'
      simpa [div_eq_mul_inv, mul_left_comm, mul_comm] using hlog.const_mul (w i)
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ Real.log ((1 - t) * (∑ i : Fin k, b i) + t * (∑ i : Fin k, a i)))
        (((∑ i : Fin k, a i) - (∑ i : Fin k, b i)) /
          ((1 - α) * (∑ i : Fin k, b i) + α * (∑ i : Fin k, a i))) α := by
      have hlin : HasDerivAt
          (fun t : ℝ ↦ (1 - t) * (∑ i : Fin k, b i) + t * (∑ i : Fin k, a i))
          ((∑ i : Fin k, a i) - (∑ i : Fin k, b i)) α := by
        have hraw :=
          (((hasDerivAt_const α (1 : ℝ)).fun_sub (hasDerivAt_id α)).mul_const
            (∑ i : Fin k, b i)).fun_add ((hasDerivAt_id α).mul_const (∑ i : Fin k, a i))
        convert hraw using 1
        · ext t; dsimp
        · ring
      simpa [div_eq_mul_inv] using hlin.log (hsum_pos α hα_mem).ne'
    exact (hd1.sub hd2).sub_const (∑ i : Fin k, w i * Real.log (w i))
  have hg_antitone_Ico : AntitoneOn g (Set.Ico (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
      (hg_cont.mono Set.Ico_subset_Icc_self) ?_ ?_
    · rw [interior_Ico]
      intro α hα
      exact (hg_deriv α ⟨hα.1.le, hα.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro α hα
      have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
      rw [(hg_deriv α hα_ico).deriv]
      have hlem2 := weighted_ratio_sum_le (fun i ↦ (ha_pos i).le) hb_pos hα.1.le hα.2
      have hterm_eq : ∀ i : Fin k,
          w i * ((a i - b i) / ((1 - α) * b i + α * a i)) =
            (∑ j : Fin k, b j)⁻¹ * ((a i - b i) / ((1 - α) + α * (a i / b i))) := by
        intro i
        have hbne : b i ≠ 0 := (hb_pos i).ne'
        have hsumbne : (∑ j : Fin k, b j) ≠ 0 := hsum_b_pos.ne'
        have hwi : w i = (∑ j : Fin k, b j)⁻¹ * b i := by
          rw [hb_eq i, hsum_b_eq, inv_mul_cancel_left₀ (durationMean_pos hP).ne']
        rw [hwi]
        field_simp [hbne, hsumbne]
      have hsum_term_eq :
          ((∑ i : Fin k, a i) - (∑ i : Fin k, b i)) /
            ((1 - α) * (∑ i : Fin k, b i) + α * (∑ i : Fin k, a i)) =
          (∑ j : Fin k, b j)⁻¹ *
            (((∑ i : Fin k, a i) - (∑ i : Fin k, b i)) /
              ((1 - α) + α * ((∑ i : Fin k, a i) / (∑ i : Fin k, b i)))) := by
        have hsumbne : (∑ j : Fin k, b j) ≠ 0 := hsum_b_pos.ne'
        field_simp [hsumbne]
      simp_rw [hterm_eq, ← Finset.mul_sum, hsum_term_eq, ← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hsum_b_pos.le) (sub_nonpos.mpr hlem2)
  have hg_antitone : AntitoneOn g (Set.Icc (0 : ℝ) 1) := by
    intro α₁ hα₁ α₂ hα₂ hle
    by_cases hα₂1 : α₂ = 1
    · subst hα₂1
      by_cases hα₁1 : α₁ = 1
      · subst hα₁1; exact le_rfl
      · have hα₁_lt : α₁ < 1 := lt_of_le_of_ne hα₁.2 hα₁1
        have ht_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), g t ≤ g α₁ := by
          filter_upwards [Ioo_mem_nhdsLT hα₁_lt] with t ht
          exact hg_antitone_Ico ⟨hα₁.1, hα₁_lt⟩ ⟨hα₁.1.trans ht.1.le, ht.2⟩ ht.1.le
        have hcont_at : ContinuousWithinAt g (Set.Ioo α₁ 1) 1 :=
          (hg_cont 1 ⟨zero_le_one, le_rfl⟩).mono fun x hx ↦ ⟨hα₁.1.trans hx.1.le, hx.2.le⟩
        have hnhds : 𝓝[Set.Ioo α₁ 1] (1 : ℝ) = 𝓝[<] (1 : ℝ) := nhdsWithin_Ioo_eq_nhdsLT hα₁_lt
        rw [ContinuousWithinAt, hnhds] at hcont_at
        exact le_of_tendsto hcont_at ht_ev
    · exact hg_antitone_Ico ⟨hα₁.1, lt_of_le_of_ne hα₁.2 fun h ↦ hα₂1 (le_antisymm hα₂.2 (h ▸ hle))⟩
        ⟨hα₂.1, lt_of_le_of_ne hα₂.2 hα₂1⟩ hle
  intro α₁ hα₁ α₂ hα₂ hle
  have hpos : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < condDepth s₀ P (depthRay θ s α) := by
    intro α hα
    have hint := hray_int α hα
    have hlt : s₀ < lastEvent (depthRay θ s α) :=
      (lastEvent_gt_start_iff_ne_origin hint.1).mpr fun heq ↦
        hint.2 (heq ▸ originEvent_mem_boundaryEventSet s₀)
    rw [condDepth_of_mem hint.1 hlt]
    refine Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos
      (div_pos ?_ (mul_pos (sub_pos.mpr hlt) (hw_pos i))) _
    rw [interEventTime_depthRay]
    exact hterm_pos i α hα
  dsimp only
  rw [← Real.log_le_log_iff (hpos α₂ hα₂) (hpos α₁ hα₁), hlog_eq α₂ hα₂, hlog_eq α₁ hα₁]
  exact hg_antitone hα₁ hα₂ hle

/-- **Property P4 (`\label{thm1}` (iv), `main.tex:175, 509–600`)**: for every
`s ∈ orderedEventSet k s₀` and `α ∈ [0, 1]`,
`D(s; P) ≤ D(Θ_k + α • (s - Θ_k); P)`. -/
theorem productDepth_ray_monotone {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ orderedEventSet k s₀) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    productDepth s₀ P s ≤ productDepth s₀ P (depthRay (centralPoint s₀ P) s α) := by
  by_cases hb : s ∈ boundaryEventSet k s₀
  · rw [productDepth_eq_zero_of_mem_boundaryEventSet hP hb]
    exact productDepth_nonneg hP _
  · have hint : s ∈ orderedEventSet k s₀ \ boundaryEventSet k s₀ := ⟨hs, hb⟩
    let θ := centralPoint s₀ P
    have hM_eq : s₀ + durationMean s₀ P = expectedLastEvent P :=
      (expectedLastEvent_eq_start_add_durationMean s₀
        (hP.memLp_duration.integrable one_le_two)).symm
    have hray_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        depthRay θ s t ∈ orderedEventSet k s₀ \ boundaryEventSet k s₀ := by
      intro t ht
      by_cases ht1 : t = 1
      · subst ht1; simpa using hint
      · exact depthRay_mem_interior_of_lt_one (centralPoint_mem_interior hP) hs ht.1
          (lt_of_le_of_ne ht.2 ht1)
    have hprod_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        productDepth s₀ P (depthRay θ s t) =
          (marginalMahalanobisDepth s₀ P (lastEvent (depthRay θ s t)) ^
            (|lastEvent (depthRay θ s t) - expectedLastEvent P| /
              (expectedLastEvent P - s₀))) *
          condDepth s₀ P (depthRay θ s t) := by
      intro t ht
      have ht_int := hray_int t ht
      have hlt : s₀ < lastEvent (depthRay θ s t) :=
        (lastEvent_gt_start_iff_ne_origin ht_int.1).mpr fun heq ↦
          ht_int.2 (heq ▸ originEvent_mem_boundaryEventSet s₀)
      rw [productDepth_of_mem ht_int.1 hlt, genProductDepth_def, hM_eq]
    have hmarg_anti := marginalRayFactor_antitoneOn hP s hα ⟨zero_le_one, le_rfl⟩ hα.2
    have hcond_anti := condDepth_ray_antitoneOn hP hint hα ⟨zero_le_one, le_rfl⟩ hα.2
    have hmarg_nn : 0 ≤ marginalMahalanobisDepth s₀ P
        (lastEvent (depthRay (centralPoint s₀ P) s α)) ^
          (|lastEvent (depthRay (centralPoint s₀ P) s α) - expectedLastEvent P| /
            (expectedLastEvent P - s₀)) := by
      rw [marginalMahalanobisDepth_def]
      exact Real.rpow_nonneg (mahalanobisDepth1D_pos hP.variance_pos _).le _
    have hcond_nn : 0 ≤ condDepth s₀ P (depthRay (centralPoint s₀ P) s 1) := condDepth_nonneg hP _
    dsimp only at hmarg_anti hcond_anti
    have hmul := mul_le_mul hmarg_anti hcond_anti hcond_nn hmarg_nn
    rw [← hprod_eq 1 ⟨zero_le_one, le_rfl⟩, ← hprod_eq α hα, depthRay_one] at hmul
    exact hmul

/-- Ray antitonicity on `[0, 1]` for all `s ∈ orderedEventSet k s₀`, deduced from
`productDepth_ray_monotone` via Lemma 1 (`rayDepth_antitoneOn_iff`). -/
theorem productDepth_ray_antitoneOn {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ orderedEventSet k s₀) :
    AntitoneOn (fun α ↦ productDepth s₀ P (depthRay (centralPoint s₀ P) s α))
      (Set.Icc (0 : ℝ) 1) :=
  (rayDepth_antitoneOn_iff (productDepth s₀ P) (centralPoint_mem_orderedEventSet hP)).mp
    (fun _ hx _ hα ↦ productDepth_ray_monotone hP hx hα) s hs

end PropertyP4

/-! ### Combined Theorem 1 -/

section MainTheorem

/-- **Theorem 1 (`\label{thm1}`, `main.tex:166–177`)**: for any probability distribution `P` on
`EuclideanSpace ℝ (Fin k)` satisfying `IsPointProcessDist s₀ P`, the Product Depth
`productDepth s₀ P` takes values in `[0, 1]` and satisfies all four properties:
- **(i) P1**: continuous on $\mathbb{S}_k \setminus \{\mathbf{s}_0\}$, vanishes as
  $\|\mathbf{s}_k\| \to \infty$, and vanishes identically on $\mathbb{B}_k$;
- **(ii) P2**: maximized over $\mathbb{S}_k$ at $\Theta_k = \mathrm{centralPoint}\;s_0\;P$ with
  value `1`;
- **(iii) P3**: invariant under positive scaling and real shift
  `(s_k, s_0) ↦ (a • s_k + b, a * s_0 + b)` for `a > 0`, `b ∈ ℝ`;
- **(iv) P4**: decreases monotonically along every ray $\Theta_k + \alpha(\mathbf{s}_k - \Theta_k)$
  (`α ∈ [0, 1]`) away from $\Theta_k$. -/
theorem productDepth_properties {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    (∀ s, productDepth s₀ P s ∈ Set.Icc (0 : ℝ) 1) ∧
    (ContinuousOn (productDepth s₀ P) (orderedEventSet k s₀ \ {originEvent k s₀}) ∧
      Tendsto (productDepth s₀ P) (Bornology.cobounded (EuclideanSpace ℝ (Fin k))) (𝓝 0) ∧
      ∀ s ∈ boundaryEventSet k s₀, productDepth s₀ P s = 0) ∧
    (IsGreatest (productDepth s₀ P '' orderedEventSet k s₀)
      (productDepth s₀ P (centralPoint s₀ P)) ∧
      productDepth s₀ P (centralPoint s₀ P) = 1) ∧
    (∀ {a b : ℝ}, 0 < a → ∀ s : EuclideanSpace ℝ (Fin k),
      productDepth (a * s₀ + b) (P.map (affineEventMap k a b)) (affineEventMap k a b s) =
        productDepth s₀ P s) ∧
    (∀ s ∈ orderedEventSet k s₀, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      productDepth s₀ P s ≤ productDepth s₀ P (depthRay (centralPoint s₀ P) s α)) := by
  refine ⟨fun s ↦ ⟨productDepth_nonneg hP s, productDepth_le_one hP s⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨continuousOn_productDepth_sdiff_origin hP,
      tendsto_productDepth_cobounded hP,
      fun s hs ↦ productDepth_eq_zero_of_mem_boundaryEventSet hP hs⟩
  · exact ⟨productDepth_centralPoint_isGreatest hP, productDepth_centralPoint_eq_one hP⟩
  · intro a b ha s
    exact productDepth_affine_invariance ha hP s
  · intro s hs α hα
    exact productDepth_ray_monotone hP hs hα

end MainTheorem

end Papers.arxiv_2511_19375
