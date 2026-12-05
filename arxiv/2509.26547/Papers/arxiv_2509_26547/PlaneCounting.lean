module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Tolsa, "Riesz transforms and the
   BAUPP and BWGL criteria for uniform rectifiability", arXiv:2509.26547v1,
   https://arxiv.org/abs/2509.26547v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26547.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Parallel-Plane Count Bounds and Monotone Plateau Extraction for arXiv:2509.26547

Uniform plane-count bounds and top-down monotone plane-family nesting with pigeonhole plateaus
for the formalization of Xavier Tolsa's paper *Riesz transforms and the BAUPP and BWGL criteria
for uniform rectifiability* (`arXiv:2509.26547`, Section 2).

## Main declarations

* `Papers.«arxiv-2509.26547».bauppPlaneCountBound`: explicit plane-count bound $C_1(n, C)$
  independent of the bilateral approximation tolerance $\varepsilon$.
* `Papers.«arxiv-2509.26547».exists_baupp_separated_card_le`: uniform separation bound for
  parallel planes in a $\mathrm{BAUPP}(\varepsilon)$ approximation.
* `Papers.«arxiv-2509.26547».exists_monotone_finset_plateau` and
  `Papers.«arxiv-2509.26547».exists_dyadic_baupp_plateau`: monotone plane-family nesting and
  pigeonhole plateau extraction along dyadic ancestors.

## Source correspondence

* `BAUP-BWGL.tex` (`arXiv:2509.26547`, Section 2 lines 389–433).

## Formalization notes

See `README.md#formalization-notes` (Item 3): `exists_dyadic_baupp_plateau` covers
`0 ≤ j ≤ m` (`j = 0` included) so that $I_Q \subset I_{Q^{(1)}} \subset \dots \subset I_{Q^{(m)}}$.
-/

public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_26547

/-! ### 1. Uniform Plane-Count Bound Independent of `ε` -/

section PlaneCountBound

/-- Explicit plane-count bound $C_1(n, C) = \lceil C^2 \cdot 40^n \rceil$ independent of the
bilateral approximation tolerance $\varepsilon$. -/
noncomputable def bauppPlaneCountBound (n : ℕ) (C : ℝ) : ℕ :=
  Nat.ceil (C ^ 2 * (40 : ℝ) ^ n)

/-- Definitional expansion of `Papers.«arxiv-2509.26547».bauppPlaneCountBound`. -/
theorem bauppPlaneCountBound_def (n : ℕ) (C : ℝ) :
    bauppPlaneCountBound n C = Nat.ceil (C ^ 2 * (40 : ℝ) ^ n) := by rfl

/-- Positivity `1 ≤ bauppPlaneCountBound n C` whenever `0 < C`. -/
theorem bauppPlaneCountBound_pos (n : ℕ) {C : ℝ} (hC : 0 < C) :
    1 ≤ bauppPlaneCountBound n C :=
  Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))

/-- Volume lower bound on the cardinality of a $\rho$-net covering a closed $n$-ball of
radius $R > 0$ in $\mathbb{R}^n$. -/
theorem card_maximal_separated_disk_ge {n : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin n)} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    {U : Finset (EuclideanSpace ℝ (Fin n))}
    (hcov : ∀ u ∈ Metric.closedBall u₀ R, ∃ v ∈ U, dist u v < ρ) :
    R ^ n ≤ (U.card : ℝ) * ρ ^ n := by
  have hsub : Metric.ball u₀ R ⊆ ⋃ v ∈ U, Metric.ball v ρ := fun u hu ↦ by
    obtain ⟨v, hvU, huv⟩ := hcov u (Metric.ball_subset_closedBall hu)
    exact mem_iUnion₂.mpr ⟨v, hvU, Metric.mem_ball.mpr huv⟩
  have hvol : volume (Metric.ball u₀ R) ≤ ∑ v ∈ U, volume (Metric.ball v ρ) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le U fun v ↦ Metric.ball v ρ)
  simp_rw [Measure.addHaar_ball_of_pos volume u₀ hR,
    Measure.addHaar_ball_of_pos volume _ hρ, finrank_euclideanSpace_fin,
    Finset.sum_const, nsmul_eq_mul] at hvol
  have hle_enn : ENNReal.ofReal (R ^ n) ≤ ENNReal.ofReal ((U.card : ℝ) * ρ ^ n) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact (ENNReal.mul_le_mul_iff_left
      (measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) 0 zero_lt_one).ne'
      (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))).ne).mp
      (by simpa [mul_assoc] using hvol)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn

/-- Pointwise target-to-approximant distance bound from a bilateral approximation error bound. -/
theorem infDist_target_le_of_bilateral {m : ℕ}
    {E H : Set (EuclideanSpace ℝ (Fin m))} {x₀ : EuclideanSpace ℝ (Fin m)}
    {r ε : ℝ} (hH : H.Nonempty) (hr : 0 < r) (herr : bilateralApproxError E x₀ r H ≤ ε)
    {y : EuclideanSpace ℝ (Fin m)} (hyE : y ∈ E) (hyB : y ∈ Metric.ball x₀ r) :
    Metric.infDist y H ≤ ε * r := by
  obtain ⟨w₀, hw₀⟩ := hH
  have hnonneg2 : 0 ≤ ⨆ z ∈ H ∩ Metric.ball x₀ r, Metric.infDist z E / r :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ div_nonneg Metric.infDist_nonneg hr.le
  have hbdd : BddAbove (Set.range fun z : EuclideanSpace ℝ (Fin m) ↦
      ⨆ (_ : z ∈ E ∩ Metric.ball x₀ r), Metric.infDist z H / r) := by
    refine ⟨max 0 ((r + dist x₀ w₀) / r), ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    by_cases hz : z ∈ E ∩ Metric.ball x₀ r
    · rw [ciSup_pos hz]
      refine le_trans ?_ (le_max_right _ _)
      refine div_le_div_of_nonneg_right ?_ hr.le
      calc Metric.infDist z H ≤ dist z w₀ := Metric.infDist_le_dist_of_mem hw₀
        _ ≤ dist z x₀ + dist x₀ w₀ := dist_triangle z x₀ w₀
        _ ≤ r + dist x₀ w₀ := by linarith [Metric.mem_ball.mp hz.2]
    · rw [ciSup_neg hz, Real.sSup_empty]
      exact le_max_left (0 : ℝ) _
  have h1 : Metric.infDist y H / r ≤
      ⨆ (_ : y ∈ E ∩ Metric.ball x₀ r), Metric.infDist y H / r := by
    rw [ciSup_pos ⟨hyE, hyB⟩]
  have hdiv : Metric.infDist y H / r ≤ ε := by
    rw [bilateralApproxError_def] at herr
    linarith [h1.trans (le_ciSup hbdd y)]
  exact (div_le_iff₀ hr).mp hdiv

/-- Pointwise approximant-to-target distance bound from a bilateral approximation error bound. -/
theorem infDist_source_le_of_bilateral {m : ℕ}
    {E H : Set (EuclideanSpace ℝ (Fin m))} {x₀ : EuclideanSpace ℝ (Fin m)}
    {r ε : ℝ} (hx₀ : x₀ ∈ E) (hr : 0 < r) (herr : bilateralApproxError E x₀ r H ≤ ε)
    {w : EuclideanSpace ℝ (Fin m)} (hwH : w ∈ H) (hwB : w ∈ Metric.ball x₀ r) :
    Metric.infDist w E ≤ ε * r := by
  have hbdd : BddAbove (Set.range fun z : EuclideanSpace ℝ (Fin m) ↦
      ⨆ (_ : z ∈ H ∩ Metric.ball x₀ r), Metric.infDist z E / r) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    by_cases hz : z ∈ H ∩ Metric.ball x₀ r
    · rw [ciSup_pos hz]
      exact (div_le_one hr).mpr
        ((Metric.infDist_le_dist_of_mem hx₀).trans (Metric.mem_ball.mp hz.2).le)
    · rw [ciSup_neg hz, Real.sSup_empty]
      exact zero_le_one
  have hnonneg1 : 0 ≤ ⨆ z ∈ E ∩ Metric.ball x₀ r, Metric.infDist z H / r :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ div_nonneg Metric.infDist_nonneg hr.le
  have h1 : Metric.infDist w E / r ≤
      ⨆ (_ : w ∈ H ∩ Metric.ball x₀ r), Metric.infDist w E / r := by
    rw [ciSup_pos ⟨hwH, hwB⟩]
  have hdiv : Metric.infDist w E / r ≤ ε := by
    rw [bilateralApproxError_def] at herr
    linarith [h1.trans (le_ciSup hbdd w)]
  exact (div_le_iff₀ hr).mp hdiv

/-- Vertical coordinate deviation bound for an aligned hyperplane meeting $B(x_0, \rho)$. -/
theorem height_diff_le_of_mem_ball {n : ℕ}
    {I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))))}
    {Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))) → ℝ}
    (halign : ∀ L ∈ I, Φ '' (L : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (EuclideanSpace.hyperplane n (h L) : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hLI : L ∈ I)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ}
    (hne : ((L : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball x₀ ρ).Nonempty) :
    |h L - (Φ x₀) (Fin.last n)| ≤ ρ := by
  obtain ⟨z, hzL, hzB⟩ := hne
  have hΦz : Φ z ∈ (EuclideanSpace.hyperplane n (h L) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [← halign L hLI]; exact mem_image_of_mem Φ hzL
  rw [SetLike.mem_coe, EuclideanSpace.mem_hyperplane_iff] at hΦz
  rw [← hΦz]
  have h1 : |(Φ z) (Fin.last n) - (Φ x₀) (Fin.last n)| ≤ dist (Φ z) (Φ x₀) := by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Φ z - Φ x₀) (Fin.last n)
  rw [Φ.dist_map] at h1
  exact h1.trans (Metric.mem_ball.mp hzB).le

/-- Uniform plane-count bound independent of $\varepsilon$: for any $(n, C)$-Ahlfors–David
regular measure $\mu$ and any parallel family $\mathcal{I}$ achieving
$\mathrm{BAUPP}(\varepsilon)$ ($\varepsilon \le 1/32$) on $B(x_0, r)$, at most
`bauppPlaneCountBound n C` planes in $\mathcal{I}$ meeting $B(x_0, 3r/4)$ can have pairwise
vertical separation at least $5\varepsilon r$. -/
theorem exists_baupp_separated_card_le {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsADRegularMeasureWith n C μ)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ μ.support)
    {r ε : ℝ} (hr : 0 < r) (hr_diam : ENNReal.ofReal r ≤ Metric.ediam μ.support)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 32)
    {I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))))}
    (hI : IsBilateralPlaneFamilyApprox n μ.support x₀ r ε I)
    (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))) → ℝ)
    (halign : ∀ L ∈ I, Φ '' (L : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (EuclideanSpace.hyperplane n (h L) : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {T : Finset ℝ}
    (hT_mem : ∀ t ∈ T, ∃ L ∈ I, h L = t ∧
      ((L : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball x₀ (3 * r / 4)).Nonempty)
    (hT_sep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → 5 * ε * r ≤ |t₁ - t₂|) :
    T.card ≤ bauppPlaneCountBound n C := by
  classical
  have hC := hμ.pos_constant
  let u₀ : EuclideanSpace ℝ (Fin n) := (Φ x₀).initCoords
  obtain ⟨U_disk, hU_sub, hU_sep, hU_cov⟩ :=
    exists_finset_maximal_separated (isCompact_closedBall u₀ (r / 4))
      (by positivity : 0 < 5 * ε * r)
  have hU_card : (r / 4) ^ n ≤ (U_disk.card : ℝ) * (5 * ε * r) ^ n :=
    card_maximal_separated_disk_ge (by positivity) (by positivity) hU_cov
  have hp_dist_le : ∀ q ∈ U_disk ×ˢ T,
      dist (q.1.snocCoords q.2) (Φ x₀) ≤ (13 / 16 : ℝ) * r := by
    intro q hq
    obtain ⟨huU, htT⟩ := Finset.mem_product.mp hq
    obtain ⟨L, hLI, hLt, hne⟩ := hT_mem q.2 htT
    have ht_diff : |q.2 - (Φ x₀) (Fin.last n)| ≤ 3 * r / 4 :=
      hLt ▸ height_diff_le_of_mem_ball halign hLI hne
    rw [← sq_le_sq₀ dist_nonneg (by positivity)]
    have hsq : dist (q.1.snocCoords q.2) (Φ x₀) ^ 2 =
        dist q.1 u₀ ^ 2 + (q.2 - (Φ x₀) (Fin.last n)) ^ 2 := by
      dsimp [u₀]
      conv_lhs => rw [← EuclideanSpace.snocCoords_initCoords_last (Φ x₀)]
      exact EuclideanSpace.dist_sq_snocCoords q.1 (Φ x₀).initCoords q.2 ((Φ x₀) (Fin.last n))
    have hu_d : dist q.1 u₀ ^ 2 ≤ (r / 4) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.mp (hU_sub huU)) 2
    have ht_d : (q.2 - (Φ x₀) (Fin.last n)) ^ 2 ≤ (3 * r / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht_diff 2
    nlinarith [sq_nonneg r]
  have hex_y : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      ∃ y : EuclideanSpace ℝ (Fin (n + 1)),
        q ∈ U_disk ×ˢ T → y ∈ μ.support ∧ dist (Φ y) (q.1.snocCoords q.2) ≤ 2 * ε * r := by
    intro q
    by_cases hq : q ∈ U_disk ×ˢ T
    · obtain ⟨_, htT⟩ := Finset.mem_product.mp hq
      obtain ⟨L, hLI, hLt, _⟩ := hT_mem q.2 htT
      have hp_hyp : q.1.snocCoords q.2 ∈ Φ '' (L : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
        rw [halign L hLI, SetLike.mem_coe, EuclideanSpace.mem_hyperplane_iff]
        simp [hLt]
      obtain ⟨w, hwL, hwp⟩ := hp_hyp
      have hwI : w ∈ planeFamilyUnion I := mem_planeFamilyUnion_iff.mpr ⟨L, hLI, hwL⟩
      have hwB : w ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, ← Φ.dist_map, hwp]
        linarith [hp_dist_le q hq]
      have hinf : Metric.infDist w μ.support < 2 * ε * r :=
        (infDist_source_le_of_bilateral hx₀ hr hI.2.2.2 hwI hwB).trans_lt
          (by linarith [mul_pos hε_pos hr])
      obtain ⟨y, hyS, hwy⟩ := (Metric.infDist_lt_iff ⟨x₀, hx₀⟩).mp hinf
      refine ⟨y, fun _ ↦ ⟨hyS, ?_⟩⟩
      rw [← hwp, Φ.dist_map, dist_comm]
      exact hwy.le
    · exact ⟨x₀, fun h ↦ (hq h).elim⟩
  choose y hy_spec using hex_y
  let P : Finset (EuclideanSpace ℝ (Fin n) × ℝ) := U_disk ×ˢ T
  have hball_sub : ∀ q ∈ P, Metric.ball (y q) (ε * r / 2) ⊆ Metric.ball x₀ r := by
    intro q hq z hz
    rw [Metric.mem_ball] at hz ⊢
    have h1 : dist (y q) x₀ ≤ dist (Φ (y q)) (q.1.snocCoords q.2) +
        dist (q.1.snocCoords q.2) (Φ x₀) := by
      rw [← Φ.dist_map (y q) x₀]; exact dist_triangle _ _ _
    have hεr : ε * r ≤ (1 / 32 : ℝ) * r := mul_le_mul_of_nonneg_right hε_le hr.le
    linarith [dist_triangle z (y q) x₀, (hy_spec q hq).2, hp_dist_le q hq]
  have hdisj : (↑P : Set (EuclideanSpace ℝ (Fin n) × ℝ)).PairwiseDisjoint
      (fun q ↦ Metric.ball (y q) (ε * r / 2)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    have hp_sep : 5 * ε * r ≤ dist (q₁.1.snocCoords q₁.2) (q₂.1.snocCoords q₂.2) := by
      rw [← sq_le_sq₀ (by positivity) dist_nonneg, EuclideanSpace.dist_sq_snocCoords]
      by_cases ht : q₁.2 = q₂.2
      · have hu : q₁.1 ≠ q₂.1 := fun h1 ↦ hne (Prod.ext h1 ht)
        have h1 := pow_le_pow_left₀ (by positivity)
          (hU_sep q₁.1 (Finset.mem_product.mp hq₁).1 q₂.1 (Finset.mem_product.mp hq₂).1 hu) 2
        nlinarith [sq_nonneg (q₁.2 - q₂.2)]
      · have h1 := pow_le_pow_left₀ (by positivity)
          (hT_sep q₁.2 (Finset.mem_product.mp hq₁).2 q₂.2 (Finset.mem_product.mp hq₂).2 ht) 2
        rw [sq_abs] at h1
        nlinarith [sq_nonneg (dist q₁.1 q₂.1)]
    have hy_sep : ε * r ≤ dist (y q₁) (y q₂) := by
      have htri1 : dist (q₁.1.snocCoords q₁.2) (q₂.1.snocCoords q₂.2) ≤
          dist (Φ (y q₁)) (q₁.1.snocCoords q₁.2) + dist (Φ (y q₁)) (q₂.1.snocCoords q₂.2) := by
        rw [dist_comm (Φ (y q₁)) (q₁.1.snocCoords q₁.2)]; exact dist_triangle _ _ _
      have htri2 : dist (Φ (y q₁)) (q₂.1.snocCoords q₂.2) ≤
          dist (y q₁) (y q₂) + dist (Φ (y q₂)) (q₂.1.snocCoords q₂.2) := by
        rw [← Φ.dist_map (y q₁) (y q₂)]; exact dist_triangle _ _ _
      linarith [(hy_spec q₁ hq₁).2, (hy_spec q₂ hq₂).2]
    have htri_z := dist_triangle (y q₁) z (y q₂)
    rw [dist_comm (y q₁) z] at htri_z
    linarith [Metric.mem_ball.mp hz₁, Metric.mem_ball.mp hz₂]
  have hmeas_sum : (P.card : ℝ) * (C⁻¹ * (ε * r / 2) ^ n) ≤ C * r ^ n := by
    have hrad_diam : ENNReal.ofReal (ε * r / 2) ≤ Metric.ediam μ.support :=
      (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hr_diam
    have h1 : ∑ q ∈ P, ENNReal.ofReal (C⁻¹ * (ε * r / 2) ^ n) ≤ ENNReal.ofReal (C * r ^ n) :=
      (Finset.sum_le_sum fun q hq ↦ hμ.lower_bound (hy_spec q hq).1 (by positivity) hrad_diam).trans
        ((measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm.trans_le
          ((measure_mono (iUnion₂_subset hball_sub)).trans
            (hμ.upper_bound hx₀ hr hr_diam)))
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hcard_prod : (P.card : ℝ) = (U_disk.card : ℝ) * (T.card : ℝ) := by
    dsimp [P]; rw [Finset.card_product, Nat.cast_mul]
  have hU_lower : 1 ≤ (U_disk.card : ℝ) * (20 : ℝ) ^ n * ε ^ n := by
    have h4 : r ^ n ≤ (U_disk.card : ℝ) * (20 : ℝ) ^ n * ε ^ n * r ^ n := by
      calc r ^ n = (4 : ℝ) ^ n * (r / 4) ^ n := by rw [← mul_pow]; ring
        _ ≤ (4 : ℝ) ^ n * ((U_disk.card : ℝ) * (5 * ε * r) ^ n) :=
            mul_le_mul_of_nonneg_left hU_card (by positivity)
        _ = (U_disk.card : ℝ) * ((4 : ℝ) ^ n * (5 * ε * r) ^ n) := by ring
        _ = (U_disk.card : ℝ) * (((4 : ℝ) * (5 * ε * r)) ^ n) := by rw [← mul_pow]
        _ = (U_disk.card : ℝ) * (20 : ℝ) ^ n * ε ^ n * r ^ n := by
            rw [show (4 : ℝ) * (5 * ε * r) = 20 * ε * r by ring, mul_pow, mul_pow]; ring
    exact le_of_mul_le_mul_right (by simpa using h4) (pow_pos hr n)
  have hT_le : (T.card : ℝ) ≤ C ^ 2 * (40 : ℝ) ^ n := by
    have hmul : (T.card : ℝ) * ((U_disk.card : ℝ) * (20 : ℝ) ^ n * ε ^ n) * r ^ n ≤
        (C ^ 2 * (40 : ℝ) ^ n) * r ^ n := by
      calc (T.card : ℝ) * ((U_disk.card : ℝ) * (20 : ℝ) ^ n * ε ^ n) * r ^ n
          = (C * (40 : ℝ) ^ n) *
              (((U_disk.card : ℝ) * (T.card : ℝ)) * (C⁻¹ * (ε * r / 2) ^ n)) := by
            have h40 : (40 : ℝ) ^ n * (ε * r / 2) ^ n = (20 : ℝ) ^ n * ε ^ n * r ^ n := by
              rw [← mul_pow, show (40 : ℝ) * (ε * r / 2) = 20 * ε * r by ring, mul_pow, mul_pow]
            calc (T.card : ℝ) * ((U_disk.card : ℝ) * (20 : ℝ) ^ n * ε ^ n) * r ^ n
                = (C * C⁻¹) * ((U_disk.card : ℝ) * (T.card : ℝ)) *
                    ((20 : ℝ) ^ n * ε ^ n * r ^ n) := by
                  rw [mul_inv_cancel₀ hC.ne']; ring
              _ = (C * (40 : ℝ) ^ n) *
                    (((U_disk.card : ℝ) * (T.card : ℝ)) * (C⁻¹ * (ε * r / 2) ^ n)) := by
                  rw [← h40]; ring
        _ ≤ (C * (40 : ℝ) ^ n) * (C * r ^ n) :=
            mul_le_mul_of_nonneg_left (hcard_prod ▸ hmeas_sum) (by positivity)
        _ = (C ^ 2 * (40 : ℝ) ^ n) * r ^ n := by ring
    have h1 := le_of_mul_le_mul_right hmul (pow_pos hr n)
    have hT_nn : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hU_lower hT_nn]
  rw [bauppPlaneCountBound_def]
  exact_mod_cast hT_le.trans (Nat.le_ceil _)

end PlaneCountBound

/-! ### 2. Top-Down Monotone Plane-Family Nesting and Pigeonhole Plateau -/

section MonotonePlateau

private lemma exists_maximal_separated_plane_sub {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsADRegularMeasureWith n C μ)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ μ.support)
    {r ε : ℝ} (hr : 0 < r) (hr_diam : ENNReal.ofReal r ≤ Metric.ediam μ.support)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 32)
    {I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))))}
    (hpar : ∀ L₁ ∈ I, ∀ L₂ ∈ I, L₁.direction = L₂.direction)
    (hI : IsBilateralPlaneFamilyApprox n μ.support x₀ r ε I) :
    ∃ (I_top : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))))),
      (↑I_top : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ⊆ I ∧
      I_top.Nonempty ∧
      I_top.card ≤ bauppPlaneCountBound n C ∧
      (∀ L₁ ∈ I_top, ∀ L₂ ∈ I_top, L₁.direction = L₂.direction) ∧
      (∀ L ∈ I_top, (L : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty ∧
        Module.finrank ℝ L.direction = n) ∧
      bilateralApproxError μ.support x₀ ((5 / 8 : ℝ) * r) (planeFamilyUnion (↑I_top)) ≤ 16 * ε := by
  classical
  obtain ⟨Φ, h, halign⟩ := exists_linearIsometryEquiv_parallel_hyperplanes hI.1 hI.2.1 hpar
  let I_near : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :=
    {L ∈ I | ((L : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball x₀ (3 * r / 4)).Nonempty}
  have hI_near_ne : I_near.Nonempty := by
    have hinf : Metric.infDist x₀ (planeFamilyUnion I) < r / 2 :=
      (infDist_target_le_of_bilateral (hI.2.2.1.mono inter_subset_left) hr hI.2.2.2
        hx₀ (Metric.mem_ball_self hr)).trans_lt (by nlinarith)
    obtain ⟨w, hwI, hxw⟩ :=
      (Metric.infDist_lt_iff (hI.2.2.1.mono inter_subset_left)).mp hinf
    obtain ⟨L, hLI, hwL⟩ := mem_planeFamilyUnion_iff.mp hwI
    exact ⟨L, hLI, w, hwL, Metric.mem_ball.mpr (by rw [dist_comm]; linarith)⟩
  let H_near : Set ℝ := h '' I_near
  have hH_ne : H_near.Nonempty := hI_near_ne.image h
  let K : ℕ := bauppPlaneCountBound n C
  have hK_pos : 1 ≤ K := bauppPlaneCountBound_pos n hμ.pos_constant
  let Good : ℕ → Prop := fun k ↦ ∃ T : Finset ℝ, (↑T : Set ℝ) ⊆ H_near ∧ T.card = k ∧
    ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → 5 * ε * r ≤ |t₁ - t₂|
  let S_cards : Finset ℕ := (Finset.range (K + 1)).filter Good
  have h1_mem : 1 ∈ S_cards := by
    obtain ⟨t₀, ht₀⟩ := hH_ne
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), {t₀}, ?_,
      Finset.card_singleton t₀, fun t₁ h1 t₂ h2 hne ↦ (hne (by simp_all)).elim⟩
    exact Finset.coe_singleton t₀ ▸ singleton_subset_iff.mpr ht₀
  let k_max : ℕ := S_cards.max' ⟨1, h1_mem⟩
  have hk_max_mem : k_max ∈ S_cards := Finset.max'_mem S_cards ⟨1, h1_mem⟩
  obtain ⟨hk_lt, T, hT_sub, hT_card, hT_sep⟩ := Finset.mem_filter.mp hk_max_mem
  have hT_cov : ∀ s ∈ H_near, ∃ t ∈ T, |s - t| < 5 * ε * r := by
    intro s hs
    by_contra! hall
    have hs_notMem : s ∉ T := fun hsT ↦ by
      have := hall s hsT; rw [sub_self, abs_zero] at this; linarith [mul_pos hε_pos hr]
    let T' : Finset ℝ := insert s T
    have hT'_sub : (↑T' : Set ℝ) ⊆ H_near := by
      rw [Finset.coe_insert]; exact insert_subset hs hT_sub
    have hT'_sep : ∀ t₁ ∈ T', ∀ t₂ ∈ T', t₁ ≠ t₂ → 5 * ε * r ≤ |t₁ - t₂| := by
      intro t₁ ht₁ t₂ ht₂ hne
      rcases Finset.mem_insert.mp ht₁ with rfl | ht₁' <;>
        rcases Finset.mem_insert.mp ht₂ with rfl | ht₂'
      · exact (hne rfl).elim
      · exact hall t₂ ht₂'
      · rw [abs_sub_comm]; exact hall t₁ ht₁'
      · exact hT_sep t₁ ht₁' t₂ ht₂' hne
    have hT'_mem : ∀ t ∈ T', ∃ L ∈ I, h L = t ∧
        ((L : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball x₀ (3 * r / 4)).Nonempty := by
      intro t ht
      obtain ⟨L, ⟨hLI, hLball⟩, rfl⟩ := hT'_sub ht
      exact ⟨L, hLI, rfl, hLball⟩
    have hT'_le : T'.card ≤ K :=
      exists_baupp_separated_card_le hμ hx₀ hr hr_diam hε_pos hε_le hI Φ h halign
        hT'_mem hT'_sep
    have hT'_card : T'.card = k_max + 1 := by
      rw [Finset.card_insert_of_notMem hs_notMem, hT_card]
    have hmem' : k_max + 1 ∈ S_cards :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), T', hT'_sub, hT'_card, hT'_sep⟩
    have := Finset.le_max' S_cards (k_max + 1) hmem'
    omega
  have hex_L : ∀ t : ℝ, ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      t ∈ T → L ∈ I ∧ h L = t ∧
        ((L : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball x₀ (3 * r / 4)).Nonempty := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨L, ⟨hLI, hLball⟩, hLt⟩ := hT_sub ht
      exact ⟨L, fun _ ↦ ⟨hLI, hLt, hLball⟩⟩
    · exact ⟨Classical.choose hI.1, fun h ↦ (ht h).elim⟩
  choose pickL hpickL using hex_L
  let I_top : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := T.image pickL
  have hI_top_sub : (↑I_top : Set _) ⊆ I := by
    intro L hL
    obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hL)
    exact (hpickL t htT).1
  have h1_le_kmax : 1 ≤ k_max := Finset.le_max' S_cards 1 h1_mem
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hI_top_ne : I_top.Nonempty := hT_ne.image pickL
  have hI_top_card : I_top.card ≤ K := Finset.card_image_le.trans (hT_card ▸ Nat.lt_succ_iff.mp
    (Finset.mem_range.mp hk_lt))
  have herr_top :
      bilateralApproxError μ.support x₀ ((5 / 8 : ℝ) * r) (planeFamilyUnion (↑I_top)) ≤ 16 * ε := by
    rw [bilateralApproxError_def]
    have hdir1 : (⨆ y ∈ μ.support ∩ Metric.ball x₀ ((5 / 8 : ℝ) * r),
        Metric.infDist y (planeFamilyUnion (↑I_top)) / ((5 / 8 : ℝ) * r)) ≤ 12 * ε := by
      refine Real.iSup_le (fun y ↦ Real.iSup_le (fun hy ↦ ?_) (by positivity))
        (by positivity)
      rcases hy with ⟨hyS, hyB2⟩
      have hyB : y ∈ Metric.ball x₀ r := Metric.ball_subset_ball (by linarith) hyB2
      have hinf_y : Metric.infDist y (planeFamilyUnion I) < 2 * ε * r :=
        (infDist_target_le_of_bilateral (hI.2.2.1.mono inter_subset_left) hr
          hI.2.2.2 hyS hyB).trans_lt (by linarith [mul_pos hε_pos hr])
      obtain ⟨w, hwI, hyw⟩ :=
        (Metric.infDist_lt_iff (hI.2.2.1.mono inter_subset_left)).mp hinf_y
      obtain ⟨L, hLI, hwL⟩ := mem_planeFamilyUnion_iff.mp hwI
      have hw_ball34 : w ∈ Metric.ball x₀ (3 * r / 4) := Metric.mem_ball.mpr (by
        have := dist_triangle w y x₀; rw [dist_comm w y] at this
        nlinarith [Metric.mem_ball.mp hyB2, mul_pos hε_pos hr])
      have hhL_mem : h L ∈ H_near := ⟨L, ⟨hLI, w, hwL, hw_ball34⟩, rfl⟩
      obtain ⟨t, htT, hht⟩ := hT_cov (h L) hhL_mem
      have hL'_mem : pickL t ∈ I_top := Finset.mem_image_of_mem pickL htT
      let w' : EuclideanSpace ℝ (Fin (n + 1)) := Φ.symm ((Φ w).initCoords.snocCoords t)
      have hw'_L' : w' ∈ (pickL t : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
        have h1 : Φ w' ∈ Φ '' (pickL t : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
          rw [halign (pickL t) (hpickL t htT).1, SetLike.mem_coe,
            EuclideanSpace.mem_hyperplane_iff]
          simp [w', (hpickL t htT).2.1]
        rcases h1 with ⟨z, hz, hzw⟩
        exact Φ.injective hzw ▸ hz
      have hΦw_last : (Φ w) (Fin.last n) = h L := by
        have h1 : Φ w ∈ (EuclideanSpace.hyperplane n (h L) : Set _) := by
          rw [← halign L hLI]; exact mem_image_of_mem Φ hwL
        exact EuclideanSpace.mem_hyperplane_iff.mp h1
      have hww' : dist w w' < 5 * ε * r := by
        rw [← Φ.dist_map]
        have h2 : Φ w' = (Φ w).initCoords.snocCoords t := Φ.apply_symm_apply _
        rw [h2]
        conv_lhs => arg 1; rw [← EuclideanSpace.snocCoords_initCoords_last (Φ w)]
        rw [dist_eq_norm, ← EuclideanSpace.snocCoords_sub, sub_self, hΦw_last]
        have hnorm : ‖(0 : EuclideanSpace ℝ (Fin n)).snocCoords (h L - t)‖ = |h L - t| := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_snocCoords,
            sq_abs]
          simp
        rw [hnorm]
        exact hht
      have hyw' : Metric.infDist y (planeFamilyUnion (↑I_top)) ≤ 7 * ε * r :=
        (Metric.infDist_le_dist_of_mem (mem_planeFamilyUnion_iff.mpr
          ⟨pickL t, Finset.mem_coe.mpr hL'_mem, hw'_L'⟩)).trans
          ((dist_triangle y w w').trans (by linarith))
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_pos hε_pos hr]
    have hdir2 : (⨆ z ∈ planeFamilyUnion (↑I_top) ∩ Metric.ball x₀ ((5 / 8 : ℝ) * r),
        Metric.infDist z μ.support / ((5 / 8 : ℝ) * r)) ≤ 4 * ε := by
      refine Real.iSup_le (fun z ↦ Real.iSup_le (fun hz ↦ ?_) (by positivity))
        (by positivity)
      rcases hz with ⟨hzI, hzB2⟩
      have hzI' : z ∈ planeFamilyUnion I := planeFamilyUnion_mono hI_top_sub hzI
      have hzB : z ∈ Metric.ball x₀ r := Metric.ball_subset_ball (by linarith) hzB2
      have hinf_z := infDist_source_le_of_bilateral hx₀ hr hI.2.2.2 hzI' hzB
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_pos hε_pos hr]
    linarith
  exact ⟨I_top, hI_top_sub, hI_top_ne, hI_top_card, fun L₁ h1 L₂ h2 ↦ hpar L₁ (hI_top_sub h1) L₂
    (hI_top_sub h2), fun L hL ↦ hI.2.1 L (hI_top_sub hL), herr_top⟩

private theorem cube_sideLength_eq {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) : Q.sideLength = twoScale Q.level := rfl

private lemma cube_ball_eq {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) :
    Q.ball = Metric.ball Q.center (2 * Q.sideLength) := rfl

/-- Scaling relation $\ell(Q^{(k)}) = \ell(Q^{(j)}) 2^{k-j}$ for $j \le k$. -/
theorem ancestor_sideLength_sub {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) {j k : ℕ} (hjk : j ≤ k) :
    (Q.ancestor k).sideLength = (Q.ancestor j).sideLength * (2 : ℝ) ^ (k - j) := by
  simp only [cube_sideLength_eq, DavidSemmesLattice.Cube.ancestor_level,
    show Q.level - (k : ℤ) = (Q.level - (j : ℤ)) - ((k - j : ℕ) : ℤ) by omega,
    twoScale_sub_nat]

private lemma ancestor_ball_subset_succ {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) (j : ℕ) :
    (Q.ancestor j).ball ⊆ (Q.ancestor (j + 1)).ball := by
  intro y hy
  have hsub : (Q.ancestor j).carrier ⊆ (Q.ancestor (j + 1)).carrier := by
    simpa [DavidSemmesLattice.Cube.ancestor_add] using
      (Q.ancestor j).carrier_subset_ancestor 1
  have hc_mem : (Q.ancestor j).center ∈ Metric.ball (Q.ancestor (j + 1)).center
      ((Q.ancestor (j + 1)).sideLength / 16) :=
    (Q.ancestor (j + 1)).carrier_subset_ball_div_sixteen (hsub (Q.ancestor j).center_mem_carrier)
  have hs_succ : (Q.ancestor (j + 1)).sideLength = 2 * (Q.ancestor j).sideLength := by
    rw [ancestor_sideLength_sub Q (Nat.le_succ j), show j + 1 - j = 1 by omega, pow_one, mul_comm]
  rw [cube_ball_eq, Metric.mem_ball] at hy ⊢
  linarith [dist_triangle y (Q.ancestor j).center (Q.ancestor (j + 1)).center,
    Metric.mem_ball.mp hc_mem, (Q.ancestor j).sideLength_pos]

/-- Monotonicity $B_{Q^{(j)}} \subseteq B_{Q^{(j+d)}}$ of dyadic ancestor balls. -/
theorem ancestor_ball_subset_add {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) (j d : ℕ) :
    (Q.ancestor j).ball ⊆ (Q.ancestor (j + d)).ball := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact ih.trans (ancestor_ball_subset_succ Q (j + d))

private lemma ancestor_ball_subset_top_half {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) {j k : ℕ} (hjk : j < k) :
    (Q.ancestor j).ball ⊆
      Metric.ball (Q.ancestor k).center ((5 / 4 : ℝ) * (Q.ancestor k).sideLength) := by
  intro y hy
  have hsub : (Q.ancestor j).carrier ⊆ (Q.ancestor k).carrier := by
    have heq : (Q.ancestor j).ancestor (k - j) = Q.ancestor k := by
      rw [DavidSemmesLattice.Cube.ancestor_add, Nat.add_sub_of_le hjk.le]
    exact heq ▸ (Q.ancestor j).carrier_subset_ancestor (k - j)
  have hc_mem : (Q.ancestor j).center ∈ Metric.ball (Q.ancestor k).center
      ((Q.ancestor k).sideLength / 16) :=
    (Q.ancestor k).carrier_subset_ball_div_sixteen (hsub (Q.ancestor j).center_mem_carrier)
  have hs_le : 2 * (Q.ancestor j).sideLength ≤ (Q.ancestor k).sideLength := by
    rw [ancestor_sideLength_sub Q hjk.le]
    have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k - j) :=
      pow_le_pow_right₀ one_le_two (by omega)
    nlinarith [(Q.ancestor j).sideLength_pos]
  rw [cube_ball_eq, Metric.mem_ball] at hy
  rw [Metric.mem_ball]
  linarith [dist_triangle y (Q.ancestor j).center (Q.ancestor k).center,
    Metric.mem_ball.mp hc_mem, (Q.ancestor k).sideLength_pos, hs_le]

/-- Discrete pigeonhole principle for a monotone sequence of nonempty finite sets
$I_0 \subseteq I_1 \subseteq \dots \subseteq I_m$ with $|I_j| \le K$: if $m \ge (K + 1)(N + 1)$,
there exists $j$ with $j + N < m$ such that $I_j = I_{j+1} = \dots = I_{j+N}$. -/
theorem exists_monotone_finset_plateau {α : Type*} {I : ℕ → Finset α} {K N m : ℕ}
    (hmono : ∀ j, I j ⊆ I (j + 1)) (hpos : ∀ j, 1 ≤ (I j).card)
    (hcard : ∀ j ≤ m, (I j).card ≤ K) (hm : (K + 1) * (N + 1) ≤ m) :
    ∃ j, j + N < m ∧ ∀ k ≤ N, I (j + k) = I j := by
  have hmono_add : ∀ a d, I a ⊆ I (a + d) := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih => rw [← Nat.add_assoc]; exact ih.trans (hmono (a + d))
  by_contra! hcon
  have hgrow : ∀ r ≤ K, r + 1 ≤ (I (r * (N + 1))).card := by
    intro r hr
    induction r with
    | zero => simpa using hpos 0
    | succ r ih =>
      have hrK : r ≤ K := Nat.le_of_succ_le hr
      have hprev : r + 1 ≤ (I (r * (N + 1))).card := ih hrK
      have hlt_m : r * (N + 1) + N < m := by
        have h1 : (r + 1) * (N + 1) ≤ (K + 1) * (N + 1) :=
          Nat.mul_le_mul_right (N + 1) (Nat.le_succ_of_le hr)
        nlinarith
      obtain ⟨k, hkN, hne⟩ := hcon (r * (N + 1)) hlt_m
      have hssub : I (r * (N + 1)) ⊂ I (r * (N + 1) + k) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hmono_add _ k, hne.symm⟩
      have hle_next : I (r * (N + 1) + k) ⊆ I ((r + 1) * (N + 1)) := by
        have heq : (r + 1) * (N + 1) = (r * (N + 1) + k) + (N + 1 - k) := by
          have : (r + 1) * (N + 1) = r * (N + 1) + (N + 1) := by ring
          omega
        rw [heq]; exact hmono_add _ _
      have hlt_card : (I (r * (N + 1))).card < (I ((r + 1) * (N + 1))).card :=
        (Finset.card_lt_card hssub).trans_le (Finset.card_le_card hle_next)
      omega
  have hK_le : K * (N + 1) ≤ m := le_trans (Nat.mul_le_mul_right (N + 1) (Nat.le_succ K)) hm
  have hcontra := (hgrow K le_rfl).trans (hcard (K * (N + 1)) hK_le)
  omega

/-- Top-down monotone plane-family nesting and pigeonhole plateau extraction along the dyadic
ancestors $Q^{(0)}, \dots, Q^{(m)}$ of $Q$. -/
theorem exists_dyadic_baupp_plateau {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} (Q : D.Cube)
    {m N : ℕ} {ε₀ : ℝ}
    (hm : (bauppPlaneCountBound n C + 1) * (N + 1) ≤ m)
    (hε₀_pos : 0 < ε₀) (hε₀_le : 32 * (2 : ℝ) ^ m * ε₀ ≤ 1)
    (hscale : ENNReal.ofReal (2 * (Q.ancestor m).sideLength) ≤ Metric.ediam μ.support)
    (htop : isDyadicBAUPP n μ (Q.ancestor m) ε₀) :
    ∃ (j : ℕ) (I_plat : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))))),
      j + N < m ∧
      I_plat.Nonempty ∧
      I_plat.card ≤ bauppPlaneCountBound n C ∧
      (∀ L₁ ∈ I_plat, ∀ L₂ ∈ I_plat, L₁.direction = L₂.direction) ∧
      (∀ L ∈ I_plat, (L : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty ∧
        Module.finrank ℝ L.direction = n) ∧
      (∀ L ∈ I_plat, ((L : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
        Metric.ball (Q.ancestor j).center (3 * (Q.ancestor j).sideLength)).Nonempty) ∧
      IsBilateralPlaneFamilyApprox n μ.support (Q.ancestor j).center
        (2 * (Q.ancestor j).sideLength) (21 * (2 : ℝ) ^ (m - j) * ε₀) (↑I_plat) ∧
      IsBilateralPlaneFamilyApprox n μ.support (Q.ancestor (j + N)).center
        (2 * (Q.ancestor (j + N)).sideLength) (21 * (2 : ℝ) ^ (m - (j + N)) * ε₀) (↑I_plat) := by
  classical
  have hε₀_le_32 : ε₀ ≤ 1 / 32 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
    nlinarith
  obtain ⟨I_top, hpar, hI_top_raw⟩ := isDyadicBAUPP_iff.mp htop
  obtain ⟨I_top_fin, _, hI_top_ne, hI_top_card, hI_top_par, hI_top_dim, herr_top⟩ :=
    exists_maximal_separated_plane_sub hμ (Q.ancestor m).center_mem_set
      (mul_pos two_pos (Q.ancestor m).sideLength_pos) hscale hε₀_pos hε₀_le_32 hpar hI_top_raw
  let I_fam : ℕ → Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := fun k ↦
    I_top_fin.filter fun L ↦ ((L : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      Metric.ball (Q.ancestor k).center (3 * (Q.ancestor k).sideLength)).Nonempty
  have hmono : ∀ k, I_fam k ⊆ I_fam (k + 1) := by
    intro k L hL
    obtain ⟨hL_top, hL_ball⟩ := Finset.mem_filter.mp hL
    refine Finset.mem_filter.mpr ⟨hL_top, ?_⟩
    obtain ⟨w, hwL, hwB⟩ := hL_ball
    have hsub_ball : Metric.ball (Q.ancestor k).center (3 * (Q.ancestor k).sideLength) ⊆
        Metric.ball (Q.ancestor (k + 1)).center (3 * (Q.ancestor (k + 1)).sideLength) := by
      intro z hz
      have hsub : (Q.ancestor k).carrier ⊆ (Q.ancestor (k + 1)).carrier := by
        simpa [DavidSemmesLattice.Cube.ancestor_add] using
          (Q.ancestor k).carrier_subset_ancestor 1
      have hc := (Q.ancestor (k + 1)).carrier_subset_ball_div_sixteen
        (hsub (Q.ancestor k).center_mem_carrier)
      have hs : (Q.ancestor (k + 1)).sideLength = 2 * (Q.ancestor k).sideLength := by
        rw [ancestor_sideLength_sub Q (Nat.le_succ k), show k + 1 - k = 1 by omega, pow_one,
          mul_comm]
      rw [Metric.mem_ball] at hz hc ⊢
      linarith [dist_triangle z (Q.ancestor k).center (Q.ancestor (k + 1)).center,
        (Q.ancestor k).sideLength_pos]
    exact ⟨w, hwL, hsub_ball hwB⟩
  have happrox_k : ∀ k < m, IsBilateralPlaneFamilyApprox n μ.support (Q.ancestor k).center
      (2 * (Q.ancestor k).sideLength) (21 * (2 : ℝ) ^ (m - k) * ε₀) (↑(I_fam k)) := by
    intro k hkm
    set s_k : ℝ := (Q.ancestor k).sideLength
    set s_m : ℝ := (Q.ancestor m).sideLength
    have hs_k : 0 < s_k := (Q.ancestor k).sideLength_pos
    have hs_m : 0 < s_m := (Q.ancestor m).sideLength_pos
    have hsm_eq : s_m = (2 : ℝ) ^ (m - k) * s_k := by
      dsimp [s_m, s_k]; rw [ancestor_sideLength_sub Q hkm.le, mul_comm]
    have hpow_le : (2 : ℝ) ^ (m - k) ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ one_le_two (Nat.sub_le m k)
    have hI_top_union_ne :
        (planeFamilyUnion
          (↑I_top_fin : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))))).Nonempty := by
      obtain ⟨L₀, hL₀⟩ := hI_top_ne
      obtain ⟨w₀, hw₀⟩ := (hI_top_dim L₀ hL₀).1
      exact ⟨w₀, mem_planeFamilyUnion_iff.mpr ⟨L₀, Finset.mem_coe.mpr hL₀, hw₀⟩⟩
    have hwit_near : ∀ y ∈ μ.support ∩ (Q.ancestor k).ball,
        ∃ L ∈ I_fam k, ∃ w ∈ (L : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          dist y w < 21 * ε₀ * s_m := by
      intro y ⟨hyS, hyB⟩
      have hy_top : y ∈ Metric.ball (Q.ancestor m).center ((5 / 8 : ℝ) * (2 * s_m)) := by
        have h58 : (5 / 8 : ℝ) * (2 * s_m) = (5 / 4 : ℝ) * s_m := by ring
        rw [h58]; exact ancestor_ball_subset_top_half Q hkm hyB
      have hinf_y : Metric.infDist y (planeFamilyUnion (↑I_top_fin)) < 21 * ε₀ * s_m := by
        have h1 := infDist_target_le_of_bilateral hI_top_union_ne
          (by positivity) herr_top hyS hy_top
        have h20 : 16 * ε₀ * ((5 / 8 : ℝ) * (2 * s_m)) = 20 * ε₀ * s_m := by ring
        linarith [mul_pos hε₀_pos hs_m]
      obtain ⟨w, hwI, hyw⟩ := (Metric.infDist_lt_iff hI_top_union_ne).mp hinf_y
      obtain ⟨L, hL_top, hwL⟩ := mem_planeFamilyUnion_iff.mp hwI
      have hw_ball3 : w ∈ Metric.ball (Q.ancestor k).center (3 * s_k) := by
        rw [Metric.mem_ball]; rw [cube_ball_eq, Metric.mem_ball] at hyB
        have h21_le : 21 * (2 : ℝ) ^ (m - k) * ε₀ ≤ 1 := by
          have h1 : (2 : ℝ) ^ (m - k) * ε₀ ≤ (2 : ℝ) ^ m * ε₀ :=
            mul_le_mul_of_nonneg_right hpow_le hε₀_pos.le
          linarith
        have h1 : 21 * ε₀ * s_m ≤ s_k := by
          calc 21 * ε₀ * s_m = (21 * (2 : ℝ) ^ (m - k) * ε₀) * s_k := by rw [hsm_eq]; ring
            _ ≤ 1 * s_k := mul_le_mul_of_nonneg_right h21_le hs_k.le
            _ = s_k := one_mul _
        linarith [dist_triangle w y (Q.ancestor k).center, dist_comm w y]
      have hL_fam : L ∈ I_fam k :=
        Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hL_top, w, hwL, hw_ball3⟩
      exact ⟨L, hL_fam, w, hwL, hyw⟩
    have hdir1_point : ∀ y ∈ μ.support ∩ (Q.ancestor k).ball,
        Metric.infDist y (planeFamilyUnion (↑(I_fam k))) ≤ 21 * ε₀ * s_m := by
      intro y hy
      obtain ⟨L, hL_fam, w, hwL, hyw⟩ := hwit_near y hy
      exact (Metric.infDist_le_dist_of_mem (mem_planeFamilyUnion_iff.mpr
        ⟨L, Finset.mem_coe.mpr hL_fam, hwL⟩)).trans hyw.le
    have hfam_ne : (I_fam k).Nonempty := by
      obtain ⟨L, hL_fam, _⟩ := hwit_near (Q.ancestor k).center
        ⟨(Q.ancestor k).center_mem_set, Metric.mem_ball_self (by positivity)⟩
      exact ⟨L, hL_fam⟩
    have hc_inf : Metric.infDist (Q.ancestor k).center (planeFamilyUnion (↑(I_fam k))) < s_k := by
      refine (hdir1_point (Q.ancestor k).center ⟨(Q.ancestor k).center_mem_set,
        Metric.mem_ball_self (by positivity)⟩).trans_lt ?_
      have h21_lt : 21 * (2 : ℝ) ^ (m - k) * ε₀ < 1 := by
        have h1 : (2 : ℝ) ^ (m - k) * ε₀ ≤ (2 : ℝ) ^ m * ε₀ :=
          mul_le_mul_of_nonneg_right hpow_le hε₀_pos.le
        have h2 : 0 < (2 : ℝ) ^ m * ε₀ := by positivity
        linarith
      calc 21 * ε₀ * s_m = (21 * (2 : ℝ) ^ (m - k) * ε₀) * s_k := by rw [hsm_eq]; ring
        _ < 1 * s_k := mul_lt_mul_of_pos_right h21_lt hs_k
        _ = s_k := one_mul _
    have hfam_union_ne :
        (planeFamilyUnion
          (↑(I_fam k) : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))))).Nonempty := by
      obtain ⟨L₀, hL₀⟩ := hfam_ne
      obtain ⟨w₀, hw₀⟩ := (hI_top_dim L₀ (Finset.mem_filter.mp hL₀).1).1
      exact ⟨w₀, mem_planeFamilyUnion_iff.mpr ⟨L₀, Finset.mem_coe.mpr hL₀, hw₀⟩⟩
    have hfam_ball_ne : (planeFamilyUnion (↑(I_fam k)) ∩ (Q.ancestor k).ball).Nonempty := by
      obtain ⟨w, hwI, hcw⟩ := (Metric.infDist_lt_iff hfam_union_ne).mp hc_inf
      exact ⟨w, hwI, Metric.mem_ball.mpr (by rw [dist_comm]; linarith)⟩
    refine ⟨hfam_ne, fun L hL ↦ hI_top_dim L (Finset.mem_filter.mp (Finset.mem_coe.mp hL)).1,
      hfam_ball_ne, ?_⟩
    rw [bilateralApproxError_def]
    have hsup1 : (⨆ y ∈ μ.support ∩ (Q.ancestor k).ball,
        Metric.infDist y (planeFamilyUnion (↑(I_fam k))) / (2 * s_k)) ≤
        (21 / 2 : ℝ) * (2 : ℝ) ^ (m - k) * ε₀ := by
      refine Real.iSup_le (fun y ↦ Real.iSup_le (fun hy ↦ ?_) (by positivity)) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      calc Metric.infDist y (planeFamilyUnion (↑(I_fam k))) ≤ 21 * ε₀ * s_m := hdir1_point y hy
        _ = (21 / 2 : ℝ) * (2 : ℝ) ^ (m - k) * ε₀ * (2 * s_k) := by rw [hsm_eq]; ring
    have hsup2 : (⨆ z ∈ planeFamilyUnion (↑(I_fam k)) ∩ (Q.ancestor k).ball,
        Metric.infDist z μ.support / (2 * s_k)) ≤ 10 * (2 : ℝ) ^ (m - k) * ε₀ := by
      refine Real.iSup_le (fun z ↦ Real.iSup_le (fun hz ↦ ?_) (by positivity)) (by positivity)
      rcases hz with ⟨hzI, hzB⟩
      have hz_top_fam : z ∈ planeFamilyUnion (↑I_top_fin) :=
        planeFamilyUnion_mono (fun _ h ↦ (Finset.mem_filter.mp h).1) hzI
      have hz_top_ball : z ∈ Metric.ball (Q.ancestor m).center ((5 / 8 : ℝ) * (2 * s_m)) := by
        have h58 : (5 / 8 : ℝ) * (2 * s_m) = (5 / 4 : ℝ) * s_m := by ring
        rw [h58]; exact ancestor_ball_subset_top_half Q hkm hzB
      have hinf_z := infDist_source_le_of_bilateral (Q.ancestor m).center_mem_set
        (by positivity) herr_top hz_top_fam hz_top_ball
      have h20 : 16 * ε₀ * ((5 / 8 : ℝ) * (2 * s_m)) = 20 * ε₀ * s_m := by ring
      rw [div_le_iff₀ (by positivity)]
      calc Metric.infDist z μ.support ≤ 20 * ε₀ * s_m := by linarith
        _ = 10 * (2 : ℝ) ^ (m - k) * ε₀ * (2 * s_k) := by rw [hsm_eq]; ring
    simp only [cube_ball_eq, s_k] at hsup1 hsup2
    have hpos_me : 0 ≤ (2 : ℝ) ^ (m - k) * ε₀ := by positivity
    nlinarith
  have hpos_fam : ∀ k, 1 ≤ (I_fam k).card := by
    intro k
    by_cases hkm : k < m
    · exact Finset.card_pos.mpr (happrox_k k hkm).1
    · have h0_lt_m : 0 < m := by
        have := bauppPlaneCountBound_pos n hμ.pos_constant; nlinarith
      have h0_le : ∀ d, I_fam 0 ⊆ I_fam d := fun d ↦ by
        induction d with
        | zero => exact Subset.rfl
        | succ d ih => exact ih.trans (hmono d)
      exact (Finset.card_pos.mpr (happrox_k 0 h0_lt_m).1).trans_le
        (Finset.card_le_card (h0_le k))
  have hcard_fam : ∀ k ≤ m, (I_fam k).card ≤ bauppPlaneCountBound n C := fun k _ ↦
    (Finset.card_filter_le _ _).trans hI_top_card
  obtain ⟨j, hj, hplat⟩ := exists_monotone_finset_plateau hmono hpos_fam hcard_fam hm
  have hplat_N : I_fam (j + N) = I_fam j := hplat N le_rfl
  refine ⟨j, I_fam j, hj, (happrox_k j (by omega)).1, hcard_fam j (by omega),
    fun L₁ h1 L₂ h2 ↦ hI_top_par L₁ (Finset.mem_filter.mp h1).1 L₂ (Finset.mem_filter.mp h2).1,
    (happrox_k j (by omega)).2.1,
    fun L hL ↦ (Finset.mem_filter.mp hL).2,
    happrox_k j (by omega), ?_⟩
  rw [← hplat_N]
  exact happrox_k (j + N) hj

end MonotonePlateau

end Papers.arxiv_2509_26547
