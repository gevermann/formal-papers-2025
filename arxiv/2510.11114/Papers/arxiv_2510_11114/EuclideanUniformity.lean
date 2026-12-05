module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Alan P Jose, "Rough
   isometry between Gromov hyperbolic spaces and unbounded uniformization", arXiv:2510.11114,
   https://arxiv.org/abs/2510.11114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11114.PiecewiseGeodesic
public import Papers.arxiv_2510_11114.UpperHalfPlaneBusemann

/-!
# Euclidean Identification and $3$-Uniformity at $\epsilon = 1$ on the Upper Half-Plane

This module formalizes the positive half of Section 5 (`\label{allu_jose_004_026}`, lines
825–835) of Vasudevarao Allu and Alan P Jose, *Rough isometry between Gromov hyperbolic spaces and
unbounded uniformization* (`arXiv:2510.11114v1`):

1. For $\epsilon = 1$, the Busemann conformal density on `UpperHalfPlane` with respect to $\infty$
   is $\rho_1(z) = \mathrm{Im}(z)$ (`busemannDensity_upperHalfPlaneInfty_one`), and the induced
   conformal path distance equals the Euclidean distance in $\mathbb{C}$
   (`conformalDist_upperHalfPlane_one`).
2. The completion boundary distance on $X_1$ satisfies $\mathrm{Im}(z) \le \delta_1(z)$
   (`im_le_boundaryDistCompletion_upperHalfPlane_one`), and $X_1$ is a $3$-uniform metric space
   (`isUniformMetricSpace_upperHalfPlane_one`).
3. Consequently, on `RescaledUpperHalfPlane 2` (hyperbolic distance scaled by $\frac{1}{2}$), the
   **genuine** $\epsilon = 2$ Busemann conformal deformation is a $3$-uniform metric space
   (`isUniformMetricSpace_rescaledUpperHalfPlane_two`).

## Main declarations

- `Papers.arxiv_2510_11114.busemannDensity_upperHalfPlaneInfty_one`:
  $\rho_1(z) = \mathrm{Im}(z)$ on `UpperHalfPlane`.
- `Papers.arxiv_2510_11114.conformalDist_upperHalfPlane_one`:
  $d_1(z, w) = |(z : \mathbb{C}) - (w : \mathbb{C})|$ on `UpperHalfPlane`.
- `Papers.arxiv_2510_11114.im_le_boundaryDistCompletion_upperHalfPlane_one`:
  $\mathrm{Im}(z) \le \delta_1(\mathrm{ofX}\; z)$ on the $\epsilon = 1$ deformation.
- `Papers.arxiv_2510_11114.isUniformMetricSpace_upperHalfPlane_one`:
  the $\epsilon = 1$ Busemann conformal deformation of `UpperHalfPlane` is $3$-uniform.
- `Papers.arxiv_2510_11114.isUniformMetricSpace_rescaledUpperHalfPlane_two`:
  the genuine $\epsilon = 2$ Busemann conformal deformation of `RescaledUpperHalfPlane 2` is
  $3$-uniform.

## Source correspondence

Read against the compiled TeX source in `arXiv:2510.11114v1`:

- Section 5, line 831: `busemannDensity_upperHalfPlaneInfty_one`,
  `conformalDist_upperHalfPlane_one`, `isUniformMetricSpace_upperHalfPlane_one`.
- Section 5, lines 832–834: `isUniformMetricSpace_rescaledUpperHalfPlane_two`.

## Formalization Notes

See `Papers.arxiv_2510_11114.UpperHalfPlaneBusemann` and `README.md#formalization-notes` for
the scaling/homothety slip in lines 832–834; here `isUniformMetricSpace_rescaledUpperHalfPlane_two`
uses the genuine `busemannDensity` of `RescaledUpperHalfPlane 2` ($d_X = \frac{1}{2} d_{\mathbb{H}}$
with $\epsilon = 2$).
-/

@[expose] public section

namespace Papers.arxiv_2510_11114

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-- For $\epsilon = 1$, the Busemann conformal density on `UpperHalfPlane` is
$\rho_1(z) = \mathrm{Im}(z)$. -/
@[grind =]
theorem busemannDensity_upperHalfPlaneInfty_one (z : UpperHalfPlane) :
    busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1 z = z.im := by
  rw [busemannDensity_upperHalfPlaneInfty, Real.rpow_one]

private noncomputable def upperHalfPlaneAffinePt (p q : UpperHalfPlane) (t : ℝ) :
    UpperHalfPlane :=
  let s : ℝ := projIcc (0 : ℝ) 1 zero_le_one t
  UpperHalfPlane.mk ⟨(1 - s) * p.re + s * q.re, (1 - s) * p.im + s * q.im⟩ (by
    obtain ⟨hs0, hs1⟩ := (projIcc (0 : ℝ) 1 zero_le_one t).2
    have hm : 0 < min p.im q.im := lt_min p.im_pos q.im_pos
    have hlo : min p.im q.im ≤ (1 - s) * p.im + s * q.im := by
      have h1 : (1 - s) * min p.im q.im ≤ (1 - s) * p.im :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hs1)
      have h2 : s * min p.im q.im ≤ s * q.im :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hs0
      dsimp [s] at h1 h2 ⊢
      linarith
    exact hm.trans_le hlo)

private lemma upperHalfPlaneAffinePt_coe_mem (p q : UpperHalfPlane) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ((upperHalfPlaneAffinePt p q t : UpperHalfPlane) : ℂ) =
      (1 - t : ℝ) • (p : ℂ) + (t : ℝ) • (q : ℂ) := by
  apply Complex.ext
  · simp [upperHalfPlaneAffinePt, projIcc_of_mem zero_le_one ht]
  · simp [upperHalfPlaneAffinePt, projIcc_of_mem zero_le_one ht]

private lemma upperHalfPlaneAffinePt_im_bounds (p q : UpperHalfPlane) (t : ℝ) :
    min p.im q.im ≤ (upperHalfPlaneAffinePt p q t).im ∧
      (upperHalfPlaneAffinePt p q t).im ≤ max p.im q.im := by
  obtain ⟨hs0, hs1⟩ := (projIcc (0 : ℝ) 1 zero_le_one t).2
  let s : ℝ := projIcc (0 : ℝ) 1 zero_le_one t
  change min p.im q.im ≤ (1 - s) * p.im + s * q.im ∧
    (1 - s) * p.im + s * q.im ≤ max p.im q.im
  have hlo1 := mul_le_mul_of_nonneg_left (min_le_left p.im q.im) (sub_nonneg.mpr hs1)
  have hlo2 := mul_le_mul_of_nonneg_left (min_le_right p.im q.im) hs0
  have hhi1 := mul_le_mul_of_nonneg_left (le_max_left p.im q.im) (sub_nonneg.mpr hs1)
  have hhi2 := mul_le_mul_of_nonneg_left (le_max_right p.im q.im) hs0
  dsimp [s] at *
  exact ⟨by linarith, by linarith⟩

private lemma conformalDist_one_segment_le (p q : UpperHalfPlane) :
    conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1) p q ≤
      (max p.im q.im / min p.im q.im) * dist (p : ℂ) (q : ℂ) := by
  let m : ℝ := min p.im q.im
  let M : ℝ := max p.im q.im
  let D : ℝ := dist (p : ℂ) (q : ℂ)
  have hm_pos : 0 < m := lt_min p.im_pos q.im_pos
  have hM_pos : 0 < M := p.im_pos.trans_le (le_max_left _ _)
  let γ : ℝ → UpperHalfPlane := upperHalfPlaneAffinePt p q
  have hγ_dist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) ≤ (D / m) * |s - t| := fun s hs t ht ↦ by
    rw [UpperHalfPlane.dist_eq]
    have hcdist : dist (γ s : ℂ) (γ t : ℂ) = |s - t| * D := by
      rw [upperHalfPlaneAffinePt_coe_mem p q hs, upperHalfPlaneAffinePt_coe_mem p q ht,
        Complex.dist_eq, show ((1 - s : ℝ) • (p : ℂ) + (s : ℝ) • (q : ℂ)) -
          ((1 - t : ℝ) • (p : ℂ) + (t : ℝ) • (q : ℂ)) = (s - t : ℝ) • ((q : ℂ) - (p : ℂ)) by
          module,
        norm_smul, Real.norm_eq_abs, ← Complex.dist_eq, dist_comm (q : ℂ) (p : ℂ)]
    have him_prod : m * m ≤ (γ s).im * (γ t).im :=
      mul_le_mul (upperHalfPlaneAffinePt_im_bounds p q s).1
        (upperHalfPlaneAffinePt_im_bounds p q t).1 hm_pos.le
        (hm_pos.le.trans (upperHalfPlaneAffinePt_im_bounds p q s).1)
    have hsqrt_ge : m ≤ Real.sqrt ((γ s).im * (γ t).im) :=
      (Real.sqrt_mul_self hm_pos.le).symm.trans_le (Real.sqrt_le_sqrt him_prod)
    rw [hcdist]
    calc 2 * Real.arsinh (|s - t| * D / (2 * Real.sqrt ((γ s).im * (γ t).im)))
        ≤ 2 * (|s - t| * D / (2 * Real.sqrt ((γ s).im * (γ t).im))) :=
          mul_le_mul_of_nonneg_left (arsinh_le_self_of_nonneg (by positivity)) zero_le_two
      _ = |s - t| * D / Real.sqrt ((γ s).im * (γ t).im) := by ring
      _ ≤ |s - t| * D / m :=
          div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) dist_nonneg) hm_pos hsqrt_ge
      _ = (D / m) * |s - t| := by ring
  have hγ_join : TauCeti.IsCurveJoining γ p q := by
    refine ⟨Metric.continuousOn_iff.mpr fun t ht ε hε ↦ ?_,
      by apply UpperHalfPlane.ext_re_im <;> simp [γ, upperHalfPlaneAffinePt],
      by apply UpperHalfPlane.ext_re_im <;> simp [γ, upperHalfPlaneAffinePt]⟩
    let K : ℝ := D / m + 1
    have hK : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hK, fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq] at hst
    calc dist (γ s) (γ t) ≤ (D / m) * |s - t| := hγ_dist s hs t ht
      _ ≤ K * |s - t| := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (abs_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hst hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hγ_var : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (D / m) := by
    refine iSup_le fun ⟨n, u, hu, hmem⟩ ↦ ?_
    have hsum_le : (∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))) ≤
        ENNReal.ofReal (∑ i ∈ Finset.range n, (D / m) * (u (i + 1) - u i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
        mul_nonneg (div_nonneg dist_nonneg hm_pos.le) (sub_nonneg.mpr (hu (Nat.le_succ _))))]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd := hγ_dist (u (i + 1)) (hmem (i + 1)) (u i) (hmem i)
      rwa [abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))] at hd
    refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ u i) n]
    exact (mul_le_mul_of_nonneg_left (by linarith [(hmem 0).1, (hmem n).2] : u n - u 0 ≤ 1)
      (div_nonneg dist_nonneg hm_pos.le)).trans_eq (mul_one _)
  have hγ_rect : IsRectifiableOn γ 0 1 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hγ_var
  calc conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1) p q
      ≤ pathIntegral (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1) γ 0 1 :=
        conformalDist_le_pathIntegral hγ_join hγ_rect (fun z _ ↦ (busemannDensity_pos _ _ _ z).le)
    _ ≤ M * curveLength γ 0 1 :=
        pathIntegral_le_const_mul zero_le_one hγ_join.continuousOn hγ_rect
          (busemannDensity_continuous _ _ _).continuousOn (by
            rintro _ ⟨t, _, rfl⟩
            rw [busemannDensity_upperHalfPlaneInfty_one]
            exact (upperHalfPlaneAffinePt_im_bounds p q t).2)
    _ ≤ M * (D / m) := mul_le_mul_of_nonneg_left
        (ENNReal.toReal_le_of_le_ofReal (div_nonneg dist_nonneg hm_pos.le) hγ_var) hM_pos.le
    _ = (M / m) * D := by ring

private lemma conformalDist_ge_im_mul_dist {p q : UpperHalfPlane} {δ : ℝ} (hd_lt : dist p q < δ) :
    p.im * Real.exp (-δ) * dist p q ≤
      conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1) p q := by
  let ρ₁ := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1
  have hρ₁ := isConformalWeight_busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with hd0 | hd_pos
  · rw [← hd0, mul_zero]; exact conformalDist_nonneg _ _ _
  · have hc_pos : 0 < p.im * Real.exp (-δ) := mul_pos p.im_pos (Real.exp_pos _)
    have htoR := ENNReal.toReal_mono (conformalEDist_lt_top ρ₁ p q).ne
      (conformalEDist_ge_of_not_mem_closedBall hρ₁ hd_pos hc_pos
        (fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_comm] at hz
          rw [busemannDensity_upperHalfPlaneInfty_one, Real.exp_neg, ← div_eq_mul_inv]
          exact (div_le_div_of_nonneg_left p.im_pos.le (Real.exp_pos _)
            (Real.exp_le_exp.mpr (hz.trans hd_lt.le))).trans
            (UpperHalfPlane.im_div_exp_dist_le p z))
        le_rfl)
    rwa [ENNReal.toReal_ofReal (mul_nonneg hc_pos.le dist_nonneg)] at htoR

private lemma dist_coe_le_exp_two_mul_conformalDist_one {p q : UpperHalfPlane} {δ : ℝ}
    (hd_lt : dist p q < δ) :
    dist (p : ℂ) (q : ℂ) ≤
      Real.exp (2 * δ) *
        conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1) p q := by
  let u : ℝ := dist p q
  have hexp_sub : Real.exp u - 1 ≤ u * Real.exp δ := by
    have h1 : (1 - u) * Real.exp u ≤ 1 := by
      calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
            mul_le_mul_of_nonneg_right
              (by linarith [Real.add_one_le_exp (-u)]) (Real.exp_pos u).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp u - 1 ≤ u * Real.exp u := by linarith
    exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd_lt.le) dist_nonneg)
  have hcoe : dist (p : ℂ) (q : ℂ) ≤ p.im * (Real.exp u - 1) := by
    rw [dist_comm (p : ℂ) (q : ℂ)]
    simpa only [u, dist_comm q p] using UpperHalfPlane.dist_coe_le q p
  calc dist (p : ℂ) (q : ℂ)
      ≤ p.im * (u * Real.exp δ) :=
        hcoe.trans (mul_le_mul_of_nonneg_left hexp_sub p.im_pos.le)
    _ = Real.exp (2 * δ) * (p.im * Real.exp (-δ) * u) := by
        rw [show p.im * (u * Real.exp δ) = p.im * u * Real.exp δ by ring,
          show Real.exp (2 * δ) * (p.im * Real.exp (-δ) * u) =
            p.im * u * (Real.exp (2 * δ) * Real.exp (-δ)) by ring,
          ← Real.exp_add, show 2 * δ + -δ = δ by ring]
    _ ≤ Real.exp (2 * δ) *
          conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1) p q :=
        mul_le_mul_of_nonneg_left (conformalDist_ge_im_mul_dist hd_lt) (Real.exp_pos _).le

/-- For $\epsilon = 1$, the Busemann conformal distance on `UpperHalfPlane` equals the Euclidean
distance in $\mathbb{C}$ (Section 5, line 831: $\rho_1(z)\,ds_h = |dz|$, so $X_1$ is the
Euclidean upper half-plane). -/
theorem conformalDist_upperHalfPlane_one (z w : UpperHalfPlane) :
    conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1) z w =
      dist (z : ℂ) (w : ℂ) := by
  let ρ₁ := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1
  let D : ℝ := dist (z : ℂ) (w : ℂ)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let m : ℝ := min z.im w.im
    have hm_pos : 0 < m := lt_min z.im_pos w.im_pos
    obtain ⟨N, hN⟩ := exists_nat_gt ((D ^ 2 / m) / ε)
    let K : ℕ := N + 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    let b : ℕ → UpperHalfPlane := fun k ↦ upperHalfPlaneAffinePt z w ((k : ℝ) / (K : ℝ))
    have hb0 : b 0 = z := by
      apply UpperHalfPlane.ext_re_im <;> simp [b, upperHalfPlaneAffinePt]
    have hbK : b K = w := by
      apply UpperHalfPlane.ext_re_im <;> simp [b, upperHalfPlaneAffinePt]
    have hsum := conformalDist_le_range_sum
      (isConformalWeight_busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1) b K
    rw [hb0, hbK] at hsum
    have hstep : ∀ k ∈ Finset.range K,
        conformalDist ρ₁ (b k) (b (k + 1)) ≤ D / (K : ℝ) + (D ^ 2 / m) / (K : ℝ) ^ 2 := by
      intro k hk
      have hk_lt := Finset.mem_range.mp hk
      have hk_mem : (k : ℝ) / (K : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hK_pos.le,
          (div_le_one hK_pos).mpr (Nat.cast_le.mpr hk_lt.le)⟩
      have hk1_mem : ((k + 1 : ℕ) : ℝ) / (K : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hK_pos.le,
          (div_le_one hK_pos).mpr (Nat.cast_le.mpr hk_lt)⟩
      have hd_k : dist (b k : ℂ) (b (k + 1) : ℂ) = D / (K : ℝ) := by
        dsimp only [b]
        rw [upperHalfPlaneAffinePt_coe_mem z w hk_mem,
          upperHalfPlaneAffinePt_coe_mem z w hk1_mem, Complex.dist_eq,
          show ((1 - (k : ℝ) / (K : ℝ) : ℝ) • (z : ℂ) + ((k : ℝ) / (K : ℝ) : ℝ) • (w : ℂ)) -
              ((1 - ((k + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) • (z : ℂ) +
                (((k + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) • (w : ℂ)) =
            (-1 / (K : ℝ) : ℝ) • ((w : ℂ) - (z : ℂ)) by push_cast; module,
          norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos hK_pos,
          ← Complex.dist_eq, dist_comm (w : ℂ) (z : ℂ)]
        dsimp [D]; ring
      let mk_im := min (b k).im (b (k + 1)).im
      let Mk_im := max (b k).im (b (k + 1)).im
      have hmk_ge : m ≤ mk_im := le_min
        (upperHalfPlaneAffinePt_im_bounds z w _).1 (upperHalfPlaneAffinePt_im_bounds z w _).1
      have hmk_pos : 0 < mk_im := hm_pos.trans_le hmk_ge
      have hgap_im : Mk_im - mk_im ≤ D / (K : ℝ) := by
        have habs_eq : Mk_im - mk_im = |(b (k + 1)).im - (b k).im| := by
          dsimp [Mk_im, mk_im]
          rcases le_total (b k).im (b (k + 1)).im with hle | hge
          · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
          · rw [max_eq_left hge, min_eq_right hge, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr hge)]
        have him_le : |(b (k + 1)).im - (b k).im| ≤ dist (b k : ℂ) (b (k + 1) : ℂ) := by
          rw [dist_comm, Complex.dist_eq]
          simpa only [Complex.sub_im, UpperHalfPlane.coe_im] using
            Complex.abs_im_le_norm ((b (k + 1) : ℂ) - (b k : ℂ))
        linarith [hd_k]
      calc conformalDist ρ₁ (b k) (b (k + 1))
          ≤ (Mk_im / mk_im) * (D / (K : ℝ)) := by
              rw [← hd_k]; exact conformalDist_one_segment_le (b k) (b (k + 1))
        _ = D / (K : ℝ) + ((Mk_im - mk_im) / mk_im) * (D / (K : ℝ)) := by
              field_simp [hmk_pos.ne']; ring
        _ ≤ D / (K : ℝ) + ((D / (K : ℝ)) / m) * (D / (K : ℝ)) := by
              have hdiv : (Mk_im - mk_im) / mk_im ≤ (D / (K : ℝ)) / m :=
                (div_le_div_of_nonneg_right hgap_im hmk_pos.le).trans
                  (div_le_div_of_nonneg_left (div_nonneg dist_nonneg hK_pos.le) hm_pos hmk_ge)
              exact add_le_add le_rfl
                (mul_le_mul_of_nonneg_right hdiv (div_nonneg dist_nonneg hK_pos.le))
        _ = D / (K : ℝ) + (D ^ 2 / m) / (K : ℝ) ^ 2 := by ring
    have hsum_le : conformalDist ρ₁ z w ≤ D + (D ^ 2 / m) / (K : ℝ) := by
      calc conformalDist ρ₁ z w
          ≤ ∑ k ∈ Finset.range K, (D / (K : ℝ) + (D ^ 2 / m) / (K : ℝ) ^ 2) :=
            hsum.trans (Finset.sum_le_sum hstep)
        _ = (K : ℝ) * (D / (K : ℝ) + (D ^ 2 / m) / (K : ℝ) ^ 2) := by simp; ring
        _ = D + (D ^ 2 / m) / (K : ℝ) := by field_simp [hK_pos.ne']
    have htail_le : (D ^ 2 / m) / (K : ℝ) ≤ ε := by
      rw [div_le_iff₀ hK_pos]
      have h1 : D ^ 2 / m ≤ ε * (N : ℝ) := (div_le_iff₀' hε).mp hN.le
      dsimp [K]; push_cast; linarith
    linarith
  · have hed : ENNReal.ofReal D ≤ conformalEDist ρ₁ z w := by
      refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hrect ↦ ENNReal.ofReal_le_ofReal ?_
      obtain ⟨hγ₀_rect, hlen_eq⟩ := ConformalDeformation.curveLength_eq_pathIntegral
        (isConformalWeight_busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1)
        zero_le_one hγ.continuousOn hrect
      rw [← hlen_eq]
      let γ₀ : ℝ → ConformalDeformation ρ₁ := ConformalDeformation.ofX (ρ := ρ₁) ∘ γ
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let M : ℝ := D + 1
      have hM_pos : 0 < M := by positivity
      let δ : ℝ := Real.log (1 + ε / (2 * M)) / 2
      have hδ_pos : 0 < δ :=
        div_pos (Real.log_pos (lt_add_of_pos_right 1
          (div_pos hε (mul_pos zero_lt_two hM_pos)))) zero_lt_two
      obtain ⟨η, hη_pos, hunif⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hγ.continuousOn) δ hδ_pos
      obtain ⟨m, w_pts, hw_mono, hw0, hwm, hw_mem, hw_mesh, _⟩ :=
        exists_mesh_refinement γ hη_pos 1 (fun i ↦ if i = 0 then (0 : ℝ) else 1)
          (fun i j hij ↦ by
            dsimp only
            split_ifs <;> first | exact le_rfl | exact zero_le_one | omega)
          (fun i _ ↦ by
            split_ifs
            exacts [left_mem_Icc.mpr zero_le_one, right_mem_Icc.mpr zero_le_one])
      have hw0_eq : w_pts 0 = 0 := by simpa using hw0
      have hwm_eq : w_pts m = 1 := by simpa using hwm
      have hD_sum : D ≤ ∑ j ∈ Finset.range m, dist (γ (w_pts j) : ℂ) (γ (w_pts (j + 1)) : ℂ) := by
        have hstart : (γ (w_pts 0) : ℂ) = (z : ℂ) := by rw [hw0_eq, hγ.source]
        have hend : (γ (w_pts m) : ℂ) = (w : ℂ) := by rw [hwm_eq, hγ.target]
        dsimp [D]; rw [← hstart, ← hend]
        exact dist_le_range_sum_dist (fun j ↦ (γ (w_pts j) : ℂ)) m
      have hstep_le : ∀ j ∈ Finset.range m,
          dist (γ (w_pts j) : ℂ) (γ (w_pts (j + 1)) : ℂ) ≤
            Real.exp (2 * δ) * dist (γ₀ (w_pts (j + 1))) (γ₀ (w_pts j)) := fun j hj ↦ by
        have hj_lt := Finset.mem_range.mp hj
        have hd_lt : dist (γ (w_pts j)) (γ (w_pts (j + 1))) < δ := by
          rw [dist_comm]
          refine hunif (w_pts (j + 1)) (hw_mem (j + 1) hj_lt) (w_pts j) (hw_mem j hj_lt.le) ?_
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hw_mono (Nat.le_succ j)))]
          exact hw_mesh j hj_lt
        rw [dist_comm (γ₀ (w_pts (j + 1))) (γ₀ (w_pts j))]
        exact dist_coe_le_exp_two_mul_conformalDist_one hd_lt
      have hsum_d : (∑ j ∈ Finset.range m, dist (γ₀ (w_pts (j + 1))) (γ₀ (w_pts j))) ≤
          curveLength γ₀ 0 1 := by
        have hed_le : (∑ j ∈ Finset.range m, edist (γ₀ (w_pts (j + 1))) (γ₀ (w_pts j))) ≤
            eVariationOn γ₀ (Icc 0 1) := by
          have hed_eq : (∑ j ∈ Finset.range m, edist (γ₀ (w_pts (j + 1))) (γ₀ (w_pts j))) =
              ∑ j ∈ Finset.range m,
                edist (γ₀ (w_pts (min (j + 1) m))) (γ₀ (w_pts (min j m))) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hj_lt := Finset.mem_range.mp hj
              simp only [Nat.min_eq_left (Nat.succ_le_of_lt hj_lt), Nat.min_eq_left hj_lt.le]
          rw [hed_eq, eVariationOn]
          exact le_iSup_of_le ⟨m, ⟨fun i ↦ w_pts (min i m),
            fun _ _ hij ↦ hw_mono (min_le_min_right m hij),
            fun i ↦ hw_mem (min i m) (Nat.min_le_right i m)⟩⟩ le_rfl
        have htoR := ENNReal.toReal_mono (isRectifiableOn_iff.mp hγ₀_rect) hed_le
        rwa [ENNReal.toReal_sum fun _ _ ↦ edist_ne_top _ _, ← curveLength_def] at htoR
      have hexp_eq : Real.exp (2 * δ) = 1 + ε / (2 * M) := by
        dsimp [δ]; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by positivity)]
      have htot : D ≤ (1 + ε / (2 * M)) * curveLength γ₀ 0 1 := by
        calc D ≤ ∑ j ∈ Finset.range m,
              Real.exp (2 * δ) * dist (γ₀ (w_pts (j + 1))) (γ₀ (w_pts j)) :=
              hD_sum.trans (Finset.sum_le_sum hstep_le)
          _ = Real.exp (2 * δ) *
                ∑ j ∈ Finset.range m, dist (γ₀ (w_pts (j + 1))) (γ₀ (w_pts j)) := by
              rw [Finset.mul_sum]
          _ ≤ (1 + ε / (2 * M)) * curveLength γ₀ 0 1 := by
              rw [hexp_eq]; exact mul_le_mul_of_nonneg_left hsum_d (by positivity)
      by_cases hcl : curveLength γ₀ 0 1 ≤ M
      · have hmul : (ε / (2 * M)) * curveLength γ₀ 0 1 ≤ ε / 2 :=
          (mul_le_mul_of_nonneg_left hcl (by positivity)).trans_eq (by field_simp [hM_pos.ne'])
        linarith
      · push Not at hcl; dsimp [M] at hcl; linarith
    have htoR := ENNReal.toReal_mono (conformalEDist_lt_top ρ₁ z w).ne hed
    rwa [ENNReal.toReal_ofReal dist_nonneg, ← conformalDist_def] at htoR

private lemma isometry_coe_conformalDeformation_one :
    Isometry (fun u : ConformalDeformation
      (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1) ↦ ((u.toX : UpperHalfPlane) : ℂ)) :=
  Isometry.of_dist_eq fun u v ↦ (conformalDist_upperHalfPlane_one u.toX v.toX).symm

private lemma not_completeSpace_upperHalfPlane_one :
    ¬ CompleteSpace
      (ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1)) := by
  let ρ₁ := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1
  let f : ConformalDeformation ρ₁ → ℂ := fun u ↦ ((u.toX : UpperHalfPlane) : ℂ)
  have hf_iso : Isometry f := isometry_coe_conformalDeformation_one
  intro hcomp
  let u : ℕ → ConformalDeformation ρ₁ := fun n ↦
    ConformalDeformation.ofX (UpperHalfPlane.mk ⟨0, 1 / ((n : ℝ) + 1)⟩ (by positivity))
  have hfu_tend : Tendsto (f ∘ u) atTop (𝓝 (0 : ℂ)) := by
    have hfn : f ∘ u = fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
      ext n
      apply Complex.ext
      · change (0 : ℝ) = _
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      · change 1 / ((n : ℝ) + 1) = _
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
    rw [hfn]
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat).mul_const Complex.I
  have hu_cauchy : CauchySeq u := by
    have hfc := hfu_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hfc ⊢
    intro r hr; obtain ⟨N, hN⟩ := hfc r hr
    exact ⟨N, fun m hm n hn ↦ by
      simpa only [Function.comp_apply, hf_iso.dist_eq] using hN m hm n hn⟩
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hfp : f p = 0 := tendsto_nhds_unique ((hf_iso.continuous.tendsto p).comp hp) hfu_tend
  have him0 : p.toX.im = 0 := by simpa [f] using congrArg Complex.im hfp
  exact p.toX.im_ne_zero him0

/-- On the $\epsilon = 1$ Busemann conformal deformation $X_1$ of `UpperHalfPlane`, the completion
boundary distance satisfies $\mathrm{Im}(z) \le \delta_1(\mathrm{ofX}\; z)$. -/
theorem im_le_boundaryDistCompletion_upperHalfPlane_one (z : UpperHalfPlane) :
    z.im ≤ boundaryDistCompletion
      (ConformalDeformation.ofX
        (ρ := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1) z) := by
  let ρ₁ := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1
  let f : ConformalDeformation ρ₁ → ℂ := fun u ↦ ((u.toX : UpperHalfPlane) : ℂ)
  have hf_iso : Isometry f := isometry_coe_conformalDeformation_one
  rw [boundaryDistCompletion_def, Metric.boundaryDist_def]
  refine (Metric.le_infDist
    ((metricBoundary_nonempty_iff (ConformalDeformation ρ₁)).mpr
      not_completeSpace_upperHalfPlane_one)).mpr fun ζ hζ ↦ ?_
  have hcl : ζ ∈ closure (Set.range (completionEmbed (ConformalDeformation ρ₁))) :=
    UniformSpace.Completion.denseRange_coe ζ
  have hex : ∀ n : ℕ, ∃ u : ConformalDeformation ρ₁,
      dist (completionEmbed (ConformalDeformation ρ₁) u) ζ < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp hcl (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨u, by rwa [dist_comm]⟩
  choose u hu_dist using hex
  have hu_tend : Tendsto (fun n ↦ completionEmbed (ConformalDeformation ρ₁) (u n)) atTop (𝓝 ζ) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (hu_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hfu_cauchy : CauchySeq (f ∘ u) := by
    have hc := hu_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro r hr; obtain ⟨N, hN⟩ := hc r hr
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    simpa only [Function.comp_apply, completionEmbed_dist, hf_iso.dist_eq] using hmn
  obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete hfu_cauchy
  have hw_im_nonpos : w.im ≤ 0 := by
    by_contra! hw_pos
    let wH : UpperHalfPlane := UpperHalfPlane.mk w hw_pos
    have hu_wH : Tendsto u atTop (𝓝 (ConformalDeformation.ofX wH)) := by
      have hfw : f (ConformalDeformation.ofX wH) = w := by
        apply Complex.ext <;> simp [f, wH]
      rw [tendsto_iff_dist_tendsto_zero] at hw_tend ⊢
      simpa only [Function.comp_apply, ← hf_iso.dist_eq, hfw] using hw_tend
    have hemb : Tendsto (fun n ↦ completionEmbed (ConformalDeformation ρ₁) (u n)) atTop
        (𝓝 (completionEmbed (ConformalDeformation ρ₁) (ConformalDeformation.ofX wH))) :=
      ((isometry_completionEmbed _).continuous.tendsto _).comp hu_wH
    exact hζ ⟨ConformalDeformation.ofX wH, tendsto_nhds_unique hemb hu_tend⟩
  have hd_lim : dist (z : ℂ) w =
      dist (completionEmbed (ConformalDeformation ρ₁) (ConformalDeformation.ofX z)) ζ := by
    have ht1 : Tendsto (fun n ↦ dist (z : ℂ) ((f ∘ u) n)) atTop (𝓝 (dist (z : ℂ) w)) :=
      tendsto_const_nhds.dist hw_tend
    have ht2 : Tendsto (fun n ↦ dist (completionEmbed (ConformalDeformation ρ₁)
        (ConformalDeformation.ofX z)) (completionEmbed (ConformalDeformation ρ₁) (u n))) atTop
        (𝓝 (dist (completionEmbed (ConformalDeformation ρ₁) (ConformalDeformation.ofX z)) ζ)) :=
      tendsto_const_nhds.dist hu_tend
    have heq : (fun n ↦ dist (z : ℂ) ((f ∘ u) n)) = fun n ↦
        dist (completionEmbed (ConformalDeformation ρ₁) (ConformalDeformation.ofX z))
          (completionEmbed (ConformalDeformation ρ₁) (u n)) := by
      ext n
      rw [completionEmbed_dist, ← hf_iso.dist_eq]
      rfl
    exact tendsto_nhds_unique ht1 (heq ▸ ht2)
  have him_le : z.im - w.im ≤ dist (z : ℂ) w := by
    rw [Complex.dist_eq]
    exact (le_abs_self _).trans
      (by simpa only [Complex.sub_im, UpperHalfPlane.coe_im] using
        Complex.abs_im_le_norm ((z : ℂ) - w))
  linarith

private lemma isGeodesicSegment_conformalOne (p q : UpperHalfPlane) :
    let ρ₁ := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1
    TauCeti.IsGeodesicSegment
      (fun s : ℝ ↦ ConformalDeformation.ofX (ρ := ρ₁) (upperHalfPlaneAffinePt p q s))
      (ConformalDeformation.ofX (ρ := ρ₁) p)
      (ConformalDeformation.ofX (ρ := ρ₁) q) := by
  refine ⟨?_, ?_, fun s hs t ht ↦ ?_⟩
  · congr 1; apply UpperHalfPlane.ext_re_im <;> simp [upperHalfPlaneAffinePt]
  · congr 1; apply UpperHalfPlane.ext_re_im <;> simp [upperHalfPlaneAffinePt]
  · change conformalDist _ (upperHalfPlaneAffinePt p q s) (upperHalfPlaneAffinePt p q t) =
      |s - t| * conformalDist _ p q
    rw [conformalDist_upperHalfPlane_one, conformalDist_upperHalfPlane_one,
      upperHalfPlaneAffinePt_coe_mem p q hs, upperHalfPlaneAffinePt_coe_mem p q ht,
      Complex.dist_eq, show ((1 - s : ℝ) • (p : ℂ) + (s : ℝ) • (q : ℂ)) -
        ((1 - t : ℝ) • (p : ℂ) + (t : ℝ) • (q : ℂ)) =
        (s - t : ℝ) • ((q : ℂ) - (p : ℂ)) by module,
      norm_smul, Real.norm_eq_abs, ← Complex.dist_eq, dist_comm (q : ℂ) (p : ℂ)]

/-- The $\epsilon = 1$ Busemann conformal deformation $X_1$ of `UpperHalfPlane` (the Euclidean
upper half-plane) is a $3$-uniform metric space (Section 5, line 831). -/
theorem isUniformMetricSpace_upperHalfPlane_one :
    IsUniformMetricSpace
      (ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1)) 3 := by
  let ρ₁ := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 1
  refine ⟨ConformalDeformation.instLocallyCompactSpaceBusemann UpperHalfPlane.I
    upperHalfPlaneInfty 1, not_completeSpace_upperHalfPlane_one, by norm_num, fun x y ↦ ?_⟩
  let z : UpperHalfPlane := x.toX
  let w : UpperHalfPlane := y.toX
  have hx : x = ConformalDeformation.ofX z := rfl
  have hy : y = ConformalDeformation.ofX w := rfl
  rw [hx, hy]
  let D : ℝ := dist (z : ℂ) (w : ℂ)
  let m : UpperHalfPlane :=
    UpperHalfPlane.mk ⟨(z.re + w.re) / 2, (z.im + w.im) / 2 + D⟩ (by positivity)
  let p : ℕ → ConformalDeformation ρ₁ := fun i ↦
    if i = 0 then ConformalDeformation.ofX z
    else if i = 1 then ConformalDeformation.ofX m
    else ConformalDeformation.ofX w
  let seg : ℕ → ℝ → ConformalDeformation ρ₁ := fun i s ↦
    if i = 0 then ConformalDeformation.ofX (upperHalfPlaneAffinePt z m s)
    else ConformalDeformation.ofX (upperHalfPlaneAffinePt m w s)
  have hseg : ∀ i < 2, TauCeti.IsGeodesicSegment (seg i) (p i) (p (i + 1)) := fun i hi ↦ by
    interval_cases i
    · simpa [seg, p] using isGeodesicSegment_conformalOne z m
    · simpa [seg, p] using isGeodesicSegment_conformalOne m w
  let β : ℝ → ConformalDeformation ρ₁ := piecewiseGeodesic 2 seg
  have hβ_cont : ContinuousOn β (Icc 0 1) := piecewiseGeodesic_continuousOn (by norm_num) hseg
  have hβ0 : β 0 = ConformalDeformation.ofX z := piecewiseGeodesic_zero (by norm_num) hseg
  have hβ1 : β 1 = ConformalDeformation.ofX w := piecewiseGeodesic_one (by norm_num) hseg
  have hseg0_eq : EqOn β (fun t ↦ seg 0 (2 * t)) (Icc 0 (1 / 2)) := fun t ht ↦ by
    simpa [β] using piecewiseGeodesic_eq_of_mem_Icc (N := 2) (by norm_num) hseg (i := 0)
      (by norm_num) (by simpa using ht)
  have hseg1_eq : EqOn β (fun t ↦ seg 1 (2 * t - 1)) (Icc (1 / 2) 1) := fun t ht ↦ by
    simpa [β] using piecewiseGeodesic_eq_of_mem_Icc (N := 2) (by norm_num) hseg (i := 1)
      (by norm_num) (by norm_num at ht ⊢; exact ht)
  have hvar_piece0 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
      eVariationOn β (Icc a b) = ENNReal.ofReal ((2 * b - 2 * a) * dist (z : ℂ) (m : ℂ)) := by
    intro a b ha hab hb
    rw [eVariationOn.congr (hseg0_eq.mono (Icc_subset_Icc ha hb))]
    change eVariationOn (seg 0 ∘ fun t : ℝ ↦ 2 * t) (Icc a b) = _
    have him : (fun t : ℝ ↦ 2 * t) '' Icc a b = Icc (2 * a) (2 * b) := by
      refine Subset.antisymm
        (by rintro _ ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        fun u hu ↦ ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ring⟩
    rw [eVariationOn.comp_eq_of_monotoneOn (seg 0) _ (fun _ _ _ _ h ↦ by linarith), him,
      (hseg 0 (by norm_num)).eVariationOn_eq_edist ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith),
      edist_dist, (hseg 0 (by norm_num)).dist_eq (2 * a) ⟨by linarith, by linarith⟩
        (2 * b) ⟨by linarith, by linarith⟩]
    congr 1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    change (2 * b - 2 * a) * conformalDist ρ₁ z m = _
    rw [conformalDist_upperHalfPlane_one]
  have hvar_piece1 : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 1 →
      eVariationOn β (Icc a b) = ENNReal.ofReal ((2 * b - 2 * a) * dist (m : ℂ) (w : ℂ)) := by
    intro a b ha hab hb
    rw [eVariationOn.congr (hseg1_eq.mono (Icc_subset_Icc ha hb))]
    change eVariationOn (seg 1 ∘ fun t : ℝ ↦ 2 * t - 1) (Icc a b) = _
    have him : (fun t : ℝ ↦ 2 * t - 1) '' Icc a b = Icc (2 * a - 1) (2 * b - 1) := by
      refine Subset.antisymm
        (by rintro _ ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        fun u hu ↦ ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ring⟩
    rw [eVariationOn.comp_eq_of_monotoneOn (seg 1) _ (fun _ _ _ _ h ↦ by linarith), him,
      (hseg 1 (by norm_num)).eVariationOn_eq_edist ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith),
      edist_dist, (hseg 1 (by norm_num)).dist_eq (2 * a - 1) ⟨by linarith, by linarith⟩
        (2 * b - 1) ⟨by linarith, by linarith⟩]
    congr 1
    rw [show (2 * a - 1) - (2 * b - 1) = -(2 * b - 2 * a) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
    change (2 * b - 2 * a) * conformalDist ρ₁ m w = _
    rw [conformalDist_upperHalfPlane_one]
  have hrect0 : IsRectifiableOn β 0 (1 / 2) := by
    rw [isRectifiableOn_iff, hvar_piece0 0 (1 / 2) le_rfl (by norm_num) le_rfl]
    exact ENNReal.ofReal_ne_top
  have hrect1 : IsRectifiableOn β (1 / 2) 1 := by
    rw [isRectifiableOn_iff, hvar_piece1 (1 / 2) 1 le_rfl (by norm_num) le_rfl]
    exact ENNReal.ofReal_ne_top
  have hrect : IsRectifiableOn β 0 1 := by
    rw [isRectifiableOn_iff]
    have hsum := eVariationOn.Icc_add_Icc β (s := univ)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (mem_univ _)
    simp only [univ_inter] at hsum; rw [← hsum]
    exact ENNReal.add_ne_top.mpr ⟨hrect0, hrect1⟩
  have hD_zm : dist (z : ℂ) (m : ℂ) ≤ (3 / 2) * D := by
    rw [dist_comm, Complex.dist_eq]
    have hsplit : (m : ℂ) - (z : ℂ) =
        (1 / 2 : ℝ) • ((w : ℂ) - (z : ℂ)) + (D : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [m] <;> ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (dist_nonneg : 0 ≤ D), ← Complex.dist_eq, dist_comm (w : ℂ) (z : ℂ)]
    dsimp [D]; linarith
  have hD_mw : dist (m : ℂ) (w : ℂ) ≤ (3 / 2) * D := by
    rw [Complex.dist_eq]
    have hsplit : (m : ℂ) - (w : ℂ) =
        (1 / 2 : ℝ) • ((z : ℂ) - (w : ℂ)) + (D : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [m] <;> ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (dist_nonneg : 0 ≤ D), ← Complex.dist_eq]
    dsimp [D]; linarith
  have him_diff_le : |z.im - w.im| ≤ D := by
    dsimp [D]; rw [Complex.dist_eq]
    simpa only [Complex.sub_im, UpperHalfPlane.coe_im] using
      Complex.abs_im_le_norm ((z : ℂ) - (w : ℂ))
  refine ⟨β, by norm_num, ⟨hβ_cont, hβ0, hβ1⟩, hrect, ?_, fun t ht ↦ ?_⟩
  · rw [← curveLength_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hrect,
      curveLength_def, curveLength_def, hvar_piece0 0 (1 / 2) le_rfl (by norm_num) le_rfl,
      hvar_piece1 (1 / 2) 1 le_rfl (by norm_num) le_rfl,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    change (2 * (1 / 2) - 2 * 0) * dist (z : ℂ) (m : ℂ) +
        (2 * 1 - 2 * (1 / 2)) * dist (m : ℂ) (w : ℂ) ≤
      3 * conformalDist ρ₁ z w
    rw [conformalDist_upperHalfPlane_one]; dsimp [D] at hD_zm hD_mw; linarith
  · rcases le_or_gt t (1 / 2) with ht_left | ht_right
    · refine (min_le_left _ _).trans ?_
      rw [curveLength_def, hvar_piece0 0 t le_rfl ht.1 ht_left,
        ENNReal.toReal_ofReal (mul_nonneg (by linarith [ht.1]) dist_nonneg),
        hseg0_eq ⟨ht.1, ht_left⟩]
      have hs_mem : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have hbd := im_le_boundaryDistCompletion_upperHalfPlane_one
        (upperHalfPlaneAffinePt z m (2 * t))
      have him_pt : (1 / 2) * (2 * t) * D ≤ (upperHalfPlaneAffinePt z m (2 * t)).im := by
        change (1 / 2) * (2 * t) * D ≤
          (1 - (projIcc (0 : ℝ) 1 zero_le_one (2 * t) : ℝ)) * z.im +
            (projIcc (0 : ℝ) 1 zero_le_one (2 * t) : ℝ) * ((z.im + w.im) / 2 + D)
        rw [projIcc_of_mem zero_le_one hs_mem]
        have h1 : z.im - w.im ≤ D := (le_abs_self _).trans him_diff_le
        have h2 : (1 - 2 * t) * z.im + (2 * t) * ((z.im + w.im) / 2 + D) =
            z.im + (2 * t) * (D - (z.im - w.im) / 2) := by ring
        rw [h2]
        nlinarith [z.im_pos, hs_mem.1]
      have hlen_le :
          (2 * t - 2 * 0) * dist (z : ℂ) (m : ℂ) ≤ 3 * ((1 / 2) * (2 * t) * D) := by
        nlinarith [hs_mem.1]
      dsimp [seg]
      linarith
    · refine (min_le_right _ _).trans ?_
      rw [curveLength_def, hvar_piece1 t 1 ht_right.le ht.2 le_rfl,
        ENNReal.toReal_ofReal (mul_nonneg (by linarith [ht.2]) dist_nonneg),
        hseg1_eq ⟨ht_right.le, ht.2⟩]
      have hs_mem : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      have hbd := im_le_boundaryDistCompletion_upperHalfPlane_one
        (upperHalfPlaneAffinePt m w (2 * t - 1))
      have him_pt : (1 / 2) * (2 * 1 - 2 * t) * D ≤
          (upperHalfPlaneAffinePt m w (2 * t - 1)).im := by
        change (1 / 2) * (2 * 1 - 2 * t) * D ≤
          (1 - (projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1) : ℝ)) * ((z.im + w.im) / 2 + D) +
            (projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1) : ℝ) * w.im
        rw [projIcc_of_mem zero_le_one hs_mem]
        have h1 : w.im - z.im ≤ D := by
          rw [abs_le] at him_diff_le; linarith
        have h2 : (1 - (2 * t - 1)) * ((z.im + w.im) / 2 + D) + (2 * t - 1) * w.im =
            w.im + (2 * 1 - 2 * t) * (D - (w.im - z.im) / 2) := by ring
        rw [h2]
        nlinarith [w.im_pos, ht.2]
      have hlen_le : (2 * 1 - 2 * t) * dist (m : ℂ) (w : ℂ) ≤
          3 * ((1 / 2) * (2 * 1 - 2 * t) * D) := by
        nlinarith [ht.2]
      dsimp [seg]
      linarith

/-- On `RescaledUpperHalfPlane 2` (hyperbolic metric scaled by $\frac{1}{2}$), the **genuine**
$\epsilon = 2$ Busemann conformal deformation `ConformalDeformation (busemannDensity ... 2)` is a
$3$-uniform metric space (Section 5, lines 832–834). -/
theorem isUniformMetricSpace_rescaledUpperHalfPlane_two :
    IsUniformMetricSpace
      (ConformalDeformation
        (busemannDensity
          (RescaledUpperHalfPlane.ofUpperHalfPlane (c := 2) UpperHalfPlane.I)
          (RescaledUpperHalfPlane.infty 2) 2)) 3 := by
  rw [RescaledUpperHalfPlane.isUniformMetricSpace_conformalDeformation_iff 2 2 3,
    div_self two_ne_zero]
  exact isUniformMetricSpace_upperHalfPlane_one

end Papers.arxiv_2510_11114
