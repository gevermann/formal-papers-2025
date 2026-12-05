module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Alexis A. Dowhuszko, Mehdi
   Sookhak, Risto Wichman, "Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic
   Environments with Random Obstacles", arXiv:2507.21676, https://arxiv.org/abs/2507.21676.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_21676/README.md.
-/

public import Papers.arxiv_2507_21676.TriangulationBounds

/-!
# Counterexample to the Unrepaired Lemma 3 Threshold

This module constructs an explicit planar counterexample demonstrating that Lemma 3
(`\label{Lemma:visibility_to_inside_triangle_no_obstacle}`, `main.tex:449-453`) does not hold
for unrestricted $R > 0$ at the paper's stated threshold $\delta_{\min} = \frac{\sqrt{3}}{6} r$
(whereas it holds once $\delta_{\min} \ge \psi^{5/2} r$, proved in `ObstacleVisibility.lean`).

## Main declarations

* `counterexample_lemma3_sqrt_three_div_six`: constructive planar witness at communication range
  $r = 1$ and $\delta_{\min} = \frac{\sqrt{3}}{6}$ with a valid obstacle-perforated domain $L$,
  a 13-triangle hyper-triangulation $\mathcal{HT}(2, L)$, a triangle $p$, a point
  $X \in \mathcal{V}_1(p)$, and an interior point $Q \in p$ such that $X \notin \mathcal{V}_1(Q)$.
-/

public section

namespace Papers.arxiv_2507_21676

noncomputable section

private def cePt (a b : ℝ) : Point2D :=
  WithLp.toLp 2 ![a, b]

@[simp]
private lemma cePt_zero (a b : ℝ) : (cePt a b) 0 = a := rfl

@[simp]
private lemma cePt_one (a b : ℝ) : (cePt a b) 1 = b := rfl

private lemma ce_norm_sq (x : Point2D) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private def ceO : Point2D := cePt 0 (1 / 2)

private def ceObs : Set Point2D :=
  {z | z 1 < 799 / 1000 ∧
    789 * z 0 - 580 * (z 1 - 1 / 100) < 0 ∧
    -789 * z 0 - 580 * (z 1 - 1 / 100) < 0}

private def ceOuter : Set Point2D :=
  {z | -1 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1}

private def ceLayout : Set Point2D := ceOuter \ ceObs

private lemma ceObs_mem_O : ceO ∈ ceObs := by
  simp only [ceObs, Set.mem_ofPred_eq, ceO, cePt_zero, cePt_one]
  norm_num

private def ceDom : ObstacleInradiusDomain ceLayout (Real.sqrt 3 / 6) :=
  let O := ceO
  let obs₀ := ceObs
  let outer₀ := ceOuter
  let L := ceLayout
  have hO_mem_obs : O ∈ obs₀ := ceObs_mem_O
  have hobs_conv : Convex ℝ obs₀ := by
    intro x hx y hy a b ha hb hab
    simp only [obs₀, ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at hx hy ⊢
    rcases hx with ⟨hx1, hx2, hx3⟩
    rcases hy with ⟨hy1, hy2, hy3⟩
    have hconv_lt : ∀ {u v c : ℝ}, u < c → v < c → a * u + b * v < c := by
      intro u v c hu hv
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have h1 : 0 < a * (c - u) := mul_pos ha_pos (sub_pos.mpr hu)
        have h2 : 0 ≤ b * (c - v) := mul_nonneg hb (sub_nonneg.mpr hv.le)
        have hid : c - (a * u + b * v) = a * (c - u) + b * (c - v) := by
          linear_combination -c * hab
        linarith
    refine ⟨hconv_lt hx1 hy1, ?_, ?_⟩
    · have h2 := hconv_lt hx2 hy2
      have hid : 789 * (a * x 0 + b * y 0) - 580 * (a * x 1 + b * y 1 - 1 / 100) =
          a * (789 * x 0 - 580 * (x 1 - 1 / 100)) +
            b * (789 * y 0 - 580 * (y 1 - 1 / 100)) := by
        linear_combination -(580 / 100 : ℝ) * hab
      linarith
    · have h3 := hconv_lt hx3 hy3
      have hid : -789 * (a * x 0 + b * y 0) - 580 * (a * x 1 + b * y 1 - 1 / 100) =
          a * (-789 * x 0 - 580 * (x 1 - 1 / 100)) +
            b * (-789 * y 0 - 580 * (y 1 - 1 / 100)) := by
        linear_combination -(580 / 100 : ℝ) * hab
      linarith
  have houter_conv : Convex ℝ outer₀ := by
    intro x hx y hy a b ha hb hab
    simp only [outer₀, ceOuter, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at hx hy ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  { outer := outer₀,
    convex_outer := houter_conv,
    b := 1,
      obs := fun _ ↦ obs₀,
      isOpen_obs := fun _ ↦ by
        have hc0 : Continuous fun z : Point2D ↦ z 0 := PiLp.continuous_apply 2 _ 0
        have hc1 : Continuous fun z : Point2D ↦ z 1 := PiLp.continuous_apply 2 _ 1
        have h2 : Continuous fun z : Point2D ↦ 789 * z 0 - 580 * (z 1 - 1 / 100) := by fun_prop
        have h3 : Continuous fun z : Point2D ↦ -789 * z 0 - 580 * (z 1 - 1 / 100) := by fun_prop
        exact (isOpen_lt hc1 continuous_const).inter
          ((isOpen_lt h2 continuous_const).inter (isOpen_lt h3 continuous_const)),
      isConnected_obs := fun _ ↦ hobs_conv.isConnected ⟨O, hO_mem_obs⟩,
      disjoint_obs := fun _ ↦ by
        rw [Set.disjoint_left]
        intro z hz hL
        exact hL.2 hz,
      layout_eq := by ext z; simp [ceLayout, outer₀, obs₀],
      center := fun _ ↦ O,
      ball_subset_hull := fun _ ↦ by
        intro z hz
        apply subset_convexHull ℝ obs₀
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have hsq : ‖z - O‖ ^ 2 ≤ (Real.sqrt 3 / 6) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hz 2
        rw [ce_norm_sq, div_pow, Real.sq_sqrt (by norm_num)] at hsq
        simp only [PiLp.sub_apply, O, ceO, cePt_zero, cePt_one] at hsq
        simp only [obs₀]
        refine ⟨?_, ?_, ?_⟩
        · nlinarith
        · have hcs : (789 * z 0 - 580 * (z 1 - 1 / 2)) ^ 2 ≤
              (789 ^ 2 + 580 ^ 2) * (z 0 ^ 2 + (z 1 - 1 / 2) ^ 2) := by
            have hid : (789 ^ 2 + 580 ^ 2) * (z 0 ^ 2 + (z 1 - 1 / 2) ^ 2) -
                (789 * z 0 - 580 * (z 1 - 1 / 2)) ^ 2 =
                (580 * z 0 + 789 * (z 1 - 1 / 2)) ^ 2 := by ring
            nlinarith [sq_nonneg (580 * z 0 + 789 * (z 1 - 1 / 2))]
          nlinarith
        · have hcs : (-789 * z 0 - 580 * (z 1 - 1 / 2)) ^ 2 ≤
              (789 ^ 2 + 580 ^ 2) * (z 0 ^ 2 + (z 1 - 1 / 2) ^ 2) := by
            have hid : (789 ^ 2 + 580 ^ 2) * (z 0 ^ 2 + (z 1 - 1 / 2) ^ 2) -
                (-789 * z 0 - 580 * (z 1 - 1 / 2)) ^ 2 =
                (-580 * z 0 + 789 * (z 1 - 1 / 2)) ^ 2 := by ring
            nlinarith [sq_nonneg (-580 * z 0 + 789 * (z 1 - 1 / 2))]
          nlinarith }

private abbrev ceHt : HyperTriangulation ceLayout 2 :=
  let obs₀ := ceObs
  let outer₀ := ceOuter
  let L := ceLayout
  let v₀ : Point2D := cePt (-3 / 5) (4 / 5)
  let v₁ : Point2D := cePt (3 / 5) (4 / 5)
  let v₂ : Point2D := cePt (59 / 100) (4 / 5)
  let p : Triangle2D := ⟨v₀, v₁, v₂⟩
  let t1 : Triangle2D := ⟨cePt (-1) 0, cePt 0 0, cePt 0 (1 / 100)⟩
  let t2 : Triangle2D := ⟨cePt (-1) 0, cePt 0 (1 / 100), cePt (-1) (1 / 100)⟩
  let t3 : Triangle2D := ⟨cePt 0 0, cePt 1 0, cePt 1 (1 / 100)⟩
  let t4 : Triangle2D := ⟨cePt 0 0, cePt 1 (1 / 100), cePt 0 (1 / 100)⟩
  let t5 : Triangle2D := ⟨cePt (-1) (799 / 1000), cePt 0 (799 / 1000), cePt 0 1⟩
  let t6 : Triangle2D := ⟨cePt (-1) (799 / 1000), cePt 0 1, cePt (-1) 1⟩
  let t7 : Triangle2D := ⟨cePt 0 (799 / 1000), cePt 1 (799 / 1000), cePt 1 1⟩
  let t8 : Triangle2D := ⟨cePt 0 (799 / 1000), cePt 1 1, cePt 0 1⟩
  let t9 : Triangle2D := ⟨cePt (-1) (1 / 100), cePt 0 (1 / 100), cePt (-58 / 100) (799 / 1000)⟩
  let t10 : Triangle2D :=
    ⟨cePt (-1) (1 / 100), cePt (-58 / 100) (799 / 1000), cePt (-1) (799 / 1000)⟩
  let t11 : Triangle2D := ⟨cePt 0 (1 / 100), cePt 1 (1 / 100), cePt 1 (799 / 1000)⟩
  let t12 : Triangle2D := ⟨cePt 0 (1 / 100), cePt 1 (799 / 1000), cePt (58 / 100) (799 / 1000)⟩
  let tris : Fin 13 → Triangle2D :=
    ![p, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
  have hbox_sub : ∀ (T : Triangle2D),
      (-1 ≤ T.v₀ 0 ∧ T.v₀ 0 ≤ 0 ∨ 0 ≤ T.v₀ 0 ∧ T.v₀ 0 ≤ 1) →
      (0 ≤ T.v₀ 1 ∧ T.v₀ 1 ≤ 1) →
      (-1 ≤ T.v₁ 0 ∧ T.v₁ 0 ≤ 0 ∨ 0 ≤ T.v₁ 0 ∧ T.v₁ 0 ≤ 1) →
      (0 ≤ T.v₁ 1 ∧ T.v₁ 1 ≤ 1) →
      (-1 ≤ T.v₂ 0 ∧ T.v₂ 0 ≤ 0 ∨ 0 ≤ T.v₂ 0 ∧ T.v₂ 0 ≤ 1) →
      (0 ≤ T.v₂ 1 ∧ T.v₂ 1 ≤ 1) →
      (∀ z ∈ T.toSet, z ∈ outer₀) := by
    intro T hx0 hy0 hx1 hy1 hx2 hy2 z hz
    rcases (T.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    simp only [outer₀]
    have hv0x : -1 ≤ T.v₀ 0 ∧ T.v₀ 0 ≤ 1 := by rcases hx0 with h | h <;> constructor <;> linarith
    have hv1x : -1 ≤ T.v₁ 0 ∧ T.v₁ 0 ≤ 1 := by rcases hx1 with h | h <;> constructor <;> linarith
    have hv2x : -1 ≤ T.v₂ 0 ∧ T.v₂ 0 ≤ 1 := by rcases hx2 with h | h <;> constructor <;> linarith
    have hconv3 : ∀ {u₀ u₁ u₂ lo hi : ℝ}, lo ≤ u₀ → u₀ ≤ hi → lo ≤ u₁ → u₁ ≤ hi →
        lo ≤ u₂ → u₂ ≤ hi →
        lo ≤ w₀ * u₀ + w₁ * u₁ + w₂ * u₂ ∧ w₀ * u₀ + w₁ * u₁ + w₂ * u₂ ≤ hi := by
      intro u₀ u₁ u₂ lo hi h0l h0h h1l h1h h2l h2h
      constructor
      · linarith [mul_nonneg hw₀ (sub_nonneg.mpr h0l), mul_nonneg hw₁ (sub_nonneg.mpr h1l),
          mul_nonneg hw₂ (sub_nonneg.mpr h2l),
          show w₀ * u₀ + w₁ * u₁ + w₂ * u₂ - lo =
            w₀ * (u₀ - lo) + w₁ * (u₁ - lo) + w₂ * (u₂ - lo) by
            linear_combination lo * hsum]
      · linarith [mul_nonneg hw₀ (sub_nonneg.mpr h0h), mul_nonneg hw₁ (sub_nonneg.mpr h1h),
          mul_nonneg hw₂ (sub_nonneg.mpr h2h),
          show hi - (w₀ * u₀ + w₁ * u₁ + w₂ * u₂) =
            w₀ * (hi - u₀) + w₁ * (hi - u₁) + w₂ * (hi - u₂) by
            linear_combination -hi * hsum]
    exact ⟨(hconv3 hv0x.1 hv0x.2 hv1x.1 hv1x.2 hv2x.1 hv2x.2).1,
      (hconv3 hv0x.1 hv0x.2 hv1x.1 hv1x.2 hv2x.1 hv2x.2).2,
      (hconv3 hy0.1 hy0.2 hy1.1 hy1.2 hy2.1 hy2.2).1,
      (hconv3 hy0.1 hy0.2 hy1.1 hy1.2 hy2.1 hy2.2).2⟩
  have hhalf_side : ∀ (T : Triangle2D),
      ((-1 ≤ T.v₀ 0 ∧ T.v₀ 0 ≤ 0 ∧ -1 ≤ T.v₁ 0 ∧ T.v₁ 0 ≤ 0 ∧ -1 ≤ T.v₂ 0 ∧ T.v₂ 0 ≤ 0) ∨
       (0 ≤ T.v₀ 0 ∧ T.v₀ 0 ≤ 1 ∧ 0 ≤ T.v₁ 0 ∧ T.v₁ 0 ≤ 1 ∧ 0 ≤ T.v₂ 0 ∧ T.v₂ 0 ≤ 1)) →
      (0 ≤ T.v₀ 1 ∧ T.v₀ 1 ≤ 1 ∧ 0 ≤ T.v₁ 1 ∧ T.v₁ 1 ≤ 1 ∧ 0 ≤ T.v₂ 1 ∧ T.v₂ 1 ≤ 1) →
      T.maxSideLength ≤ 2 := by
    intro T hx hy
    have hdist : ∀ a b : Point2D,
        ((-1 ≤ a 0 ∧ a 0 ≤ 0 ∧ -1 ≤ b 0 ∧ b 0 ≤ 0) ∨ (0 ≤ a 0 ∧ a 0 ≤ 1 ∧ 0 ≤ b 0 ∧ b 0 ≤ 1)) →
        (0 ≤ a 1 ∧ a 1 ≤ 1 ∧ 0 ≤ b 1 ∧ b 1 ≤ 1) → dist a b ≤ 2 := by
      intro a b habx haby
      have hsq : dist a b ^ 2 ≤ 2 ^ 2 := by
        rw [dist_eq_norm, ce_norm_sq]
        simp only [PiLp.sub_apply]
        rcases habx with hx' | hx' <;> nlinarith
      nlinarith [dist_nonneg (x := a) (y := b)]
    rw [Triangle2D.maxSideLength_def]
    rcases hx with hx' | hx'
    · exact max_le
        (hdist _ _ (Or.inl ⟨hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2.1⟩)
          ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩)
        (max_le
          (hdist _ _ (Or.inl ⟨hx'.2.2.1, hx'.2.2.2.1, hx'.2.2.2.2.1, hx'.2.2.2.2.2⟩)
            ⟨hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2⟩)
          (hdist _ _ (Or.inl ⟨hx'.2.2.2.2.1, hx'.2.2.2.2.2, hx'.1, hx'.2.1⟩)
            ⟨hy.2.2.2.2.1, hy.2.2.2.2.2, hy.1, hy.2.1⟩))
    · exact max_le
        (hdist _ _ (Or.inr ⟨hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2.1⟩)
          ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩)
        (max_le
          (hdist _ _ (Or.inr ⟨hx'.2.2.1, hx'.2.2.2.1, hx'.2.2.2.2.1, hx'.2.2.2.2.2⟩)
            ⟨hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2⟩)
          (hdist _ _ (Or.inr ⟨hx'.2.2.2.2.1, hx'.2.2.2.2.2, hx'.1, hx'.2.1⟩)
            ⟨hy.2.2.2.2.1, hy.2.2.2.2.2, hy.1, hy.2.1⟩))
  let ht : HyperTriangulation L 2 :=
    { M := 13
      tri := tris
      subset_layout := fun i z hz ↦ by
        fin_cases i
        all_goals
          simp only [tris, p, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12] at hz
        · refine ⟨hbox_sub p
            (Or.inl ⟨by dsimp only [p, v₀, cePt]; norm_num, by dsimp only [p, v₀, cePt]; norm_num⟩)
            ⟨by dsimp only [p, v₀, cePt]; norm_num, by dsimp only [p, v₀, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [p, v₁, cePt]; norm_num, by dsimp only [p, v₁, cePt]; norm_num⟩)
            ⟨by dsimp only [p, v₁, cePt]; norm_num, by dsimp only [p, v₁, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [p, v₂, cePt]; norm_num, by dsimp only [p, v₂, cePt]; norm_num⟩)
            ⟨by dsimp only [p, v₂, cePt]; norm_num, by dsimp only [p, v₂, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (p.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            p, v₀, v₁, v₂, cePt_zero, cePt_one]
          intro h; linarith
        · refine ⟨hbox_sub t1
            (Or.inl ⟨by dsimp only [t1, cePt]; norm_num, by dsimp only [t1, cePt]; norm_num⟩)
            ⟨by dsimp only [t1, cePt]; norm_num, by dsimp only [t1, cePt]; norm_num⟩
            (Or.inl ⟨by dsimp only [t1, cePt]; norm_num, by dsimp only [t1, cePt]; norm_num⟩)
            ⟨by dsimp only [t1, cePt]; norm_num, by dsimp only [t1, cePt]; norm_num⟩
            (Or.inl ⟨by dsimp only [t1, cePt]; norm_num, by dsimp only [t1, cePt]; norm_num⟩)
            ⟨by dsimp only [t1, cePt]; norm_num, by dsimp only [t1, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (t1.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t1, cePt_zero, cePt_one]
          intro h; linarith
        · refine ⟨hbox_sub t2
            (Or.inl ⟨by dsimp only [t2, cePt]; norm_num, by dsimp only [t2, cePt]; norm_num⟩)
            ⟨by dsimp only [t2, cePt]; norm_num, by dsimp only [t2, cePt]; norm_num⟩
            (Or.inl ⟨by dsimp only [t2, cePt]; norm_num, by dsimp only [t2, cePt]; norm_num⟩)
            ⟨by dsimp only [t2, cePt]; norm_num, by dsimp only [t2, cePt]; norm_num⟩
            (Or.inl ⟨by dsimp only [t2, cePt]; norm_num, by dsimp only [t2, cePt]; norm_num⟩)
            ⟨by dsimp only [t2, cePt]; norm_num, by dsimp only [t2, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (t2.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t2, cePt_zero, cePt_one]
          intro h; linarith
        · refine ⟨hbox_sub t3
            (Or.inr ⟨by dsimp only [t3, cePt]; norm_num, by dsimp only [t3, cePt]; norm_num⟩)
            ⟨by dsimp only [t3, cePt]; norm_num, by dsimp only [t3, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [t3, cePt]; norm_num, by dsimp only [t3, cePt]; norm_num⟩)
            ⟨by dsimp only [t3, cePt]; norm_num, by dsimp only [t3, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [t3, cePt]; norm_num, by dsimp only [t3, cePt]; norm_num⟩)
            ⟨by dsimp only [t3, cePt]; norm_num, by dsimp only [t3, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (t3.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t3, cePt_zero, cePt_one]
          intro h; linarith
        · refine ⟨hbox_sub t4
            (Or.inr ⟨by dsimp only [t4, cePt]; norm_num, by dsimp only [t4, cePt]; norm_num⟩)
            ⟨by dsimp only [t4, cePt]; norm_num, by dsimp only [t4, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [t4, cePt]; norm_num, by dsimp only [t4, cePt]; norm_num⟩)
            ⟨by dsimp only [t4, cePt]; norm_num, by dsimp only [t4, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [t4, cePt]; norm_num, by dsimp only [t4, cePt]; norm_num⟩)
            ⟨by dsimp only [t4, cePt]; norm_num, by dsimp only [t4, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (t4.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t4, cePt_zero, cePt_one]
          intro h; linarith
        · refine ⟨hbox_sub t5
            (Or.inl ⟨by dsimp only [t5, cePt]; norm_num, by dsimp only [t5, cePt]; norm_num⟩)
            ⟨by dsimp only [t5, cePt]; norm_num, by dsimp only [t5, cePt]; norm_num⟩
            (Or.inl ⟨by dsimp only [t5, cePt]; norm_num, by dsimp only [t5, cePt]; norm_num⟩)
            ⟨by dsimp only [t5, cePt]; norm_num, by dsimp only [t5, cePt]; norm_num⟩
            (Or.inl ⟨by dsimp only [t5, cePt]; norm_num, by dsimp only [t5, cePt]; norm_num⟩)
            ⟨by dsimp only [t5, cePt]; norm_num, by dsimp only [t5, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (t5.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t5, cePt_zero, cePt_one]
          intro h; linarith
        · refine ⟨hbox_sub t6
            (Or.inl ⟨by dsimp only [t6, cePt]; norm_num, by dsimp only [t6, cePt]; norm_num⟩)
            ⟨by dsimp only [t6, cePt]; norm_num, by dsimp only [t6, cePt]; norm_num⟩
            (Or.inl ⟨by dsimp only [t6, cePt]; norm_num, by dsimp only [t6, cePt]; norm_num⟩)
            ⟨by dsimp only [t6, cePt]; norm_num, by dsimp only [t6, cePt]; norm_num⟩
            (Or.inl ⟨by dsimp only [t6, cePt]; norm_num, by dsimp only [t6, cePt]; norm_num⟩)
            ⟨by dsimp only [t6, cePt]; norm_num, by dsimp only [t6, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (t6.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t6, cePt_zero, cePt_one]
          intro h; linarith
        · refine ⟨hbox_sub t7
            (Or.inr ⟨by dsimp only [t7, cePt]; norm_num, by dsimp only [t7, cePt]; norm_num⟩)
            ⟨by dsimp only [t7, cePt]; norm_num, by dsimp only [t7, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [t7, cePt]; norm_num, by dsimp only [t7, cePt]; norm_num⟩)
            ⟨by dsimp only [t7, cePt]; norm_num, by dsimp only [t7, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [t7, cePt]; norm_num, by dsimp only [t7, cePt]; norm_num⟩)
            ⟨by dsimp only [t7, cePt]; norm_num, by dsimp only [t7, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (t7.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t7, cePt_zero, cePt_one]
          intro h; linarith
        · refine ⟨hbox_sub t8
            (Or.inr ⟨by dsimp only [t8, cePt]; norm_num, by dsimp only [t8, cePt]; norm_num⟩)
            ⟨by dsimp only [t8, cePt]; norm_num, by dsimp only [t8, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [t8, cePt]; norm_num, by dsimp only [t8, cePt]; norm_num⟩)
            ⟨by dsimp only [t8, cePt]; norm_num, by dsimp only [t8, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [t8, cePt]; norm_num, by dsimp only [t8, cePt]; norm_num⟩)
            ⟨by dsimp only [t8, cePt]; norm_num, by dsimp only [t8, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (t8.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t8, cePt_zero, cePt_one]
          intro h; linarith
        · refine ⟨hbox_sub t9
            (Or.inl ⟨by dsimp only [t9, cePt]; norm_num, by dsimp only [t9, cePt]; norm_num⟩)
            ⟨by dsimp only [t9, cePt]; norm_num, by dsimp only [t9, cePt]; norm_num⟩
            (Or.inl ⟨by dsimp only [t9, cePt]; norm_num, by dsimp only [t9, cePt]; norm_num⟩)
            ⟨by dsimp only [t9, cePt]; norm_num, by dsimp only [t9, cePt]; norm_num⟩
            (Or.inl ⟨by dsimp only [t9, cePt]; norm_num, by dsimp only [t9, cePt]; norm_num⟩)
            ⟨by dsimp only [t9, cePt]; norm_num, by dsimp only [t9, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (t9.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t9, cePt_zero, cePt_one]
          intro h; linarith
        · refine ⟨hbox_sub t10
            (Or.inl ⟨by dsimp only [t10, cePt]; norm_num, by dsimp only [t10, cePt]; norm_num⟩)
            ⟨by dsimp only [t10, cePt]; norm_num, by dsimp only [t10, cePt]; norm_num⟩
            (Or.inl ⟨by dsimp only [t10, cePt]; norm_num, by dsimp only [t10, cePt]; norm_num⟩)
            ⟨by dsimp only [t10, cePt]; norm_num, by dsimp only [t10, cePt]; norm_num⟩
            (Or.inl ⟨by dsimp only [t10, cePt]; norm_num, by dsimp only [t10, cePt]; norm_num⟩)
            ⟨by dsimp only [t10, cePt]; norm_num, by dsimp only [t10, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (t10.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t10, cePt_zero, cePt_one]
          intro h; linarith
        · refine ⟨hbox_sub t11
            (Or.inr ⟨by dsimp only [t11, cePt]; norm_num, by dsimp only [t11, cePt]; norm_num⟩)
            ⟨by dsimp only [t11, cePt]; norm_num, by dsimp only [t11, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [t11, cePt]; norm_num, by dsimp only [t11, cePt]; norm_num⟩)
            ⟨by dsimp only [t11, cePt]; norm_num, by dsimp only [t11, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [t11, cePt]; norm_num, by dsimp only [t11, cePt]; norm_num⟩)
            ⟨by dsimp only [t11, cePt]; norm_num, by dsimp only [t11, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (t11.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t11, cePt_zero, cePt_one]
          intro h; linarith
        · refine ⟨hbox_sub t12
            (Or.inr ⟨by dsimp only [t12, cePt]; norm_num, by dsimp only [t12, cePt]; norm_num⟩)
            ⟨by dsimp only [t12, cePt]; norm_num, by dsimp only [t12, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [t12, cePt]; norm_num, by dsimp only [t12, cePt]; norm_num⟩)
            ⟨by dsimp only [t12, cePt]; norm_num, by dsimp only [t12, cePt]; norm_num⟩
            (Or.inr ⟨by dsimp only [t12, cePt]; norm_num, by dsimp only [t12, cePt]; norm_num⟩)
            ⟨by dsimp only [t12, cePt]; norm_num, by dsimp only [t12, cePt]; norm_num⟩ z hz, ?_⟩
          rcases (t12.mem_toSet_iff z).mp hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t12, cePt_zero, cePt_one]
          intro h; linarith
      cover_layout := fun z ⟨⟨hzx0, hzx1, hzy0, hzy1⟩, hnot_obs⟩ ↦ by
        rw [Set.mem_iUnion]
        simp only [ceObs, Set.mem_ofPred_eq, not_and_or, not_lt] at hnot_obs
        have hbox2 : ∀ {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁),
            x₀ ≤ z 0 → z 0 ≤ x₁ → y₀ ≤ z 1 → z 1 ≤ y₁ →
            z ∈ (⟨cePt x₀ y₀, cePt x₁ y₀, cePt x₁ y₁⟩ : Triangle2D).toSet ∨
              z ∈ (⟨cePt x₀ y₀, cePt x₁ y₁, cePt x₀ y₁⟩ : Triangle2D).toSet := by
          intro x₀ x₁ y₀ y₁ hx hy hx0 hx1 hy0 hy1
          by_cases hdiag : (z 1 - y₀) * (x₁ - x₀) ≤ (z 0 - x₀) * (y₁ - y₀)
          · left; rw [Triangle2D.mem_toSet_iff]
            have hdx : 0 < x₁ - x₀ := sub_pos.mpr hx
            have hdy : 0 < y₁ - y₀ := sub_pos.mpr hy
            let w₂ := (z 1 - y₀) / (y₁ - y₀)
            let w₁ := (z 0 - x₀) / (x₁ - x₀) - w₂
            refine ⟨1 - w₁ - w₂, w₁, w₂, ?_, ?_, div_nonneg (by linarith) hdy.le,
              by ring, ?_⟩
            · dsimp [w₁, w₂]; have : (z 0 - x₀) / (x₁ - x₀) ≤ 1 := by rw [div_le_one hdx]; linarith
              linarith
            · dsimp [w₁, w₂]; rw [sub_nonneg, div_le_div_iff₀ hdy hdx]; exact hdiag
            · ext i; fin_cases i
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                dsimp [w₁, cePt]; field_simp; ring
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                dsimp [w₁, w₂, cePt]; field_simp; ring
          · right; push Not at hdiag; rw [Triangle2D.mem_toSet_iff]
            have hdx : 0 < x₁ - x₀ := sub_pos.mpr hx
            have hdy : 0 < y₁ - y₀ := sub_pos.mpr hy
            let w₁ := (z 0 - x₀) / (x₁ - x₀)
            let w₂ := (z 1 - y₀) / (y₁ - y₀) - w₁
            refine ⟨1 - w₁ - w₂, w₁, w₂, ?_, div_nonneg (by linarith) hdx.le, ?_,
              by ring, ?_⟩
            · dsimp [w₂]; have : (z 1 - y₀) / (y₁ - y₀) ≤ 1 := by rw [div_le_one hdy]; linarith
              linarith
            · dsimp [w₂, w₁]; rw [sub_nonneg, div_le_div_iff₀ hdx hdy]; linarith
            · ext i; fin_cases i
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                dsimp [w₁, cePt]; field_simp; ring
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                dsimp [w₁, w₂, cePt]; field_simp; ring
        by_cases hy_lo : z 1 ≤ 1 / 100
        · by_cases hx_mid : z 0 ≤ 0
          · rcases hbox2 (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 100)
              hzx0 hx_mid hzy0 hy_lo with h | h
            · exact ⟨1, h⟩
            · exact ⟨2, h⟩
          · push Not at hx_mid
            rcases hbox2 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 100)
              hx_mid.le hzx1 hzy0 hy_lo with h | h
            · exact ⟨3, h⟩
            · exact ⟨4, h⟩
        · push Not at hy_lo
          by_cases hy_hi : 799 / 1000 ≤ z 1
          · by_cases hx_mid : z 0 ≤ 0
            · rcases hbox2 (by norm_num : (-1 : ℝ) < 0) (by norm_num : (799 / 1000 : ℝ) < 1)
                hzx0 hx_mid hy_hi hzy1 with h | h
              · exact ⟨5, h⟩
              · exact ⟨6, h⟩
            · push Not at hx_mid
              rcases hbox2 (by norm_num : (0 : ℝ) < 1) (by norm_num : (799 / 1000 : ℝ) < 1)
                hx_mid.le hzx1 hy_hi hzy1 with h | h
              · exact ⟨7, h⟩
              · exact ⟨8, h⟩
          · push Not at hy_hi
            have hs_nn : 0 ≤ (z 1 - 1 / 100) / (789 / 1000) := by positivity
            have hs_le : (z 1 - 1 / 100) / (789 / 1000) ≤ 1 := by
              rw [div_le_one (by norm_num)]; linarith
            set s := (z 1 - 1 / 100) / (789 / 1000)
            have hside : 0 ≤ 789 * z 0 - 580 * (z 1 - 1 / 100) ∨
                0 ≤ -789 * z 0 - 580 * (z 1 - 1 / 100) := by
              rcases hnot_obs with h | h | h
              · linarith
              · exact Or.inl h
              · exact Or.inr h
            rcases hside with hr_side | hl_side
            · have hz0_ge : (58 / 100) * s ≤ z 0 := by
                dsimp [s]; rw [mul_div, div_le_iff₀ (by norm_num)]; linarith
              by_cases hst : s ≤ z 0
              · refine ⟨11, ?_⟩
                rw [Triangle2D.mem_toSet_iff]
                refine ⟨1 - z 0, z 0 - s, s, by linarith, by linarith, hs_nn, by ring, ?_⟩
                ext i; fin_cases i
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  dsimp [tris, t11, cePt]; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  dsimp [tris, t11, cePt, s]; field_simp; ring
              · push Not at hst
                refine ⟨12, ?_⟩
                rw [Triangle2D.mem_toSet_iff]
                refine ⟨1 - s, (z 0 - (58 / 100) * s) / (42 / 100),
                  (s - z 0) / (42 / 100), by linarith, by positivity, by positivity,
                  by ring, ?_⟩
                ext i; fin_cases i
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  dsimp [tris, t12, cePt]; field_simp; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  dsimp [tris, t12, cePt, s]; field_simp; ring
            · have hz0_le : z 0 ≤ -(58 / 100) * s := by
                dsimp [s]; rw [mul_div, le_div_iff₀ (by norm_num)]; linarith
              by_cases hst : s ≤ (1 + z 0) / (42 / 100)
              · refine ⟨9, ?_⟩
                rw [Triangle2D.mem_toSet_iff]
                refine ⟨-z 0 - (58 / 100) * s, 1 + z 0 - (42 / 100) * s, s,
                  by linarith, ?_, hs_nn, by ring, ?_⟩
                · rw [le_div_iff₀ (by norm_num)] at hst; linarith
                · ext i; fin_cases i
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                    dsimp [tris, t9, cePt]; ring
                  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                    dsimp [tris, t9, cePt, s]; field_simp; ring
              · push Not at hst
                refine ⟨10, ?_⟩
                rw [Triangle2D.mem_toSet_iff]
                refine ⟨1 - s, (1 + z 0) / (42 / 100),
                  s - (1 + z 0) / (42 / 100), by linarith,
                  div_nonneg (by linarith) (by norm_num), by linarith,
                  by ring, ?_⟩
                ext i; fin_cases i
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  dsimp [tris, t10, cePt]; field_simp; ring
                · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  dsimp [tris, t10, cePt, s]; field_simp; ring
      side_le := fun i ↦ by
        fin_cases i
        · dsimp only [tris, p]
          rw [Triangle2D.maxSideLength_def]
          have hd01 : dist v₀ v₁ ≤ 2 := by
            have hnn : 0 ≤ dist v₀ v₁ := dist_nonneg
            have hsq : dist v₀ v₁ ^ 2 ≤ 2 ^ 2 := by
              rw [dist_eq_norm, ce_norm_sq]; simp [v₀, v₁]; norm_num
            nlinarith
          have hd12 : dist v₁ v₂ ≤ 2 := by
            have hnn : 0 ≤ dist v₁ v₂ := dist_nonneg
            have hsq : dist v₁ v₂ ^ 2 ≤ 2 ^ 2 := by
              rw [dist_eq_norm, ce_norm_sq]; simp [v₁, v₂]; norm_num
            nlinarith
          have hd20 : dist v₂ v₀ ≤ 2 := by
            have hnn : 0 ≤ dist v₂ v₀ := dist_nonneg
            have hsq : dist v₂ v₀ ^ 2 ≤ 2 ^ 2 := by
              rw [dist_eq_norm, ce_norm_sq]; simp [v₂, v₀]; norm_num
            nlinarith
          exact max_le hd01 (max_le hd12 hd20)
        · dsimp only [tris, t1, cePt]
          exact hhalf_side _ (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        · dsimp only [tris, t2, cePt]
          exact hhalf_side _ (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        · dsimp only [tris, t3, cePt]
          exact hhalf_side _ (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        · dsimp only [tris, t4, cePt]
          exact hhalf_side _ (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        · dsimp only [tris, t5, cePt]
          exact hhalf_side _ (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        · dsimp only [tris, t6, cePt]
          exact hhalf_side _ (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        · dsimp only [tris, t7, cePt]
          exact hhalf_side _ (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        · dsimp only [tris, t8, cePt]
          exact hhalf_side _ (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        · dsimp only [tris, t9, cePt]
          exact hhalf_side _ (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        · dsimp only [tris, t10, cePt]
          exact hhalf_side _ (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        · dsimp only [tris, t11, cePt]
          exact hhalf_side _ (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        · dsimp only [tris, t12, cePt]
          exact hhalf_side _ (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩ }
  ht

private lemma ceHt_M : ceHt.M = 13 := rfl

private lemma ceHt_tri_zero :
    ceHt.tri ⟨0, ceHt_M ▸ (by norm_num)⟩ =
      ⟨cePt (-3 / 5) (4 / 5), cePt (3 / 5) (4 / 5), cePt (59 / 100) (4 / 5)⟩ := rfl

/-- Counterexample to Lemma 3 (`main.tex:450`): with communication range $r = 1$ and minimum
obstacle convex-hull inradius $\delta_{\min} = \frac{\sqrt{3}}{6}$, there exists a valid
obstacle-perforated domain $L$, a hyper-triangulation $\mathcal{HT}(R, L)$, a triangle $p$, a
point $X \in \mathcal{V}_r(p)$, and an interior point $Q \in p$ such that
$X \notin \mathcal{V}_r(Q)$. -/
theorem counterexample_lemma3_sqrt_three_div_six :
    ∃ (L : Set Point2D) (R : ℝ)
      (_dom : ObstacleInradiusDomain L (Real.sqrt 3 / 6))
      (ht : HyperTriangulation L R) (i : Fin ht.M)
      (X Q : Point2D),
      X ∈ triangleVisibility L 1 (ht.tri i) ∧
      Q ∈ (ht.tri i).toSet ∧
      X ∉ pointVisibility L 1 Q := by
  let v₀ : Point2D := cePt (-3 / 5) (4 / 5)
  let v₁ : Point2D := cePt (3 / 5) (4 / 5)
  let v₂ : Point2D := cePt (59 / 100) (4 / 5)
  let X : Point2D := cePt 0 0
  let Q : Point2D := cePt 0 (4 / 5)
  refine ⟨ceLayout, 2, ceDom, ceHt, ⟨0, ceHt_M ▸ (by norm_num)⟩, X, Q, ?_, ?_, ?_⟩
  · have hXL : X ∈ ceLayout := by
      refine ⟨?_, ?_⟩
      · simp only [ceOuter, Set.mem_ofPred_eq, X, cePt_zero, cePt_one]; norm_num
      · simp only [ceObs, Set.mem_ofPred_eq, X, cePt_zero, cePt_one]; intro h; linarith
    rw [ceHt_tri_zero]
    simp only [mem_triangleVisibility_iff, mem_pointVisibility_iff]
    refine ⟨⟨hXL, ?_, ?_⟩, ⟨hXL, ?_, ?_⟩, ⟨hXL, ?_, ?_⟩⟩
    · rintro z ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [ceOuter, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          X, cePt_zero, cePt_one]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          X, cePt_zero, cePt_one]
        intro h; linarith
    · have hnn : 0 ≤ dist (cePt (-3 / 5) (4 / 5)) X := dist_nonneg
      have hsq : dist (cePt (-3 / 5) (4 / 5)) X ^ 2 ≤ 1 ^ 2 := by
        rw [dist_eq_norm, ce_norm_sq]
        simp only [PiLp.sub_apply, X, cePt_zero, cePt_one]
        norm_num
      nlinarith
    · rintro z ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [ceOuter, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          X, cePt_zero, cePt_one]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          X, cePt_zero, cePt_one]
        intro h; linarith
    · have hnn : 0 ≤ dist (cePt (3 / 5) (4 / 5)) X := dist_nonneg
      have hsq : dist (cePt (3 / 5) (4 / 5)) X ^ 2 ≤ 1 ^ 2 := by
        rw [dist_eq_norm, ce_norm_sq]
        simp only [PiLp.sub_apply, X, cePt_zero, cePt_one]
        norm_num
      nlinarith
    · rintro z ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [ceOuter, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          X, cePt_zero, cePt_one]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simp only [ceObs, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          X, cePt_zero, cePt_one]
        intro h; linarith
    · have hnn : 0 ≤ dist (cePt (59 / 100) (4 / 5)) X := dist_nonneg
      have hsq : dist (cePt (59 / 100) (4 / 5)) X ^ 2 ≤ 1 ^ 2 := by
        rw [dist_eq_norm, ce_norm_sq]
        simp only [PiLp.sub_apply, X, cePt_zero, cePt_one]
        norm_num
      nlinarith
  · rw [ceHt_tri_zero, Triangle2D.mem_toSet_iff]
    refine ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, le_rfl, by norm_num, ?_⟩
    ext i; fin_cases i <;> simp [Q] <;> norm_num
  · rw [mem_pointVisibility_iff]
    rintro ⟨_, hseg, _⟩
    have hO_seg : ceO ∈ segment ℝ Q X := by
      refine ⟨5 / 8, 3 / 8, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i <;> simp [Q, X, ceO]; norm_num
    have hO_L : ceO ∈ ceLayout := hseg hO_seg
    exact hO_L.2 ceObs_mem_O

end

end Papers.arxiv_2507_21676
