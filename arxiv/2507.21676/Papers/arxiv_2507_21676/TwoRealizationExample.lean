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

public import Papers.arxiv_2507_21676.PVGraph

/-!
# Two-Realization Stochastic Environment Instantiation

This module constructs a concrete, non-degenerate two-realization ($T = 2$) stochastic
environment on the unit square $[0, 1]^2$ with a moving square obstacle, verifying jointly
that the hyper-triangulations $\mathcal{HT}(R, \mathcal{L}^{(t)})$, PV graph, and two-AP
seamless Line-of-Sight coverage conditions hold simultaneously.

## Main declarations

* `exampleTwoRealization_seamless_coverage`: constructive witness of a $T = 2$ stochastic
  environment with $M^{(0)} = M^{(1)} = 8$ triangles, communication range $r = 2$,
  hyper-triangulation bound $R = 2 \le \sqrt{3}\,r$, and two corner access points guaranteeing
  full LoS coverage across both obstacle realizations.
-/

public section

namespace Papers.arxiv_2507_21676

noncomputable section

private def exPt (a b : ℝ) : Point2D :=
  WithLp.toLp 2 ![a, b]

/-- Concrete two-realization ($T = 2$) stochastic environment on the unit square $[0, 1]^2$
with a moving square obstacle occupying $(1/8, 3/8)^2$ in realization $0$ and $(5/8, 7/8)^2$ in
realization $1$, verifying jointly that the hyper-triangulations, PV graph, and two-AP
seamless LoS coverage hypotheses are simultaneously satisfied on a non-degenerate layout. -/
theorem exampleTwoRealization_seamless_coverage :
    ∃ (env : StochasticEnvironment) (r : ℝ) (ap : Fin 2 → Point2D),
      env.T = 2 ∧
      0 < r ∧
      env.R ≤ Real.sqrt 3 * r ∧
      (∀ t : Fin env.T, ∀ Q ∈ env.layout t,
        ∃ j : Fin 2, Q ∈ pointVisibility (env.layout t) r (ap j)) := by
  let obs₀ : Set Point2D := {z | 1 / 8 < z 0 ∧ z 0 < 3 / 8 ∧ 1 / 8 < z 1 ∧ z 1 < 3 / 8}
  let obs₁ : Set Point2D := {z | 5 / 8 < z 0 ∧ z 0 < 7 / 8 ∧ 5 / 8 < z 1 ∧ z 1 < 7 / 8}
  let outer : Set Point2D := {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1}
  let L₀ : Set Point2D := outer \ obs₀
  let L₁ : Set Point2D := outer \ obs₁
  let t0a : Triangle2D := ⟨exPt 0 0, exPt 1 0, exPt 1 (1 / 8)⟩
  let t0b : Triangle2D := ⟨exPt 0 0, exPt 1 (1 / 8), exPt 0 (1 / 8)⟩
  let t0c : Triangle2D := ⟨exPt 0 (3 / 8), exPt 1 (3 / 8), exPt 1 1⟩
  let t0d : Triangle2D := ⟨exPt 0 (3 / 8), exPt 1 1, exPt 0 1⟩
  let t0e : Triangle2D := ⟨exPt 0 (1 / 8), exPt (1 / 8) (1 / 8), exPt (1 / 8) (3 / 8)⟩
  let t0f : Triangle2D := ⟨exPt 0 (1 / 8), exPt (1 / 8) (3 / 8), exPt 0 (3 / 8)⟩
  let t0g : Triangle2D := ⟨exPt (3 / 8) (1 / 8), exPt 1 (1 / 8), exPt 1 (3 / 8)⟩
  let t0h : Triangle2D := ⟨exPt (3 / 8) (1 / 8), exPt 1 (3 / 8), exPt (3 / 8) (3 / 8)⟩
  let tris₀ : Fin 8 → Triangle2D :=
    ![t0a, t0b, t0c, t0d, t0e, t0f, t0g, t0h]
  let t1a : Triangle2D := ⟨exPt 0 0, exPt 1 0, exPt 1 (5 / 8)⟩
  let t1b : Triangle2D := ⟨exPt 0 0, exPt 1 (5 / 8), exPt 0 (5 / 8)⟩
  let t1c : Triangle2D := ⟨exPt 0 (7 / 8), exPt 1 (7 / 8), exPt 1 1⟩
  let t1d : Triangle2D := ⟨exPt 0 (7 / 8), exPt 1 1, exPt 0 1⟩
  let t1e : Triangle2D := ⟨exPt 0 (5 / 8), exPt (5 / 8) (5 / 8), exPt (5 / 8) (7 / 8)⟩
  let t1f : Triangle2D := ⟨exPt 0 (5 / 8), exPt (5 / 8) (7 / 8), exPt 0 (7 / 8)⟩
  let t1g : Triangle2D := ⟨exPt (7 / 8) (5 / 8), exPt 1 (5 / 8), exPt 1 (7 / 8)⟩
  let t1h : Triangle2D := ⟨exPt (7 / 8) (5 / 8), exPt 1 (7 / 8), exPt (7 / 8) (7 / 8)⟩
  let tris₁ : Fin 8 → Triangle2D :=
    ![t1a, t1b, t1c, t1d, t1e, t1f, t1g, t1h]
  have hrect_tri : ∀ {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (z : Point2D),
      x₀ ≤ z 0 ∧ z 0 ≤ x₁ ∧ y₀ ≤ z 1 ∧ z 1 ≤ y₁ ↔
        z ∈ (⟨exPt x₀ y₀, exPt x₁ y₀, exPt x₁ y₁⟩ : Triangle2D).toSet ∪
          (⟨exPt x₀ y₀, exPt x₁ y₁, exPt x₀ y₁⟩ : Triangle2D).toSet := by
    intro x₀ x₁ y₀ y₁ hx hy z
    constructor
    · rintro ⟨hx0, hx1, hy0, hy1⟩
      by_cases hdiag : (z 1 - y₀) * (x₁ - x₀) ≤ (z 0 - x₀) * (y₁ - y₀)
      · left
        rw [Triangle2D.mem_toSet_iff]
        by_cases hdx : x₁ - x₀ = 0
        · have hx01 : x₁ = x₀ := by linarith
          have hzx : z 0 = x₀ := by linarith
          by_cases hdy : y₁ - y₀ = 0
          · have hy01 : y₁ = y₀ := by linarith
            have hzy : z 1 = y₀ := by linarith
            refine ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, ?_⟩
            ext i; fin_cases i <;> simp [exPt, hzx, hzy]
          · have hy_pos : 0 < y₁ - y₀ := lt_of_le_of_ne (sub_nonneg.mpr hy) (Ne.symm hdy)
            let w₂ := (z 1 - y₀) / (y₁ - y₀)
            refine ⟨1 - w₂, 0, w₂, ?_, le_rfl, div_nonneg (by linarith) hy_pos.le,
              by ring, ?_⟩
            · dsimp [w₂]; rw [sub_nonneg, div_le_one hy_pos]; linarith
            · ext i; fin_cases i
              · simp [exPt, hx01, hzx]; ring
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exPt]
                dsimp [w₂]; field_simp; ring
        · have hx_pos : 0 < x₁ - x₀ := lt_of_le_of_ne (sub_nonneg.mpr hx) (Ne.symm hdx)
          by_cases hdy : y₁ - y₀ = 0
          · have hy01 : y₁ = y₀ := by linarith
            have hzy : z 1 = y₀ := by linarith
            let w₁ := (z 0 - x₀) / (x₁ - x₀)
            refine ⟨1 - w₁, w₁, 0, ?_, div_nonneg (by linarith) hx_pos.le, le_rfl,
              by ring, ?_⟩
            · dsimp [w₁]; rw [sub_nonneg, div_le_one hx_pos]; linarith
            · ext i; fin_cases i
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exPt]
                dsimp [w₁]; field_simp; ring
              · simp [exPt, hy01, hzy]; ring
          · have hy_pos : 0 < y₁ - y₀ := lt_of_le_of_ne (sub_nonneg.mpr hy) (Ne.symm hdy)
            let w₂ := (z 1 - y₀) / (y₁ - y₀)
            let w₁ := (z 0 - x₀) / (x₁ - x₀) - w₂
            let w₀ := 1 - w₁ - w₂
            have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) hy_pos.le
            have hw₁ : 0 ≤ w₁ := by
              dsimp [w₁, w₂]
              rw [sub_nonneg, div_le_div_iff₀ hy_pos hx_pos]
              exact hdiag
            have hw₀ : 0 ≤ w₀ := by
              dsimp [w₀, w₁]
              have : (z 0 - x₀) / (x₁ - x₀) ≤ 1 := by
                rw [div_le_one hx_pos]; linarith
              linarith
            refine ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, by dsimp [w₀]; ring, ?_⟩
            ext i; fin_cases i
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exPt]
              dsimp [w₀, w₁]; field_simp; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exPt]
              dsimp [w₀, w₁, w₂]; field_simp; ring
      · right
        push Not at hdiag
        rw [Triangle2D.mem_toSet_iff]
        have hdx_pos : 0 < x₁ - x₀ := by nlinarith
        have hdy_pos : 0 < y₁ - y₀ := by nlinarith
        let w₁ := (z 0 - x₀) / (x₁ - x₀)
        let w₂ := (z 1 - y₀) / (y₁ - y₀) - w₁
        let w₀ := 1 - w₁ - w₂
        have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) hdx_pos.le
        have hw₂ : 0 ≤ w₂ := by
          dsimp [w₂, w₁]
          rw [sub_nonneg, div_le_div_iff₀ hdx_pos hdy_pos]
          linarith
        have hw₀ : 0 ≤ w₀ := by
          dsimp [w₀, w₂]
          have : (z 1 - y₀) / (y₁ - y₀) ≤ 1 := by rw [div_le_one hdy_pos]; linarith
          linarith
        refine ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, by dsimp [w₀]; ring, ?_⟩
        ext i; fin_cases i
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exPt]
          dsimp [w₀, w₁]; field_simp; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exPt]
          dsimp [w₀, w₁, w₂]; field_simp; ring
    · rintro (h1 | h2)
      · rcases (Triangle2D.mem_toSet_iff _ z).mp h1 with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exPt, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        refine ⟨by linarith [mul_nonneg hw₁ (sub_nonneg.mpr hx), mul_nonneg hw₂ (sub_nonneg.mpr hx),
            (show w₀ * x₀ + w₁ * x₁ + w₂ * x₁ - x₀ = (w₁ + w₂) * (x₁ - x₀) by
              linear_combination x₀ * hsum)],
          by linarith [mul_nonneg hw₀ (sub_nonneg.mpr hx),
            (show x₁ - (w₀ * x₀ + w₁ * x₁ + w₂ * x₁) = w₀ * (x₁ - x₀) by
              linear_combination -x₁ * hsum)],
          by linarith [mul_nonneg hw₂ (sub_nonneg.mpr hy),
            (show w₀ * y₀ + w₁ * y₀ + w₂ * y₁ - y₀ = w₂ * (y₁ - y₀) by
              linear_combination y₀ * hsum)],
          by linarith [mul_nonneg hw₀ (sub_nonneg.mpr hy), mul_nonneg hw₁ (sub_nonneg.mpr hy),
            (show y₁ - (w₀ * y₀ + w₁ * y₀ + w₂ * y₁) = (w₀ + w₁) * (y₁ - y₀) by
              linear_combination -y₁ * hsum)]⟩
      · rcases (Triangle2D.mem_toSet_iff _ z).mp h2 with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exPt, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        refine ⟨by linarith [mul_nonneg hw₁ (sub_nonneg.mpr hx),
            (show w₀ * x₀ + w₁ * x₁ + w₂ * x₀ - x₀ = w₁ * (x₁ - x₀) by
              linear_combination x₀ * hsum)],
          by linarith [mul_nonneg hw₀ (sub_nonneg.mpr hx), mul_nonneg hw₂ (sub_nonneg.mpr hx),
            (show x₁ - (w₀ * x₀ + w₁ * x₁ + w₂ * x₀) = (w₀ + w₂) * (x₁ - x₀) by
              linear_combination -x₁ * hsum)],
          by linarith [mul_nonneg hw₁ (sub_nonneg.mpr hy), mul_nonneg hw₂ (sub_nonneg.mpr hy),
            (show w₀ * y₀ + w₁ * y₁ + w₂ * y₁ - y₀ = (w₁ + w₂) * (y₁ - y₀) by
              linear_combination y₀ * hsum)],
          by linarith [mul_nonneg hw₀ (sub_nonneg.mpr hy),
            (show y₁ - (w₀ * y₀ + w₁ * y₁ + w₂ * y₁) = w₀ * (y₁ - y₀) by
              linear_combination -y₁ * hsum)]⟩
  have hside_rect : ∀ {x₀ x₁ y₀ y₁ : ℝ}, 0 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 1 →
      0 ≤ y₀ → y₀ ≤ y₁ → y₁ ≤ 1 →
      (⟨exPt x₀ y₀, exPt x₁ y₀, exPt x₁ y₁⟩ : Triangle2D).maxSideLength ≤ 2 ∧
      (⟨exPt x₀ y₀, exPt x₁ y₁, exPt x₀ y₁⟩ : Triangle2D).maxSideLength ≤ 2 := by
    intro x₀ x₁ y₀ y₁ hx0 hxx hx1 hy0 hyy hy1
    have hdist : ∀ a₀ b₀ a₁ b₁ : ℝ, 0 ≤ a₀ → a₀ ≤ a₁ → a₁ ≤ 1 →
        0 ≤ b₀ → b₀ ≤ b₁ → b₁ ≤ 1 → dist (exPt a₀ b₀) (exPt a₁ b₁) ≤ 2 := by
      intro a₀ b₀ a₁ b₁ ha0 haa ha1 hb0 hbb hb1
      have hsq : dist (exPt a₀ b₀) (exPt a₁ b₁) ^ 2 ≤ 2 ^ 2 := by
        rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, exPt, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        nlinarith
      nlinarith [dist_nonneg (x := exPt a₀ b₀) (y := exPt a₁ b₁)]
    have hd1 : dist (exPt x₁ y₁) (exPt x₀ y₀) ≤ 2 := by
      rw [dist_comm]; exact hdist x₀ y₀ x₁ y₁ hx0 hxx hx1 hy0 hyy hy1
    have hd2 : dist (exPt x₁ y₁) (exPt x₀ y₁) ≤ 2 := by
      rw [dist_comm]; exact hdist x₀ y₁ x₁ y₁ hx0 hxx hx1 (hy0.trans hyy) le_rfl hy1
    have hd3 : dist (exPt x₀ y₁) (exPt x₀ y₀) ≤ 2 := by
      rw [dist_comm]; exact hdist x₀ y₀ x₀ y₁ hx0 le_rfl (hxx.trans hx1) hy0 hyy hy1
    rw [Triangle2D.maxSideLength_def, Triangle2D.maxSideLength_def]
    refine ⟨max_le (hdist x₀ y₀ x₁ y₀ hx0 hxx hx1 hy0 le_rfl (hyy.trans hy1))
        (max_le (hdist x₁ y₀ x₁ y₁ (hx0.trans hxx) le_rfl hx1 hy0 hyy hy1) hd1),
      max_le (hdist x₀ y₀ x₁ y₁ hx0 hxx hx1 hy0 hyy hy1) (max_le hd2 hd3)⟩
  let ht₀ : HyperTriangulation L₀ 2 :=
    { M := 8
      tri := tris₀
      subset_layout := fun i z hz ↦ by
        fin_cases i
        all_goals
          simp only [tris₀, t0a, t0b, t0c, t0d, t0e, t0f, t0g, t0h] at hz
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inl hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₀, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inr hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₀, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inl hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₀, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inr hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₀, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inl hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₀, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inr hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₀, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inl hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₀, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inr hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₀, Set.mem_ofPred_eq]; intro h; linarith
      cover_layout := fun z ⟨⟨hzx0, hzx1, hzy0, hzy1⟩, hnot_obs⟩ ↦ by
        rw [Set.mem_iUnion]
        simp only [obs₀, Set.mem_ofPred_eq, not_and_or, not_lt] at hnot_obs
        by_cases hy_lo : z 1 ≤ 1 / 8
        · rcases (hrect_tri (by norm_num) (by norm_num) z).mp
            ⟨hzx0, hzx1, hzy0, hy_lo⟩ with h | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
        · push Not at hy_lo
          by_cases hy_hi : 3 / 8 ≤ z 1
          · rcases (hrect_tri (by norm_num) (by norm_num) z).mp
              ⟨hzx0, hzx1, hy_hi, hzy1⟩ with h | h
            · exact ⟨2, h⟩
            · exact ⟨3, h⟩
          · push Not at hy_hi
            have hx_side : z 0 ≤ 1 / 8 ∨ 3 / 8 ≤ z 0 := by
              rcases hnot_obs with h | h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · linarith
              · linarith
            rcases hx_side with hx_lo | hx_hi
            · rcases (hrect_tri (by norm_num) (by norm_num) z).mp
                ⟨hzx0, hx_lo, hy_lo.le, hy_hi.le⟩ with h | h
              · exact ⟨4, h⟩
              · exact ⟨5, h⟩
            · rcases (hrect_tri (by norm_num) (by norm_num) z).mp
                ⟨hx_hi, hzx1, hy_lo.le, hy_hi.le⟩ with h | h
              · exact ⟨6, h⟩
              · exact ⟨7, h⟩
      side_le := fun i ↦ by
        fin_cases i
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).1
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).2
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).1
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).2
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).1
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).2
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).1
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).2 }
  let ht₁ : HyperTriangulation L₁ 2 :=
    { M := 8
      tri := tris₁
      subset_layout := fun i z hz ↦ by
        fin_cases i
        all_goals
          simp only [tris₁, t1a, t1b, t1c, t1d, t1e, t1f, t1g, t1h] at hz
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inl hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₁, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inr hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₁, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inl hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₁, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inr hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₁, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inl hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₁, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inr hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₁, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inl hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₁, Set.mem_ofPred_eq]; intro h; linarith
        · have hb := (hrect_tri (by norm_num) (by norm_num) z).mpr (Or.inr hz)
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
          simp only [obs₁, Set.mem_ofPred_eq]; intro h; linarith
      cover_layout := fun z ⟨⟨hzx0, hzx1, hzy0, hzy1⟩, hnot_obs⟩ ↦ by
        rw [Set.mem_iUnion]
        simp only [obs₁, Set.mem_ofPred_eq, not_and_or, not_lt] at hnot_obs
        by_cases hy_lo : z 1 ≤ 5 / 8
        · rcases (hrect_tri (by norm_num) (by norm_num) z).mp
            ⟨hzx0, hzx1, hzy0, hy_lo⟩ with h | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
        · push Not at hy_lo
          by_cases hy_hi : 7 / 8 ≤ z 1
          · rcases (hrect_tri (by norm_num) (by norm_num) z).mp
              ⟨hzx0, hzx1, hy_hi, hzy1⟩ with h | h
            · exact ⟨2, h⟩
            · exact ⟨3, h⟩
          · push Not at hy_hi
            have hx_side : z 0 ≤ 5 / 8 ∨ 7 / 8 ≤ z 0 := by
              rcases hnot_obs with h | h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · linarith
              · linarith
            rcases hx_side with hx_lo | hx_hi
            · rcases (hrect_tri (by norm_num) (by norm_num) z).mp
                ⟨hzx0, hx_lo, hy_lo.le, hy_hi.le⟩ with h | h
              · exact ⟨4, h⟩
              · exact ⟨5, h⟩
            · rcases (hrect_tri (by norm_num) (by norm_num) z).mp
                ⟨hx_hi, hzx1, hy_lo.le, hy_hi.le⟩ with h | h
              · exact ⟨6, h⟩
              · exact ⟨7, h⟩
      side_le := fun i ↦ by
        fin_cases i
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).1
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).2
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).1
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).2
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).1
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).2
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).1
        · exact (hside_rect (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)).2 }
  let env : StochasticEnvironment :=
    { T := 2
      R := 2
      layout := ![L₀, L₁]
      ht := fun ⟨t, ht⟩ ↦ by
        match t, ht with
        | 0, _ => exact ht₀
        | 1, _ => exact ht₁ }
  let ap : Fin 2 → Point2D := ![exPt 0 1, exPt 1 0]
  have hsq_cov : ∀ {lo hi : ℝ} (hlo0 : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi1 : hi ≤ 1)
      (Q : Point2D),
      (0 ≤ Q 0 ∧ Q 0 ≤ 1 ∧ 0 ≤ Q 1 ∧ Q 1 ≤ 1) →
      ¬ (lo < Q 0 ∧ Q 0 < hi ∧ lo < Q 1 ∧ Q 1 < hi) →
      ∃ j : Fin 2, Q ∈ pointVisibility
        (outer \ {z | lo < z 0 ∧ z 0 < hi ∧ lo < z 1 ∧ z 1 < hi}) 2 (ap j) := by
    intro lo hi hlo0 hlohi hhi1 Q hQ_out hnot
    have hdist_box : ∀ p z : Point2D,
        (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1) →
        (0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1) → dist p z ≤ 2 := by
      intro p z hp hz
      have hsq : dist p z ^ 2 ≤ 2 ^ 2 := by
        rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith
      nlinarith [dist_nonneg (x := p) (y := z)]
    simp only [not_and_or, not_lt] at hnot
    have hcases : (Q 0 ≤ lo ∨ hi ≤ Q 1) ∨ (hi ≤ Q 0 ∨ Q 1 ≤ lo) := by
      rcases hnot with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr h)
    rcases hcases with h0 | h1
    · refine ⟨0, ?_⟩
      rw [mem_pointVisibility_iff]
      have hap0 : 0 ≤ ap 0 0 ∧ ap 0 0 ≤ 1 ∧ 0 ≤ ap 0 1 ∧ ap 0 1 ≤ 1 := by
        simp [ap, exPt]
      refine ⟨⟨hQ_out, by simp only [Set.mem_ofPred_eq, not_and_or, not_lt]; exact hnot⟩,
        ?_, hdist_box (ap 0) Q hap0 hQ_out⟩
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      have hz_out : 0 ≤ (a • ap 0 + b • Q) 0 ∧ (a • ap 0 + b • Q) 0 ≤ 1 ∧
          0 ≤ (a • ap 0 + b • Q) 1 ∧ (a • ap 0 + b • Q) 1 ≤ 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ap, exPt,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      refine ⟨hz_out, ?_⟩
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ap, exPt,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      intro hobs
      rcases h0 with hx_le | hy_ge <;> nlinarith
    · refine ⟨1, ?_⟩
      rw [mem_pointVisibility_iff]
      have hap1 : 0 ≤ ap 1 0 ∧ ap 1 0 ≤ 1 ∧ 0 ≤ ap 1 1 ∧ ap 1 1 ≤ 1 := by
        simp [ap, exPt]
      refine ⟨⟨hQ_out, by simp only [Set.mem_ofPred_eq, not_and_or, not_lt]; exact hnot⟩,
        ?_, hdist_box (ap 1) Q hap1 hQ_out⟩
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      have hz_out : 0 ≤ (a • ap 1 + b • Q) 0 ∧ (a • ap 1 + b • Q) 0 ≤ 1 ∧
          0 ≤ (a • ap 1 + b • Q) 1 ∧ (a • ap 1 + b • Q) 1 ≤ 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ap, exPt,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      refine ⟨hz_out, ?_⟩
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ap, exPt,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      intro hobs
      rcases h1 with hx_ge | hy_le <;> nlinarith
  refine ⟨env, 2, ap, rfl, by norm_num, ?_, ?_⟩
  · have h1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · intro t Q hQ
    rcases t with ⟨_ | _ | k, hk⟩
    · exact hsq_cov (by norm_num) (by norm_num) (by norm_num) Q hQ.1 hQ.2
    · exact hsq_cov (by norm_num) (by norm_num) (by norm_num) Q hQ.1 hQ.2
    · dsimp only [env] at hk; omega

end

end Papers.arxiv_2507_21676
