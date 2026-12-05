module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "$\mathcal{KL}$ and Lyapunov
   Approaches for Discrete-time Peak Computation Problems", arXiv:2509.24689,
   https://arxiv.org/abs/2509.24689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24689.Defs
public import Papers.arxiv_2509_24689.KLApproach
public import Papers.arxiv_2509_24689.LyapunovApproach
import Papers.arxiv_2509_24689.RunningExampleTheory
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Source Statement Discrepancy Counterexamples (`arXiv:2509.24689`)

Explicit, self-contained counterexamples on genuine `EuclideanSpace ℝ (Fin 2)` carriers
documenting seven statement discrepancies in `lyapunovworkarxiv.tex` (`arXiv:2509.24689`):

1. **Proposition 9**:
   - `erratum_prop9_khalil_envelopes_not_classK`: exhibits `f x = min ‖x‖ 1 + max (‖x‖ - 2) 0`,
     `X = Set.univ`, `r = 3`, satisfying every local and global hypothesis of Proposition 9, yet
     both raw radial envelopes `Dynamics.posDefLowerEnvelope f 3` and
     `Dynamics.posDefUpperEnvelope f` fail strict monotonicity on `[1, 2]` and thus belong neither
     to `ODE.IsClassKOn _ (3 : EReal)` nor to `ODE.IsClassKInf`.
   - `erratum_prop9_exists_bridge`: direct bridge from
     `Dynamics.exists_posDefEnvelope_not_strictMonoOn_fin2`.
2. **Proposition 10 item 4, Corollary 2 item 1, Theorems 6–7**:
   - `erratum_ratio_operator_zero_when_locally_null`: exhibits nonzero continuous
     `T x = max (‖x‖ - 2) 0 • x`, `D = X_in = Metric.closedBall 0 1`, `V x = φ x = ‖x‖ ^ 2`,
     `lam = 1 / 2`, satisfying all standing and local Lyapunov/DPCP hypotheses, yet
     `posDefRatioOp T D V = 0 ∉ Set.Ioo 0 1` and `(h, (posDefRatioOp T D V).toReal) ∉ gammaPairs`.
3. **Subsection 5.3.1 (running-example Lyapunov envelope formulas)**:
   - `erratum_subsec531_stateSup_missing_e`: on `runningInitC` with `r_c = 884 / 100`, shows
     `max r_c (runningAuxF r_c) < stateSupOn runningV runningInitC` (the factor `e` on
     `runningAuxF r_c` is missing in the prose formula).
   - `erratum_subsec531_missing_exponent_k`: on `Metric.closedBall 0 1` (`r = 1`), shows
     `Real.sqrt ((posDefRatioOp runningH X runningV).toReal * stateSupOn runningV X) <
     runningOmega1 X 0` (exponent `k` on `posDefRatioOp` is missing in the prose bound).
4. **Subsection 5.3.2 (running-example numerical evaluations on `runningInitB`)**:
   - `erratum_subsec532_wrong_maximizer_point`: proves
     `coordProj2 (runningH^[3] y¹) < coordProj2 (runningH^[3] y²)`, so
     `runningOmega2 runningInitB 3 = coordProj2 (runningH^[3] y²)` rather than the value at `y¹`.
   - `erratum_subsec532_sign_typo_y1`: verifies that the sign-flipped point `(-2.3, -0.013)` does
     not belong to `runningInitB` and yields a distinct `k = 3` iterate.
5. **Section 5.1 (`lyapunovworkarxiv.tex:928`, unbounded domains)**:
   - `erratum_unbounded_posDef_not_localLyapunov`: on `D = Set.univ`, `F x = vec2 0 (x 1 / 2)`,
     `V x = x 0 ^ 2 / (1 + x 0 ^ 4) + x 1 ^ 2`, shows all stated hypotheses (`D ∈ stableSets F`,
     `0 ∈ interior D`, `Continuous V`, `Dynamics.IsPosDefOn D V`, and `V (F x) ≤ (1 / 4) * V x`)
     hold, yet Def. 6(1) fails and `¬ IsLocalLyapunov F D V`.
6. **Section 5.1 (`lyapunovworkarxiv.tex:923–926`, fixed-`V` decrease converses)**:
   - `erratum_fixedV_decrease_converses_false`: on compact `X = Metric.closedBall 0 1`,
     `F x = (1 / Real.sqrt (1 + ‖x‖ ^ 2)) • x`, `V x = ‖x‖ ^ 2`, both additive decrease
     `V (F x) ≤ V x - α ‖x‖` and comparison decrease `V (F x) ≤ ρ (V x)` hold alongside
     Def. 6(1), yet `¬ ∃ lam ∈ Set.Ioo 0 1, ∀ x ∈ X, V (F x) ≤ lam * V x` and
     `¬ IsLocalLyapunov F X V`.
7. **Subsection 5.3.2 (`lyapunovworkarxiv.tex:1124`, norm vs. Lyapunov supremum)**:
   - `erratum_subsec532_norm_sup_ne_lyap_sup`: on `runningInitA`, proves
     `runningV x = ‖x‖ ^ 2` for all `x ∈ runningInitA` and
     `stateSupOn runningV runningInitA = (stateSupOn (fun x ↦ ‖x‖) runningInitA) ^ 2`, hence
     `stateSupOn (fun x ↦ ‖x‖) runningInitA ≠ stateSupOn runningV runningInitA`.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_24689

/-! ## Private Planar Norm and Box-Propagation Helpers -/

private lemma norm_sq_euclid2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_vec2 (x₀ x₁ : ℝ) :
    ‖vec2 x₀ x₁‖ ^ 2 = x₀ ^ 2 + x₁ ^ 2 := by
  rw [norm_sq_euclid2, vec2_zero_apply, vec2_one_apply]

private lemma norm_runningH_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖runningH x‖ ^ 2 = runningAuxF (‖x‖ ^ 2) := by
  rw [norm_sq_euclid2, runningH_zero_apply, runningH_one_apply, runningAuxF_apply,
    norm_sq_euclid2]
  ring

private lemma mul_mem_Icc_corners {x y ax bx ay by_ c d : ℝ}
    (hx : ax ≤ x ∧ x ≤ bx) (hy : ay ≤ y ∧ y ≤ by_)
    (hlo : c ≤ min (min (ax * ay) (ax * by_)) (min (bx * ay) (bx * by_)))
    (hhi : max (max (ax * ay) (ax * by_)) (max (bx * ay) (bx * by_)) ≤ d) :
    c ≤ x * y ∧ x * y ≤ d := by
  have hc1 : c ≤ ax * ay := hlo.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : c ≤ ax * by_ := hlo.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : c ≤ bx * ay := hlo.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : c ≤ bx * by_ := hlo.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd1 : ax * ay ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hhi
  have hd2 : ax * by_ ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans hhi
  have hd3 : bx * ay ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hhi
  have hd4 : bx * by_ ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hhi
  have hxy_lo : min (ax * y) (bx * y) ≤ x * y := by
    by_cases hy0 : 0 ≤ y
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hy0)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hy0))
  have hxy_hi : x * y ≤ max (ax * y) (bx * y) := by
    by_cases hy0 : 0 ≤ y
    · exact (mul_le_mul_of_nonneg_right hx.2 hy0).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hy0)).trans (le_max_left _ _)
  have hax_lo : c ≤ ax * y := by
    by_cases hax0 : 0 ≤ ax
    · exact hc1.trans (mul_le_mul_of_nonneg_left hy.1 hax0)
    · exact hc2.trans (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hax0))
  have hbx_lo : c ≤ bx * y := by
    by_cases hbx0 : 0 ≤ bx
    · exact hc3.trans (mul_le_mul_of_nonneg_left hy.1 hbx0)
    · exact hc4.trans (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hbx0))
  have hax_hi : ax * y ≤ d := by
    by_cases hax0 : 0 ≤ ax
    · exact (mul_le_mul_of_nonneg_left hy.2 hax0).trans hd2
    · exact (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hax0)).trans hd1
  have hbx_hi : bx * y ≤ d := by
    by_cases hbx0 : 0 ≤ bx
    · exact (mul_le_mul_of_nonneg_left hy.2 hbx0).trans hd4
    · exact (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hbx0)).trans hd3
  exact ⟨(le_min hax_lo hbx_lo).trans hxy_lo, hxy_hi.trans (max_le hax_hi hbx_hi)⟩

private lemma sq_mem_Icc_noncrossing {x a b : ℝ} (hx : a ≤ x ∧ x ≤ b) (hs : 0 ≤ a ∨ b ≤ 0) :
    min (a ^ 2) (b ^ 2) ≤ x ^ 2 ∧ x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  rcases hs with ha | hb
  · have h1 : a ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
    have h2 : x ^ 2 ≤ b ^ 2 := by nlinarith [hx.1, hx.2]
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  · have h1 : b ^ 2 ≤ x ^ 2 := by nlinarith [hx.2]
    have h2 : x ^ 2 ≤ a ^ 2 := by nlinarith [hx.1, hx.2]
    exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩

private lemma runningH_box_step {x : EuclideanSpace ℝ (Fin 2)}
    {a0 b0 a1 b1 c0 d0 c1 d1 : ℝ}
    (hx0 : a0 ≤ x 0 ∧ x 0 ≤ b0) (hx1 : a1 ≤ x 1 ∧ x 1 ≤ b1)
    (hs0 : 0 ≤ a0 ∨ b0 ≤ 0) (hs1 : 0 ≤ a1 ∨ b1 ≤ 0)
    (hc0 : 8 * c0 ≤ min (min ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * a0)
        ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * b0))
      (min ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * a0)
        ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * b0)) - b1)
    (hd0 : max (max ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * a0)
        ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * b0))
      (max ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * a0)
        ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * b0)) - a1 ≤ 8 * d0)
    (hc1 : 8 * c1 ≤ a0 + min (min ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * a1)
        ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * b1))
      (min ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * a1)
        ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * b1)))
    (hd1 : b0 + max (max ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * a1)
        ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * b1))
      (max ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * a1)
        ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * b1)) ≤ 8 * d1) :
    (c0 ≤ runningH x 0 ∧ runningH x 0 ≤ d0) ∧ (c1 ≤ runningH x 1 ∧ runningH x 1 ≤ d1) := by
  have hs0' := sq_mem_Icc_noncrossing hx0 hs0
  have hs1' := sq_mem_Icc_noncrossing hx1 hs1
  have hm : min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1 ≤ ‖x‖ ^ 2 - 1 ∧
      ‖x‖ ^ 2 - 1 ≤ max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1 := by
    rw [norm_sq_euclid2]
    exact ⟨by linarith [hs0'.1, hs1'.1], by linarith [hs0'.2, hs1'.2]⟩
  have hp0 := mul_mem_Icc_corners hm hx0 le_rfl le_rfl
  have hp1 := mul_mem_Icc_corners hm hx1 le_rfl le_rfl
  rw [runningH_zero_apply, runningH_one_apply]
  exact ⟨⟨by linarith [hp0.1, hx1.2], by linarith [hp0.2, hx1.1]⟩,
    ⟨by linarith [hp1.1, hx0.1], by linarith [hp1.2, hx0.2]⟩⟩

/-! ## 1. Proposition 9: Non-Strict Raw Radial Envelopes -/

/-- Counterexample to compiled Proposition 9 (`\label{khalil}`, `lyapunovworkarxiv.tex:647-662`):
for `f x = min ‖x‖ 1 + max (‖x‖ - 2) 0`, `X = Set.univ`, and `r = 3`, every local and global
hypothesis of Proposition 9 holds, yet both `Dynamics.posDefLowerEnvelope f 3` and
`Dynamics.posDefUpperEnvelope f` are constant equal to `1` at `s = 1` and `s = 2`, hence belong
neither to `ODE.IsClassKOn _ (3 : EReal)` nor to `ODE.IsClassKInf`. (Contrast the repaired
theorems `Dynamics.exists_isClassK_sandwich_of_isPosDefOn`,
`Dynamics.exists_isClassKOn_sandwich_of_isPosDefOn`, and
`Dynamics.exists_isClassKInf_sandwich_of_isPosDefOn_univ`.) -/
theorem erratum_prop9_khalil_envelopes_not_classK :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ min ‖x‖ 1 + max (‖x‖ - 2) 0
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let r : ℝ := 3
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior X ∧
      Continuous f ∧ ContinuousOn f X ∧ Dynamics.IsPosDefOn X f ∧
      0 < r ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ X ∧
      Filter.Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) Filter.atTop ∧
      ¬ ODE.IsClassKOn (Dynamics.posDefLowerEnvelope f r) (r : EReal) ∧
      ¬ ODE.IsClassKOn (Dynamics.posDefUpperEnvelope f) (r : EReal) ∧
      ¬ ODE.IsClassKInf (Dynamics.posDefLowerEnvelope f r) ∧
      ¬ ODE.IsClassKInf (Dynamics.posDefUpperEnvelope f) := by
  intro f X r
  have hf_cont : Continuous f :=
    (continuous_norm.min continuous_const).add
      ((continuous_norm.sub continuous_const).max continuous_const)
  have hf_pd : Dynamics.IsPosDefOn X f := by
    refine Dynamics.isPosDefOn_iff.mpr ⟨trivial, fun x _ ↦
      add_nonneg (le_min (norm_nonneg x) zero_le_one) (le_max_right _ _),
      fun x _ ↦ ⟨fun h0 ↦ ?_, fun hx0 ↦ ?_⟩⟩
    · by_contra hx_ne
      have hmin : 0 < min ‖x‖ 1 := lt_min (norm_pos_iff.mpr hx_ne) zero_lt_one
      have hmax : 0 ≤ max (‖x‖ - 2) 0 := le_max_right _ _
      linarith
    · simp [f, hx0]
  have hf_coerc :
      Filter.Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have hset : {x : EuclideanSpace ℝ (Fin 2) | max (B + 1) 2 < ‖x‖} ∈
        Bornology.cobounded (EuclideanSpace ℝ (Fin 2)) :=
      Bornology.isBounded_compl_iff.mp
        ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
          (r := max (B + 1) 2)).subset fun x hx ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact not_lt.mp hx)
    filter_upwards [hset] with x hx
    have hx2 : 2 ≤ ‖x‖ := (le_max_right (B + 1) 2).trans hx.le
    have hxB : B + 1 ≤ ‖x‖ := (le_max_left (B + 1) 2).trans hx.le
    have hfx : f x = ‖x‖ - 1 := by
      simp only [f, min_eq_right (by linarith : (1 : ℝ) ≤ ‖x‖),
        max_eq_left (by linarith : (0 : ℝ) ≤ ‖x‖ - 2)]
      ring
    linarith
  let e₀ : EuclideanSpace ℝ (Fin 2) := vec2 1 0
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by simp [e₀, norm_sq_vec2]
    nlinarith [norm_nonneg e₀]
  have hlow_eq : ∀ {s : ℝ}, 1 ≤ s → s ≤ 2 →
      Dynamics.posDefLowerEnvelope f r s = 1 := fun {s} hs1 hs2 ↦ by
    rw [Dynamics.posDefLowerEnvelope_apply]
    let xs : EuclideanSpace ℝ (Fin 2) := s • e₀
    have hxs_norm : ‖xs‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), he₀_norm, mul_one]
    have hxs_mem : xs ∈ {x : EuclideanSpace ℝ (Fin 2) | s ≤ ‖x‖ ∧ ‖x‖ ≤ r} :=
      ⟨hxs_norm.symm.le, hxs_norm.le.trans (by dsimp [r]; linarith)⟩
    have hfxs : f xs = 1 := by
      simp only [f, hxs_norm, min_eq_right hs1, max_eq_right (by linarith : s - 2 ≤ 0), add_zero]
    refine le_antisymm ?_ ?_
    · rw [← hfxs]
      refine csInf_le ⟨0, fun _ hy ↦ ?_⟩ ⟨xs, hxs_mem, rfl⟩
      obtain ⟨x, _, rfl⟩ := hy
      exact hf_pd.nonneg trivial
    · refine le_csInf ⟨f xs, xs, hxs_mem, rfl⟩ fun _ hy ↦ ?_
      obtain ⟨x, hx, rfl⟩ := hy
      have h1 : 1 ≤ min ‖x‖ 1 := le_min (hs1.trans hx.1) le_rfl
      have h2 : 0 ≤ max (‖x‖ - 2) 0 := le_max_right _ _
      dsimp [f]
      linarith
  have hupp_eq : ∀ {s : ℝ}, 1 ≤ s → s ≤ 2 →
      Dynamics.posDefUpperEnvelope f s = 1 := fun {s} hs1 hs2 ↦ by
    rw [Dynamics.posDefUpperEnvelope_apply]
    have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) s := by
      rw [Metric.mem_closedBall, dist_zero_right, he₀_norm]
      exact hs1
    have hfe₀ : f e₀ = 1 := by
      simp only [f, he₀_norm, min_self, max_eq_right (by norm_num : (1 : ℝ) - 2 ≤ 0), add_zero]
    have hle1 : ∀ y ∈ f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) s, y ≤ 1 := by
      intro _ hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have h1 : min ‖x‖ 1 ≤ 1 := min_le_right _ _
      have h2 : max (‖x‖ - 2) 0 = 0 := max_eq_right (by linarith)
      dsimp [f]
      linarith
    refine le_antisymm (csSup_le ⟨f e₀, e₀, he₀_mem, rfl⟩ hle1) ?_
    rw [← hfe₀]
    exact le_csSup ⟨1, hle1⟩ ⟨e₀, he₀_mem, rfl⟩
  have hnot_dom_low : ¬ ODE.IsClassKOn (Dynamics.posDefLowerEnvelope f r) (r : EReal) := by
    intro hk
    have hlt := hk.strictMonoOn
      ⟨by norm_num, EReal.coe_lt_coe_iff.mpr (by dsimp [r]; norm_num)⟩
      ⟨by norm_num, EReal.coe_lt_coe_iff.mpr (by dsimp [r]; norm_num)⟩
      (by norm_num : (1 : ℝ) < 2)
    rw [hlow_eq le_rfl (by norm_num), hlow_eq (by norm_num) le_rfl] at hlt
    exact lt_irrefl 1 hlt
  have hnot_dom_upp : ¬ ODE.IsClassKOn (Dynamics.posDefUpperEnvelope f) (r : EReal) := by
    intro hk
    have hlt := hk.strictMonoOn
      ⟨by norm_num, EReal.coe_lt_coe_iff.mpr (by dsimp [r]; norm_num)⟩
      ⟨by norm_num, EReal.coe_lt_coe_iff.mpr (by dsimp [r]; norm_num)⟩
      (by norm_num : (1 : ℝ) < 2)
    rw [hupp_eq le_rfl (by norm_num), hupp_eq (by norm_num) le_rfl] at hlt
    exact lt_irrefl 1 hlt
  have hnot_inf_low : ¬ ODE.IsClassKInf (Dynamics.posDefLowerEnvelope f r) := fun hk ↦ by
    have hlt := hk.isClassK.strictMonoOn (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) < 2)
    rw [hlow_eq le_rfl (by norm_num), hlow_eq (by norm_num) le_rfl] at hlt
    exact lt_irrefl 1 hlt
  have hnot_inf_upp : ¬ ODE.IsClassKInf (Dynamics.posDefUpperEnvelope f) := fun hk ↦ by
    have hlt := hk.isClassK.strictMonoOn (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) < 2)
    rw [hupp_eq le_rfl (by norm_num), hupp_eq (by norm_num) le_rfl] at hlt
    exact lt_irrefl 1 hlt
  exact ⟨by simp [X, interior_univ], hf_cont, hf_cont.continuousOn, hf_pd,
    by norm_num, Set.subset_univ _, hf_coerc,
    hnot_dom_low, hnot_dom_upp, hnot_inf_low, hnot_inf_upp⟩

/-- Existential bridge from `Dynamics.exists_posDefEnvelope_not_strictMonoOn_fin2` showing that
`Dynamics.posDefLowerEnvelope f 3` and `Dynamics.posDefUpperEnvelope f` fail
`ODE.IsClassKOn _ (3 : EReal)`, `ODE.IsClassKOn _ ⊤`, and `ODE.IsClassKInf` despite satisfying all
hypotheses of Proposition 9. -/
theorem erratum_prop9_exists_bridge :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      Dynamics.IsPosDefOn Set.univ f ∧ Continuous f ∧
      Filter.Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) Filter.atTop ∧
      ¬ ODE.IsClassKOn (Dynamics.posDefLowerEnvelope f 3) (3 : EReal) ∧
      ¬ ODE.IsClassKOn (Dynamics.posDefUpperEnvelope f) ⊤ ∧
      ¬ ODE.IsClassKInf (Dynamics.posDefLowerEnvelope f 3) ∧
      ¬ ODE.IsClassKInf (Dynamics.posDefUpperEnvelope f) := by
  obtain ⟨f, hf_pd, hf_cont, hf_coerc, hnot_low, hnot_upp, _⟩ :=
    Dynamics.exists_posDefEnvelope_not_strictMonoOn_fin2
  have hcoe_Ico : Set.Ico (0 : ℝ) 3 ⊆ ODE.classKInterval (3 : EReal) := fun _ hs ↦
    ⟨hs.1, EReal.coe_lt_coe_iff.mpr hs.2⟩
  refine ⟨f, hf_pd, hf_cont, hf_coerc, ?_, ?_, ?_, ?_⟩
  · intro hk
    exact hnot_low (hk.strictMonoOn.mono hcoe_Ico)
  · intro hk
    exact hnot_upp (ODE.isClassKOn_top_iff_isClassK.mp hk).strictMonoOn
  · intro hk
    exact hnot_low (hk.isClassK.strictMonoOn.mono Set.Ico_subset_Ici_self)
  · intro hk
    exact hnot_upp hk.isClassK.strictMonoOn

/-! ## 2. Ratio Operator Zero Value When Locally Null (`\label{ratioprop}` Item 4, Theorems 6–7) -/

/-- Counterexample to Proposition 10 item 4 (`\label{ratioprop}`, `lyapunovworkarxiv.tex:947`),
Corollary 2 item 1 (`lyapunovworkarxiv.tex:966`), Theorem 6 (`\label{directlyap}`,
`lyapunovworkarxiv.tex:1069`), and Theorem 7 (`\label{lyapunovversion}`,
`lyapunovworkarxiv.tex:1091`): `T x = max (‖x‖ - 2) 0 • x` is continuous, satisfies `T 0 = 0`,
and is globally nonzero (`T (vec2 3 0) ≠ 0`), while `D = X_in = Metric.closedBall 0 1 ∈
stableSets T` carries the local Lyapunov function `V x = ‖x‖ ^ 2` with `lam = 1 / 2` and
`φ x = ‖x‖ ^ 2` (satisfying `HoldsMainAssum`, `HoldsPositivityAssum`, and Theorem 7's growth
condition), YET `posDefRatioOp T D V = 0`, so `posDefRatioOp T D V ∉ Set.Ioo 0 1` and
`(h, (posDefRatioOp T D V).toReal) ∉ gammaPairs (dpcpStepVal X_in T φ)` for every `h`. -/
theorem erratum_ratio_operator_zero_when_locally_null :
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (max (‖x‖ - 2) 0) • x
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let X_in : Set (EuclideanSpace ℝ (Fin 2)) := D
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let lam : ℝ := 1 / 2
    T 0 = 0 ∧ Continuous T ∧ T ≠ 0 ∧ (∃ z : EuclideanSpace ℝ (Fin 2), T z ≠ 0) ∧
      D ∈ stableSets T ∧ D.Nonempty ∧ Bornology.IsBounded D ∧ D ≠ {0} ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior D ∧
      Dynamics.IsPosDefOn D V ∧ ContinuousOn V D ∧
      lam ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ x ∈ D, V (T x) ≤ lam * V x) ∧
      IsLocalLyapunov T D V ∧
      (∀ x ∈ D, φ x ≤ V x) ∧ φ 0 = 0 ∧ Continuous φ ∧
      HoldsMainAssum X_in T φ ∧ HoldsPositivityAssum X_in T φ ∧
      (∃ s₀ : ℝ, 0 < s₀ ∧ (s₀ : EReal) < ⊤ ∧ stateSupOn V X_in < s₀ ^ 2) ∧
      posDefRatioOp T D V = 0 ∧
      posDefRatioOp T D V ∉ Set.Ioo (0 : ℝ≥0∞) 1 ∧
      (∀ h : ℝ → ℝ, (h, (posDefRatioOp T D V).toReal) ∉ gammaPairs (dpcpStepVal X_in T φ)) := by
  intro T D X_in V φ lam
  have hT0 : T 0 = 0 := by simp [T]
  have hT_cont : Continuous T :=
    ((continuous_norm.sub continuous_const).max continuous_const).smul continuous_id
  have hT_nontriv : ∃ z : EuclideanSpace ℝ (Fin 2), T z ≠ 0 := by
    let z : EuclideanSpace ℝ (Fin 2) := vec2 3 0
    have hz_norm : ‖z‖ = 3 := by
      have hsq : ‖z‖ ^ 2 = 9 := by simp [z, norm_sq_vec2]; norm_num
      nlinarith [norm_nonneg z]
    have hTz : T z = z := by
      simp [T, hz_norm, show max ((3 : ℝ) - 2) 0 = 1 by norm_num]
    refine ⟨z, fun h0 ↦ ?_⟩
    have h0' : z 0 = 0 := by
      rw [← hTz, h0]
      rfl
    simp [z] at h0'
  have hT_null_D : ∀ x ∈ D, T x = 0 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hmax : max (‖x‖ - 2) 0 = 0 := max_eq_right (by linarith)
    simp [T, hmax]
  have h0D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ D := Metric.mem_closedBall_self zero_le_one
  have he1D : vec2 1 0 ∈ D := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖vec2 1 0‖ ^ 2 = 1 := by simp [norm_sq_vec2]
    nlinarith [norm_nonneg (vec2 1 0)]
  have he1_ne0 : vec2 1 0 ≠ 0 := fun h0 ↦ by
    have h0' : (vec2 1 0) 0 = 0 := by rw [h0]; rfl
    simp at h0'
  have hD_ne0 : D ≠ {0} := fun heq ↦ by
    have hmem : vec2 1 0 ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := heq ▸ he1D
    exact he1_ne0 (Set.mem_singleton_iff.mp hmem)
  have hD_stab : D ∈ stableSets T := by
    refine mem_stableSets_iff.mpr ⟨Metric.isClosed_closedBall, h0D, hD_ne0, fun x hx ↦ ?_⟩
    rw [hT_null_D x hx]
    exact h0D
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior D :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hV_pd : Dynamics.IsPosDefOn D V := by
    refine Dynamics.isPosDefOn_iff.mpr ⟨h0D, fun x _ ↦ sq_nonneg ‖x‖, fun x _ ↦ ?_⟩
    simp [V, norm_eq_zero]
  have hV_cont : Continuous V := continuous_norm.pow 2
  have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [lam]; norm_num
  have hdec : ∀ x ∈ D, V (T x) ≤ lam * V x := fun x hx ↦ by
    rw [hT_null_D x hx]
    dsimp [V, lam]
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    positivity
  have hk_sq : ODE.IsClassKOn (fun s : ℝ ↦ s ^ 2) ⊤ :=
    ODE.isClassKOn_top_iff_isClassK.mpr (ODE.isClassK_pow two_ne_zero)
  have hV_lyap : IsLocalLyapunov T D V :=
    isLocalLyapunov_iff.mpr ⟨hD_stab, ⟨⊤, ⊤, fun s ↦ s ^ 2, fun s ↦ s ^ 2, hk_sq, hk_sq,
      fun x _ ↦ ⟨EReal.coe_lt_top _, EReal.coe_lt_top _, le_rfl, le_rfl⟩⟩,
      ⟨lam, hlam_mem, hdec⟩⟩
  have hmain : HoldsMainAssum X_in T φ :=
    (directLyapunov_unconditional ⟨0, h0D⟩ Metric.isBounded_closedBall hD_ne0 hV_lyap
      Set.Subset.rfl (fun _ _ ↦ le_rfl)).1
  have hpos : HoldsPositivityAssum X_in T φ := by
    refine holdsPositivityAssum_iff.mpr ⟨0, vec2 1 0, he1D, ?_⟩
    have hsq : ‖vec2 1 0‖ ^ 2 = 1 := by simp [norm_sq_vec2]
    simp [φ, hsq]
  have hs₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ (s₀ : EReal) < ⊤ ∧ stateSupOn V X_in < s₀ ^ 2 := by
    refine ⟨2, by norm_num, EReal.coe_lt_top _, ?_⟩
    have hsup_le : stateSupOn V X_in ≤ 1 := by
      rw [stateSupOn_apply]
      refine csSup_le (⟨V 0, 0, h0D, rfl⟩) fun _ hy ↦ ?_
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      dsimp [V]
      nlinarith [norm_nonneg x]
    linarith
  have hratio_zero : posDefRatioOp T D V = 0 := by
    rw [posDefRatioOp_def]
    refine le_antisymm (iSup_le fun x ↦ ?_) bot_le
    rw [hT_null_D x.1 x.2.1]
    simp [V, ENNReal.zero_div]
  have hratio_notin : posDefRatioOp T D V ∉ Set.Ioo (0 : ℝ≥0∞) 1 := by
    rw [hratio_zero, Set.mem_Ioo]
    rintro ⟨hlt, _⟩
    exact (lt_irrefl (0 : ℝ≥0∞)) hlt
  have hgamma_notin : ∀ h : ℝ → ℝ,
      (h, (posDefRatioOp T D V).toReal) ∉ gammaPairs (dpcpStepVal X_in T φ) := by
    intro h hp
    rw [hratio_zero, ENNReal.toReal_zero, mem_gammaPairs_iff, Set.mem_Ioo] at hp
    exact (lt_irrefl (0 : ℝ)) hp.2.1.1
  have hT_ne0 : T ≠ 0 := fun h0 ↦ by
    obtain ⟨z, hz⟩ := hT_nontriv
    exact hz (by rw [h0]; rfl)
  exact ⟨hT0, hT_cont, hT_ne0, hT_nontriv, hD_stab, ⟨0, h0D⟩, Metric.isBounded_closedBall,
    hD_ne0, h0_int, hV_pd, hV_cont.continuousOn, hlam_mem, hdec, hV_lyap,
    fun _ _ ↦ le_rfl, by simp [φ], hV_cont, hmain, hpos, hs₀,
    hratio_zero, hratio_notin, hgamma_notin⟩

/-! ## 3. Subsection 5.3.1: Running-Example Lyapunov Envelope Formula Omissions -/

/-- Counterexample to `lyapunovworkarxiv.tex:1111` (missing factor `e` on `\mathfrak{f}(r)`):
for `X_c = runningInitC = {(2.2, -2)}` and `r_c = 884 / 100 < runningRhoBar`, `X_c ⊆
Metric.closedBall 0 (Real.sqrt r_c)` contains a point with `‖x‖ ^ 2 = r_c`, `runningAuxF r_c ≤
r_c`, and `stateSupOn runningV X_c = Real.exp 1 * runningAuxF r_c > max r_c (runningAuxF r_c)`. -/
theorem erratum_subsec531_stateSup_missing_e :
    let X_c : Set (EuclideanSpace ℝ (Fin 2)) := runningInitC
    let r_c : ℝ := 884 / 100
    0 < r_c ∧ r_c < runningRhoBar ∧
      X_c.Nonempty ∧ Bornology.IsBounded X_c ∧ X_c ≠ {0} ∧
      X_c ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r_c) ∧
      (∃ x ∈ X_c, ‖x‖ ^ 2 = r_c) ∧
      runningAuxF r_c ≤ r_c ∧
      stateSupOn runningV X_c = Real.exp 1 * runningAuxF r_c ∧
      max r_c (runningAuxF r_c) < stateSupOn runningV X_c ∧
      stateSupOn runningV X_c ≠ max r_c (runningAuxF r_c) := by
  intro X_c r_c
  let z₀ : EuclideanSpace ℝ (Fin 2) := vec2 (22 / 10) (-2)
  have hXc_eq : X_c = {z₀} := runningInitC_def
  have hz₀_mem : z₀ ∈ X_c := by rw [hXc_eq]; exact Set.mem_singleton z₀
  have hz₀_sq : ‖z₀‖ ^ 2 = r_c := by
    rw [norm_sq_vec2]
    dsimp [r_c]
    norm_num
  have hrho_lt : r_c < runningRhoBar := by
    rw [runningRhoBar_def]
    have hsqrt : (784 / 100 : ℝ) < Real.sqrt 63 :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    dsimp [r_c]
    linarith
  have hz₀_ne0 : z₀ ≠ 0 := fun h0 ↦ by
    have hsq0 : ‖z₀‖ ^ 2 = 0 := by rw [h0]; simp
    rw [hz₀_sq] at hsq0
    dsimp [r_c] at hsq0
    norm_num at hsq0
  have hXc_ne0 : X_c ≠ {0} := fun heq ↦ by
    have hmem : z₀ ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := heq ▸ hz₀_mem
    exact hz₀_ne0 (Set.mem_singleton_iff.mp hmem)
  have hXc_sub : X_c ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r_c) := by
    intro x hx
    rw [hXc_eq, Set.mem_singleton_iff] at hx
    subst hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le hz₀_sq.le
  have hf_val : runningAuxF r_c = 8628061 / 1000000 := by
    rw [runningAuxF_apply]
    dsimp [r_c]
    norm_num
  have hf_le : runningAuxF r_c ≤ r_c := by
    rw [hf_val]
    dsimp [r_c]
    norm_num
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hV_z₀ : runningV z₀ = Real.exp 1 * runningAuxF r_c := by
    rw [runningV_apply, norm_runningH_sq, hz₀_sq]
    have hle : r_c ≤ Real.exp 1 * runningAuxF r_c := by
      have h2f : r_c < 2 * runningAuxF r_c := by
        rw [hf_val]
        dsimp [r_c]
        norm_num
      have hf_pos : 0 < runningAuxF r_c := by rw [hf_val]; norm_num
      nlinarith
    exact max_eq_right hle
  have hsup_eq : stateSupOn runningV X_c = Real.exp 1 * runningAuxF r_c := by
    rw [stateSupOn_apply, hXc_eq, Set.image_singleton, csSup_singleton, hV_z₀]
  have hlt_sup : max r_c (runningAuxF r_c) < stateSupOn runningV X_c := by
    rw [max_eq_left hf_le, hsup_eq]
    have h2f : r_c < 2 * runningAuxF r_c := by
      rw [hf_val]
      dsimp [r_c]
      norm_num
    have hf_pos : 0 < runningAuxF r_c := by rw [hf_val]; norm_num
    nlinarith
  exact ⟨by dsimp [r_c]; norm_num, hrho_lt, ⟨z₀, hz₀_mem⟩,
    (hXc_eq ▸ Set.finite_singleton z₀).isBounded, hXc_ne0, hXc_sub, ⟨z₀, hz₀_mem, hz₀_sq⟩,
    hf_le, hsup_eq, hlt_sup, hlt_sup.ne'⟩

/-- Counterexample to `lyapunovworkarxiv.tex:1118` (missing exponent `k` on
`N_{\mathsf{H}}^r(\mathsf{V})`): for `X = Metric.closedBall 0 1` (`r = 1 < runningRhoBar`), we
have `X ∈ stableSets runningH`, `IsLocalLyapunov runningH X runningV`, `stateSupOn runningV X = 1`,
`posDefRatioOp runningH X runningV ≤ 1 / 32`, and `runningOmega1 X 0 = 1`, YET
`Real.sqrt ((posDefRatioOp runningH X runningV).toReal * stateSupOn runningV X) <
runningOmega1 X 0`. -/
theorem erratum_subsec531_missing_exponent_k :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let r : ℝ := 1
    0 < r ∧ r < runningRhoBar ∧
      X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r) ∧
      (∃ x ∈ X, ‖x‖ ^ 2 = r) ∧
      X ∈ stableSets runningH ∧
      IsLocalLyapunov runningH X runningV ∧
      stateSupOn runningV X = 1 ∧
      posDefRatioOp runningH X runningV ≤ (1 / 32 : ℝ≥0∞) ∧
      runningOmega1 X 0 = 1 ∧
      Real.sqrt ((posDefRatioOp runningH X runningV).toReal * stateSupOn runningV X) <
        runningOmega1 X 0 := by
  intro X r
  let e₀ : EuclideanSpace ℝ (Fin 2) := vec2 1 0
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by simp [e₀, norm_sq_vec2]
  have he₀_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀]
  have he₀_mem : e₀ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have he₀_ne0 : e₀ ≠ 0 := fun h0 ↦ by
    have h0' : e₀ 0 = 0 := by rw [h0]; rfl
    simp [e₀] at h0'
  have hX_ne0 : X ≠ {0} := fun heq ↦ by
    have hmem : e₀ ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := heq ▸ he₀_mem
    exact he₀_ne0 (Set.mem_singleton_iff.mp hmem)
  have hf_bound : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → runningAuxF s ≤ s / 32 := fun {s} hs0 hs1 ↦ by
    rw [runningAuxF_apply]
    have hsq : (s - 1) ^ 2 ≤ 1 := by nlinarith
    have hmul : s * (1 + (s - 1) ^ 2) ≤ s * 2 := by nlinarith
    linarith
  have hexp_le : Real.exp 1 ≤ 32 := by linarith [Real.exp_one_lt_d9]
  have hV_eq_sq : ∀ x ∈ X, runningV x = ‖x‖ ^ 2 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx_sq1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have haux_le : runningAuxF (‖x‖ ^ 2) ≤ ‖x‖ ^ 2 / 32 :=
      hf_bound (sq_nonneg ‖x‖) hx_sq1
    have hexp_mul : Real.exp 1 * ‖runningH x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_runningH_sq]
      have haux_nn : 0 ≤ runningAuxF (‖x‖ ^ 2) := by
        rw [← norm_runningH_sq]
        exact sq_nonneg _
      nlinarith
    rw [runningV_apply]
    exact max_eq_left hexp_mul
  have hmaps : Set.MapsTo runningH X X := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    have hx_sq1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hH_sq : ‖runningH x‖ ^ 2 ≤ 1 := by
      rw [norm_runningH_sq]
      linarith [hf_bound (sq_nonneg ‖x‖) hx_sq1]
    nlinarith [norm_nonneg (runningH x)]
  have hX_stab : X ∈ stableSets runningH :=
    mem_stableSets_iff.mpr ⟨Metric.isClosed_closedBall,
      Metric.mem_closedBall_self zero_le_one, hX_ne0, hmaps⟩
  have hdec : ∀ x ∈ X, runningV (runningH x) ≤ (1 / 32 : ℝ) * runningV x := fun x hx ↦ by
    rw [hV_eq_sq (runningH x) (hmaps hx), hV_eq_sq x hx, norm_runningH_sq]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx_sq1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    linarith [hf_bound (sq_nonneg ‖x‖) hx_sq1]
  have hk_sq : ODE.IsClassKOn (fun s : ℝ ↦ s ^ 2) ⊤ :=
    ODE.isClassKOn_top_iff_isClassK.mpr (ODE.isClassK_pow two_ne_zero)
  have hlyap : IsLocalLyapunov runningH X runningV :=
    isLocalLyapunov_iff.mpr ⟨hX_stab, ⟨⊤, ⊤, fun s ↦ s ^ 2, fun s ↦ s ^ 2, hk_sq, hk_sq,
      fun x hx ↦ ⟨EReal.coe_lt_top _, EReal.coe_lt_top _,
        (hV_eq_sq x hx).symm.le, (hV_eq_sq x hx).le⟩⟩,
      ⟨1 / 32, ⟨by norm_num, by norm_num⟩, hdec⟩⟩
  have hsupV : stateSupOn runningV X = 1 := by
    rw [stateSupOn_apply]
    have hle1 : ∀ y ∈ runningV '' X, y ≤ 1 := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hV_eq_sq x hx]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      nlinarith [norm_nonneg x]
    refine le_antisymm (csSup_le ⟨runningV e₀, e₀, he₀_mem, rfl⟩ hle1) ?_
    have hVe₀ : runningV e₀ = 1 := by rw [hV_eq_sq e₀ he₀_mem, he₀_sq]
    rw [← hVe₀]
    exact le_csSup ⟨1, hle1⟩ ⟨e₀, he₀_mem, rfl⟩
  have hratio_le : posDefRatioOp runningH X runningV ≤ (1 / 32 : ℝ≥0∞) := by
    have hle := posDefRatioOp_le_of_forall hlyap.posDefOn (by norm_num : (0 : ℝ) ≤ 1 / 32) hdec
    have hcoe : ENNReal.ofReal (1 / 32 : ℝ) = (1 / 32 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rwa [hcoe] at hle
  have homega0 : runningOmega1 X 0 = 1 := by
    rw [runningOmega1_def, dpcpStepVal_apply]
    have hle1 : ∀ y ∈ (coordProj1 ∘ runningH^[0]) '' X, y ≤ 1 := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [Function.comp_apply, Function.iterate_zero, id_eq, coordProj1_apply]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hx0_sq : x 0 ^ 2 ≤ 1 := by
        have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := (norm_sq_euclid2 x).symm
        nlinarith [sq_nonneg (x 1), norm_nonneg x]
      nlinarith
    have he₀_val : (coordProj1 ∘ runningH^[0]) e₀ = 1 := by simp [e₀]
    refine le_antisymm (csSup_le ⟨1, e₀, he₀_mem, he₀_val⟩ hle1) ?_
    rw [← he₀_val]
    exact le_csSup ⟨1, hle1⟩ ⟨e₀, he₀_mem, rfl⟩
  have hrho_lt : r < runningRhoBar := by
    rw [runningRhoBar_def]
    have hpos_sqrt : 0 < Real.sqrt 63 := Real.sqrt_pos.mpr (by norm_num)
    dsimp [r]
    linarith
  have hsub : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r) := by
    dsimp [X, r]
    rw [Real.sqrt_one]
  have hratio_toReal : (posDefRatioOp runningH X runningV).toReal ≤ 1 / 32 := by
    have hto := ENNReal.toReal_mono (by norm_num : (1 / 32 : ℝ≥0∞) ≠ ⊤) hratio_le
    simpa using hto
  have hsqrt_lt :
      Real.sqrt ((posDefRatioOp runningH X runningV).toReal * stateSupOn runningV X) <
        runningOmega1 X 0 := by
    rw [hsupV, homega0, mul_one]
    exact (Real.sqrt_le_sqrt hratio_toReal).trans_lt
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1) |>.mpr (by norm_num))
  exact ⟨by dsimp [r]; norm_num, hrho_lt, hsub, ⟨e₀, he₀_mem, he₀_sq⟩, hX_stab, hlyap,
    hsupV, hratio_le, homega0, hsqrt_lt⟩

/-! ## 4. Subsection 5.3.2: Incorrect Maximizer Point and Sign Typo on `runningInitB` -/

private lemma y1_iter3_bounds :
    (coordProj2 (runningH^[3] (vec2 (-23 / 10) (13 / 1000))) ≤ 1393 / 100000) := by
  let y1 : EuclideanSpace ℝ (Fin 2) := vec2 (-23 / 10) (13 / 1000)
  have h0 : (-23 / 10 ≤ y1 0 ∧ y1 0 ≤ -23 / 10) ∧ (13 / 1000 ≤ y1 1 ∧ y1 1 ≤ 13 / 1000) := by
    simp [y1]
  have h1 : (-1235049 / 1000000 ≤ (runningH y1) 0 ∧ (runningH y1) 0 ≤ -154381 / 125000) ∧
      (-280529 / 1000000 ≤ (runningH y1) 1 ∧ (runningH y1) 1 ≤ -17533 / 62500) :=
    runningH_box_step h0.1 h0.2 (Or.inr (by norm_num)) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : (-58187 / 1000000 ≤ (runningH^[2] y1) 0 ∧ (runningH^[2] y1) 0 ≤ -29093 / 500000) ∧
      (-175563 / 1000000 ≤ (runningH^[2] y1) 1 ∧ (runningH^[2] y1) 1 ≤ -87781 / 500000) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact runningH_box_step h1.1 h1.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (181 / 6250 ≤ (runningH^[3] y1) 0 ∧ (runningH^[3] y1) 0 ≤ 2897 / 100000) ∧
      (87 / 6250 ≤ (runningH^[3] y1) 1 ∧ (runningH^[3] y1) 1 ≤ 1393 / 100000) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h2.1 h2.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [coordProj2_apply]
  exact h3.2.2

private lemma y2_iter3_bounds :
    41 / 1000 ≤ coordProj2 (runningH^[3] (vec2 (7 / 10) (-229 / 100))) := by
  let y2 : EuclideanSpace ℝ (Fin 2) := vec2 (7 / 10) (-229 / 100)
  have h0 : (7 / 10 ≤ y2 0 ∧ y2 0 ≤ 7 / 10) ∧ (-229 / 100 ≤ y2 1 ∧ y2 1 ≤ -229 / 100) := by
    simp [y2]
  have h1 : (7 / 10 ≤ (runningH y2) 0 ∧ (runningH y2) 0 ≤ 701 / 1000) ∧
      (-317 / 250 ≤ (runningH y2) 1 ∧ (runningH y2) 1 ≤ -1267 / 1000) :=
    runningH_box_step h0.1 h0.2 (Or.inl (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : (127 / 500 ≤ (runningH^[2] y2) 0 ∧ (runningH^[2] y2) 0 ≤ 51 / 200) ∧
      (-87 / 1000 ≤ (runningH^[2] y2) 1 ∧ (runningH^[2] y2) 1 ≤ -17 / 200) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact runningH_box_step h1.1 h1.2 (Or.inl (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (-19 / 1000 ≤ (runningH^[3] y2) 0 ∧ (runningH^[3] y2) 0 ≤ -9 / 500) ∧
      (41 / 1000 ≤ (runningH^[3] y2) 1 ∧ (runningH^[3] y2) 1 ≤ 21 / 500) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h2.1 h2.2 (Or.inl (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [coordProj2_apply]
  exact h3.2.1

/-- Counterexample to `lyapunovworkarxiv.tex:1150`: on `runningInitB = {y¹, y²}` with
`y¹ = vec2 (-23 / 10) (13 / 1000)` and `y² = vec2 (7 / 10) (-229 / 100)`, we have
`coordProj2 (runningH^[3] y¹) < coordProj2 (runningH^[3] y²)`, so the step-3 supremum
`runningOmega2 runningInitB 3` is attained at `y²` and not at `y¹`. -/
theorem erratum_subsec532_wrong_maximizer_point :
    let y1 : EuclideanSpace ℝ (Fin 2) := vec2 (-23 / 10) (13 / 1000)
    let y2 : EuclideanSpace ℝ (Fin 2) := vec2 (7 / 10) (-229 / 100)
    y1 ∈ runningInitB ∧ y2 ∈ runningInitB ∧
      coordProj2 (runningH^[3] y1) ≤ 1393 / 100000 ∧
      41 / 1000 ≤ coordProj2 (runningH^[3] y2) ∧
      coordProj2 (runningH^[3] y1) < coordProj2 (runningH^[3] y2) ∧
      runningOmega2 runningInitB 3 = coordProj2 (runningH^[3] y2) ∧
      runningOmega2 runningInitB 3 ≠ coordProj2 (runningH^[3] y1) := by
  intro y1 y2
  have hy1_mem : y1 ∈ runningInitB := by rw [runningInitB_def]; exact Set.mem_insert _ _
  have hy2_mem : y2 ∈ runningInitB := by
    rw [runningInitB_def]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hy1_ub : coordProj2 (runningH^[3] y1) ≤ 1393 / 100000 := y1_iter3_bounds
  have hy2_lb : 41 / 1000 ≤ coordProj2 (runningH^[3] y2) := y2_iter3_bounds
  have hlt : coordProj2 (runningH^[3] y1) < coordProj2 (runningH^[3] y2) := by linarith
  have homega : runningOmega2 runningInitB 3 = coordProj2 (runningH^[3] y2) := by
    rw [runningOmega2_def, dpcpStepVal_apply, runningInitB_def, Set.image_pair, csSup_pair]
    change max (coordProj2 (runningH^[3] y1)) (coordProj2 (runningH^[3] y2)) =
      coordProj2 (runningH^[3] y2)
    rw [max_eq_right hlt.le]
  exact ⟨hy1_mem, hy2_mem, hy1_ub, hy2_lb, hlt, homega, by rw [homega]; exact hlt.ne'⟩

/-- Companion verification for the sign discrepancy in `lyapunovworkarxiv.tex:1144` vs `794`:
the sign-flipped point `(-2.3, -0.013)` does not belong to `runningInitB` and produces a
strictly larger `coordProj2` value at step `3` than `y¹ = (-2.3, 0.013)`. -/
theorem erratum_subsec532_sign_typo_y1 :
    let y1 : EuclideanSpace ℝ (Fin 2) := vec2 (-23 / 10) (13 / 1000)
    let y1Typo : EuclideanSpace ℝ (Fin 2) := vec2 (-23 / 10) (-13 / 1000)
    y1Typo ∉ runningInitB ∧
      coordProj2 (runningH^[3] y1) ≤ 1393 / 100000 ∧
      89 / 6250 ≤ coordProj2 (runningH^[3] y1Typo) ∧
      coordProj2 (runningH^[3] y1) < coordProj2 (runningH^[3] y1Typo) ∧
      runningH^[3] y1Typo ≠ runningH^[3] y1 ∧
      runningOmega2 runningInitB 3 ≠ coordProj2 (runningH^[3] y1Typo) := by
  intro y1 y1Typo
  have hnotin : y1Typo ∉ runningInitB := by
    rw [runningInitB_def]
    rintro (h1 | h2)
    · have hc : y1Typo 1 = y1 1 := by rw [h1]
      simp [y1Typo, y1] at hc
      norm_num at hc
    · have hc : y1Typo 0 = (vec2 (7 / 10) (-229 / 100)) 0 := by rw [Set.mem_singleton_iff.mp h2]
      simp [y1Typo] at hc
      norm_num at hc
  have h0 : (-23 / 10 ≤ y1Typo 0 ∧ y1Typo 0 ≤ -23 / 10) ∧
      (-13 / 1000 ≤ y1Typo 1 ∧ y1Typo 1 ≤ -13 / 1000) := by
    simp [y1Typo]
  have h1 : (-1231799 / 1000000 ≤ (runningH y1Typo) 0 ∧ (runningH y1Typo) 0 ≤ -615899 / 500000) ∧
      (-36809 / 125000 ≤ (runningH y1Typo) 1 ∧ (runningH y1Typo) 1 ≤ -294471 / 1000000) :=
    runningH_box_step h0.1 h0.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : (-56199 / 1000000 ≤ (runningH^[2] y1Typo) 0 ∧
      (runningH^[2] y1Typo) 0 ≤ -56197 / 1000000) ∧
      (-17621 / 100000 ≤ (runningH^[2] y1Typo) 1 ∧
      (runningH^[2] y1Typo) 1 ≤ -11013 / 62500) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact runningH_box_step h1.1 h1.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (2881 / 100000 ≤ (runningH^[3] y1Typo) 0 ∧
      (runningH^[3] y1Typo) 0 ≤ 1441 / 50000) ∧
      (89 / 6250 ≤ (runningH^[3] y1Typo) 1 ∧ (runningH^[3] y1Typo) 1 ≤ 57 / 4000) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h2.1 h2.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hy1_ub : coordProj2 (runningH^[3] y1) ≤ 1393 / 100000 := y1_iter3_bounds
  have htypo_lb : 89 / 6250 ≤ coordProj2 (runningH^[3] y1Typo) := by
    rw [coordProj2_apply]
    exact h3.2.1
  have htypo_ub : coordProj2 (runningH^[3] y1Typo) ≤ 57 / 4000 := by
    rw [coordProj2_apply]
    exact h3.2.2
  have hlt : coordProj2 (runningH^[3] y1) < coordProj2 (runningH^[3] y1Typo) := by linarith
  have hne_vec : runningH^[3] y1Typo ≠ runningH^[3] y1 := fun heq ↦ by
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have homega : runningOmega2 runningInitB 3 =
      coordProj2 (runningH^[3] (vec2 (7 / 10) (-229 / 100))) :=
    erratum_subsec532_wrong_maximizer_point.2.2.2.2.2.1
  have hne_omega : runningOmega2 runningInitB 3 ≠ coordProj2 (runningH^[3] y1Typo) := by
    rw [homega]
    have hy2_lb := y2_iter3_bounds
    linarith
  exact ⟨hnotin, hy1_ub, htypo_lb, hlt, hne_vec, hne_omega⟩

/-! ## 5. Section 5.1 (`lyapunovworkarxiv.tex:928`): Unbounded Domains -/

/-- Counterexample to `lyapunovworkarxiv.tex:928`: on the unbounded stable domain `D = Set.univ`,
`F x = vec2 0 (x 1 / 2)` and `V x = x 0 ^ 2 / (1 + x 0 ^ 4) + x 1 ^ 2` satisfy
`D ∈ stableSets F`, `(0 : EuclideanSpace ℝ (Fin 2)) ∈ interior D`, `Continuous F`, `F 0 = 0`,
`Continuous V`, `ContinuousOn V D`, `Dynamics.IsPosDefOn D V`, and `V (F x) ≤ (1 / 4) * V x`,
yet no `ODE.IsClassKOn α₁ a₁` bounds `V` from below on `D`, so `¬ IsLocalLyapunov F D V`. -/
theorem erratum_unbounded_posDef_not_localLyapunov :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ vec2 0 (x 1 / 2)
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 / (1 + x 0 ^ 4) + x 1 ^ 2
    D ∈ stableSets F ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior D ∧
      Continuous F ∧ F 0 = 0 ∧
      Continuous V ∧ ContinuousOn V D ∧ Dynamics.IsPosDefOn D V ∧
      (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ x ∈ D, V (F x) ≤ (1 / 4) * V x) ∧
      (¬ ∃ a₁ : EReal, ∃ α₁ : ℝ → ℝ,
        ODE.IsClassKOn α₁ a₁ ∧ ∀ x ∈ D, (‖x‖ : EReal) < a₁ ∧ α₁ ‖x‖ ≤ V x) ∧
      ¬ IsLocalLyapunov F D V := by
  intro D F V
  have he1_ne0 : vec2 1 0 ≠ 0 := fun h0 ↦ by
    have h0' : (vec2 1 0) 0 = 0 := by rw [h0]; rfl
    simp at h0'
  have hD_ne0 : D ≠ {0} := fun heq ↦ by
    have hmem : vec2 1 0 ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := heq ▸ Set.mem_univ _
    exact he1_ne0 (Set.mem_singleton_iff.mp hmem)
  have hD_stab : D ∈ stableSets F :=
    mem_stableSets_iff.mpr ⟨isClosed_univ, Set.mem_univ 0, hD_ne0, Set.mapsTo_univ _ _⟩
  have h0_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hF_cont : Continuous F :=
    continuous_vec2.comp (continuous_const.prodMk (h1_cont.div_const 2))
  have hF0 : F 0 = 0 := by
    ext i
    fin_cases i <;> simp [F]
  have hV_den : ∀ x : EuclideanSpace ℝ (Fin 2), 1 + x 0 ^ 4 ≠ 0 := fun x ↦ by
    have h4 : 0 ≤ x 0 ^ 4 := Even.pow_nonneg (by decide) _
    linarith
  have hV_cont : Continuous V :=
    ((h0_cont.pow 2).div (continuous_const.add (h0_cont.pow 4)) hV_den).add (h1_cont.pow 2)
  have hV_pd : Dynamics.IsPosDefOn D V := by
    refine Dynamics.isPosDefOn_iff.mpr
      ⟨Set.mem_univ 0, fun x _ ↦ by dsimp [V]; positivity, fun x _ ↦ ⟨fun h0 ↦ ?_, fun hx0 ↦ ?_⟩⟩
    · have hnn : 0 ≤ x 0 ^ 2 / (1 + x 0 ^ 4) := by positivity
      have hx1_sq : x 1 ^ 2 = 0 := by
        have hx1_nn : 0 ≤ x 1 ^ 2 := sq_nonneg _
        dsimp [V] at h0
        linarith
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp hx1_sq
      have hdiv : x 0 ^ 2 / (1 + x 0 ^ 4) = 0 := by
        dsimp [V] at h0
        linarith
      have hx0_sq : x 0 ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right (by positivity)
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp hx0_sq
      ext i
      fin_cases i <;> simp [hx0, hx1]
    · simp [V, hx0]
  have hdec : ∀ x ∈ D, V (F x) ≤ (1 / 4) * V x := fun x _ ↦ by
    dsimp [V, F]
    simp only [vec2_zero_apply, vec2_one_apply]
    have hnn : 0 ≤ x 0 ^ 2 / (1 + x 0 ^ 4) := by positivity
    linarith
  have hno_low : ¬ ∃ a₁ : EReal, ∃ α₁ : ℝ → ℝ,
      ODE.IsClassKOn α₁ a₁ ∧ ∀ x ∈ D, (‖x‖ : EReal) < a₁ ∧ α₁ ‖x‖ ≤ V x := by
    rintro ⟨a₁, α₁, hα₁, hbd⟩
    have hn_norm : ∀ n : ℕ, ‖vec2 (n : ℝ) 0‖ = (n : ℝ) := fun n ↦ by
      have hsq : ‖vec2 (n : ℝ) 0‖ ^ 2 = (n : ℝ) ^ 2 := by simp [norm_sq_vec2]
      nlinarith [norm_nonneg (vec2 (n : ℝ) 0), Nat.cast_nonneg (α := ℝ) n]
    have h1 := hbd (vec2 1 0) trivial
    have h1_norm : ‖vec2 (1 : ℝ) 0‖ = 1 := by simpa using hn_norm 1
    have h1_lt : ((1 : ℝ) : EReal) < a₁ := by simpa [h1_norm] using h1.1
    have hα1_pos : 0 < α₁ 1 := hα₁.pos_of_pos ⟨zero_le_one, h1_lt⟩ zero_lt_one
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) (1 / α₁ 1))
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := (le_max_left _ _).trans_lt hn
    have hn_gt_inv : 1 / α₁ 1 < (n : ℝ) := (le_max_right _ _).trans_lt hn
    have hn_bd := hbd (vec2 (n : ℝ) 0) trivial
    rw [hn_norm n] at hn_bd
    have hmono : α₁ 1 ≤ α₁ (n : ℝ) :=
      hα₁.monotoneOn ⟨zero_le_one, h1_lt⟩ ⟨Nat.cast_nonneg n, hn_bd.1⟩ hn_gt1.le
    have hVn : V (vec2 (n : ℝ) 0) = (n : ℝ) ^ 2 / (1 + (n : ℝ) ^ 4) := by simp [V]
    have hle_div : α₁ 1 ≤ (n : ℝ) ^ 2 / (1 + (n : ℝ) ^ 4) := hmono.trans (hn_bd.2.trans hVn.le)
    have hmul_le : α₁ 1 * (1 + (n : ℝ) ^ 4) ≤ (n : ℝ) ^ 2 :=
      (le_div_iff₀ (by positivity)).mp hle_div
    have hmul_gt : (1 : ℝ) < α₁ 1 * (n : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hα1_pos).mp hn_gt_inv
    have hn3_lt : (n : ℝ) ^ 3 < α₁ 1 * (n : ℝ) ^ 4 := by
      have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
      calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ < (n : ℝ) ^ 3 * (α₁ 1 * (n : ℝ)) := mul_lt_mul_of_pos_left hmul_gt hn3_pos
        _ = α₁ 1 * (n : ℝ) ^ 4 := by ring
    have hn2_lt_n3 : (n : ℝ) ^ 2 < (n : ℝ) ^ 3 := by nlinarith
    nlinarith [hα1_pos, hmul_le, hn3_lt, hn2_lt_n3]
  have hnot_lyap : ¬ IsLocalLyapunov F D V := fun hL ↦ by
    obtain ⟨_, ⟨a₁, _, α₁, _, hα₁, _, hsand⟩, _⟩ := isLocalLyapunov_iff.mp hL
    exact hno_low ⟨a₁, α₁, hα₁, fun x hx ↦ ⟨(hsand x hx).1, (hsand x hx).2.2.1⟩⟩
  exact ⟨hD_stab, by simp [D, interior_univ], hF_cont, hF0, hV_cont, hV_cont.continuousOn,
    hV_pd, ⟨by norm_num, by norm_num⟩, hdec, hno_low, hnot_lyap⟩

/-! ## 6. Section 5.1 (`lyapunovworkarxiv.tex:923–926`): Fixed-`V` Decrease Converses -/

/-- Counterexample to `lyapunovworkarxiv.tex:923–926`: on the compact ball
`X = Metric.closedBall 0 1`, `F x = (1 / Real.sqrt (1 + ‖x‖ ^ 2)) • x`, and `V x = ‖x‖ ^ 2`,
all standing, continuity, positive-definiteness, and Definition 6(1) hypotheses hold, and both
additive decrease `V (F x) ≤ V x - α ‖x‖` (with `α s = s ^ 4 / (1 + s ^ 2)`) and comparison
decrease `V (F x) ≤ ρ (V x)` (with `ρ s = s / (1 + s)`) hold on `X`, yet there is no
`lam ∈ Set.Ioo 0 1` with `V (F x) ≤ lam * V x` on `X`, so `¬ IsLocalLyapunov F X V`. -/
theorem erratum_fixedV_decrease_converses_false :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (1 / Real.sqrt (1 + ‖x‖ ^ 2)) • x
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let α : ℝ → ℝ := fun s ↦ s ^ 4 / (1 + s ^ 2)
    let ρ : ℝ → ℝ := fun s ↦ s / (1 + s)
    X ∈ stableSets F ∧ IsCompact X ∧ Bornology.IsBounded X ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior X ∧
      Continuous F ∧ F 0 = 0 ∧ Continuous V ∧ Dynamics.IsPosDefOn X V ∧
      (∃ a₁ a₂ : EReal, ∃ α₁ α₂ : ℝ → ℝ,
        ODE.IsClassKOn α₁ a₁ ∧ ODE.IsClassKOn α₂ a₂ ∧
        ∀ x ∈ X, (‖x‖ : EReal) < a₁ ∧ (‖x‖ : EReal) < a₂ ∧ α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
      (ContinuousOn α (Set.Ici 0) ∧ α 0 = 0 ∧ (∀ s > 0, 0 < α s) ∧
        ∀ x ∈ X, V (F x) ≤ V x - α ‖x‖) ∧
      (ContinuousOn ρ (Set.Ici 0) ∧ ρ 0 = 0 ∧ (∀ s > 0, 0 < ρ s) ∧
        ContinuousOn (fun s ↦ s - ρ s) (Set.Ici 0) ∧ (∀ s > 0, 0 < s - ρ s) ∧
        ∀ x ∈ X, V (F x) ≤ ρ (V x)) ∧
      ¬ (∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, V (F x) ≤ lam * V x) ∧
      ¬ IsLocalLyapunov F X V := by
  intro X F V α ρ
  have hV_F : ∀ x : EuclideanSpace ℝ (Fin 2), V (F x) = ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := fun x ↦ by
    dsimp [V, F]
    have hr_pos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by positivity), inv_mul_eq_div]
  have h0X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := Metric.mem_closedBall_self zero_le_one
  have he1X : vec2 1 0 ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖vec2 1 0‖ ^ 2 = 1 := by simp [norm_sq_vec2]
    nlinarith [norm_nonneg (vec2 1 0)]
  have he1_ne0 : vec2 1 0 ≠ 0 := fun h0 ↦ by
    have h0' : (vec2 1 0) 0 = 0 := by rw [h0]; rfl
    simp at h0'
  have hX_ne0 : X ≠ {0} := fun heq ↦ by
    have hmem : vec2 1 0 ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := heq ▸ he1X
    exact he1_ne0 (Set.mem_singleton_iff.mp hmem)
  have hmaps : Set.MapsTo F X X := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    have hsq : ‖F x‖ ^ 2 ≤ 1 := by
      change V (F x) ≤ 1
      rw [hV_F x]
      have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      have hden : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
      exact (div_le_one (by positivity)).mpr (hx_sq.trans hden)
    nlinarith [norm_nonneg (F x)]
  have hX_stab : X ∈ stableSets F :=
    mem_stableSets_iff.mpr ⟨Metric.isClosed_closedBall, h0X, hX_ne0, hmaps⟩
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior X :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hF_den : ∀ x : EuclideanSpace ℝ (Fin 2), Real.sqrt (1 + ‖x‖ ^ 2) ≠ 0 := fun x ↦
    (Real.sqrt_pos.mpr (by linarith [sq_nonneg ‖x‖])).ne'
  have hF_cont : Continuous F :=
    (continuous_const.div (continuous_const.add (continuous_norm.pow 2)).sqrt hF_den).smul
      continuous_id
  have hF0 : F 0 = 0 := by simp [F]
  have hV_cont : Continuous V := continuous_norm.pow 2
  have hV_pd : Dynamics.IsPosDefOn X V := by
    refine Dynamics.isPosDefOn_iff.mpr ⟨h0X, fun x _ ↦ sq_nonneg ‖x‖, fun x _ ↦ ?_⟩
    simp [V, norm_eq_zero]
  have hk_sq : ODE.IsClassKOn (fun s : ℝ ↦ s ^ 2) ⊤ :=
    ODE.isClassKOn_top_iff_isClassK.mpr (ODE.isClassK_pow two_ne_zero)
  have hdef6_1 : ∃ a₁ a₂ : EReal, ∃ α₁ α₂ : ℝ → ℝ,
      ODE.IsClassKOn α₁ a₁ ∧ ODE.IsClassKOn α₂ a₂ ∧
      ∀ x ∈ X, (‖x‖ : EReal) < a₁ ∧ (‖x‖ : EReal) < a₂ ∧ α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖ :=
    ⟨⊤, ⊤, fun s ↦ s ^ 2, fun s ↦ s ^ 2, hk_sq, hk_sq,
      fun x _ ↦ ⟨EReal.coe_lt_top _, EReal.coe_lt_top _, le_rfl, le_rfl⟩⟩
  have hα_den : ∀ s : ℝ, 1 + s ^ 2 ≠ 0 := fun s ↦ by linarith [sq_nonneg s]
  have hα_cont : ContinuousOn α (Set.Ici 0) :=
    ((continuous_pow 4).div (continuous_const.add (continuous_pow 2)) hα_den).continuousOn
  have hα_dec : ∀ x ∈ X, V (F x) ≤ V x - α ‖x‖ := fun x _ ↦ by
    rw [hV_F x]
    dsimp [V, α]
    have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [le_iff_eq_or_lt]
    left
    field_simp [hpos.ne']
    ring
  have hρ_cont : ContinuousOn ρ (Set.Ici 0) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id) fun s hs ↦ by
      change 0 ≤ s at hs
      linarith
  have hρ_diff_pos : ∀ s > 0, 0 < s - ρ s := fun s hs ↦ by
    dsimp [ρ]
    rw [sub_pos, div_lt_iff₀ (by linarith)]
    nlinarith
  have hρ_dec : ∀ x ∈ X, V (F x) ≤ ρ (V x) := fun x _ ↦ by
    rw [hV_F x]
  have hno_lam : ¬ (∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, V (F x) ≤ lam * V x) := by
    rintro ⟨lam, hlam, hdec⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - lam))
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.succ_pos n)
    have hm_gt : 1 / (1 - lam) < m := hn.trans (by dsimp [m]; push_cast; linarith)
    let x : EuclideanSpace ℝ (Fin 2) := vec2 (1 / m) 0
    have hx_norm : ‖x‖ = 1 / m := by
      have hsq : ‖x‖ ^ 2 = (1 / m) ^ 2 := by simp [x, norm_sq_vec2]
      nlinarith [norm_nonneg x, show (0 : ℝ) < 1 / m by positivity]
    have hx_mem : x ∈ X := by
      rw [Metric.mem_closedBall, dist_zero_right, hx_norm]
      exact div_le_one_of_le₀ hm_ge1 (by positivity)
    have hV_x : V x = 1 / m ^ 2 := by
      dsimp [V]
      rw [hx_norm, one_div, inv_pow, one_div]
    have hV_x_pos : 0 < V x := by rw [hV_x]; positivity
    have hdec_x := hdec x hx_mem
    rw [hV_F x] at hdec_x
    change V x / (1 + V x) ≤ lam * V x at hdec_x
    have hmul := (div_le_iff₀ (by positivity : 0 < 1 + V x)).mp hdec_x
    have hmul' : 1 * V x ≤ (lam * (1 + V x)) * V x := by linarith
    have h1_le : 1 ≤ lam * (1 + V x) := le_of_mul_le_mul_right hmul' hV_x_pos
    have h1m : 1 / m < 1 - lam :=
      (div_lt_iff₀ (by positivity)).mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hlam.2)).mp hm_gt)
    have hm2 : 1 / m ^ 2 ≤ 1 / m :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have hVx_lt : V x < 1 - lam := by rw [hV_x]; exact hm2.trans_lt h1m
    have hlam_lt : lam * (1 + V x) < 1 := by nlinarith [hlam.1, hlam.2, hVx_lt, hV_x_pos]
    linarith
  have hnot_lyap : ¬ IsLocalLyapunov F X V := fun hL ↦
    hno_lam (isLocalLyapunov_iff.mp hL).2.2
  exact ⟨hX_stab, isCompact_closedBall 0 1, Metric.isBounded_closedBall, h0_int, hF_cont, hF0,
    hV_cont, hV_pd, hdef6_1,
    ⟨hα_cont, by simp [α], fun s hs ↦ by dsimp [α]; positivity, hα_dec⟩,
    ⟨hρ_cont, by simp [ρ], fun s hs ↦ by dsimp [ρ]; positivity,
      continuousOn_id.sub hρ_cont, hρ_diff_pos, hρ_dec⟩,
    hno_lam, hnot_lyap⟩

/-! ## 7. Subsection 5.3.2 (`lyapunovworkarxiv.tex:1124`): Norm vs. Lyapunov Supremum -/

/-- Counterexample to `lyapunovworkarxiv.tex:1124` (missing square on
`\overline{\|\cdot\|_{\mathsf{X}}}`): on `runningInitA`, `runningV x = ‖x‖ ^ 2` for every
`x ∈ runningInitA`, yet `stateSupOn runningV runningInitA = 185 / 100` whereas
`stateSupOn (fun x ↦ ‖x‖) runningInitA = Real.sqrt (185 / 100)`, so
`stateSupOn runningV runningInitA = (stateSupOn (fun x ↦ ‖x‖) runningInitA) ^ 2` and
`stateSupOn (fun x ↦ ‖x‖) runningInitA ≠ stateSupOn runningV runningInitA`. -/
theorem erratum_subsec532_norm_sup_ne_lyap_sup :
    (∀ x ∈ runningInitA, runningV x = ‖x‖ ^ 2) ∧
      stateSupOn runningV runningInitA = 185 / 100 ∧
      stateSupOn (fun x ↦ ‖x‖) runningInitA = Real.sqrt (185 / 100) ∧
      stateSupOn runningV runningInitA = (stateSupOn (fun x ↦ ‖x‖) runningInitA) ^ 2 ∧
      stateSupOn (fun x ↦ ‖x‖) runningInitA ≠ stateSupOn runningV runningInitA := by
  let x1 : EuclideanSpace ℝ (Fin 2) := vec2 (-13 / 10) (-3 / 10)
  let x2 : EuclideanSpace ℝ (Fin 2) := vec2 (-11 / 10) (-8 / 10)
  have hx1_sq : ‖x1‖ ^ 2 = 89 / 50 := by dsimp [x1]; rw [norm_sq_vec2]; norm_num
  have hx2_sq : ‖x2‖ ^ 2 = 185 / 100 := by dsimp [x2]; rw [norm_sq_vec2]; norm_num
  have hr_u : (185 / 100 : ℝ) < runningRhoUnder := by linarith [runningRhoUnder_bounds]
  have hA_sub : runningInitA ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
      (Real.sqrt (185 / 100)) := by
    intro x hx
    rw [runningInitA_def] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hx with rfl | rfl
    · exact Real.le_sqrt_of_sq_le (by change ‖x1‖ ^ 2 ≤ 185 / 100; rw [hx1_sq]; norm_num)
    · exact Real.le_sqrt_of_sq_le (by change ‖x2‖ ^ 2 ≤ 185 / 100; rw [hx2_sq])
  have hV_eq : ∀ x ∈ runningInitA, runningV x = ‖x‖ ^ 2 := fun x hx ↦ by
    refine runningV_eq_of_le_rhoUnder ?_
    rw [runningInitA_def] at hx
    rcases hx with rfl | rfl
    · change ‖x1‖ ^ 2 ≤ runningRhoUnder
      rw [hx1_sq]
      linarith
    · change ‖x2‖ ^ 2 ≤ runningRhoUnder
      rw [hx2_sq]
      linarith
  have hx2_mem : x2 ∈ runningInitA := by
    rw [runningInitA_def]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hsupV : stateSupOn runningV runningInitA = 185 / 100 :=
    running_stateSupOn_runningV_le_rhoUnder (by norm_num) hr_u.le hA_sub ⟨x2, hx2_mem, hx2_sq⟩
  have hsupNorm : stateSupOn (fun x ↦ ‖x‖) runningInitA = Real.sqrt (185 / 100) := by
    rw [stateSupOn_apply, runningInitA_def, Set.image_pair, csSup_pair]
    have hle : ‖x1‖ ≤ ‖x2‖ :=
      (sq_le_sq₀ (norm_nonneg x1) (norm_nonneg x2)).mp (by rw [hx1_sq, hx2_sq]; norm_num)
    change max ‖x1‖ ‖x2‖ = Real.sqrt (185 / 100)
    rw [max_eq_right hle, ← Real.sqrt_sq (norm_nonneg x2), hx2_sq]
  have hsup_sq : stateSupOn runningV runningInitA =
      (stateSupOn (fun x ↦ ‖x‖) runningInitA) ^ 2 := by
    rw [hsupV, hsupNorm, Real.sq_sqrt (by norm_num)]
  have hne : stateSupOn (fun x ↦ ‖x‖) runningInitA ≠ stateSupOn runningV runningInitA := by
    intro heq
    rw [hsupV, hsupNorm] at heq
    have hsq : Real.sqrt (185 / 100) ^ 2 = (185 / 100 : ℝ) ^ 2 := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨hV_eq, hsupV, hsupNorm, hsup_sq, hne⟩

end Papers.arxiv_2509_24689
