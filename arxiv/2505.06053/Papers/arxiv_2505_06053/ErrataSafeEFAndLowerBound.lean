module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.SafeEF
public import Papers.arxiv_2505_06053.LowerBound
public import Papers.arxiv_2505_06053.ErrataProjEF21
public import PaperLib.Optimization.Compression.Contractive

/-!
# Errata Counterexamples for `Safe-EF`, Section 3.1, and Appendix E Lower Bounds

Formal counterexamples on genuine carriers (`ℝ`, `EuclideanSpace ℝ (Fin d)`, `Bool`,
`Fin T → Bool`, `SafeEFState`, `CompressedProtocolTrace`) for verified discrepancies in Section
3.1, Section 4.3, Appendix D, and Appendix E of `arXiv:2505.06053v1`:

1. **Appendix D Corollary D.4 and randomized `Safe-EF` (`SafeEFCounterexamples`)**:
   - `erratum_cor_stepsize_choice_omits_delta_s`: counterexample showing $\delta_s$ cannot be
     omitted from the $\sqrt{\delta_s \delta T}$ denominator of Corollary D.4
     (`\label{cor:stepsize_choice}`, `main.tex:1462–1468`).
   - `erratum_rand_safeEF_empty_feasible_steps`: fair Bernoulli randomized compressor
     counterexample (`Optimization.bernoulliSparsifier`, `Optimization.fairCoinMeasure`) where
     $\mathcal{B} = \emptyset$ on an event of strictly positive probability $(1/2)^T > 0$
     (`main.tex:1422–1468`).
2. **Section 3.1 and Appendix E lower-bound errata (`LowerBoundErrata`)**:
   - `eq253Fun`, `eq253MaxFun`, `erratum_eq253_unbounded_subgrad`, and
     `erratum_eq253_max_unbounded_subgrad`: unbounded subgradients of the objective in
     `main.tex:253`.
   - `appendixEHuberFun` and `erratum_appendixE_nonconvex_huber`: midpoint non-convexity of the
     Appendix E Huber-like formula (`main.tex:1615–1618`).
   - `erratum_appendixE_C_gt_M_and_d_lt_T`: $C > M$ (`main.tex:1620`) and
     $d = \lfloor 5 T \delta \rfloor < T$ (`main.tex:1681`) at $\delta = 1/10, T = 100$.
   - `localSubgradIter`, `localSubgradTrace`, and `erratum_literal_zero_respecting_bypass`:
     uncommunicating local subgradient descent satisfies `IsLiteralZeroRespecting`
     (`main.tex:1538–1579`) and attains $\mathcal{O}(MR / \sqrt{T})$, bypassing the
     $\Omega(MR / \sqrt{\delta T})$ compressed lower bound.

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Finset BigOperators MeasureTheory ProbabilityTheory Optimization
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2505_06053

/-! ### 1. Appendix D Corollary D.4 and Randomized Safe-EF Counterexamples -/

section SafeEFCounterexamples

/-- **Appendix D Corollary D.4 erratum (`\label{cor:stepsize_choice}`, `main.tex:1462–1468`)**:
On $E = \mathbb{R}$ ($n = 1, R = 1, M = 1, \delta = 1, \delta_s = 10^{-12}, \mathcal{C}_0(v) =
\delta_s v, \mathcal{C}_1 = \mathrm{id}, T = 10000, f(x) = g(x) = |x|, x^0 = 1, x_* = 0$), the
literal rate $\frac{32 M R}{\sqrt{\delta T}} = 0.32$ in `main.tex:1465–1466` fails for both the
objective gap and constraint violation ($> 0.99 > 0.32$), showing $\delta_s$ cannot be omitted
from the denominator. -/
theorem erratum_cor_stepsize_choice_omits_delta_s :
    let n : ℕ := 1
    let R : ℝ := 1
    let M : ℝ := 1
    let δ : ℝ := 1
    let δs : ℝ := 1 / 10 ^ 12
    let C0 : ℝ → ℝ := fun v ↦ δs * v
    let Ci : Fin n → ℝ → ℝ := fun _ ↦ id
    let T : ℕ := 10000
    let f : Fin n → ℝ → ℝ := fun _ x ↦ |x|
    let g : Fin n → ℝ → ℝ := fun _ x ↦ |x|
    let f' : Fin n → ℝ → ℝ := fun _ ↦ absSubgradReal
    let g' : Fin n → ℝ → ℝ := fun _ ↦ absSubgradReal
    let x0 : ℝ := 1
    let xStar : ℝ := 0
    let γ : ℝ := R * Real.sqrt (δs * δ) / (M * Real.sqrt (T : ℝ))
    let c : ℝ := 32 * M * R / Real.sqrt (δs * δ * (T : ℝ))
    let xSeq : ℕ → ℝ := fun t ↦ (safeEFIter n γ c C0 Ci g f' g' x0 t).x
    let xBar : ℝ := safeEFAvgIter n c g xSeq T
    InProblemClassRM n R M f g f' g' x0 xStar ∧
      IsContractiveCompressor δs C0 ∧
      (∀ i : Fin n, IsContractiveCompressor δ (Ci i)) ∧
      32 * M * R / Real.sqrt (δ * (T : ℝ)) < distAverage n f xBar - distAverage n f xStar ∧
      32 * M * R / Real.sqrt (δ * (T : ℝ)) < distAverage n g xBar := by
  intro n R M δ δs C0 Ci T f g f' g' x0 xStar γ c xSeq xBar
  have hdist : ∀ φ : Fin n → ℝ → ℝ, ∀ x : ℝ, distAverage n φ x = φ 0 x := fun φ x ↦ by
    simp [distAverage_apply, n]
  have hProb : InProblemClassRM n R M f g f' g' x0 xStar := by
    refine ⟨fun _ ↦ isConvexSubgradOracle_abs, fun _ ↦ isConvexSubgradOracle_abs,
      fun _ ↦ hasBoundedSubgradOracle_abs, fun _ ↦ hasBoundedSubgradOracle_abs,
      ?_, fun x _ ↦ ?_, ?_⟩
    · simp [feasibleSet_def, g, xStar]
    · rw [hdist, hdist]; simp [f, xStar, abs_nonneg]
    · norm_num [x0, xStar, R]
  have hC0 : IsContractiveCompressor δs C0 := by
    refine ⟨⟨by norm_num [δs], by norm_num [δs]⟩, fun v ↦ ?_⟩
    simp only [C0, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg v, show (1 - δs) ^ 2 ≤ 1 - δs by norm_num [δs]]
  have hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i) := fun _ ↦ isContractiveCompressor_id
  have hγ_eq : γ = 10 ^ (-8 : ℤ) := by
    have hs1 : Real.sqrt (δs * δ) = 10 ^ (-6 : ℤ) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]; norm_num [δs, δ]
    have hs2 : Real.sqrt (T : ℝ) = 100 := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]; norm_num [T]
    dsimp [γ]; rw [hs1, hs2]; norm_num [R, M]
  have hc_eq : c = 320000 := by
    have hs : Real.sqrt (δs * δ * (T : ℝ)) = 10 ^ (-4 : ℤ) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]; norm_num [δs, δ, T]
    dsimp [c]; rw [hs]; norm_num [M, R]
  have hγ_nn : 0 ≤ γ := by rw [hγ_eq]; positivity
  have hTγ_le : ∀ t ≤ T, (t : ℝ) * γ ≤ 0.0001 := fun t ht ↦ by
    have ht' : (t : ℝ) ≤ 10000 := by exact_mod_cast ht
    rw [hγ_eq]
    calc (t : ℝ) * 10 ^ (-8 : ℤ)
      _ ≤ 10000 * 10 ^ (-8 : ℤ) := mul_le_mul_of_nonneg_right ht' (by positivity)
      _ ≤ 0.0001 := by norm_num
  have hinv : ∀ t ≤ T, (safeEFIter n γ c C0 Ci g f' g' x0 t).e 0 = 0 ∧
      1 - (t : ℝ) * γ ≤ (safeEFIter n γ c C0 Ci g f' g' x0 t).w ∧
      (safeEFIter n γ c C0 Ci g f' g' x0 t).w ≤ 1 ∧
      1 - (t : ℝ) * γ ≤ (safeEFIter n γ c C0 Ci g f' g' x0 t).x ∧
      (safeEFIter n γ c C0 Ci g f' g' x0 t).x ≤ 1 := by
    intro t ht
    induction t with
    | zero =>
      simp only [safeEFIter_zero, safeEFInit_e, safeEFInit_w, safeEFInit_x, Nat.cast_zero,
        zero_mul, sub_zero, le_refl, and_self, x0]
    | succ t ih =>
      obtain ⟨he, hw_lo, hw_hi, hx_lo, hx_hi⟩ := ih (Nat.le_of_succ_le ht)
      set st := safeEFIter n γ c C0 Ci g f' g' x0 t
      have hx_pos : 0 ≤ st.x := by linarith [hTγ_le t (Nat.le_of_succ_le ht)]
      have hg_le : distAverage n g st.x ≤ c := by
        rw [hdist]; simp only [g, abs_of_nonneg hx_pos]
        linarith [show (1 : ℝ) ≤ c by rw [hc_eq]; norm_num]
      have hdir : safeEFDir n c g f' g' st.x 0 = 1 := by
        rw [safeEFDir_of_le hg_le]; simp [f', absSubgradReal_apply, hx_pos]
      have he_next : (safeEFIter n γ c C0 Ci g f' g' x0 (t + 1)).e 0 = 0 := by
        rw [safeEFIter_succ, safeEFStep_e, hdir, he]; simp [Ci]
      have hw_next_eq : (safeEFIter n γ c C0 Ci g f' g' x0 (t + 1)).w = st.w - γ := by
        rw [safeEFIter_succ, safeEFStep_w]
        simp only [n, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          Nat.cast_one, inv_one, one_smul, Ci, id_eq]
        change st.w - γ * (st.e 0 + safeEFDir n c g f' g' st.x 0) = st.w - γ
        rw [he, hdir, zero_add, mul_one]
      have hx_next_eq : (safeEFIter n γ c C0 Ci g f' g' x0 (t + 1)).x =
          (1 - δs) * st.x + δs * (safeEFIter n γ c C0 Ci g f' g' x0 (t + 1)).w := by
        rw [safeEFIter_succ, safeEFStep_x]; dsimp [C0]; ring
      have hδs0 : 0 ≤ δs := by norm_num [δs]
      have h1δs : 0 ≤ 1 - δs := by norm_num [δs]
      have hw_next_lo : 1 - ((t + 1 : ℕ) : ℝ) * γ ≤
          (safeEFIter n γ c C0 Ci g f' g' x0 (t + 1)).w := by
        rw [hw_next_eq, Nat.cast_add, Nat.cast_one]; linarith
      have hx_lo' : 1 - ((t + 1 : ℕ) : ℝ) * γ ≤ st.x := by
        rw [Nat.cast_add, Nat.cast_one]; linarith
      refine ⟨he_next, hw_next_lo, by rw [hw_next_eq]; linarith,
        by rw [hx_next_eq]; nlinarith, by rw [hx_next_eq]; nlinarith⟩
  have hB_eq : safeEFFeasibleSteps n c g xSeq T = Finset.range T := by
    ext t; rw [mem_safeEFFeasibleSteps_iff, Finset.mem_range]
    refine ⟨And.left, fun ht ↦ ⟨ht, ?_⟩⟩
    obtain ⟨_, _, _, hx_lo, hx_hi⟩ := hinv t ht.le
    have hxt_pos : 0 ≤ xSeq t := by linarith [hTγ_le t ht.le]
    rw [hdist]; simp only [g, abs_of_nonneg hxt_pos]
    linarith [show (1 : ℝ) ≤ c by rw [hc_eq]; norm_num]
  have hxBar_ge : (0.99 : ℝ) < xBar := by
    have hsum : ∑ t ∈ Finset.range T, (0.9999 : ℝ) ≤ ∑ t ∈ Finset.range T, xSeq t :=
      Finset.sum_le_sum fun t ht ↦ by
        have ht_lt := Finset.mem_range.mp ht
        linarith [(hinv t ht_lt.le).2.2.2.1, hTγ_le t ht_lt.le]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hxBar_eq : xBar = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, xSeq t := by
      dsimp [xBar]; rw [safeEFAvgIter_def, hB_eq, Finset.card_range, smul_eq_mul]
    rw [hxBar_eq]
    have hT_pos : (0 : ℝ) < T := by norm_num [T]
    have hle : (0.9999 : ℝ) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, xSeq t := by
      calc (0.9999 : ℝ) = (T : ℝ)⁻¹ * ((T : ℝ) * 0.9999) := by field_simp [hT_pos.ne']
        _ ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, xSeq t :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith
  have hrhs_eq : 32 * M * R / Real.sqrt (δ * (T : ℝ)) = 0.32 := by
    have hs : Real.sqrt (δ * (T : ℝ)) = 100 := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]; norm_num [δ, T]
    rw [hs]; norm_num [M, R]
  refine ⟨hProb, hC0, hCi, ?_, ?_⟩
  · rw [hrhs_eq, hdist, hdist]; simp [f, xStar, abs_of_pos (by linarith : 0 < xBar)]; linarith
  · rw [hrhs_eq, hdist]; simp [g, abs_of_pos (by linarith : 0 < xBar)]; linarith

private lemma fairCoinMeasure_singleton_false :
    Optimization.fairCoinMeasure {false} = (2 : ℝ≥0∞)⁻¹ := by
  rw [Optimization.fairCoinMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton false),
    Measure.dirac_apply' _ (MeasurableSet.singleton false)]
  simp

/-- **Randomized `Safe-EF` empty feasible-step counterexample (`main.tex:1422–1468`)**:
Using `Optimization.bernoulliSparsifier` under the fair coin product measure on `Fin T → Bool`
($T = 10000, n = 1, \delta = 1/2, c = 32 / \sqrt{5000}, f_0(x) = 0, g_0(x) = |x|, x^0 = 1,
x_* = 0$), on the positive-probability event $\{\omega \mid \forall t, \omega_t = \mathrm{false}\}$
of probability $(1/2)^T > 0$, every iterate remains at $x^t = 1$ and the feasible step set
$\mathcal{B}$ is empty, showing the deterministic-compressor restriction in `SafeEF.lean` and
Theorem 5.1 is essential. -/
theorem erratum_rand_safeEF_empty_feasible_steps :
    let T : ℕ := 10000
    let P : Measure (Fin T → Bool) := Measure.pi (fun _ : Fin T ↦ Optimization.fairCoinMeasure)
    let n : ℕ := 1
    let δ : ℝ := 1 / 2
    let γ : ℝ := 1 * Real.sqrt δ / (1 * Real.sqrt (T : ℝ))
    let c : ℝ := 32 / Real.sqrt 5000
    let f : Fin n → ℝ → ℝ := fun _ _ ↦ 0
    let g : Fin n → ℝ → ℝ := fun _ x ↦ |x|
    let f' : Fin n → ℝ → ℝ := fun _ _ ↦ 0
    let g' : Fin n → ℝ → ℝ := fun _ ↦ absSubgradReal
    let x0 : ℝ := 1
    let xStar : ℝ := 0
    let E_false : Set (Fin T → Bool) := {ω | ∀ t : Fin T, ω t = false}
    IsProbabilityMeasure P ∧
      (∀ t : Fin T,
        IsRandContractiveCompressor δ
          (fun ω ↦ Optimization.bernoulliSparsifier (H := ℝ) (ω t)) P) ∧
      InProblemClassRM n 1 1 f g f' g' x0 xStar ∧
      P.real E_false = (1 / 2 : ℝ) ^ T ∧
      0 < P.real E_false ∧
      ∀ ω ∈ E_false,
        (∀ t ≤ T, (safeEFRoundIter n γ c
          (fun t _ ↦ if h : t < T then Optimization.bernoulliSparsifier (ω ⟨t, h⟩) else id)
            g f' g' x0 t).x = 1) ∧
        safeEFFeasibleSteps n c g
          (fun t ↦ (safeEFRoundIter n γ c
            (fun t _ ↦ if h : t < T then Optimization.bernoulliSparsifier (ω ⟨t, h⟩) else id)
              g f' g' x0 t).x) T = ∅ := by
  intro T P n δ γ c f g f' g' x0 xStar E_false
  have hP : IsProbabilityMeasure P := inferInstance
  have hC : ∀ t : Fin T,
      IsRandContractiveCompressor δ
        (fun ω ↦ Optimization.bernoulliSparsifier (H := ℝ) (ω t)) P := by
    intro t
    refine isRandContractiveCompressor_of_optimization ⟨by norm_num [δ], by norm_num [δ]⟩ ?_
    have hmp : MeasurePreserving (Function.eval t) P Optimization.fairCoinMeasure :=
      measurePreserving_eval (fun _ : Fin T ↦ Optimization.fairCoinMeasure) t
    have hB : Optimization.IsContractiveCompressor (Optimization.bernoulliSparsifier (H := ℝ))
        Optimization.fairCoinMeasure δ := by
      simpa [show δ = (2⁻¹ : ℝ) by norm_num [δ]] using
        (Optimization.isContractiveCompressor_bernoulliSparsifier (H := ℝ))
    refine ⟨fun x ↦ (hB.memLp_apply x).comp_measurePreserving hmp, fun x ↦ ?_⟩
    have h_meas : AEStronglyMeasurable
        (fun b ↦ ‖Optimization.bernoulliSparsifier b x - x‖ ^ 2) (P.map (Function.eval t)) := by
      rw [hmp.map_eq]
      exact (((Optimization.stronglyMeasurable_bernoulliSparsifier x).sub
        stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
    have hint : (∫ ω, ‖Optimization.bernoulliSparsifier (ω t) x - x‖ ^ 2 ∂P) =
        ∫ b, ‖Optimization.bernoulliSparsifier b x - x‖ ^ 2 ∂Optimization.fairCoinMeasure := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply t).aemeasurable h_meas]
    rw [hint]
    exact hB.integral_norm_sub_sq_le x
  have hProb : InProblemClassRM n 1 1 f g f' g' x0 xStar := by
    refine ⟨fun _ x y ↦ by simp [f, f'], fun _ ↦ isConvexSubgradOracle_abs,
      fun _ x ↦ by simp [f'], fun _ ↦ hasBoundedSubgradOracle_abs, ?_, fun x _ ↦ ?_, ?_⟩
    · simp [feasibleSet_def, distAverage_apply, g, xStar]
    · simp [distAverage_apply, f]
    · norm_num [x0, xStar]
  have hP_real : P.real E_false = (1 / 2 : ℝ) ^ T := by
    have hE : E_false = Set.univ.pi (fun _ : Fin T ↦ ({false} : Set Bool)) := by
      ext ω; simp [E_false, Set.pi]
    rw [measureReal_def, hE]; dsimp [P]
    rw [Measure.pi_pi]; simp [fairCoinMeasure_singleton_false]
  have hc_lt : c < 1 := by
    dsimp [c]
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨hP, hC, hProb, hP_real, by rw [hP_real]; positivity, fun ω hω ↦ ?_⟩
  set C_round : ℕ → Fin n → ℝ → ℝ :=
    fun t _ ↦ if h : t < T then Optimization.bernoulliSparsifier (ω ⟨t, h⟩) else id
  have hx_eq : ∀ t ≤ T, (safeEFRoundIter n γ c C_round g f' g' x0 t).w = 1 ∧
      (safeEFRoundIter n γ c C_round g f' g' x0 t).x = 1 := by
    intro t ht
    induction t with
    | zero => simp [safeEFRoundIter_zero, safeEFInit_w, safeEFInit_x, x0]
    | succ t ih =>
      obtain ⟨ihw, ihx⟩ := ih (Nat.le_of_succ_le ht)
      have ht_lt : t < T := ht
      have hωt : ω ⟨t, ht_lt⟩ = false := hω ⟨t, ht_lt⟩
      have hw : (safeEFRoundIter n γ c C_round g f' g' x0 (t + 1)).w = 1 := by
        rw [safeEFRoundIter_succ, safeEFStep_w]
        simp [C_round, ht_lt, hωt, ihw]
      have hx : (safeEFRoundIter n γ c C_round g f' g' x0 (t + 1)).x = 1 := by
        rw [safeEFRoundIter_succ, safeEFStep_x, id_eq, ihx, add_sub_cancel,
          ← safeEFRoundIter_succ]
        exact hw
      exact ⟨hw, hx⟩
  refine ⟨fun t ht ↦ (hx_eq t ht).2, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_safeEFFeasibleSteps_iff] at ht
  have hx1 := (hx_eq t ht.1.le).2
  have hg1 : distAverage n g 1 = 1 := by simp [distAverage_apply, n, g]
  rw [hx1, hg1] at ht; linarith [ht.2]

end SafeEFCounterexamples

/-! ### 2. Section 3.1 (`main.tex:253`) and Appendix E Lower-Bound Errata -/

section LowerBoundErrata

/-- Hard objective in `main.tex:253` ($T = 1$):
$f(x) = C x_0 + \frac{\mu}{2} \|x\|_2 \max\{\|x\|_2, R/2\}$. -/
noncomputable def eq253Fun (C μ R : ℝ) (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  C * x 0 + (μ / 2) * ‖x‖ * max ‖x‖ (R / 2)

/-- Definitional unfolding of `eq253Fun`. -/
theorem eq253Fun_def (C μ R : ℝ) (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    eq253Fun C μ R d x = C * x 0 + (μ / 2) * ‖x‖ * max ‖x‖ (R / 2) := by rfl

/-- Multi-coordinate hard objective in `main.tex:253`:
$f(x) = C \max_{0 \le j < T} x_j + \frac{\mu}{2} \|x\|_2 \max\{\|x\|_2, R/2\}$. -/
noncomputable def eq253MaxFun (C μ R : ℝ) (T d : ℕ) (hT : 0 < T) (hTd : T ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let s : Finset (Fin T) := Finset.univ
  have hs : s.Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  C * s.sup' hs (fun j ↦ x ⟨j.1, j.2.trans_le hTd⟩) + (μ / 2) * ‖x‖ * max ‖x‖ (R / 2)

/-- Definitional unfolding of `eq253MaxFun`. -/
theorem eq253MaxFun_def (C μ R : ℝ) (T d : ℕ) (hT : 0 < T) (hTd : T ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    eq253MaxFun C μ R T d hT hTd x =
      C * (Finset.univ : Finset (Fin T)).sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
        (fun j ↦ x ⟨j.1, j.2.trans_le hTd⟩) + (μ / 2) * ‖x‖ * max ‖x‖ (R / 2) := by
  rfl

private lemma eq253_ray_subgrad_lower {C μ R : ℝ} (hC : 0 < C) (hμ : 0 < μ)
    {d : ℕ} (hd : 0 < d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hray : ∀ t : ℝ, R / 2 ≤ t →
      f (t • EuclideanSpace.single ⟨0, hd⟩ 1) = C * t + (μ / 2) * t ^ 2) :
    ∀ M' : ℝ, ∃ x : EuclideanSpace ℝ (Fin d), ∀ v ∈ hilbertSubdiff f x, M' < ‖v‖ := by
  intro M'
  set e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by dsimp [e0]; rw [PiLp.norm_single]; norm_num
  set t : ℝ := max (R / 2 + 1) ((M' + 1) / μ + 1 / 2)
  have ht_ge : R / 2 ≤ t - 1 := by linarith [le_max_left (R / 2 + 1) ((M' + 1) / μ + 1 / 2)]
  have hft : f (t • e0) = C * t + (μ / 2) * t ^ 2 := hray t (by linarith)
  have hft1 : f ((t - 1) • e0) = C * (t - 1) + (μ / 2) * (t - 1) ^ 2 := hray (t - 1) ht_ge
  refine ⟨t • e0, fun v hv ↦ ?_⟩
  have hsub := (mem_hilbertSubdiff_iff).mp hv ((t - 1) • e0)
  have hdiff_vec : (t - 1) • e0 - t • e0 = -e0 := by module
  rw [hdiff_vec, inner_neg_right, hft, hft1] at hsub
  have hcs : ⟪v, e0⟫_ℝ ≤ ‖v‖ := by
    calc ⟪v, e0⟫_ℝ ≤ ‖v‖ * ‖e0‖ := real_inner_le_norm v e0
      _ = ‖v‖ := by rw [he0_norm, mul_one]
  have hmu_ge : M' + 1 ≤ μ * t - μ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (le_max_right (R / 2 + 1) ((M' + 1) / μ + 1 / 2)) hμ.le
    have heq : μ * ((M' + 1) / μ + 1 / 2) = M' + 1 + μ / 2 := by field_simp [hμ.ne']
    linarith
  linarith

/-- **Section 3.1 (`main.tex:253`) unbounded subgradients for `eq253Fun`**:
For any $R, M, C, \mu > 0$ and any bound $M' \in \mathbb{R}$, there exists $x \in \mathbb{R}^d$
where every subgradient in $\partial f(x)$ has norm $> M'$,
violating `HasBoundedSubgradOracle M`. -/
theorem erratum_eq253_unbounded_subgrad {d : ℕ} [NeZero d] {R M C μ : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hC : 0 < C) (hμ : 0 < μ) :
    (∀ M' : ℝ, ∃ x : EuclideanSpace ℝ (Fin d),
      ∀ v ∈ hilbertSubdiff (eq253Fun C μ R d) x, M' < ‖v‖) ∧
    ∀ f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsConvexSubgradOracle (eq253Fun C μ R d) f' → ¬ HasBoundedSubgradOracle M f' := by
  have hd : 0 < d := NeZero.pos d
  have hray : ∀ t : ℝ, R / 2 ≤ t →
      eq253Fun C μ R d (t • EuclideanSpace.single ⟨0, hd⟩ 1) = C * t + (μ / 2) * t ^ 2 := by
    intro t ht
    have hnorm :
        ‖t • (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (le_trans (by positivity) ht), PiLp.norm_single]
      norm_num
    have hx0 :
        (t • (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d))) 0 = t := by
      rw [PiLp.smul_apply, smul_eq_mul, single_zero_apply hd 0]
      simp
    rw [eq253Fun_def, hnorm, hx0, max_eq_left ht]; ring
  have hall := eq253_ray_subgrad_lower hC hμ hd (eq253Fun C μ R d) hray
  refine ⟨hall, fun f' hf' hb ↦ ?_⟩
  obtain ⟨x, hx⟩ := hall (2 * M)
  linarith [hM, hx (f' x) (hf'.mem_hilbertSubdiff x), hb x]

/-- **Section 3.1 (`main.tex:253`) unbounded subgradients for `eq253MaxFun`**:
Unbounded subgradients hold identically for the general $T$-coordinate version
of `main.tex:253`. -/
theorem erratum_eq253_max_unbounded_subgrad {T d : ℕ} (hT : 0 < T) (hTd : T ≤ d)
    {R M C μ : ℝ} (hR : 0 < R) (hM : 0 < M) (hC : 0 < C) (hμ : 0 < μ) :
    (∀ M' : ℝ, ∃ x : EuclideanSpace ℝ (Fin d),
      ∀ v ∈ hilbertSubdiff (eq253MaxFun C μ R T d hT hTd) x, M' < ‖v‖) ∧
    ∀ f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsConvexSubgradOracle (eq253MaxFun C μ R T d hT hTd) f' →
        ¬ HasBoundedSubgradOracle M f' := by
  have hd : 0 < d := lt_of_lt_of_le hT hTd
  have hray : ∀ t : ℝ, R / 2 ≤ t →
      eq253MaxFun C μ R T d hT hTd (t • EuclideanSpace.single ⟨0, hd⟩ 1) =
        C * t + (μ / 2) * t ^ 2 := by
    intro t ht
    have hnorm :
        ‖t • (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (le_trans (by positivity) ht), PiLp.norm_single]
      norm_num
    have hsup : (Finset.univ : Finset (Fin T)).sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
        (fun j ↦ (t • (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) :
          EuclideanSpace ℝ (Fin d))) ⟨j.1, j.2.trans_le hTd⟩) = t := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · rw [PiLp.smul_apply, smul_eq_mul, single_zero_apply hd]; split_ifs <;> linarith
      · refine Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0, hT⟩ : Fin T)) ?_
        rw [PiLp.smul_apply, smul_eq_mul, single_zero_apply hd]; simp
    rw [eq253MaxFun_def, hnorm, hsup, max_eq_left ht]; ring
  have hall := eq253_ray_subgrad_lower hC hμ hd (eq253MaxFun C μ R T d hT hTd) hray
  refine ⟨hall, fun f' hf' hb ↦ ?_⟩
  obtain ⟨x, hx⟩ := hall (2 * M)
  linarith [hM, hx (f' x) (hf'.mem_hilbertSubdiff x), hb x]

/-- Literal Appendix E objective `h_paper` (`main.tex:1615–1618`):
$h_{\mathrm{paper}}(x) = C \max_{0 \le j < T} x_j +
\frac{\mu}{2}\|x\|^2$ for $\|x\| \le R/2$, and $\frac{\mu R}{4}\|x\|$ otherwise. -/
noncomputable def appendixEHuberFun (C μ R : ℝ) (T d : ℕ) (hT : 0 < T) (hTd : T ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let s : Finset (Fin T) := Finset.univ
  have hs : s.Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  C * s.sup' hs (fun j ↦ x ⟨j.1, j.2.trans_le hTd⟩) +
    if ‖x‖ ≤ R / 2 then (μ / 2) * ‖x‖ ^ 2 else (μ * R / 4) * ‖x‖

/-- Definitional unfolding of `appendixEHuberFun`. -/
theorem appendixEHuberFun_def (C μ R : ℝ) (T d : ℕ) (hT : 0 < T) (hTd : T ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    appendixEHuberFun C μ R T d hT hTd x =
      C * (Finset.univ : Finset (Fin T)).sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
        (fun j ↦ x ⟨j.1, j.2.trans_le hTd⟩) +
        if ‖x‖ ≤ R / 2 then (μ / 2) * ‖x‖ ^ 2 else (μ * R / 4) * ‖x‖ := by
  rfl

/-- **Appendix E non-convex Huber-formula counterexample (`main.tex:1615–1618`)**:
For any $T \ge 2, T \le d, C \in \mathbb{R}, R > 0, \mu > 0$, `appendixEHuberFun` fails midpoint
convexity between $(-R/4, 0, \dots)$ and $(-3R/4, 0, \dots)$ (missing $-\mu R^2 / 8$ on the
outer branch), so `¬ ConvexOn ℝ Set.univ (appendixEHuberFun C μ R T d ...)`. -/
theorem erratum_appendixE_nonconvex_huber {T d : ℕ} (hT : 2 ≤ T) (hTd : T ≤ d)
    (C : ℝ) {R μ : ℝ} (hR : 0 < R) (hμ : 0 < μ) :
    let hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) hT
    let hd_pos : 0 < d := lt_of_lt_of_le hT_pos hTd
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
    let x1 : EuclideanSpace ℝ (Fin d) := (-R / 4) • e0
    let x2 : EuclideanSpace ℝ (Fin d) := (-3 * R / 4) • e0
    let h := appendixEHuberFun C μ R T d hT_pos hTd
    (1 / 2 : ℝ) * h x1 + (1 / 2 : ℝ) * h x2 < h ((1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2) ∧
      ¬ ConvexOn ℝ Set.univ h := by
  intro hT_pos hd_pos e0 x1 x2 h
  have he0_norm : ‖e0‖ = 1 := by dsimp [e0]; rw [PiLp.norm_single]; norm_num
  have hsup_nonpos : ∀ α : ℝ, α ≤ 0 →
      (Finset.univ : Finset (Fin T)).sup' ⟨⟨0, hT_pos⟩, Finset.mem_univ _⟩
        (fun j : Fin T ↦ (α • e0) ⟨j.1, j.2.trans_le hTd⟩) = 0 := fun α hα ↦ by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · rw [PiLp.smul_apply, smul_eq_mul, single_zero_apply hd_pos]; split_ifs <;> linarith
    · refine Finset.le_sup'_of_le _ (Finset.mem_univ (⟨1, by omega⟩ : Fin T)) ?_
      rw [PiLp.smul_apply, smul_eq_mul, single_zero_apply hd_pos]; simp [Fin.ext_iff]
  have hx1_norm : ‖x1‖ = R / 4 := by
    dsimp [x1]
    rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  have hx2_norm : ‖x2‖ = 3 * R / 4 := by
    dsimp [x2]
    rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  have hmid_eq : (1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2 = (-R / 2) • e0 := by dsimp [x1, x2]; module
  have hmid_norm : ‖(1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2‖ = R / 2 := by
    rw [hmid_eq, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  have hx1_val : h x1 = (μ / 2) * (R / 4) ^ 2 := by
    rw [show h x1 = appendixEHuberFun C μ R T d hT_pos hTd x1 from rfl, appendixEHuberFun_def,
      hsup_nonpos (-R / 4) (by linarith), hx1_norm,
      ite_eq_left_iff.mpr (fun hn ↦ absurd (by linarith) hn)]
    ring
  have hx2_val : h x2 = (μ * R / 4) * (3 * R / 4) := by
    rw [show h x2 = appendixEHuberFun C μ R T d hT_pos hTd x2 from rfl, appendixEHuberFun_def,
      hsup_nonpos (-3 * R / 4) (by linarith), hx2_norm,
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp (by linarith))]
    ring
  have hmid_val : h ((1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2) = (μ / 2) * (R / 2) ^ 2 := by
    rw [show h _ = appendixEHuberFun C μ R T d hT_pos hTd _ from rfl, appendixEHuberFun_def,
      hmid_eq, hsup_nonpos (-R / 2) (by linarith), ← hmid_eq, hmid_norm,
      ite_eq_left_iff.mpr (fun hn ↦ absurd le_rfl hn)]
    ring
  have hstrict : (1 / 2 : ℝ) * h x1 + (1 / 2 : ℝ) * h x2 <
      h ((1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2) := by
    rw [hx1_val, hx2_val, hmid_val]
    have hdiff : (μ / 2) * (R / 2) ^ 2 -
        ((1 / 2 : ℝ) * ((μ / 2) * (R / 4) ^ 2) + (1 / 2 : ℝ) * ((μ * R / 4) * (3 * R / 4))) =
        μ * R ^ 2 / 64 := by ring
    have hpos : 0 < μ * R ^ 2 / 64 := by positivity
    linarith
  refine ⟨hstrict, fun hconv ↦ ?_⟩
  have hle := hconv.2 (Set.mem_univ x1) (Set.mem_univ x2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hle; linarith

/-- **Appendix E parameter contradictions (`main.tex:1620, 1681`)**:
At $\delta = 1/10$ and $T = 100 \ge \delta^{-2}$, $C = \frac{M\sqrt{T}}{1 + \sqrt{\delta T}} > M$
(violating the $M$-bounded subgradient oracle at $x = 0$) and $d = \lfloor 5 T \delta \rfloor =
50 < 100 = T$ (contradicting $T \le d$). -/
theorem erratum_appendixE_C_gt_M_and_d_lt_T {M : ℝ} (hM : 0 < M) :
    let δ : ℝ := 1 / 10
    let T : ℕ := 100
    δ ∈ Set.Ioc (0 : ℝ) (3 / 10) ∧
      δ⁻¹ ^ 2 ≤ (T : ℝ) ∧
      M < M * Real.sqrt (T : ℝ) / (1 + Real.sqrt (δ * (T : ℝ))) ∧
      Nat.floor (5 * (T : ℝ) * δ) < T := by
  intro δ T
  have hsT : Real.sqrt (T : ℝ) = 10 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num [T]) (by norm_num)]; norm_num [T]
  have hs10 : Real.sqrt (δ * (T : ℝ)) < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [δ, T]
  have hC : M < M * Real.sqrt (T : ℝ) / (1 + Real.sqrt (δ * (T : ℝ))) := by
    rw [hsT, lt_div_iff₀ (by linarith [Real.sqrt_nonneg (δ * (T : ℝ))])]
    nlinarith
  have hd_eq : Nat.floor (5 * (T : ℝ) * δ) = 50 := by
    rw [show 5 * (T : ℝ) * δ = (50 : ℕ) by norm_num [T, δ], Nat.floor_natCast]
  refine ⟨⟨by norm_num [δ], by norm_num [δ]⟩, by norm_num [δ, T], hC, by rw [hd_eq]; omega⟩

/-- Pure local subgradient descent sequence $x^{t+1} = x^t - \gamma f'(x^t)$ from $x^0 = 0$. -/
noncomputable def localSubgradIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f' : E → E) (γ : ℝ) : ℕ → E
  | 0 => 0
  | t + 1 => localSubgradIter f' γ t - γ • f' (localSubgradIter f' γ t)

/-- Initial iterate of `localSubgradIter` is `0`. -/
@[simp, grind =] theorem localSubgradIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f' : E → E) (γ : ℝ) : localSubgradIter f' γ 0 = 0 := by unfold localSubgradIter; rfl

/-- One-step recurrence of `localSubgradIter`. -/
@[simp, grind =] theorem localSubgradIter_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f' : E → E) (γ : ℝ) (t : ℕ) :
    localSubgradIter f' γ (t + 1) =
      localSubgradIter f' γ t - γ • f' (localSubgradIter f' γ t) := by
  rw [localSubgradIter]

/-- Zero-communication protocol trace running pure local subgradient descent at each worker
without sending or broadcasting any messages, outputting worker $0$'s ergodic iterate average. -/
noncomputable def localSubgradTrace (n d T : ℕ) (hn : 0 < n)
    (f' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    CompressedProtocolTrace n d T where
  y := fun i t ↦ localSubgradIter (f' i) γ t
  z := fun i t ↦ localSubgradIter (f' i) γ t
  x := fun i t ↦ localSubgradIter (f' i) γ t
  preMsgs := fun _ _ ↦ ∅
  compMsgs := fun _ _ ↦ ∅
  compressors := fun _ _ ↦ id
  compMsgs_mem_iff := fun _ _ _ ↦ by simp
  bcasts := fun _ ↦ ∅
  output := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, localSubgradIter (f' ⟨0, hn⟩) γ t
  output_mem_span := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht ↦ ?_)
    exact Submodule.subset_span ⟨⟨0, hn⟩, t, (Finset.mem_range.mp ht).le, rfl⟩

/-- **Literal zero-respecting bypass (`main.tex:1538–1579`)**:
Because clause 1 (`query_support`) of `IsLiteralZeroRespecting` permits `y i t` to depend on past
local iterates `x i s` and subgradient queries `f' i (y i s)` (`s < t`) without receiving any
broadcast or compressed message, pure zero-communication local subgradient descent satisfies
`IsLiteralZeroRespecting` for every problem in `InProblemClassRM` with identical objectives
$f_i = \varphi$ and achieves $f(\hat{x}^T) - f(x_*) \le \frac{MR}{\sqrt{T}}$, bypassing the
$\Omega(\frac{MR}{\sqrt{\delta T}})$ compressed lower bound. -/
theorem erratum_literal_zero_respecting_bypass {n d T : ℕ} (hn : 2 ≤ n) (hT : 0 < T)
    {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {f g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hf_const : ∀ i : Fin n, f i = φ)
    (hProb : InProblemClassRM n R M f g f' g' 0 xStar) :
    let hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
    let γ : ℝ := R / (M * Real.sqrt (T : ℝ))
    let tr := localSubgradTrace n d T hn_pos f' γ
    (∀ i t, tr.preMsgs i t = ∅) ∧
      (∀ i t, tr.compMsgs i t = ∅) ∧
      (∀ t, tr.bcasts t = ∅) ∧
      IsLiteralZeroRespecting f' g' tr ∧
      distAverage n f tr.output - distAverage n f xStar ≤ M * R / Real.sqrt (T : ℝ) := by
  intro hn_pos γ tr
  have hlit : IsLiteralZeroRespecting f' g' tr := by
    refine ⟨fun _ ↦ rfl, ?_, ?_, fun _ _ _ _ hv ↦ by simp [tr, localSubgradTrace] at hv,
      fun _ _ _ hv ↦ by simp [tr, localSubgradTrace] at hv⟩
    · intro t _ i j hj
      cases t with
      | zero => simp [tr, localSubgradTrace] at hj
      | succ s =>
        change (localSubgradIter (f' i) γ s - γ • f' i (localSubgradIter (f' i) γ s)) j ≠ 0
          at hj
        by_cases hx : localSubgradIter (f' i) γ s j = 0
        · refine Or.inr (Or.inl ⟨s, Nat.lt_succ_self s, Or.inl fun h0 ↦ hj ?_⟩)
          change (f' i (localSubgradIter (f' i) γ s)) j = 0 at h0
          simp [PiLp.sub_apply, PiLp.smul_apply, hx, h0]
        · exact Or.inl ⟨s, Nat.lt_succ_self s, hx⟩
    · intro t _ i j hj
      change (localSubgradIter (f' i) γ t - γ • f' i (localSubgradIter (f' i) γ t)) j ≠ 0 at hj
      by_cases hx : localSubgradIter (f' i) γ t j = 0
      · refine Or.inr (Or.inl ⟨t, le_rfl, Or.inl fun h0 ↦ hj ?_⟩)
        change (f' i (localSubgradIter (f' i) γ t)) j = 0 at h0
        simp [PiLp.sub_apply, PiLp.smul_apply, hx, h0]
      · exact Or.inl ⟨t, le_rfl, hx⟩
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, hlit, ?_⟩
  rcases inProblemClassRM_iff.mp hProb with ⟨hf_orc, _, hf'_bdd, _, _, _, hR_bd⟩
  set i0 : Fin n := ⟨0, hn_pos⟩
  set xSeq : ℕ → EuclideanSpace ℝ (Fin d) := localSubgradIter (f' i0) γ
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hstep : ∀ t : ℕ, 2 * γ * (φ (xSeq t) - φ xStar) ≤
      ‖xSeq t - xStar‖ ^ 2 - ‖xSeq (t + 1) - xStar‖ ^ 2 + γ ^ 2 * M ^ 2 := fun t ↦ by
    have hconv : φ (xSeq t) - φ xStar ≤ ⟪f' i0 (xSeq t), xSeq t - xStar⟫_ℝ := by
      have h := (hf_orc i0).sub_le_inner (xSeq t) xStar; rwa [hf_const i0] at h
    have hnorm : ‖xSeq (t + 1) - xStar‖ ^ 2 =
        ‖xSeq t - xStar‖ ^ 2 - 2 * γ * ⟪f' i0 (xSeq t), xSeq t - xStar⟫_ℝ +
          γ ^ 2 * ‖f' i0 (xSeq t)‖ ^ 2 := by
      have hdiff : xSeq (t + 1) - xStar = (xSeq t - xStar) - γ • f' i0 (xSeq t) := by
        change localSubgradIter (f' i0) γ (t + 1) - xStar = _; rw [localSubgradIter_succ]; abel
      rw [hdiff, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (xSeq t - xStar),
        norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]; ring
    have hgrad_sq : ‖f' i0 (xSeq t)‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hf'_bdd i0 (xSeq t)) 2
    have hmul : 2 * γ * (φ (xSeq t) - φ xStar) ≤ 2 * γ * ⟪f' i0 (xSeq t), xSeq t - xStar⟫_ℝ :=
      mul_le_mul_of_nonneg_left hconv (by positivity)
    nlinarith [sq_nonneg γ]
  have hsum_le : 2 * γ * ∑ t ∈ Finset.range T, (φ (xSeq t) - φ xStar) ≤
      R ^ 2 + (T : ℝ) * γ ^ 2 * M ^ 2 := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub',
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h0 : ‖xSeq 0 - xStar‖ ^ 2 ≤ R ^ 2 := by
      rw [show xSeq 0 = 0 from rfl]; exact pow_le_pow_left₀ (norm_nonneg _) hR_bd 2
    nlinarith [sq_nonneg ‖xSeq T - xStar‖]
  have hjensen : φ tr.output ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, φ (xSeq t) := by
    have hconv : ConvexOn ℝ Set.univ φ := by
      have := (hf_orc i0).convexOn_univ; rwa [hf_const i0] at this
    have hrew : tr.output = ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ • xSeq t := by
      change (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, localSubgradIter (f' i0) γ t = _
      rw [Finset.smul_sum]
    rw [hrew, Finset.mul_sum]
    refine (hconv.map_sum_le (fun _ _ ↦ by positivity) ?_ (fun _ _ ↦ Set.mem_univ _)).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul])
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
  have hdiv : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, φ (xSeq t) - φ xStar ≤
      R ^ 2 / (2 * γ * (T : ℝ)) + γ * M ^ 2 / 2 := by
    have hrew : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, φ (xSeq t) - φ xStar =
        (2 * γ * (T : ℝ))⁻¹ * (2 * γ * ∑ t ∈ Finset.range T, (φ (xSeq t) - φ xStar)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hγ_pos.ne', hT_pos.ne']
    rw [hrew]
    have h2 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (2 * γ * (T : ℝ))⁻¹)
    have hrhs : (2 * γ * (T : ℝ))⁻¹ * (R ^ 2 + (T : ℝ) * γ ^ 2 * M ^ 2) =
        R ^ 2 / (2 * γ * (T : ℝ)) + γ * M ^ 2 / 2 := by
      field_simp [hγ_pos.ne', hT_pos.ne']
    linarith
  have hrhs_eq : R ^ 2 / (2 * γ * (T : ℝ)) + γ * M ^ 2 / 2 = M * R / Real.sqrt (T : ℝ) := by
    dsimp [γ]
    have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    have hs_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
    field_simp [hR.ne', hM.ne', hT_pos.ne', hs_pos.ne']; nlinarith [hsq]
  rw [distAverage_const hn_pos φ hf_const, distAverage_const hn_pos φ hf_const]
  linarith

end LowerBoundErrata

end Papers.arxiv_2505_06053
