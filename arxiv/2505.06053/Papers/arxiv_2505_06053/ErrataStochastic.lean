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

public import Papers.arxiv_2505_06053.StochasticSafeEF
public import Papers.arxiv_2505_06053.ErrataProjEF21
public import PaperLib.Optimization.Compression.Unbiased

/-!
# Errata Counterexamples for Appendix F Stochastic `Safe-EF`

Formal counterexamples on genuine carriers (`ℝ`, `Bool`, `Fin T → Bool`, `MeasureTheory.Measure`,
`SafeEFState`) using `Optimization.fairCoinMeasure` for verified discrepancies in Appendix F
Theorem F.3 (`\label{th:theorem_stoch}`, `main.tex:1802–2091`), Corollary F.4 (`\label{cor:g5}`,
`main.tex:2094–2208`), and Lemma F.5 (`\label{lem:g6}`, `main.tex:2210–2225`) of
`arXiv:2505.06053v1`:

1. `erratum_theorem_stoch_t1_counterexample`: $T = 1$ binary counterexample where the literal
   $A_0$ (`main.tex:2000`) violates the claimed conditional MGF bound.
2. `erratum_cor_g5_indexing_and_telescoping`: exact counterexample for $T = 2, C_1 = 1$ showing
   $w_0 = 5/8 < 105/128 = w_{-1}$ (`main.tex:2123`) and zero denominator at $t = 0$
   (`main.tex:2166`).
3. `erratum_cor_g5_weight_drop_sign`: deterministic $T = 2$ trajectory where
   $f(x^t) - f(x^*) < 0$ on $x^t \in \mathcal{B}$ reverses step `(18) => (19)`
   (`main.tex:2181–2183`).
4. `erratum_cor_g5_and_lem_g6_without_batch_bound`: product-fair-coin counterexample refuting
   the literal $1 - \beta$ bound of `cor:g5` and `lem:g6` without the batch bound.

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Finset BigOperators MeasureTheory ProbabilityTheory Optimization
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2505_06053

/-! ### Appendix F Theorem F.3 (`th:theorem_stoch`), Corollary F.4, and Lemma F.5 Errata -/

section StochasticSafeEFErrata

/-- **Appendix F Theorem F.3 (`\label{th:theorem_stoch}`, `main.tex:1802–2091`) counterexample**:
On $\Omega = \mathrm{Bool}$ with fair-coin probability measure `Optimization.fairCoinMeasure`,
$T = n = \delta = M = N_{\mathrm{fv}} = 1$, $\sigma_{\mathrm{fv}} = 2$, $f_0(x, \omega) = |x|$,
$g_0(x, \omega) = |x| + (\text{if } \omega \text{ then } 2 \text{ else } -2)$, $x^0 = x_* = 0$,
$c = 1$, $\gamma = 10^{-6}$, $w_0 = 10^4$, all assumptions hold yet literal $A_0$ (`main.tex:2000`)
violates the MGF bound. -/
theorem erratum_theorem_stoch_t1_counterexample :
    let P : Measure Bool := Optimization.fairCoinMeasure
    let n : ℕ := 1; let δ : ℝ := 1; let M : ℝ := 1; let σfv : ℝ := 2; let Nfv : ℕ := 1
    let f0 : ℝ → Bool → ℝ := fun x _ ↦ |x|
    let g0 : ℝ → Bool → ℝ := fun x ω ↦ |x| + if ω then 2 else -2
    let f'0 : ℝ → Bool → ℝ := fun x _ ↦ absSubgradReal x; let g'0 : ℝ → Bool → ℝ := f'0
    let x0 : ℝ := 0; let xStar : ℝ := 0; let c : ℝ := 1; let γ : ℝ := 10 ^ (-6 : ℤ)
    let w0 : ℝ := 10 ^ 4; let gHat0 : Bool → ℝ := fun ω ↦ g0 x0 ω
    let x1 : Bool → ℝ := fun ω ↦ x0 - γ * (if c < gHat0 ω then g'0 x0 ω else f'0 x0 ω)
    let A0 : Bool → ℝ := fun ω ↦
      2 * γ * c * (if c < gHat0 ω then 1 else 0) +
        2 * γ * (|x0| - |xStar|) * (if gHat0 ω ≤ c then 1 else 0) - ‖x0 - xStar‖ ^ 2 +
        ‖x1 ω - xStar‖ ^ 2 - (12 * Real.sqrt (1 - δ) / δ) * γ ^ 2 * M ^ 2 - 2 * γ ^ 2 * M ^ 2
    IsProbabilityMeasure P ∧ (∀ x ω, |f'0 x ω| ≤ M ∧ |g'0 x ω| ≤ M) ∧
      (∀ ω, IsConvexSubgradOracle (fun x ↦ f0 x ω) (fun x ↦ f'0 x ω) ∧
        IsConvexSubgradOracle (fun x ↦ g0 x ω) (fun x ↦ g'0 x ω)) ∧
      (∀ x, (∫ ω, f0 x ω ∂P) = |x| ∧ (∫ ω, g0 x ω ∂P) = |x|) ∧
      (∀ x, (∫ ω, Real.exp ((g0 x ω - |x|) ^ 2 / (σfv ^ 2 / (Nfv : ℝ))) ∂P) ≤ Real.exp 1) ∧
      γ ^ 2 * w0 ≤ (n : ℝ) / (32 * M ^ 2) ∧
      Real.exp (48 * M ^ 2 * γ ^ 2 * w0 + 8 * σfv ^ 2 / ((n : ℝ) * (Nfv : ℝ)) * w0 ^ 2 * γ ^ 2) <
        ∫ ω : Bool, Real.exp (w0 * A0 ω - 48 * γ ^ 2 * w0 ^ 2 * M ^ 2 * ‖x0 - xStar‖ ^ 2) ∂P := by
  intro P n δ M σfv Nfv f0 g0 f'0 g'0 x0 xStar c γ w0 gHat0 x1 A0
  have hsg : ∀ x, (∫ ω, Real.exp ((g0 x ω - |x|) ^ 2 / (σfv ^ 2 / (Nfv : ℝ))) ∂P) ≤
      Real.exp 1 := fun x ↦ by
    rw [Optimization.integral_fairCoinMeasure]; simp only [smul_eq_mul]
    rw [show (g0 x true - |x|) ^ 2 / (σfv ^ 2 / (Nfv : ℝ)) = 1 by norm_num [g0, σfv, Nfv],
      show (g0 x false - |x|) ^ 2 / (σfv ^ 2 / (Nfv : ℝ)) = 1 by norm_num [g0, σfv, Nfv]]
    linarith
  have hA_true : A0 true = 2 * γ - γ ^ 2 := by
    have hgt : c < gHat0 true := by norm_num [gHat0, g0, x0, c]
    simp [A0, hgt, x1, g'0, f'0, absSubgradReal_apply, x0, xStar, δ, M, c]; ring
  have hA_false : A0 false = -γ ^ 2 := by
    have hngt : ¬ c < gHat0 false := not_lt.mpr (by norm_num [gHat0, g0, x0, c])
    simp [A0, hngt, x1, f'0, absSubgradReal_apply, x0, xStar, δ, M, c]; ring
  have hexp_t : (1.0201 : ℝ) < Real.exp (0.02 - 10 ^ (-8 : ℤ)) := by
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.02 - 10 ^ (-8 : ℤ)),
      exp_002_gt]
  have hexp_f : (0.9999 : ℝ) < Real.exp (-10 ^ (-8 : ℤ)) :=
    (by norm_num : (0.9999 : ℝ) < -10 ^ (-8 : ℤ) + 1).trans_le (Real.add_one_le_exp _)
  have hlhs_gt : (1.01 : ℝ) <
      ∫ ω : Bool, Real.exp (w0 * A0 ω - 48 * γ ^ 2 * w0 ^ 2 * M ^ 2 * ‖x0 - xStar‖ ^ 2) ∂P := by
    rw [Optimization.integral_fairCoinMeasure]; simp only [smul_eq_mul]
    rw [show w0 * A0 true - 48 * γ ^ 2 * w0 ^ 2 * M ^ 2 * ‖x0 - xStar‖ ^ 2 =
        0.02 - 10 ^ (-8 : ℤ) by rw [hA_true]; norm_num [w0, γ, M, x0, xStar],
      show w0 * A0 false - 48 * γ ^ 2 * w0 ^ 2 * M ^ 2 * ‖x0 - xStar‖ ^ 2 = -10 ^ (-8 : ℤ) by
        rw [hA_false]; norm_num [w0, γ, M, x0, xStar]]
    linarith
  refine ⟨inferInstance,
    fun x _ ↦ ⟨by rw [← Real.norm_eq_abs, norm_absSubgradReal],
      by rw [← Real.norm_eq_abs, norm_absSubgradReal]⟩,
    fun _ ↦ ⟨isConvexSubgradOracle_abs, isConvexSubgradOracle_abs_add_const _⟩,
    fun x ↦ ⟨by rw [Optimization.integral_fairCoinMeasure]; simp only [smul_eq_mul]; dsimp [f0]
                ring,
      by rw [Optimization.integral_fairCoinMeasure]; simp only [smul_eq_mul]; simp [g0]; ring⟩,
    hsg, by norm_num [γ, w0, n, M],
    ((Real.exp_le_exp.mpr (by norm_num [M, γ, w0, σfv, n, Nfv])).trans_lt exp_0033_lt).trans
      (by linarith)⟩

/-- **Appendix F Corollary F.4 (`\label{cor:g5}`, `main.tex:2123, 2156, 2166`) erratum**:
For $T = 2, C_1 = 1$ with backward recurrence $w_{T-1} = \frac{1}{2 C_1}$ and
$w_{t-1} = w_t + \frac{C_1}{T} w_t^2$: (1) $w_1 = 1/2, w_0 = 5/8, w_{-1} = 105/128$, so
$w_0 < w_{-1}$ and $-w_{-1} \|x^0 - x_*\|^2 < -w_0 \|x^0 - x_*\|^2$ for $x^0 \ne x_*$
(`main.tex:2123`), while $w_{-1} \le 1 / C_1$; (2) at $t = 0$, $\frac{C_1}{T} t = 0$
(`main.tex:2166`). -/
theorem erratum_cor_g5_indexing_and_telescoping :
    let T : ℕ := 2; let C1 : ℝ := 1; let w1 : ℝ := 1 / (2 * C1)
    let w0 : ℝ := w1 + (C1 / (T : ℝ)) * w1 ^ 2; let wNeg1 : ℝ := w0 + (C1 / (T : ℝ)) * w0 ^ 2
    w1 = 1 / 2 ∧ w0 = 5 / 8 ∧ wNeg1 = 105 / 128 ∧ w0 < wNeg1 ∧ wNeg1 ≤ 1 / C1 ∧
      (C1 / (T : ℝ)) * (0 : ℝ) = 0 ∧
      ∀ {E : Type*} [NormedAddCommGroup E] {x0 xStar : E}, x0 ≠ xStar →
        -wNeg1 * ‖x0 - xStar‖ ^ 2 < -w0 * ‖x0 - xStar‖ ^ 2 := by
  intro T C1 w1 w0 wNeg1
  have hw1 : w1 = 1 / 2 := by norm_num [w1, C1]
  have hw0 : w0 = 5 / 8 := by norm_num [w0, hw1, C1, T]
  have hwNeg1 : wNeg1 = 105 / 128 := by norm_num [wNeg1, hw0, C1, T]
  refine ⟨hw1, hw0, hwNeg1, by rw [hw0, hwNeg1]; norm_num, by rw [hwNeg1]; norm_num [C1],
    mul_zero _, fun {_} _ {_ _} hne ↦ ?_⟩
  rw [hw0, hwNeg1]; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]

/-- **Appendix F Corollary F.4 (`\label{cor:g5}`, `main.tex:2181–2183`) weight-drop sign erratum**:
On $E = \mathbb{R}$ ($n = R = M = \delta = 1, \mathcal{C}_0 = \mathcal{C}_1 = \mathrm{id}, T = 2,
\widetilde{\gamma} = 1 / \sqrt{48}, \gamma = 1 / \sqrt{96}, C_1 = 1, w_1 = 1/2, w_0 = 5/8,
f_0(x) = x, g_0(x) = -x, x^* = 0, x^0 = -1, c = 2$), $\mathcal{B} = \{0, 1\}$ yet
$f(x^t) - f(x^*) < 0$ reverses step `(18) => (19)` (`main.tex:2181–2183`). -/
theorem erratum_cor_g5_weight_drop_sign :
    let γtilde : ℝ := 1 / Real.sqrt 48; let γ : ℝ := γtilde / Real.sqrt 2
    let C1 : ℝ := 48 * γtilde ^ 2 * 1 ^ 2 / (1 : ℝ); let w1 : ℝ := 1 / (2 * C1)
    let w0 : ℝ := w1 + (C1 / 2) * w1 ^ 2; let c : ℝ := 2
    let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x; let g : Fin 1 → ℝ → ℝ := fun _ x ↦ -x
    let f' : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1; let g' : Fin 1 → ℝ → ℝ := fun _ _ ↦ -1
    let s := safeEFIter 1 γ c id (fun _ ↦ id) g f' g' (-1)
    InProblemClassRM 1 1 1 f g f' g' (-1) 0 ∧ C1 = 1 ∧ w1 = 1 / 2 ∧ w0 = 5 / 8 ∧
      safeEFFeasibleSteps 1 c g (fun t ↦ (s t).x) 2 = Finset.range 2 ∧
      2 * γ * w0 * (distAverage 1 f (s 0).x - distAverage 1 f 0) +
          2 * γ * w1 * (distAverage 1 f (s 1).x - distAverage 1 f 0) <
        (1 / C1) * (γ * (distAverage 1 f (s 0).x - distAverage 1 f 0) +
          γ * (distAverage 1 f (s 1).x - distAverage 1 f 0)) := by
  intro γtilde γ C1 w1 w0 c f g f' g' s
  have hC1 : C1 = 1 := by dsimp [C1, γtilde]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt : γ < 1 := by
    dsimp [γ, γtilde]; rw [div_div, div_lt_one (by positivity), ← Real.sqrt_mul (by norm_num),
      Real.lt_sqrt zero_le_one]; norm_num
  have hProb : InProblemClassRM 1 1 1 f g f' g' (-1) 0 := by
    refine ⟨fun _ x y ↦ by simp [f, f'], fun _ x y ↦ by simp [g, g'],
      fun _ _ ↦ by norm_num [f'], fun _ _ ↦ by norm_num [g'],
      by simp [feasibleSet_def, distAverage_apply, g], fun x hx ↦ ?_, by norm_num⟩
    simp only [mem_feasibleSet_iff, distAverage_apply, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul, f, g] at hx ⊢; linarith
  have hg0 : distAverage 1 g (-1) ≤ c := by simp [distAverage_apply, g, c]
  have hs1 : (s 1).x = -1 - γ := by simp [s, safeEFDir_of_le hg0, f']
  have hB : safeEFFeasibleSteps 1 c g (fun t ↦ (s t).x) 2 = Finset.range 2 := by
    ext t; simp only [mem_safeEFFeasibleSteps_iff, Finset.mem_range, and_iff_left_iff_imp]
    intro ht; interval_cases t; · exact hg0
    simp only [hs1, distAverage_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Nat.cast_one, inv_one, one_mul, g, c]; linarith
  have hw1 : w1 = 1 / 2 := by norm_num [w1, hC1]
  have hw0 : w0 = 5 / 8 := by norm_num [w0, hw1, hC1]
  refine ⟨hProb, hC1, hw1, hw0, hB, ?_⟩
  rw [show distAverage 1 f (s 0).x - distAverage 1 f 0 = -1 by simp [s, distAverage_apply, f],
    show distAverage 1 f (s 1).x - distAverage 1 f 0 = -1 - γ by simp [hs1, distAverage_apply, f],
    hC1, hw1, hw0]; nlinarith

/-- **Appendix F Corollary F.4 (`\label{cor:g5}`, `main.tex:2094–2104`) and Lemma F.5
(`\label{lem:g6}`, `main.tex:2210–2225`) counterexample without batch bound**:
On $\Omega = \mathrm{Fin}\ 289 \to \mathrm{Bool}$ with product fair-coin measure $P$,
$T = 289, n = \delta = M = N_{\mathrm{fv}} = \widetilde{\gamma} = 1, \mathcal{C}_1 = \mathrm{id},
\sigma_{\mathrm{fv}} = 24, \gamma = 1/17, C_1 = 48, \beta = 2/5, x^0 = x^* = 0, f_0 = g_0 = 0$,
zero subgradients, independent $\pm 24$ Rademacher `gStoch`, and $c = 1188/50$, all hypotheses
hold strictly yet the event holds with probability $\le 1/2 < 3/5 = 1 - \beta$ without
`main.tex:2352`. -/
theorem erratum_cor_g5_and_lem_g6_without_batch_bound :
    let T : ℕ := 289; let P : Measure (Fin T → Bool) := Measure.pi (fun _ ↦ fairCoinMeasure)
    let n : ℕ := 1; let δ : ℝ := 1; let Ci : Fin n → ℝ → ℝ := fun _ ↦ id
    let M : ℝ := 1; let σfv : ℝ := 24; let Nfv : ℕ := 1
    let γ : ℝ := 1 / 17; let C1 : ℝ := 48; let β : ℝ := 2 / 5; let x0 : ℝ := 0; let xStar : ℝ := 0
    let f : Fin n → ℝ → ℝ := fun _ _ ↦ 0; let g : Fin n → ℝ → ℝ := fun _ _ ↦ 0
    let f' : Fin n → ℝ → ℝ := fun _ _ ↦ 0; let g' : Fin n → ℝ → ℝ := fun _ _ ↦ 0
    let fStochGrad : ℕ → Fin n → _ → ℝ → ℝ := fun _ _ _ _ ↦ 0; let gStochGrad := fStochGrad
    let gStoch : ℕ → Fin n → (Fin T → Bool) → ℝ → ℝ :=
      fun t _ ω _ ↦ if h : t < T then (if ω ⟨t, h⟩ then (24 : ℝ) else -24) else 0
    let c : ℝ := 1188 / 50; let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun t ω ↦ (iter t ω).x)
    let RHS : ℝ := C1 * Real.log (1 / β) + ‖x0 - xStar‖ ^ 2 +
      γ ^ 2 * M ^ 2 * (50 + 12 * Real.sqrt (1 - δ) / δ) * (T : ℝ) +
      8 * σfv ^ 2 / (C1 * (n : ℝ) * (Nfv : ℝ)) * (T : ℝ) * γ ^ 2
    IsProbabilityMeasure P ∧ InProblemClassRM n 1 M f g f' g' x0 xStar ∧
      β ∈ Set.Ioo (0 : ℝ) 1 ∧ (T : ℝ) = 289 ∧ γ = 1 / Real.sqrt (T : ℝ) ∧
      C1 = 48 * 1 ^ 2 * M ^ 2 / (n : ℝ) ∧
      (∀ (t : Fin T) (x : ℝ), (∫ ω, gStoch t.1 0 ω x ∂P) = g 0 x ∧
        (∫ ω, Real.exp ((gStoch t.1 0 ω x - g 0 x) ^ 2 / (σfv ^ 2 / (Nfv : ℝ))) ∂P) ≤
          Real.exp 1) ∧
      RHS < ((T : ℝ) / 2) * γ * c ∧
      P.real {ω | (∑ _t ∈ stochSafeEFInfeasibleSteps c gHat T ω, γ * c) +
        (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
          γ * (distAverage n f (iter t ω).x - distAverage n f xStar)) ≤ RHS} < 1 - β := by
  intro T P n δ Ci M σfv Nfv γ C1 β x0 xStar f g f' g' fStochGrad gStochGrad gStoch c iter gHat RHS
  have hProb : InProblemClassRM n 1 M f g f' g' x0 xStar :=
    ⟨fun _ _ _ ↦ by simp [f, f'], fun _ _ _ ↦ by simp [g, g'], fun _ _ ↦ by norm_num [f', M],
      fun _ _ ↦ by norm_num [g', M], by simp [feasibleSet_def, distAverage_apply, g],
      fun _ _ ↦ by simp [distAverage_apply, f], by norm_num [x0, xStar]⟩
  have hγ_sqrt : γ = 1 / Real.sqrt (T : ℝ) := by
    rw [show Real.sqrt (T : ℝ) = 17 from
      (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by norm_num [T])]
  have hnoise : ∀ (t : Fin T) (x : ℝ), (∫ ω, gStoch t.1 0 ω x ∂P) = g 0 x ∧
      (∫ ω, Real.exp ((gStoch t.1 0 ω x - g 0 x) ^ 2 / (σfv ^ 2 / (Nfv : ℝ))) ∂P) ≤
        Real.exp 1 := fun t x ↦ by
    let φ : Bool → ℝ := fun b ↦ if b then 24 else -24
    have hmap_t : P.map (fun ω : Fin T → Bool ↦ ω t) = Optimization.fairCoinMeasure := by
      dsimp [P]; rw [Measure.pi_map_eval]; simp only [measure_univ, Finset.prod_const_one, one_smul]
    refine ⟨?_, ?_⟩
    · rw [show (fun ω : Fin T → Bool ↦ gStoch t.1 0 ω x) = fun ω ↦ φ (ω t) by
        ext ω; simp [gStoch, t.isLt, φ], (integral_map (measurable_pi_apply t).aemeasurable
          Integrable.of_finite.aestronglyMeasurable).symm, hmap_t]
      simp only [Optimization.integral_fairCoinMeasure, smul_eq_mul]
      dsimp [φ, g]; ring
    · have hsq : ∀ ω : Fin T → Bool,
          (gStoch t.1 0 ω x - g 0 x) ^ 2 / (σfv ^ 2 / (Nfv : ℝ)) = 1 := fun ω ↦ by
        simp only [gStoch, t.isLt, ↓reduceDIte, g, σfv, Nfv]; cases ω t <;> norm_num
      simp_rw [hsq]; simp [integral_const, probReal_univ]
  have hRHS_le : RHS ≤ 194 := by
    have hlog : Real.log (1 / β) ≤ 1 := (Real.log_le_log (by norm_num [β])
      (by norm_num [β]; exact exp_one_ge_five_halves)).trans_eq (Real.log_exp 1)
    dsimp [RHS]; norm_num [C1, x0, xStar, γ, M, δ, T, σfv, n, Nfv]; linarith
  refine ⟨inferInstance, hProb, ⟨by norm_num [β], by norm_num [β]⟩, by norm_num [T], hγ_sqrt,
    by norm_num [C1, M, n], hnoise, hRHS_le.trans_lt (by norm_num [T, γ, c]), ?_⟩
  let E_good : Set (Fin T → Bool) := {ω | (∑ _t ∈ stochSafeEFInfeasibleSteps c gHat T ω, γ * c) +
    (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
      γ * (distAverage n f (iter t ω).x - distAverage n f xStar)) ≤ RHS}
  change P.real E_good < 1 - β
  have hcard_N : ∀ ω : Fin T → Bool, #(stochSafeEFInfeasibleSteps c gHat T ω) =
      #(Finset.univ.filter (fun s : Fin T ↦ ω s = true)) := fun ω ↦ by
    rw [show stochSafeEFInfeasibleSteps c gHat T ω =
        (Finset.univ.filter (fun s : Fin T ↦ ω s = true)).image Fin.val by
      ext t; simp only [mem_stochSafeEFInfeasibleSteps_iff, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨ht, hgt⟩ ↦ ⟨⟨t, ht⟩, ?_, rfl⟩, fun ⟨s, hs, hst⟩ ↦ hst ▸ ⟨s.isLt, ?_⟩⟩
      · by_contra hf; simp only [gHat, stochSafeEFGHat_apply, n, Finset.univ_unique,
          Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul,
          gStoch, ht, ↓reduceDIte, Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte,
          c] at hgt; norm_num at hgt
      · simp [gHat, stochSafeEFGHat_apply, n, gStoch, s.isLt, hs, c]; norm_num,
      Finset.card_image_of_injective _ Fin.val_injective]
  have hnot_good : ∀ ω : Fin T → Bool,
      145 ≤ #(Finset.univ.filter (fun s : Fin T ↦ ω s = true)) → ω ∉ E_good := fun ω h145 hmem ↦ by
    have hsum : (#(Finset.univ.filter (fun s : Fin T ↦ ω s = true)) : ℝ) * (γ * c) ≤ RHS := by
      simpa [E_good, Finset.sum_const, nsmul_eq_mul, hcard_N ω, distAverage_apply, f] using hmem
    have h145' : (145 : ℝ) ≤ #(Finset.univ.filter (fun s : Fin T ↦ ω s = true)) := mod_cast h145
    have hge := mul_le_mul_of_nonneg_right h145' (by norm_num [γ, c] : 0 ≤ γ * c)
    linarith [hRHS_le, show (194 : ℝ) < 145 * (γ * c) by norm_num [γ, c]]
  let flip : (Fin T → Bool) → (Fin T → Bool) := fun ω s ↦ !ω s
  have hdisj : Disjoint E_good (flip ⁻¹' E_good) := by
    rw [Set.disjoint_left]; intro ω hω1 hω2
    set a := #(Finset.univ.filter (fun s : Fin T ↦ ω s = true))
    set b := #(Finset.univ.filter (fun s : Fin T ↦ flip ω s = true))
    have hpart : a + b = 289 := by
      rw [show b = #(Finset.univ.filter (fun s : Fin T ↦ ¬ (ω s = true))) from
        congrArg Finset.card (by ext s; simp [flip]),
        Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    exact (show 145 ≤ a ∨ 145 ≤ b by omega).elim (hnot_good ω · hω1) (hnot_good (flip ω) · hω2)
  have hnot_map : Optimization.fairCoinMeasure.map Bool.not = Optimization.fairCoinMeasure := by
    rw [Optimization.fairCoinMeasure_def, Measure.map_add _ _ Measurable.of_discrete,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable, Measure.map_dirac,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable, Measure.map_dirac,
      Bool.not_true, Bool.not_false, add_comm]
  have hflip_map : P.map flip = P := (Measure.pi_eq fun s hs ↦ by
    rw [Measure.map_apply Measurable.of_discrete (.univ_pi hs),
      show flip ⁻¹' Set.univ.pi s = Set.univ.pi (fun i ↦ Bool.not ⁻¹' s i) by ext ω; simp [flip],
      Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← Measure.map_apply Measurable.of_discrete (hs i), hnot_map]).symm
  have hPf : P.real (flip ⁻¹' E_good) = P.real E_good := by
    rw [measureReal_def, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      hflip_map, ← measureReal_def]
  have hunion : P.real E_good + P.real (flip ⁻¹' E_good) ≤ 1 :=
    (measureReal_union hdisj MeasurableSet.of_discrete).symm.trans_le
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  rw [hPf] at hunion; dsimp [β]; linarith

end StochasticSafeEFErrata

end Papers.arxiv_2505_06053
