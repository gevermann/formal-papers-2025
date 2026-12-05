module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem M. Ponomarenko, "Generalization of
   Jamet's test for convergence of number series and its new modifications", arXiv:2502.15753
   (v1), https://arxiv.org/abs/2502.15753. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15753.Section1LogSchlomilch

/-!
# Section 1: Generalized Jamet and Modification Tests (`arXiv:2502.15753`)

Formalizes the generalized Jamet tests (`Theorem 3`, `Theorem 3.1`, `Theorem 3.2`), the two
families of modification tests (`Theorem 4`–`4.2` and `Theorem 5`–`5.2`), `Remark 1`, classical
Raabe and Jamet specializations, and concrete non-vacuity checks.

All tests are proved under `IsPosSeq` hypotheses on the auxiliary sequences `f, g, φ, ζ`, strictly
generalizing the source statements by omitting unused monotonicity and unboundedness hypotheses
(while concrete witnesses below verify all literal regularity predicates as well). For the finite
limit hypotheses (`q`, `s`, `β`), positivity (`0 < q`, etc.) is required explicitly so the limit
of positive expressions is non-vacuous.

## Main declarations

* `Papers.arxiv_2502_15753.jametExpr`, `Papers.arxiv_2502_15753.modTestExpr`,
  `Papers.arxiv_2502_15753.modOneTestExpr`: Section 1 Jamet and modification test quantities.
* `Papers.arxiv_2502_15753.theorem3_converges`, `Papers.arxiv_2502_15753.theorem3_diverges`,
  `Papers.arxiv_2502_15753.theorem3_1_converges`,
  `Papers.arxiv_2502_15753.theorem3_1_diverges`,
  `Papers.arxiv_2502_15753.theorem3_2_diverges`: generalized Jamet tests (`q > 0`, `q = +∞`,
  `q = 0`).
* `Papers.arxiv_2502_15753.theorem4_converges`, `Papers.arxiv_2502_15753.theorem4_diverges`,
  `Papers.arxiv_2502_15753.theorem4_1_converges`,
  `Papers.arxiv_2502_15753.theorem4_1_diverges`,
  `Papers.arxiv_2502_15753.theorem4_2_diverges`: modification tests with exponent `1 / ζ n`.
* `Papers.arxiv_2502_15753.theorem5_converges`, `Papers.arxiv_2502_15753.theorem5_diverges`,
  `Papers.arxiv_2502_15753.theorem5_1_converges`,
  `Papers.arxiv_2502_15753.theorem5_1_diverges`,
  `Papers.arxiv_2502_15753.theorem5_2_diverges`: modification tests with `ζ ≡ 1`.
* `Papers.arxiv_2502_15753.remark1_theorem4_converges`,
  `Papers.arxiv_2502_15753.remark1_theorem4_diverges`,
  `Papers.arxiv_2502_15753.remark1_theorem4_1_converges`,
  `Papers.arxiv_2502_15753.remark1_theorem4_2_diverges`,
  `Papers.arxiv_2502_15753.remark1_theorem5_converges`,
  `Papers.arxiv_2502_15753.remark1_theorem5_diverges`,
  `Papers.arxiv_2502_15753.remark1_theorem5_1_converges`,
  `Papers.arxiv_2502_15753.remark1_theorem5_2_diverges`: asymptotic reformulations replacing
  `λ_{k+2}(n+1) - λ_{k+2}(n)` by `(∏_{i=0}^{k+1} λ_i(n))⁻¹`.
* `Papers.arxiv_2502_15753.raabe_converges_of_theorem5`,
  `Papers.arxiv_2502_15753.raabe_diverges_of_theorem5`,
  `Papers.arxiv_2502_15753.jamet_converges_of_theorem3`,
  `Papers.arxiv_2502_15753.jamet_diverges_of_theorem3`,
  `Papers.arxiv_2502_15753.jamet_const_g_gives_zero`: classical Raabe and Jamet corollaries
  together with concrete non-vacuity checks.

## Source correspondence

* `aaaa.tex` (`arXiv:2502.15753v1`, Section 1, lines 174–557,
  `\label{eq5}`–`\label{er12112}`, `Remark 1`).

## Formalization Notes

See `README.md#formalization-notes` for line 543 (`g(n) = 1` vs `g(n) = log n` in the
classical Jamet specialization of Theorem 3).
-/

public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2502_15753

/-! ### Test quantities $J_{k,n}$, $P_{k,n}$, and $\tilde{P}_{k,n}$ -/

/-- Generalized Jamet test quantity
`J_{k,n} = (1 - (a n * ∏_{i=0}^k λ_i(n)) ^ (1 / φ n)) * (f n / g n)`. -/
def jametExpr (a f g φ : ℕ → ℝ) (k n : ℕ) : ℝ :=
  (1 - (a n * iterLogProd k n) ^ (1 / φ n)) * (f n / g n)

/-- Definitional expansion of `jametExpr`. -/
theorem jametExpr_def (a f g φ : ℕ → ℝ) (k : ℕ) :
    jametExpr a f g φ k = fun n ↦
      (1 - (a n * iterLogProd k n) ^ (1 / φ n)) * (f n / g n) := by rfl

/-- Pointwise evaluation of `jametExpr`. -/
@[simp, grind =]
theorem jametExpr_apply (a f g φ : ℕ → ℝ) (k n : ℕ) :
    jametExpr a f g φ k n =
      (1 - (a n * iterLogProd k n) ^ (1 / φ n)) * (f n / g n) := by rfl

/-- Modification test quantity
`P_{k,n} = (1 - ((a(n+1) / a(n)) * ∏_{i=0}^k (λ_i(n+1) / λ_i(n))) ^ (1 / ζ n)) * (f n / g n)`. -/
def modTestExpr (a f g ζ : ℕ → ℝ) (k n : ℕ) : ℝ :=
  (1 - ((a (n + 1) / a n) * (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) ^ (1 / ζ n)) *
    (f n / g n)

/-- Definitional expansion of `modTestExpr`. -/
theorem modTestExpr_def (a f g ζ : ℕ → ℝ) (k : ℕ) :
    modTestExpr a f g ζ k = fun n ↦
      (1 - ((a (n + 1) / a n) * (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) ^ (1 / ζ n)) *
        (f n / g n) := by rfl

/-- Pointwise evaluation of `modTestExpr`. -/
@[simp, grind =]
theorem modTestExpr_apply (a f g ζ : ℕ → ℝ) (k n : ℕ) :
    modTestExpr a f g ζ k n =
      (1 - ((a (n + 1) / a n) * (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) ^ (1 / ζ n)) *
        (f n / g n) := by rfl

/-- Special modification test quantity for `ζ ≡ 1`:
`\tilde{P}_{k,n} = (1 - (a(n+1) / a(n)) * ∏_{i=0}^k (λ_i(n+1) / λ_i(n))) * (f n / g n)`. -/
def modOneTestExpr (a f g : ℕ → ℝ) (k n : ℕ) : ℝ :=
  (1 - (a (n + 1) / a n) * (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) * (f n / g n)

/-- Definitional expansion of `modOneTestExpr`. -/
theorem modOneTestExpr_def (a f g : ℕ → ℝ) (k : ℕ) :
    modOneTestExpr a f g k = fun n ↦
      (1 - (a (n + 1) / a n) * (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) *
        (f n / g n) := by rfl

/-- Pointwise evaluation of `modOneTestExpr`. -/
@[simp, grind =]
theorem modOneTestExpr_apply (a f g : ℕ → ℝ) (k n : ℕ) :
    modOneTestExpr a f g k n =
      (1 - (a (n + 1) / a n) * (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) *
        (f n / g n) := by rfl

/-- `modOneTestExpr` coincides with `modTestExpr` at constant exponent `ζ ≡ 1`. -/
theorem modOneTestExpr_eq_modTestExpr (a f g : ℕ → ℝ) (k n : ℕ) :
    modOneTestExpr a f g k n = modTestExpr a f g (fun _ ↦ 1) k n := by
  simp only [modOneTestExpr_apply, modTestExpr_apply, div_one, Real.rpow_one]

/-! ### Common Section 1 setup and reduction helpers -/

private lemma jamet_eventually_pos {a f g φ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hφ : IsPosSeq φ) (k : ℕ) :
    (∀ᶠ n : ℕ in atTop, 0 < a n * iterLogProd k n) ∧
      (∀ᶠ n : ℕ in atTop, 0 < φ n) ∧
      (∀ᶠ n : ℕ in atTop, 0 < g n / f n) ∧
      (∀ᶠ n : ℕ in atTop, 0 < Real.iteratedLog (k + 1) n) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1,
      hnat.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hn1 hnx
    exact mul_pos (isPosSeq_iff.mp ha n hn1)
      (iterLogProd_pos k ((Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx))
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    exact isPosSeq_iff.mp hφ n hn1
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    exact div_pos (isPosSeq_iff.mp hg n hn1) (isPosSeq_iff.mp hf n hn1)
  · filter_upwards [hnat.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnx
    exact Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx

private lemma jamet_ratio_eq (a f g φ : ℕ → ℝ) (k n : ℕ) :
    jametExpr a f g φ k n = (1 - (a n * iterLogProd k n) ^ (1 / φ n)) / (g n / f n) := by
  rw [jametExpr_apply, div_div_eq_mul_div, mul_div_assoc']

private lemma jamet_logTest_eq {a : ℕ → ℝ} {k n : ℕ} :
    Real.log (a n * iterLogProd k n)⁻¹ / Real.iteratedLog (k + 1) n = logTestExpr a k n := by
  rw [logTestExpr_apply, one_div]

private lemma mod_eventually_pos {a f g ζ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) (k : ℕ) :
    (∀ᶠ n : ℕ in atTop,
        0 < (a (n + 1) / a n) * (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) ∧
      (∀ᶠ n : ℕ in atTop, 0 < ζ n) ∧
      (∀ᶠ n : ℕ in atTop, 0 < g n / f n) ∧
      (∀ᶠ n : ℕ in atTop,
        0 < Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1,
      hnat.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hn1 hnx
    have hnx_k : Real.iteratedExp k 0 < (n : ℝ) :=
      (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx
    have hnx1_k : Real.iteratedExp k 0 < ((n + 1 : ℕ) : ℝ) :=
      hnx_k.trans (by exact_mod_cast Nat.lt_succ_self n)
    exact mul_pos (div_pos (isPosSeq_iff.mp ha (n + 1) (by omega)) (isPosSeq_iff.mp ha n hn1))
      (div_pos (iterLogProd_pos k hnx1_k) (iterLogProd_pos k hnx_k))
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    exact isPosSeq_iff.mp hζ n hn1
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    exact div_pos (isPosSeq_iff.mp hg n hn1) (isPosSeq_iff.mp hf n hn1)
  · filter_upwards [hnat.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnx
    have hnx1 : Real.iteratedExp (k + 1) 0 < ((n + 1 : ℕ) : ℝ) :=
      hnx.trans (by exact_mod_cast Nat.lt_succ_self n)
    exact sub_pos.mpr
      (Real.strictMonoOn_iteratedLog (k + 1) hnx hnx1 (by exact_mod_cast Nat.lt_succ_self n))

private lemma mod_ratio_eq (a f g ζ : ℕ → ℝ) (k n : ℕ) :
    modTestExpr a f g ζ k n =
      (1 - ((a (n + 1) / a n) * (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) ^ (1 / ζ n)) /
        (g n / f n) := by
  rw [modTestExpr_apply, div_div_eq_mul_div, mul_div_assoc']

private lemma mod_schlomilch_eq (a : ℕ → ℝ) (k n : ℕ) :
    Real.log ((a (n + 1) / a n) * (iterLogProd k (n + 1 : ℕ) / iterLogProd k n))⁻¹ /
        (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n) =
      schlomilchTestExpr a k n := by
  rw [schlomilchTestExpr_apply, schlomilchLogRatio_apply, mul_inv, inv_div, inv_div]

private lemma tendsto_mul_div_eq_of_div {f g h d : ℕ → ℝ} :
    (fun n ↦ h n * (g n / f n) / d n) = fun n ↦ h n * g n / (f n * d n) := by
  ext n
  ring

/-! ### Theorems 3, 3.1, and 3.2 (Generalized Jamet tests) -/

/-- Eventual form of Theorem 3(1) (`q > 0`), generalized to positive `f, g, φ`. -/
theorem theorem3_converges_eventually {a f g φ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hφ : IsPosSeq φ) {k : ℕ} {q p : ℝ} (hq : 0 < q) (hpq : 1 / q < p)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog (k + 1) n)) atTop (𝓝 q))
    (hJ : ∀ᶠ n : ℕ in atTop, p ≤ jametExpr a f g φ k n) : Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := jamet_eventually_pos ha hf hg hφ k
  have hlim' :
      Tendsto (fun n : ℕ ↦ φ n * (g n / f n) / Real.iteratedLog (k + 1) n) atTop (𝓝 q) := by
    simpa only [tendsto_mul_div_eq_of_div] using hlim
  have hJ' : ∀ᶠ n : ℕ in atTop, p ≤ (1 - (a n * iterLogProd k n) ^ (1 / φ n)) / (g n / f n) := by
    filter_upwards [hJ] with n hn
    rwa [← jamet_ratio_eq]
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_one_add_le_log_inv_div_of_limit hq hpq hX hZ hr hD hrat hlim' hJ'
  refine theorem1_converges_eventually ha (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← jamet_logTest_eq]

/-- **Theorem 3(1) (Generalized Jamet's test, convergence)**: generalized to positive `f, g, φ`
and `0 < q`. -/
theorem theorem3_converges {a f g φ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f) (hg : IsPosSeq g)
    (hφ : IsPosSeq φ) {k N : ℕ} {q p : ℝ} (hq : 0 < q) (hpq : 1 / q < p)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog (k + 1) n)) atTop (𝓝 q))
    (hJ : ∀ n : ℕ, N < n → p ≤ jametExpr a f g φ k n) : Summable a :=
  theorem3_converges_eventually ha hf hg hφ hq hpq hrat hlim
    (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hJ n hn⟩)

/-- Eventual form of Theorem 3(2) (`q > 0`), generalized to positive `f, g, φ`. -/
theorem theorem3_diverges_eventually {a f g φ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hφ : IsPosSeq φ) {k : ℕ} {q p : ℝ} (hq : 0 < q) (hpq : p < 1 / q)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog (k + 1) n)) atTop (𝓝 q))
    (hJ : ∀ᶠ n : ℕ in atTop, jametExpr a f g φ k n ≤ p) : ¬ Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := jamet_eventually_pos ha hf hg hφ k
  have hlim' :
      Tendsto (fun n : ℕ ↦ φ n * (g n / f n) / Real.iteratedLog (k + 1) n) atTop (𝓝 q) := by
    simpa only [tendsto_mul_div_eq_of_div] using hlim
  have hpq' : p * q < 1 := (lt_div_iff₀ hq).mp hpq
  have hJ' : ∀ᶠ n : ℕ in atTop, (1 - (a n * iterLogProd k n) ^ (1 / φ n)) / (g n / f n) ≤ p := by
    filter_upwards [hJ] with n hn
    rwa [← jamet_ratio_eq]
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_log_inv_div_le_one_sub_of_limit hpq' hX hZ hr hD hrat hlim' hJ'
  refine theorem1_diverges_eventually ha (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← jamet_logTest_eq]

/-- **Theorem 3(2) (Generalized Jamet's test, divergence)**: generalized to positive `f, g, φ`
and `0 < q`. -/
theorem theorem3_diverges {a f g φ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f) (hg : IsPosSeq g)
    (hφ : IsPosSeq φ) {k N : ℕ} {q p : ℝ} (hq : 0 < q) (hpq : p < 1 / q)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog (k + 1) n)) atTop (𝓝 q))
    (hJ : ∀ n : ℕ, N < n → jametExpr a f g φ k n ≤ p) : ¬ Summable a :=
  theorem3_diverges_eventually ha hf hg hφ hq hpq hrat hlim
    (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hJ n hn⟩)

/-- **Theorem 3.1(1) (Generalized Jamet's test, `q = +∞`, convergence)**: generalized to positive
`f, g, φ`. -/
theorem theorem3_1_converges {a f g φ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hφ : IsPosSeq φ) {k N : ℕ} {p : ℝ} (hp : 0 < p)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog (k + 1) n)) atTop atTop)
    (hJ : ∀ n : ℕ, N < n → p ≤ jametExpr a f g φ k n) : Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := jamet_eventually_pos ha hf hg hφ k
  have hlim' :
      Tendsto (fun n : ℕ ↦ φ n * (g n / f n) / Real.iteratedLog (k + 1) n) atTop atTop := by
    simpa only [tendsto_mul_div_eq_of_div] using hlim
  have hJ' : ∀ᶠ n : ℕ in atTop, p ≤ (1 - (a n * iterLogProd k n) ^ (1 / φ n)) / (g n / f n) := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← jamet_ratio_eq]
    exact hJ n hn
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_one_add_le_log_inv_div_of_atTop hp hX hZ hr hD hrat hlim' hJ'
  refine theorem1_converges_eventually ha (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← jamet_logTest_eq]

/-- **Theorem 3.1(2) (Generalized Jamet's test, `q = +∞`, divergence)**: holds without limit
assumptions whenever `jametExpr a f g φ k n ≤ 0` eventually (generalizing `< 0`). -/
theorem theorem3_1_diverges {a f g φ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hφ : IsPosSeq φ) {k N : ℕ}
    (hJ : ∀ n : ℕ, N < n → jametExpr a f g φ k n ≤ 0) : ¬ Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := jamet_eventually_pos ha hf hg hφ k
  have hJ' : ∀ᶠ n : ℕ in atTop, (1 - (a n * iterLogProd k n) ^ (1 / φ n)) / (g n / f n) ≤ 0 := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← jamet_ratio_eq]
    exact hJ n hn
  obtain ⟨δ, hδ, hlog⟩ := eventually_log_inv_div_le_one_sub_of_lt_zero hX hZ hr hD hJ'
  refine theorem1_diverges_eventually ha (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← jamet_logTest_eq]

/-- **Theorem 3.2 (Generalized Jamet's test, `q = 0`, divergence)**: generalized to positive
`f, g, φ`. -/
theorem theorem3_2_diverges {a f g φ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hφ : IsPosSeq φ) {k N : ℕ} {p : ℝ}
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog (k + 1) n)) atTop (𝓝 0))
    (hJ : ∀ n : ℕ, N < n → jametExpr a f g φ k n ≤ p) : ¬ Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := jamet_eventually_pos ha hf hg hφ k
  have hlim' :
      Tendsto (fun n : ℕ ↦ φ n * (g n / f n) / Real.iteratedLog (k + 1) n) atTop (𝓝 0) := by
    simpa only [tendsto_mul_div_eq_of_div] using hlim
  have hJ' : ∀ᶠ n : ℕ in atTop, (1 - (a n * iterLogProd k n) ^ (1 / φ n)) / (g n / f n) ≤ p := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← jamet_ratio_eq]
    exact hJ n hn
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_log_inv_div_le_one_sub_of_limit (by norm_num : p * 0 < 1) hX hZ hr hD hrat hlim' hJ'
  refine theorem1_diverges_eventually ha (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← jamet_logTest_eq]

/-! ### Theorems 4, 4.1, and 4.2 (Modification tests with exponent `1 / ζ`) -/

/-- Eventual form of Theorem 4(1) (`s > 0`), generalized to positive `f, g, ζ`. -/
theorem theorem4_converges_eventually {a f g ζ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) {k : ℕ} {s r : ℝ} (hs : 0 < s) (hrs : 1 / s < r)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n))) atTop (𝓝 s))
    (hP : ∀ᶠ n : ℕ in atTop, r ≤ modTestExpr a f g ζ k n) : Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := mod_eventually_pos ha hf hg hζ k
  have hlim' : Tendsto (fun n : ℕ ↦ ζ n * (g n / f n) /
      (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)) atTop (𝓝 s) := by
    simpa only [tendsto_mul_div_eq_of_div] using hlim
  have hP' : ∀ᶠ n : ℕ in atTop, r ≤ (1 - ((a (n + 1) / a n) *
      (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) ^ (1 / ζ n)) / (g n / f n) := by
    filter_upwards [hP] with n hn
    rwa [← mod_ratio_eq]
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_one_add_le_log_inv_div_of_limit hs hrs hX hZ hr hD hrat hlim' hP'
  refine theorem2_converges_eventually ha (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← mod_schlomilch_eq]

/-- **Theorem 4(1) (Modification test, convergence)**: generalized to positive `f, g, ζ` and
`0 < s`. -/
theorem theorem4_converges {a f g ζ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f) (hg : IsPosSeq g)
    (hζ : IsPosSeq ζ) {k N : ℕ} {s r : ℝ} (hs : 0 < s) (hrs : 1 / s < r)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n))) atTop (𝓝 s))
    (hP : ∀ n : ℕ, N < n → r ≤ modTestExpr a f g ζ k n) : Summable a :=
  theorem4_converges_eventually ha hf hg hζ hs hrs hrat hlim
    (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hP n hn⟩)

/-- Eventual form of Theorem 4(2) (`s > 0`), generalized to positive `f, g, ζ`. -/
theorem theorem4_diverges_eventually {a f g ζ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) {k : ℕ} {s r : ℝ} (hs : 0 < s) (hrs : r < 1 / s)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n))) atTop (𝓝 s))
    (hP : ∀ᶠ n : ℕ in atTop, modTestExpr a f g ζ k n ≤ r) : ¬ Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := mod_eventually_pos ha hf hg hζ k
  have hlim' : Tendsto (fun n : ℕ ↦ ζ n * (g n / f n) /
      (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)) atTop (𝓝 s) := by
    simpa only [tendsto_mul_div_eq_of_div] using hlim
  have hrs' : r * s < 1 := (lt_div_iff₀ hs).mp hrs
  have hP' : ∀ᶠ n : ℕ in atTop, (1 - ((a (n + 1) / a n) *
      (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) ^ (1 / ζ n)) / (g n / f n) ≤ r := by
    filter_upwards [hP] with n hn
    rwa [← mod_ratio_eq]
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_log_inv_div_le_one_sub_of_limit hrs' hX hZ hr hD hrat hlim' hP'
  refine theorem2_diverges_eventually ha (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← mod_schlomilch_eq]

/-- **Theorem 4(2) (Modification test, divergence)**: generalized to positive `f, g, ζ` and
`0 < s`. -/
theorem theorem4_diverges {a f g ζ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f) (hg : IsPosSeq g)
    (hζ : IsPosSeq ζ) {k N : ℕ} {s r : ℝ} (hs : 0 < s) (hrs : r < 1 / s)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n))) atTop (𝓝 s))
    (hP : ∀ n : ℕ, N < n → modTestExpr a f g ζ k n ≤ r) : ¬ Summable a :=
  theorem4_diverges_eventually ha hf hg hζ hs hrs hrat hlim
    (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hP n hn⟩)

/-- **Theorem 4.1(1) (Modification test, `s = +∞`, convergence)**: generalized to positive
`f, g, ζ`. -/
theorem theorem4_1_converges {a f g ζ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) {k N : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n))) atTop atTop)
    (hP : ∀ n : ℕ, N < n → r ≤ modTestExpr a f g ζ k n) : Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := mod_eventually_pos ha hf hg hζ k
  have hlim' : Tendsto (fun n : ℕ ↦ ζ n * (g n / f n) /
      (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)) atTop atTop := by
    simpa only [tendsto_mul_div_eq_of_div] using hlim
  have hP' : ∀ᶠ n : ℕ in atTop, r ≤ (1 - ((a (n + 1) / a n) *
      (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) ^ (1 / ζ n)) / (g n / f n) := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← mod_ratio_eq]
    exact hP n hn
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_one_add_le_log_inv_div_of_atTop hr0 hX hZ hr hD hrat hlim' hP'
  refine theorem2_converges_eventually ha (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← mod_schlomilch_eq]

/-- **Theorem 4.1(2) (Modification test, `s = +∞`, divergence)**: holds without limit assumptions
whenever `modTestExpr a f g ζ k n ≤ 0` eventually (generalizing `< 0`). -/
theorem theorem4_1_diverges {a f g ζ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) {k N : ℕ}
    (hP : ∀ n : ℕ, N < n → modTestExpr a f g ζ k n ≤ 0) : ¬ Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := mod_eventually_pos ha hf hg hζ k
  have hP' : ∀ᶠ n : ℕ in atTop, (1 - ((a (n + 1) / a n) *
      (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) ^ (1 / ζ n)) / (g n / f n) ≤ 0 := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← mod_ratio_eq]
    exact hP n hn
  obtain ⟨δ, hδ, hlog⟩ := eventually_log_inv_div_le_one_sub_of_lt_zero hX hZ hr hD hP'
  refine theorem2_diverges_eventually ha (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← mod_schlomilch_eq]

/-- **Theorem 4.2 (Modification test, `s = 0`, divergence)**: generalized to positive `f, g, ζ` and
non-strict `≤ r` (generalizing `< r` in the source). -/
theorem theorem4_2_diverges {a f g ζ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) {k N : ℕ} {r : ℝ}
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n))) atTop (𝓝 0))
    (hP : ∀ n : ℕ, N < n → modTestExpr a f g ζ k n ≤ r) : ¬ Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := mod_eventually_pos ha hf hg hζ k
  have hlim' : Tendsto (fun n : ℕ ↦ ζ n * (g n / f n) /
      (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)) atTop (𝓝 0) := by
    simpa only [tendsto_mul_div_eq_of_div] using hlim
  have hP' : ∀ᶠ n : ℕ in atTop, (1 - ((a (n + 1) / a n) *
      (iterLogProd k (n + 1 : ℕ) / iterLogProd k n)) ^ (1 / ζ n)) / (g n / f n) ≤ r := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← mod_ratio_eq]
    exact hP n hn
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_log_inv_div_le_one_sub_of_limit (by norm_num : r * 0 < 1) hX hZ hr hD hrat hlim' hP'
  refine theorem2_diverges_eventually ha (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← mod_schlomilch_eq]

/-! ### Theorems 5, 5.1, and 5.2 (Modification tests with `ζ ≡ 1`) -/

private lemma isPosSeq_const_one : IsPosSeq (fun _ : ℕ ↦ (1 : ℝ)) :=
  isPosSeq_iff.mpr fun _ _ ↦ one_pos

/-- **Theorem 5(1) (Modification test with `ζ ≡ 1`, convergence)**: generalized to positive `f, g`
and `0 < β`. -/
theorem theorem5_converges {a f g : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f) (hg : IsPosSeq g)
    {k N : ℕ} {β α : ℝ} (hβ : 0 < β) (hαβ : 1 / β < α)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n))) atTop (𝓝 β))
    (hP : ∀ n : ℕ, N < n → α ≤ modOneTestExpr a f g k n) : Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)))
      atTop (𝓝 β) := by
    simpa only [one_mul] using hlim
  refine theorem4_converges ha hf hg isPosSeq_const_one (k := k) (N := N) hβ hαβ hrat hlim'
    fun n hn ↦ ?_
  simpa only [← modOneTestExpr_eq_modTestExpr] using hP n hn

/-- **Theorem 5(2) (Modification test with `ζ ≡ 1`, divergence)**: generalized to positive `f, g`
and `0 < β`. -/
theorem theorem5_diverges {a f g : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f) (hg : IsPosSeq g)
    {k N : ℕ} {β α : ℝ} (hβ : 0 < β) (hαβ : α < 1 / β)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n))) atTop (𝓝 β))
    (hP : ∀ n : ℕ, N < n → modOneTestExpr a f g k n ≤ α) : ¬ Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)))
      atTop (𝓝 β) := by
    simpa only [one_mul] using hlim
  refine theorem4_diverges ha hf hg isPosSeq_const_one (k := k) (N := N) hβ hαβ hrat hlim'
    fun n hn ↦ ?_
  simpa only [← modOneTestExpr_eq_modTestExpr] using hP n hn

/-- **Theorem 5.1(1) (Modification test with `ζ ≡ 1`, `β = +∞`, convergence)**: generalized to
positive `f, g`. -/
theorem theorem5_1_converges {a f g : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f) (hg : IsPosSeq g)
    {k N : ℕ} {α : ℝ} (hα : 0 < α) (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n))) atTop atTop)
    (hP : ∀ n : ℕ, N < n → α ≤ modOneTestExpr a f g k n) : Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)))
      atTop atTop := by
    simpa only [one_mul] using hlim
  refine theorem4_1_converges ha hf hg isPosSeq_const_one (k := k) (N := N) hα hrat hlim'
    fun n hn ↦ ?_
  simpa only [← modOneTestExpr_eq_modTestExpr] using hP n hn

/-- **Theorem 5.1(2) (Modification test with `ζ ≡ 1`, `β = +∞`, divergence)**: holds without limit
assumptions whenever `modOneTestExpr a f g k n ≤ 0` eventually (generalizing `< 0`). -/
theorem theorem5_1_diverges {a f g : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f) (hg : IsPosSeq g)
    {k N : ℕ} (hP : ∀ n : ℕ, N < n → modOneTestExpr a f g k n ≤ 0) : ¬ Summable a := by
  refine theorem4_1_diverges ha hf hg isPosSeq_const_one (k := k) (N := N) fun n hn ↦ ?_
  simpa only [← modOneTestExpr_eq_modTestExpr] using hP n hn

/-- **Theorem 5.2 (Modification test with `ζ ≡ 1`, `β = 0`, divergence)**: generalized to positive
`f, g` and non-strict `≤ α` (generalizing `< α` in the source). -/
theorem theorem5_2_diverges {a f g : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f) (hg : IsPosSeq g)
    {k N : ℕ} {α : ℝ} (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n))) atTop (𝓝 0))
    (hP : ∀ n : ℕ, N < n → modOneTestExpr a f g k n ≤ α) : ¬ Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)))
      atTop (𝓝 0) := by
    simpa only [one_mul] using hlim
  refine theorem4_2_diverges ha hf hg isPosSeq_const_one (k := k) (N := N) (r := α) hrat hlim'
    fun n hn ↦ ?_
  simpa only [← modOneTestExpr_eq_modTestExpr] using hP n hn

/-! ### Remark 1 (Asymptotic equivalence replacement) -/

private lemma tendsto_div_diff_of_tendsto_mul_iterLogProd {u : ℕ → ℝ} {k : ℕ} {l : Filter ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ u n * iterLogProd (k + 1) n) atTop l)
    (hl : Tendsto (fun x : ℝ × ℝ ↦ x.1 / x.2) (l ×ˢ 𝓝 (1 : ℝ)) l) :
    Tendsto (fun n : ℕ ↦
      u n / (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)) atTop l := by
  let r : ℕ → ℝ := fun n ↦
    (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n) * iterLogProd (k + 1) n
  have hr : Tendsto r atTop (𝓝 1) := tendsto_iteratedLog_sub_mul_iterLogProd_id k
  have hdiv : Tendsto (fun n ↦ (u n * iterLogProd (k + 1) n) / r n) atTop l := by
    simpa only [Function.comp_def] using hl.comp (hlim.prodMk hr)
  refine hdiv.congr' ?_
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnx
  have hprod_ne : iterLogProd (k + 1) n ≠ 0 := (iterLogProd_pos (k + 1) hnx).ne'
  simp only [r]
  field_simp [hprod_ne]

private lemma tendsto_div_diff_nhds {f g ζ : ℕ → ℝ} {k : ℕ} {s : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n / f n * iterLogProd (k + 1) n) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)))
      atTop (𝓝 s) := by
  have heq : (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n))) =
      fun n ↦ (ζ n * g n / f n) /
        (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n) := by
    ext n
    rw [div_div]
  rw [heq]
  refine tendsto_div_diff_of_tendsto_mul_iterLogProd hlim ?_
  have h : Tendsto (fun x : ℝ × ℝ ↦ x.1 / x.2) (𝓝 s ×ˢ 𝓝 (1 : ℝ)) (𝓝 (s / 1)) :=
    tendsto_fst.div tendsto_snd one_ne_zero
  simpa only [div_one] using h

private lemma tendsto_div_diff_atTop {f g ζ : ℕ → ℝ} {k : ℕ}
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n / f n * iterLogProd (k + 1) n) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)))
      atTop atTop := by
  have heq : (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n))) =
      fun n ↦ (ζ n * g n / f n) /
        (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n) := by
    ext n
    rw [div_div]
  rw [heq]
  refine tendsto_div_diff_of_tendsto_mul_iterLogProd hlim ?_
  have hinv : Tendsto (fun x : ℝ × ℝ ↦ x.2⁻¹) (atTop ×ˢ 𝓝 (1 : ℝ)) (𝓝 1) := by
    simpa only [inv_one] using
      (tendsto_snd (f := atTop) (g := 𝓝 (1 : ℝ))).inv₀ one_ne_zero
  have h1 : Tendsto (fun x : ℝ × ℝ ↦ x.1 * x.2⁻¹) (atTop ×ˢ 𝓝 (1 : ℝ)) atTop :=
    Filter.Tendsto.atTop_mul_pos one_pos tendsto_fst hinv
  simpa only [div_eq_mul_inv] using h1

/-- **Remark 1(1), convergence**: Theorem 4(1) with `(λ_{k+2}(n+1) - λ_{k+2}(n))⁻¹` replaced by
`∏_{i=0}^{k+1} λ_i(n)`. -/
theorem remark1_theorem4_converges {a f g ζ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) {k N : ℕ} {s r : ℝ} (hs : 0 < s) (hrs : 1 / s < r)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n / f n * iterLogProd (k + 1) n) atTop (𝓝 s))
    (hP : ∀ n : ℕ, N < n → r ≤ modTestExpr a f g ζ k n) : Summable a :=
  theorem4_converges ha hf hg hζ hs hrs hrat (tendsto_div_diff_nhds hlim) hP

/-- **Remark 1(1), divergence**: Theorem 4(2) with `(λ_{k+2}(n+1) - λ_{k+2}(n))⁻¹` replaced by
`∏_{i=0}^{k+1} λ_i(n)`. -/
theorem remark1_theorem4_diverges {a f g ζ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) {k N : ℕ} {s r : ℝ} (hs : 0 < s) (hrs : r < 1 / s)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n / f n * iterLogProd (k + 1) n) atTop (𝓝 s))
    (hP : ∀ n : ℕ, N < n → modTestExpr a f g ζ k n ≤ r) : ¬ Summable a :=
  theorem4_diverges ha hf hg hζ hs hrs hrat (tendsto_div_diff_nhds hlim) hP

/-- **Remark 1(2), convergence**: Theorem 4.1(1) with `(λ_{k+2}(n+1) - λ_{k+2}(n))⁻¹` replaced by
`∏_{i=0}^{k+1} λ_i(n)`. -/
theorem remark1_theorem4_1_converges {a f g ζ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) {k N : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n / f n * iterLogProd (k + 1) n) atTop atTop)
    (hP : ∀ n : ℕ, N < n → r ≤ modTestExpr a f g ζ k n) : Summable a :=
  theorem4_1_converges ha hf hg hζ hr0 hrat (tendsto_div_diff_atTop hlim) hP

/-- **Remark 1(3), divergence**: Theorem 4.2 with `(λ_{k+2}(n+1) - λ_{k+2}(n))⁻¹` replaced by
`∏_{i=0}^{k+1} λ_i(n)`. -/
theorem remark1_theorem4_2_diverges {a f g ζ : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) {k N : ℕ} {r : ℝ}
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n / f n * iterLogProd (k + 1) n) atTop (𝓝 0))
    (hP : ∀ n : ℕ, N < n → modTestExpr a f g ζ k n ≤ r) : ¬ Summable a :=
  theorem4_2_diverges ha hf hg hζ hrat (tendsto_div_diff_nhds hlim) hP

/-- **Remark 1(4), convergence**: Theorem 5(1) with `(λ_{k+2}(n+1) - λ_{k+2}(n))⁻¹` replaced by
`∏_{i=0}^{k+1} λ_i(n)`. -/
theorem remark1_theorem5_converges {a f g : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) {k N : ℕ} {β α : ℝ} (hβ : 0 < β) (hαβ : 1 / β < α)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ g n / f n * iterLogProd (k + 1) n) atTop (𝓝 β))
    (hP : ∀ n : ℕ, N < n → α ≤ modOneTestExpr a f g k n) : Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) * g n / f n * iterLogProd (k + 1) n) atTop (𝓝 β) := by
    simpa only [one_mul] using hlim
  have hdiff : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)))
      atTop (𝓝 β) := by
    simpa only [one_mul] using tendsto_div_diff_nhds hlim'
  exact theorem5_converges ha hf hg hβ hαβ hrat hdiff hP

/-- **Remark 1(4), divergence**: Theorem 5(2) with `(λ_{k+2}(n+1) - λ_{k+2}(n))⁻¹` replaced by
`∏_{i=0}^{k+1} λ_i(n)`. -/
theorem remark1_theorem5_diverges {a f g : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) {k N : ℕ} {β α : ℝ} (hβ : 0 < β) (hαβ : α < 1 / β)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ g n / f n * iterLogProd (k + 1) n) atTop (𝓝 β))
    (hP : ∀ n : ℕ, N < n → modOneTestExpr a f g k n ≤ α) : ¬ Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) * g n / f n * iterLogProd (k + 1) n) atTop (𝓝 β) := by
    simpa only [one_mul] using hlim
  have hdiff : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)))
      atTop (𝓝 β) := by
    simpa only [one_mul] using tendsto_div_diff_nhds hlim'
  exact theorem5_diverges ha hf hg hβ hαβ hrat hdiff hP

/-- **Remark 1(5), convergence**: Theorem 5.1(1) with `(λ_{k+2}(n+1) - λ_{k+2}(n))⁻¹` replaced by
`∏_{i=0}^{k+1} λ_i(n)`. -/
theorem remark1_theorem5_1_converges {a f g : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) {k N : ℕ} {α : ℝ} (hα : 0 < α)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ g n / f n * iterLogProd (k + 1) n) atTop atTop)
    (hP : ∀ n : ℕ, N < n → α ≤ modOneTestExpr a f g k n) : Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) * g n / f n * iterLogProd (k + 1) n) atTop atTop := by
    simpa only [one_mul] using hlim
  have hdiff : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)))
      atTop atTop := by
    simpa only [one_mul] using tendsto_div_diff_atTop hlim'
  exact theorem5_1_converges ha hf hg hα hrat hdiff hP

/-- **Remark 1(6), divergence**: Theorem 5.2 with `(λ_{k+2}(n+1) - λ_{k+2}(n))⁻¹` replaced by
`∏_{i=0}^{k+1} λ_i(n)`. -/
theorem remark1_theorem5_2_diverges {a f g : ℕ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) {k N : ℕ} {α : ℝ}
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ g n / f n * iterLogProd (k + 1) n) atTop (𝓝 0))
    (hP : ∀ n : ℕ, N < n → modOneTestExpr a f g k n ≤ α) : ¬ Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) * g n / f n * iterLogProd (k + 1) n) atTop (𝓝 0) := by
    simpa only [one_mul] using hlim
  have hdiff : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)))
      atTop (𝓝 0) := by
    simpa only [one_mul] using tendsto_div_diff_nhds hlim'
  exact theorem5_2_diverges ha hf hg hrat hdiff hP

/-! ### Classical Raabe and Jamet specializations and non-vacuity witnesses -/

private lemma isPosSeq_natCast : IsPosSeq (fun n : ℕ ↦ (n : ℝ)) :=
  isPosSeq_iff.mpr fun n hn ↦ by exact_mod_cast (by omega : 0 < n)

private lemma tendsto_inv_natCast_nhds_zero :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_div_natCast_nhds_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg hn_ge1) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc
        Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
        _ = Real.log (Real.sqrt (n : ℝ)) + Real.log (Real.sqrt (n : ℝ)) :=
            Real.log_mul hsq_pos.ne' hsq_pos.ne'
        _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by ring
    have h2 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hsq_pos]
    have h3 : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
    have h4 : Real.log (n : ℝ) / (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right h3 hn_pos.le
    refine h4.trans_eq ?_
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc
      2 * Real.sqrt (n : ℝ) / (n : ℝ)
        = 2 * Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
      _ = 2 / Real.sqrt (n : ℝ) := by field_simp [hsq_pos.ne']

/-- **Classical Raabe convergence test** deduced from Theorem 5 (`Remark 1(4)`) with
`f(n) = n`, `g(n) = 1`, `k = 0`, and `β = 1`. -/
theorem raabe_converges_of_theorem5 {a : ℕ → ℝ} (ha : IsPosSeq a) {N : ℕ} {α : ℝ} (hα : 1 < α)
    (hR : ∀ n : ℕ, N < n → α ≤ (1 - a (n + 1) / a n) * (n : ℝ)) : Summable a := by
  refine remark1_theorem5_converges ha isPosSeq_natCast isPosSeq_const_one (k := 0) (N := N)
    one_pos (by simpa only [div_one] using hα) tendsto_inv_natCast_nhds_zero ?_ fun n hn ↦ ?_
  · have heq : (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) * iterLogProd (0 + 1) n) =ᶠ[atTop] fun _ ↦ 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp only [Nat.zero_add, iterLogProd_one]
      field_simp [hn_ne]
    exact tendsto_const_nhds.congr' heq.symm
  · simpa only [modOneTestExpr_apply, iterLogProd_zero, div_one, mul_one] using hR n hn

/-- **Classical Raabe divergence test** deduced from Theorem 5 (`Remark 1(4)`) with
`f(n) = n`, `g(n) = 1`, `k = 0`, and `β = 1`. -/
theorem raabe_diverges_of_theorem5 {a : ℕ → ℝ} (ha : IsPosSeq a) {N : ℕ} {α : ℝ} (hα : α < 1)
    (hR : ∀ n : ℕ, N < n → (1 - a (n + 1) / a n) * (n : ℝ) ≤ α) : ¬ Summable a := by
  refine remark1_theorem5_diverges ha isPosSeq_natCast isPosSeq_const_one (k := 0) (N := N)
    one_pos (by simpa only [div_one] using hα) tendsto_inv_natCast_nhds_zero ?_ fun n hn ↦ ?_
  · have heq : (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) * iterLogProd (0 + 1) n) =ᶠ[atTop] fun _ ↦ 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp only [Nat.zero_add, iterLogProd_one]
      field_simp [hn_ne]
    exact tendsto_const_nhds.congr' heq.symm
  · simpa only [modOneTestExpr_apply, iterLogProd_zero, div_one, mul_one] using hR n hn

private lemma jamet_log_g_props :
    let g : ℕ → ℝ := fun n ↦ if n ≤ 1 then 1 else Real.log n
    IsPosSeq g ∧
      Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * g n / ((n : ℝ) * Real.iteratedLog 1 n)) atTop (𝓝 1) := by
  intro g
  refine ⟨isPosSeq_iff.mpr fun n _ ↦ ?_, ?_, ?_⟩
  · dsimp [g]
    split_ifs with hle
    · exact one_pos
    · exact Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  · refine tendsto_log_div_natCast_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnot : ¬ n ≤ 1 := by omega
    simp [g, hnot]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hnot : ¬ n ≤ 1 := by omega
    have hg_eq : g n = Real.log n := by simp [g, hnot]
    rw [hg_eq, Real.iteratedLog_one]
    field_simp [hn_ne, hlog_ne]

/-- **Classical Jamet convergence test** deduced from Theorem 3 with `f(n) = n`, `g(n) = log n`,
`φ(n) = n`, `k = 0`, and `q = 1`. -/
theorem jamet_converges_of_theorem3 {a : ℕ → ℝ} (ha : IsPosSeq a) {N : ℕ} {p : ℝ} (hp : 1 < p)
    (hJ : ∀ n : ℕ, N < n → p ≤ (1 - (a n) ^ (1 / (n : ℝ))) * ((n : ℝ) / Real.log (n : ℝ))) :
    Summable a := by
  let g : ℕ → ℝ := fun n ↦ if n ≤ 1 then 1 else Real.log n
  obtain ⟨hg, hrat, hlim⟩ := jamet_log_g_props
  refine theorem3_converges ha isPosSeq_natCast hg isPosSeq_natCast one_pos
    (by simpa only [div_one] using hp) hrat hlim (N := max N 1) fun n hn ↦ ?_
  have hn1 : 1 < n := (le_max_right N 1).trans_lt hn
  have hnN : N < n := (le_max_left N 1).trans_lt hn
  have hnot : ¬ n ≤ 1 := by omega
  have hg_eq : (if n ≤ 1 then 1 else Real.log (n : ℝ)) = Real.log (n : ℝ) := by simp [hnot]
  rw [jametExpr_apply, iterLogProd_zero, mul_one, hg_eq]
  exact hJ n hnN

/-- **Classical Jamet divergence test** deduced from Theorem 3 with `f(n) = n`, `g(n) = log n`,
`φ(n) = n`, `k = 0`, and `q = 1`. -/
theorem jamet_diverges_of_theorem3 {a : ℕ → ℝ} (ha : IsPosSeq a) {N : ℕ} {p : ℝ} (hp : p < 1)
    (hJ : ∀ n : ℕ, N < n → (1 - (a n) ^ (1 / (n : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)) ≤ p) :
    ¬ Summable a := by
  let g : ℕ → ℝ := fun n ↦ if n ≤ 1 then 1 else Real.log n
  obtain ⟨hg, hrat, hlim⟩ := jamet_log_g_props
  refine theorem3_diverges ha isPosSeq_natCast hg isPosSeq_natCast one_pos
    (by simpa only [div_one] using hp) hrat hlim (N := max N 1) fun n hn ↦ ?_
  have hn1 : 1 < n := (le_max_right N 1).trans_lt hn
  have hnN : N < n := (le_max_left N 1).trans_lt hn
  have hnot : ¬ n ≤ 1 := by omega
  have hg_eq : (if n ≤ 1 then 1 else Real.log (n : ℝ)) = Real.log (n : ℝ) := by simp [hnot]
  rw [jametExpr_apply, iterLogProd_zero, mul_one, hg_eq]
  exact hJ n hnN

/-- Note on line 543 of `aaaa.tex`: taking `f(n) = n`, `g(n) = 1`, `φ(n) = n`, `k = 0` yields limit
`q = 0` (`Theorem 3.2`) rather than `q = 1` (which requires `g(n) = log n`). -/
theorem jamet_const_g_gives_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 : ℝ) / ((n : ℝ) * Real.iteratedLog 1 n)) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ (n : ℝ) * (1 : ℝ) / ((n : ℝ) * Real.iteratedLog 1 n)) =ᶠ[atTop]
      fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Real.iteratedLog_one]
    field_simp [hn_ne]
  exact (tendsto_inv_atTop_zero.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' heq.symm

/-- Non-vacuity witness: `1 / n ^ 2` converges via `raabe_converges_of_theorem5` and
`1 / Real.sqrt n` diverges via `raabe_diverges_of_theorem5`, while `f(n) = n` satisfies all
Section 1 sequence predicates. -/
theorem section1_nonvacuity_witness :
    IsPosSeq (fun n : ℕ ↦ (n : ℝ)) ∧ IsStrictIncSeq (fun n : ℕ ↦ (n : ℝ)) ∧
      IsUnboundedSeq (fun n : ℕ ↦ (n : ℝ)) ∧ IsNondecSeq (fun _ : ℕ ↦ (1 : ℝ)) ∧
      Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) ∧
      ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) := by
  refine ⟨isPosSeq_natCast, isStrictIncSeq_iff.mpr fun n _ ↦ by exact_mod_cast Nat.lt_succ_self n,
    isUnboundedSeq_iff.mpr fun A ↦ ?_, isNondecSeq_iff.mpr fun _ _ ↦ le_rfl, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := exists_nat_gt (max A 1)
    refine ⟨M, by exact_mod_cast ((le_max_right A 1).trans_lt hM).le, ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg M)]
    exact ((le_max_left A 1).trans_lt hM).le
  · refine raabe_converges_of_theorem5 (isPosSeq_iff.mpr fun n hn ↦ by positivity)
      (by norm_num : (1 : ℝ) < 3 / 2) (N := 4) fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have heq : (1 - ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) / ((1 : ℝ) / (n : ℝ) ^ 2)) * (n : ℝ) =
        (2 * (n : ℝ) ^ 2 + (n : ℝ)) / ((n : ℝ) + 1) ^ 2 := by
      push_cast
      field_simp [hn_pos.ne']
      ring
    rw [heq, le_div_iff₀ (by positivity)]
    nlinarith
  · refine raabe_diverges_of_theorem5
      (isPosSeq_iff.mpr fun n hn ↦ div_pos one_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)))
      (by norm_num : (1 / 2 : ℝ) < 1) (N := 1) fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq1_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hdiff_mul :
        (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
      have h1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have h3 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have h4 :
          (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
            (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) =
            Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (n : ℝ) ^ 2 := by ring
      linarith
    have hdiff_le :
        Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hfrac : (1 - ((1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) / ((1 : ℝ) / Real.sqrt (n : ℝ))) *
        (n : ℝ) = ((Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) /
          Real.sqrt ((n + 1 : ℕ) : ℝ)) * (n : ℝ) := by
      field_simp [hsq_pos.ne', hsq1_pos.ne']
    rw [hfrac]
    have hdiv_le : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) /
        Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ (1 / (2 * Real.sqrt (n : ℝ))) / Real.sqrt (n : ℝ) :=
      div_le_div₀ (by positivity) hdiff_le hsq_pos hsq_le
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hn_pos.le
    refine hmul.trans_eq ?_
    have hsq := Real.mul_self_sqrt hn_pos.le
    calc
      ((1 / (2 * Real.sqrt (n : ℝ))) / Real.sqrt (n : ℝ)) * (n : ℝ)
        = (n : ℝ) / (2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by ring
      _ = (n : ℝ) / (2 * (n : ℝ)) := by rw [hsq]
      _ = 1 / 2 := by field_simp [hn_pos.ne']

end Papers.arxiv_2502_15753
