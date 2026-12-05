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

public import Papers.arxiv_2502_15753.Section2LogSchlomilch

/-!
# Section 2: Repaired Weighted Jamet and Modification Tests (`arXiv:2502.15753`)

Formalizes the repaired Section 2 weighted Jamet tests (`Theorem 8`, `Theorem 8.1`, `Theorem 8.2`),
weighted modification tests (`Theorem 9`–`9.2` and `Theorem 10`–`10.2`), `Remark 2`, and concrete
admissible weight functions (`log`, `x ^ 2`, `exp`) satisfying `IsClassPhi`, `HasPhiUpperDeriv`,
and `HasPhiLowerDeriv`.

As in Section 1, the auxiliary sequence tests require `IsPosSeq` on `f, g, φ, ζ` (generalizing the
unused monotonicity/unboundedness hypotheses) and positive finite limits (`0 < Q`, `0 < S`,
`0 < ω`). Each Section 2 convergence theorem additionally assumes `HasPhiUpperDeriv ψ` and each
divergence theorem assumes `HasPhiLowerDeriv ψ`, repairing the missing discrete derivative bounds
documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2502_15753.phiJametExpr`, `Papers.arxiv_2502_15753.phiModTestExpr`,
  `Papers.arxiv_2502_15753.phiModOneTestExpr`: Section 2 weighted test quantities.
* `Papers.arxiv_2502_15753.theorem8_converges`, `Papers.arxiv_2502_15753.theorem8_diverges`,
  `Papers.arxiv_2502_15753.theorem8_1_converges`,
  `Papers.arxiv_2502_15753.theorem8_1_diverges`,
  `Papers.arxiv_2502_15753.theorem8_2_diverges`: repaired weighted Jamet tests.
* `Papers.arxiv_2502_15753.theorem9_converges`, `Papers.arxiv_2502_15753.theorem9_diverges`,
  `Papers.arxiv_2502_15753.theorem9_1_converges`,
  `Papers.arxiv_2502_15753.theorem9_1_diverges`,
  `Papers.arxiv_2502_15753.theorem9_2_diverges`: repaired weighted modification tests (`1 / ζ`).
* `Papers.arxiv_2502_15753.theorem10_converges`,
  `Papers.arxiv_2502_15753.theorem10_diverges`,
  `Papers.arxiv_2502_15753.theorem10_1_converges`,
  `Papers.arxiv_2502_15753.theorem10_1_diverges`,
  `Papers.arxiv_2502_15753.theorem10_2_diverges`: repaired weighted modification tests (`ζ ≡ 1`).
* `Papers.arxiv_2502_15753.remark2_theorem9_converges`,
  `Papers.arxiv_2502_15753.remark2_theorem9_diverges`,
  `Papers.arxiv_2502_15753.remark2_theorem9_1_converges`,
  `Papers.arxiv_2502_15753.remark2_theorem9_2_diverges`,
  `Papers.arxiv_2502_15753.remark2_theorem10_converges`,
  `Papers.arxiv_2502_15753.remark2_theorem10_diverges`,
  `Papers.arxiv_2502_15753.remark2_theorem10_1_converges`,
  `Papers.arxiv_2502_15753.remark2_theorem10_2_diverges`: repaired `Remark 2` asymptotic
  reformulations under `ψ(n) / (ψ(n+1) - ψ(n)) → +∞`.
* `Papers.arxiv_2502_15753.isClassPhi_log`, `Papers.arxiv_2502_15753.hasPhiDerivs_log`,
  `Papers.arxiv_2502_15753.isClassPhi_sq`, `Papers.arxiv_2502_15753.hasPhiDerivs_sq`,
  `Papers.arxiv_2502_15753.isClassPhi_exp`, `Papers.arxiv_2502_15753.hasPhiDerivs_exp`:
  concrete non-vacuity checks for Section 2 regularity hypotheses.

## Source correspondence

* `aaaa.tex` (`arXiv:2502.15753v1`, Section 2, lines 631–923,
  `\label{eq21}`–`\label{er12112vbn8}`, `Remark 2`).

## Formalization Notes

See `README.md#formalization-notes` for counterexamples showing that `IsClassPhi ψ` alone is
insufficient for Section 2 tests without `HasPhiUpperDeriv ψ` / `HasPhiLowerDeriv ψ`.
-/

public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2502_15753

/-! ### Weighted test quantities $J_{k,n;\psi}$, $P_{k,n;\psi}$, and $\tilde{P}_{k,n;\psi}$ -/

/-- Weighted generalized Jamet test quantity
`J_{k,n;ψ} = (1 - (a n / ψ'(n) * ∏_{i=0}^k λ_i(ψ(n))) ^ (1 / φ n)) * (f n / g n)`. -/
def phiJametExpr (a f g φ : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) : ℝ :=
  (1 - (a n / deriv ψ n * iterLogProd k (ψ n)) ^ (1 / φ n)) * (f n / g n)

/-- Definitional expansion of `phiJametExpr`. -/
theorem phiJametExpr_def (a f g φ : ℕ → ℝ) (ψ : ℝ → ℝ) (k : ℕ) :
    phiJametExpr a f g φ ψ k = fun n ↦
      (1 - (a n / deriv ψ n * iterLogProd k (ψ n)) ^ (1 / φ n)) * (f n / g n) := by rfl

/-- Pointwise evaluation of `phiJametExpr`. -/
@[simp, grind =]
theorem phiJametExpr_apply (a f g φ : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) :
    phiJametExpr a f g φ ψ k n =
      (1 - (a n / deriv ψ n * iterLogProd k (ψ n)) ^ (1 / φ n)) * (f n / g n) := by rfl

/-- Weighted modification test quantity
`P_{k,n;ψ} = (1 - ((a(n+1)/a(n)) * (ψ'(n)/ψ'(n+1)) * ∏(λ_i(ψ(n+1))/λ_i(ψ(n))))^(1/ζ n))*(f/g)`. -/
def phiModTestExpr (a f g ζ : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) : ℝ :=
  (1 - ((a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
    (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) ^ (1 / ζ n)) * (f n / g n)

/-- Definitional expansion of `phiModTestExpr`. -/
theorem phiModTestExpr_def (a f g ζ : ℕ → ℝ) (ψ : ℝ → ℝ) (k : ℕ) :
    phiModTestExpr a f g ζ ψ k = fun n ↦
      (1 - ((a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
        (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) ^ (1 / ζ n)) * (f n / g n) := by
  rfl

/-- Pointwise evaluation of `phiModTestExpr`. -/
@[simp, grind =]
theorem phiModTestExpr_apply (a f g ζ : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) :
    phiModTestExpr a f g ζ ψ k n =
      (1 - ((a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
        (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) ^ (1 / ζ n)) * (f n / g n) := by
  rfl

/-- Special weighted modification test quantity for `ζ ≡ 1`. -/
def phiModOneTestExpr (a f g : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) : ℝ :=
  (1 - (a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
    (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) * (f n / g n)

/-- Definitional expansion of `phiModOneTestExpr`. -/
theorem phiModOneTestExpr_def (a f g : ℕ → ℝ) (ψ : ℝ → ℝ) (k : ℕ) :
    phiModOneTestExpr a f g ψ k = fun n ↦
      (1 - (a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
        (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) * (f n / g n) := by rfl

/-- Pointwise evaluation of `phiModOneTestExpr`. -/
@[simp, grind =]
theorem phiModOneTestExpr_apply (a f g : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) :
    phiModOneTestExpr a f g ψ k n =
      (1 - (a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
        (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) * (f n / g n) := by rfl

/-- `phiModOneTestExpr` coincides with `phiModTestExpr` at constant exponent `ζ ≡ 1`. -/
theorem phiModOneTestExpr_eq_phiModTestExpr (a f g : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) :
    phiModOneTestExpr a f g ψ k n = phiModTestExpr a f g (fun _ ↦ 1) ψ k n := by
  simp only [phiModOneTestExpr_apply, phiModTestExpr_apply, div_one, Real.rpow_one]

/-! ### Common Section 2 setup and reduction helpers -/

private lemma phiJamet_eventually_pos {a f g φ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hf : IsPosSeq f) (hg : IsPosSeq g) (hφ : IsPosSeq φ) (hψ : IsClassPhi ψ) (k : ℕ) :
    (∀ᶠ n : ℕ in atTop, 0 < a n / deriv ψ n * iterLogProd k (ψ n)) ∧
      (∀ᶠ n : ℕ in atTop, 0 < φ n) ∧
      (∀ᶠ n : ℕ in atTop, 0 < g n / f n) ∧
      (∀ᶠ n : ℕ in atTop, 0 < Real.iteratedLog (k + 1) (ψ n)) := by
  obtain ⟨σ, _, _, _, hderiv, htop⟩ := hψ.exists_tail_deriv
  have hσ_ev : ∀ᶠ n : ℕ in atTop, σ < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop σ
  have hψ_top : Tendsto (fun n : ℕ ↦ ψ n) atTop atTop := htop.comp tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hσ_ev,
      hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hn1 hσn hnx
    exact mul_pos (div_pos (isPosSeq_iff.mp ha n hn1) (hderiv n hσn).2)
      (iterLogProd_pos k ((Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx))
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    exact isPosSeq_iff.mp hφ n hn1
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    exact div_pos (isPosSeq_iff.mp hg n hn1) (isPosSeq_iff.mp hf n hn1)
  · filter_upwards [hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnx
    exact Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx

private lemma phiJamet_ratio_eq (a f g φ : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) :
    phiJametExpr a f g φ ψ k n =
      (1 - (a n / deriv ψ n * iterLogProd k (ψ n)) ^ (1 / φ n)) / (g n / f n) := by
  rw [phiJametExpr_apply, div_div_eq_mul_div, mul_div_assoc']

private lemma phiJamet_logTest_eq {a : ℕ → ℝ} {ψ : ℝ → ℝ} {k n : ℕ} :
    Real.log (a n / deriv ψ n * iterLogProd k (ψ n))⁻¹ / Real.iteratedLog (k + 1) (ψ n) =
      phiLogTestExpr a ψ k n := by
  rw [phiLogTestExpr_apply]
  congr 2
  rw [div_eq_mul_inv, mul_inv, mul_inv, inv_inv, div_eq_mul_inv, mul_inv]
  ring

private lemma phiMod_eventually_pos {a f g ζ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hf : IsPosSeq f) (hg : IsPosSeq g) (hζ : IsPosSeq ζ) (hψ : IsClassPhi ψ) (k : ℕ) :
    (∀ᶠ n : ℕ in atTop,
        0 < (a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
          (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) ∧
      (∀ᶠ n : ℕ in atTop, 0 < ζ n) ∧
      (∀ᶠ n : ℕ in atTop, 0 < g n / f n) ∧
      (∀ᶠ n : ℕ in atTop,
        0 < Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)) := by
  obtain ⟨σ, _, _, hstrict, hderiv, htop⟩ := hψ.exists_tail_deriv
  have hσ_ev : ∀ᶠ n : ℕ in atTop, σ < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop σ
  have hψ_top : Tendsto (fun n : ℕ ↦ ψ n) atTop atTop := htop.comp tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hσ_ev,
      hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hn1 hσn hnx
    have hσn1 : σ < ((n + 1 : ℕ) : ℝ) := hσn.trans (by exact_mod_cast Nat.lt_succ_self n)
    have hinc : ψ n < ψ (n + 1 : ℕ) :=
      hstrict hσn.le hσn1.le (by exact_mod_cast Nat.lt_succ_self n)
    have hnx_k : Real.iteratedExp k 0 < ψ n := (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx
    have hnx1_k : Real.iteratedExp k 0 < ψ (n + 1 : ℕ) := hnx_k.trans hinc
    exact mul_pos
      (mul_pos (div_pos (isPosSeq_iff.mp ha (n + 1) (by omega)) (isPosSeq_iff.mp ha n hn1))
        (div_pos (hderiv n hσn).2 (hderiv (n + 1 : ℕ) hσn1).2))
      (div_pos (iterLogProd_pos k hnx1_k) (iterLogProd_pos k hnx_k))
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    exact isPosSeq_iff.mp hζ n hn1
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    exact div_pos (isPosSeq_iff.mp hg n hn1) (isPosSeq_iff.mp hf n hn1)
  · filter_upwards [hσ_ev, hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with
      n hσn hnx
    have hσn1 : σ < ((n + 1 : ℕ) : ℝ) := hσn.trans (by exact_mod_cast Nat.lt_succ_self n)
    have hinc : ψ n < ψ (n + 1 : ℕ) :=
      hstrict hσn.le hσn1.le (by exact_mod_cast Nat.lt_succ_self n)
    exact sub_pos.mpr (Real.strictMonoOn_iteratedLog (k + 1) hnx (hnx.trans hinc) hinc)

private lemma phiMod_ratio_eq (a f g ζ : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) :
    phiModTestExpr a f g ζ ψ k n =
      (1 - ((a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
        (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) ^ (1 / ζ n)) / (g n / f n) := by
  rw [phiModTestExpr_apply, div_div_eq_mul_div, mul_div_assoc']

private lemma phiMod_schlomilch_eq (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) :
    Real.log ((a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
        (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n)))⁻¹ /
        (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)) =
      phiSchlomilchTestExpr a ψ k n := by
  rw [phiSchlomilchTestExpr_apply, phiSchlomilchLogRatio_apply, mul_inv, mul_inv, inv_div, inv_div,
    inv_div]

private lemma tendsto_phi_mul_div_eq {f g h d : ℕ → ℝ} :
    (fun n ↦ h n * (g n / f n) / d n) = fun n ↦ h n * g n / (f n * d n) := by
  ext n
  ring

/-! ### Repaired Theorems 8, 8.1, and 8.2 (Weighted Generalized Jamet tests) -/

/-- **Repaired Theorem 8(1)** (`Q > 0`): under `IsClassPhi ψ` and `HasPhiUpperDeriv ψ`,
generalized to positive `f, g, φ`. -/
theorem theorem8_converges {a f g φ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hφ : IsPosSeq φ) (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ)
    {k N : ℕ} {Q T : ℝ} (hQ : 0 < Q) (hTQ : 1 / Q < T)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog (k + 1) (ψ n)))
      atTop (𝓝 Q))
    (hJ : ∀ n : ℕ, N < n → T ≤ phiJametExpr a f g φ ψ k n) : Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := phiJamet_eventually_pos ha hf hg hφ hψ k
  have hlim' :
      Tendsto (fun n : ℕ ↦ φ n * (g n / f n) / Real.iteratedLog (k + 1) (ψ n)) atTop (𝓝 Q) := by
    simpa only [tendsto_phi_mul_div_eq] using hlim
  have hJ' : ∀ᶠ n : ℕ in atTop,
      T ≤ (1 - (a n / deriv ψ n * iterLogProd k (ψ n)) ^ (1 / φ n)) / (g n / f n) := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← phiJamet_ratio_eq]
    exact hJ n hn
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_one_add_le_log_inv_div_of_limit hQ hTQ hX hZ hr hD hrat hlim' hJ'
  refine theorem6_converges_eventually ha hψ hup (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← phiJamet_logTest_eq]

/-- **Repaired Theorem 8(2)** (`Q > 0`): under `IsClassPhi ψ` and `HasPhiLowerDeriv ψ`,
generalized to positive `f, g, φ`. -/
theorem theorem8_diverges {a f g φ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hφ : IsPosSeq φ) (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    {k N : ℕ} {Q T : ℝ} (hQ : 0 < Q) (hTQ : T < 1 / Q)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog (k + 1) (ψ n)))
      atTop (𝓝 Q))
    (hJ : ∀ n : ℕ, N < n → phiJametExpr a f g φ ψ k n ≤ T) : ¬ Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := phiJamet_eventually_pos ha hf hg hφ hψ k
  have hlim' :
      Tendsto (fun n : ℕ ↦ φ n * (g n / f n) / Real.iteratedLog (k + 1) (ψ n)) atTop (𝓝 Q) := by
    simpa only [tendsto_phi_mul_div_eq] using hlim
  have hTQ' : T * Q < 1 := (lt_div_iff₀ hQ).mp hTQ
  have hJ' : ∀ᶠ n : ℕ in atTop,
      (1 - (a n / deriv ψ n * iterLogProd k (ψ n)) ^ (1 / φ n)) / (g n / f n) ≤ T := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← phiJamet_ratio_eq]
    exact hJ n hn
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_log_inv_div_le_one_sub_of_limit hTQ' hX hZ hr hD hrat hlim' hJ'
  refine theorem6_diverges_eventually ha hψ hlow (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← phiJamet_logTest_eq]

/-- **Repaired Theorem 8.1(1)** (`Q = +∞`): under `IsClassPhi ψ` and `HasPhiUpperDeriv ψ`,
generalized to positive `f, g, φ`. -/
theorem theorem8_1_converges {a f g φ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hφ : IsPosSeq φ) (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ)
    {k N : ℕ} {T : ℝ} (hT : 0 < T) (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog (k + 1) (ψ n)))
      atTop atTop)
    (hJ : ∀ n : ℕ, N < n → T ≤ phiJametExpr a f g φ ψ k n) : Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := phiJamet_eventually_pos ha hf hg hφ hψ k
  have hlim' :
      Tendsto (fun n : ℕ ↦ φ n * (g n / f n) / Real.iteratedLog (k + 1) (ψ n)) atTop atTop := by
    simpa only [tendsto_phi_mul_div_eq] using hlim
  have hJ' : ∀ᶠ n : ℕ in atTop,
      T ≤ (1 - (a n / deriv ψ n * iterLogProd k (ψ n)) ^ (1 / φ n)) / (g n / f n) := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← phiJamet_ratio_eq]
    exact hJ n hn
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_one_add_le_log_inv_div_of_atTop hT hX hZ hr hD hrat hlim' hJ'
  refine theorem6_converges_eventually ha hψ hup (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← phiJamet_logTest_eq]

/-- **Repaired Theorem 8.1(2)** (`Q = +∞`): under `IsClassPhi ψ` and `HasPhiLowerDeriv ψ`, holds
without limit assumptions whenever `phiJametExpr a f g φ ψ k n ≤ 0` eventually (generalizing
`< 0`). -/
theorem theorem8_1_diverges {a f g φ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hφ : IsPosSeq φ) (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    {k N : ℕ} (hJ : ∀ n : ℕ, N < n → phiJametExpr a f g φ ψ k n ≤ 0) : ¬ Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := phiJamet_eventually_pos ha hf hg hφ hψ k
  have hJ' : ∀ᶠ n : ℕ in atTop,
      (1 - (a n / deriv ψ n * iterLogProd k (ψ n)) ^ (1 / φ n)) / (g n / f n) ≤ 0 := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← phiJamet_ratio_eq]
    exact hJ n hn
  obtain ⟨δ, hδ, hlog⟩ := eventually_log_inv_div_le_one_sub_of_lt_zero hX hZ hr hD hJ'
  refine theorem6_diverges_eventually ha hψ hlow (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← phiJamet_logTest_eq]

/-- **Repaired Theorem 8.2** (`Q = 0`): under `IsClassPhi ψ` and `HasPhiLowerDeriv ψ`,
generalized to positive `f, g, φ`. -/
theorem theorem8_2_diverges {a f g φ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hφ : IsPosSeq φ) (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    {k N : ℕ} {T : ℝ} (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog (k + 1) (ψ n)))
      atTop (𝓝 0))
    (hJ : ∀ n : ℕ, N < n → phiJametExpr a f g φ ψ k n ≤ T) : ¬ Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := phiJamet_eventually_pos ha hf hg hφ hψ k
  have hlim' :
      Tendsto (fun n : ℕ ↦ φ n * (g n / f n) / Real.iteratedLog (k + 1) (ψ n)) atTop (𝓝 0) := by
    simpa only [tendsto_phi_mul_div_eq] using hlim
  have hJ' : ∀ᶠ n : ℕ in atTop,
      (1 - (a n / deriv ψ n * iterLogProd k (ψ n)) ^ (1 / φ n)) / (g n / f n) ≤ T := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← phiJamet_ratio_eq]
    exact hJ n hn
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_log_inv_div_le_one_sub_of_limit (by norm_num : T * 0 < 1) hX hZ hr hD hrat hlim' hJ'
  refine theorem6_diverges_eventually ha hψ hlow (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← phiJamet_logTest_eq]

/-! ### Repaired Theorems 9, 9.1, and 9.2 (Weighted modification tests with `1 / ζ`) -/

/-- **Repaired Theorem 9(1)** (`S > 0`): under `IsClassPhi ψ` and `HasPhiUpperDeriv ψ`,
generalized to positive `f, g, ζ`. -/
theorem theorem9_converges {a f g ζ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ)
    {k N : ℕ} {S R : ℝ} (hS : 0 < S) (hRS : 1 / S < R)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 S))
    (hP : ∀ n : ℕ, N < n → R ≤ phiModTestExpr a f g ζ ψ k n) : Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := phiMod_eventually_pos ha hf hg hζ hψ k
  have hlim' : Tendsto (fun n : ℕ ↦ ζ n * (g n / f n) /
      (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)))
      atTop (𝓝 S) := by
    simpa only [tendsto_phi_mul_div_eq] using hlim
  have hP' : ∀ᶠ n : ℕ in atTop, R ≤ (1 - ((a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
      (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) ^ (1 / ζ n)) / (g n / f n) := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← phiMod_ratio_eq]
    exact hP n hn
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_one_add_le_log_inv_div_of_limit hS hRS hX hZ hr hD hrat hlim' hP'
  refine theorem7_converges_eventually ha hψ hup (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← phiMod_schlomilch_eq]

/-- **Repaired Theorem 9(2)** (`S > 0`): under `IsClassPhi ψ` and `HasPhiLowerDeriv ψ`,
generalized to positive `f, g, ζ`. -/
theorem theorem9_diverges {a f g ζ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    {k N : ℕ} {S R : ℝ} (hS : 0 < S) (hRS : R < 1 / S)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 S))
    (hP : ∀ n : ℕ, N < n → phiModTestExpr a f g ζ ψ k n ≤ R) : ¬ Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := phiMod_eventually_pos ha hf hg hζ hψ k
  have hlim' : Tendsto (fun n : ℕ ↦ ζ n * (g n / f n) /
      (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)))
      atTop (𝓝 S) := by
    simpa only [tendsto_phi_mul_div_eq] using hlim
  have hRS' : R * S < 1 := (lt_div_iff₀ hS).mp hRS
  have hP' : ∀ᶠ n : ℕ in atTop, (1 - ((a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
      (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) ^ (1 / ζ n)) / (g n / f n) ≤ R := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← phiMod_ratio_eq]
    exact hP n hn
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_log_inv_div_le_one_sub_of_limit hRS' hX hZ hr hD hrat hlim' hP'
  refine theorem7_diverges_eventually ha hψ hlow (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← phiMod_schlomilch_eq]

/-- **Repaired Theorem 9.1(1)** (`S = +∞`): under `IsClassPhi ψ` and `HasPhiUpperDeriv ψ`,
generalized to positive `f, g, ζ`. -/
theorem theorem9_1_converges {a f g ζ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ)
    {k N : ℕ} {R : ℝ} (hR : 0 < R) (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop atTop)
    (hP : ∀ n : ℕ, N < n → R ≤ phiModTestExpr a f g ζ ψ k n) : Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := phiMod_eventually_pos ha hf hg hζ hψ k
  have hlim' : Tendsto (fun n : ℕ ↦ ζ n * (g n / f n) /
      (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)))
      atTop atTop := by
    simpa only [tendsto_phi_mul_div_eq] using hlim
  have hP' : ∀ᶠ n : ℕ in atTop, R ≤ (1 - ((a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
      (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) ^ (1 / ζ n)) / (g n / f n) := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← phiMod_ratio_eq]
    exact hP n hn
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_one_add_le_log_inv_div_of_atTop hR hX hZ hr hD hrat hlim' hP'
  refine theorem7_converges_eventually ha hψ hup (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← phiMod_schlomilch_eq]

/-- **Repaired Theorem 9.1(2)** (`S = +∞`): under `IsClassPhi ψ` and `HasPhiLowerDeriv ψ`, holds
without limit assumptions whenever `phiModTestExpr a f g ζ ψ k n ≤ 0` eventually (generalizing
`< 0`). -/
theorem theorem9_1_diverges {a f g ζ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    {k N : ℕ} (hP : ∀ n : ℕ, N < n → phiModTestExpr a f g ζ ψ k n ≤ 0) : ¬ Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := phiMod_eventually_pos ha hf hg hζ hψ k
  have hP' : ∀ᶠ n : ℕ in atTop, (1 - ((a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
      (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) ^ (1 / ζ n)) / (g n / f n) ≤ 0 := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← phiMod_ratio_eq]
    exact hP n hn
  obtain ⟨δ, hδ, hlog⟩ := eventually_log_inv_div_le_one_sub_of_lt_zero hX hZ hr hD hP'
  refine theorem7_diverges_eventually ha hψ hlow (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← phiMod_schlomilch_eq]

/-- **Repaired Theorem 9.2** (`S = 0`): under `IsClassPhi ψ` and `HasPhiLowerDeriv ψ`,
generalized to positive `f, g, ζ`. -/
theorem theorem9_2_diverges {a f g ζ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hζ : IsPosSeq ζ) (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    {k N : ℕ} {R : ℝ} (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 0))
    (hP : ∀ n : ℕ, N < n → phiModTestExpr a f g ζ ψ k n ≤ R) : ¬ Summable a := by
  obtain ⟨hX, hZ, hr, hD⟩ := phiMod_eventually_pos ha hf hg hζ hψ k
  have hlim' : Tendsto (fun n : ℕ ↦ ζ n * (g n / f n) /
      (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)))
      atTop (𝓝 0) := by
    simpa only [tendsto_phi_mul_div_eq] using hlim
  have hP' : ∀ᶠ n : ℕ in atTop, (1 - ((a (n + 1) / a n) * (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
      (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n))) ^ (1 / ζ n)) / (g n / f n) ≤ R := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [← phiMod_ratio_eq]
    exact hP n hn
  obtain ⟨δ, hδ, hlog⟩ :=
    eventually_log_inv_div_le_one_sub_of_limit (by norm_num : R * 0 < 1) hX hZ hr hD hrat hlim' hP'
  refine theorem7_diverges_eventually ha hψ hlow (k := k) hδ ?_
  filter_upwards [hlog] with n hn
  rwa [← phiMod_schlomilch_eq]

/-! ### Repaired Theorems 10, 10.1, and 10.2 (Weighted modification tests with `ζ ≡ 1`) -/

private lemma isPosSeq_const_one_sec2 : IsPosSeq (fun _ : ℕ ↦ (1 : ℝ)) :=
  isPosSeq_iff.mpr fun _ _ ↦ one_pos

/-- **Repaired Theorem 10(1)** (`ω > 0`, `ζ ≡ 1`): under `IsClassPhi ψ` and `HasPhiUpperDeriv ψ`,
generalized to positive `f, g`. -/
theorem theorem10_converges {a f g : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ)
    {k N : ℕ} {ω υ : ℝ} (hω : 0 < ω) (hυω : 1 / ω < υ)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 ω))
    (hP : ∀ n : ℕ, N < n → υ ≤ phiModOneTestExpr a f g ψ k n) : Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) * g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 ω) := by
    simpa only [one_mul] using hlim
  refine theorem9_converges ha hf hg isPosSeq_const_one_sec2 hψ hup (k := k) (N := N) hω hυω
    hrat hlim' fun n hn ↦ ?_
  simpa only [← phiModOneTestExpr_eq_phiModTestExpr] using hP n hn

/-- **Repaired Theorem 10(2)** (`ω > 0`, `ζ ≡ 1`): under `IsClassPhi ψ` and `HasPhiLowerDeriv ψ`,
generalized to positive `f, g`. -/
theorem theorem10_diverges {a f g : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    {k N : ℕ} {ω υ : ℝ} (hω : 0 < ω) (hυω : υ < 1 / ω)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 ω))
    (hP : ∀ n : ℕ, N < n → phiModOneTestExpr a f g ψ k n ≤ υ) : ¬ Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) * g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 ω) := by
    simpa only [one_mul] using hlim
  refine theorem9_diverges ha hf hg isPosSeq_const_one_sec2 hψ hlow (k := k) (N := N) hω hυω
    hrat hlim' fun n hn ↦ ?_
  simpa only [← phiModOneTestExpr_eq_phiModTestExpr] using hP n hn

/-- **Repaired Theorem 10.1(1)** (`ω = +∞`, `ζ ≡ 1`): under `IsClassPhi ψ` and
`HasPhiUpperDeriv ψ`, generalized to positive `f, g`. -/
theorem theorem10_1_converges {a f g : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ)
    {k N : ℕ} {υ : ℝ} (hυ : 0 < υ) (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop atTop)
    (hP : ∀ n : ℕ, N < n → υ ≤ phiModOneTestExpr a f g ψ k n) : Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) * g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop atTop := by
    simpa only [one_mul] using hlim
  refine theorem9_1_converges ha hf hg isPosSeq_const_one_sec2 hψ hup (k := k) (N := N) hυ hrat
    hlim' fun n hn ↦ ?_
  simpa only [← phiModOneTestExpr_eq_phiModTestExpr] using hP n hn

/-- **Repaired Theorem 10.1(2)** (`ω = +∞`, `ζ ≡ 1`): under `IsClassPhi ψ` and
`HasPhiLowerDeriv ψ`, holds without limit assumptions whenever `phiModOneTestExpr a f g ψ k n ≤ 0`
eventually (generalizing `< 0`). -/
theorem theorem10_1_diverges {a f g : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    {k N : ℕ} (hP : ∀ n : ℕ, N < n → phiModOneTestExpr a f g ψ k n ≤ 0) : ¬ Summable a := by
  refine theorem9_1_diverges ha hf hg isPosSeq_const_one_sec2 hψ hlow (k := k) (N := N)
    fun n hn ↦ ?_
  simpa only [← phiModOneTestExpr_eq_phiModTestExpr] using hP n hn

/-- **Repaired Theorem 10.2** (`ω = 0`, `ζ ≡ 1`): under `IsClassPhi ψ` and `HasPhiLowerDeriv ψ`,
generalized to positive `f, g` and non-strict `≤ υ` (generalizing `< υ` in the source). -/
theorem theorem10_2_diverges {a f g : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a) (hf : IsPosSeq f)
    (hg : IsPosSeq g) (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    {k N : ℕ} {υ : ℝ} (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 0))
    (hP : ∀ n : ℕ, N < n → phiModOneTestExpr a f g ψ k n ≤ υ) : ¬ Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) * g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 0) := by
    simpa only [one_mul] using hlim
  refine theorem9_2_diverges ha hf hg isPosSeq_const_one_sec2 hψ hlow (k := k) (N := N) (R := υ)
    hrat hlim' fun n hn ↦ ?_
  simpa only [← phiModOneTestExpr_eq_phiModTestExpr] using hP n hn

/-! ### Repaired Remark 2 (Asymptotic equivalence replacement under Theorem 7* hypothesis) -/

private lemma tendsto_phi_div_diff_of_tendsto_mul_iterLogProd {u : ℕ → ℝ} {ψ : ℝ → ℝ} {k : ℕ}
    {l : Filter ℝ} (hψ : IsClassPhi ψ)
    (hrat : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    (hlim : Tendsto (fun n : ℕ ↦ u n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n)))
      atTop l)
    (hl : Tendsto (fun x : ℝ × ℝ ↦ x.1 / x.2) (l ×ˢ 𝓝 (1 : ℝ)) l) :
    Tendsto (fun n : ℕ ↦
      u n / (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)))
      atTop l := by
  let r : ℕ → ℝ := fun n ↦
    (Real.iteratedLog (k + 1) (ψ (n + 1)) - Real.iteratedLog (k + 1) (ψ n)) *
      (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))
  have hr : Tendsto r atTop (𝓝 1) := tendsto_iteratedLog_sub_mul_iterLogProd_div hψ k hrat
  have hdiv : Tendsto (fun n ↦
      (u n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) / r n) atTop l := by
    simpa only [Function.comp_def] using hl.comp (hlim.prodMk hr)
  obtain ⟨σ, _, _, hstrict, _, htop⟩ := hψ.exists_tail_deriv
  have hσ_ev : ∀ᶠ n : ℕ in atTop, σ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop σ
  have hψ_top : Tendsto (fun n : ℕ ↦ ψ n) atTop atTop := htop.comp tendsto_natCast_atTop_atTop
  refine hdiv.congr' ?_
  filter_upwards [hσ_ev, hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hσn hnx
  have hinc : ψ n < ψ (n + 1) := hstrict hσn (hσn.trans (by linarith)) (by linarith)
  have hdiff_ne : ψ (n + 1) - ψ n ≠ 0 := (sub_pos.mpr hinc).ne'
  have hprod_ne : iterLogProd (k + 1) (ψ n) ≠ 0 := (iterLogProd_pos (k + 1) hnx).ne'
  simp only [r, Nat.cast_add, Nat.cast_one]
  field_simp [hprod_ne, hdiff_ne]

private lemma tendsto_phi_div_diff_nhds {f g ζ : ℕ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {S : ℝ}
    (hψ : IsClassPhi ψ)
    (hrat : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    (hlim : Tendsto (fun n : ℕ ↦
      ζ n * g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 S) := by
  have heq : (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)))) =
      fun n ↦ (ζ n * g n / f n) /
        (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)) := by
    ext n
    rw [div_div]
  rw [heq]
  refine tendsto_phi_div_diff_of_tendsto_mul_iterLogProd hψ hrat hlim ?_
  have h : Tendsto (fun x : ℝ × ℝ ↦ x.1 / x.2) (𝓝 S ×ˢ 𝓝 (1 : ℝ)) (𝓝 (S / 1)) :=
    tendsto_fst.div tendsto_snd one_ne_zero
  simpa only [div_one] using h

private lemma tendsto_phi_div_diff_atTop {f g ζ : ℕ → ℝ} {ψ : ℝ → ℝ} {k : ℕ}
    (hψ : IsClassPhi ψ)
    (hrat : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    (hlim : Tendsto (fun n : ℕ ↦
      ζ n * g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop atTop := by
  have heq : (fun n : ℕ ↦ ζ n * g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)))) =
      fun n ↦ (ζ n * g n / f n) /
        (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)) := by
    ext n
    rw [div_div]
  rw [heq]
  refine tendsto_phi_div_diff_of_tendsto_mul_iterLogProd hψ hrat hlim ?_
  have hinv : Tendsto (fun x : ℝ × ℝ ↦ x.2⁻¹) (atTop ×ˢ 𝓝 (1 : ℝ)) (𝓝 1) := by
    simpa only [inv_one] using
      (tendsto_snd (f := atTop) (g := 𝓝 (1 : ℝ))).inv₀ one_ne_zero
  have h1 : Tendsto (fun x : ℝ × ℝ ↦ x.1 * x.2⁻¹) (atTop ×ˢ 𝓝 (1 : ℝ)) atTop :=
    Filter.Tendsto.atTop_mul_pos one_pos tendsto_fst hinv
  simpa only [div_eq_mul_inv] using h1

/-- **Repaired Remark 2(1), convergence**: Theorem 9(1) with the iterated-log difference replaced by
`(ψ(n+1) - ψ(n)) / ∏_{i=0}^{k+1} λ_i(ψ(n))`. -/
theorem remark2_theorem9_converges {a f g ζ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hf : IsPosSeq f) (hg : IsPosSeq g) (hζ : IsPosSeq ζ) (hψ : IsClassPhi ψ)
    (hup : HasPhiUpperDeriv ψ)
    (hrat_psi : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    {k N : ℕ} {S R : ℝ} (hS : 0 < S) (hRS : 1 / S < R)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦
      ζ n * g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop (𝓝 S))
    (hP : ∀ n : ℕ, N < n → R ≤ phiModTestExpr a f g ζ ψ k n) : Summable a :=
  theorem9_converges ha hf hg hζ hψ hup hS hRS hrat
    (tendsto_phi_div_diff_nhds hψ hrat_psi hlim) hP

/-- **Repaired Remark 2(1), divergence**: Theorem 9(2) with the iterated-log difference replaced by
`(ψ(n+1) - ψ(n)) / ∏_{i=0}^{k+1} λ_i(ψ(n))`. -/
theorem remark2_theorem9_diverges {a f g ζ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hf : IsPosSeq f) (hg : IsPosSeq g) (hζ : IsPosSeq ζ) (hψ : IsClassPhi ψ)
    (hlow : HasPhiLowerDeriv ψ)
    (hrat_psi : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    {k N : ℕ} {S R : ℝ} (hS : 0 < S) (hRS : R < 1 / S)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦
      ζ n * g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop (𝓝 S))
    (hP : ∀ n : ℕ, N < n → phiModTestExpr a f g ζ ψ k n ≤ R) : ¬ Summable a :=
  theorem9_diverges ha hf hg hζ hψ hlow hS hRS hrat
    (tendsto_phi_div_diff_nhds hψ hrat_psi hlim) hP

/-- **Repaired Remark 2(2), convergence**: Theorem 9.1(1) with the iterated-log difference replaced
by `(ψ(n+1) - ψ(n)) / ∏_{i=0}^{k+1} λ_i(ψ(n))`. -/
theorem remark2_theorem9_1_converges {a f g ζ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hf : IsPosSeq f) (hg : IsPosSeq g) (hζ : IsPosSeq ζ) (hψ : IsClassPhi ψ)
    (hup : HasPhiUpperDeriv ψ)
    (hrat_psi : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    {k N : ℕ} {R : ℝ} (hR : 0 < R) (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦
      ζ n * g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop atTop)
    (hP : ∀ n : ℕ, N < n → R ≤ phiModTestExpr a f g ζ ψ k n) : Summable a :=
  theorem9_1_converges ha hf hg hζ hψ hup hR hrat
    (tendsto_phi_div_diff_atTop hψ hrat_psi hlim) hP

/-- **Repaired Remark 2(3), divergence**: Theorem 9.2 with the iterated-log difference replaced by
`(ψ(n+1) - ψ(n)) / ∏_{i=0}^{k+1} λ_i(ψ(n))`. -/
theorem remark2_theorem9_2_diverges {a f g ζ : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hf : IsPosSeq f) (hg : IsPosSeq g) (hζ : IsPosSeq ζ) (hψ : IsClassPhi ψ)
    (hlow : HasPhiLowerDeriv ψ)
    (hrat_psi : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    {k N : ℕ} {R : ℝ} (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦
      ζ n * g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop (𝓝 0))
    (hP : ∀ n : ℕ, N < n → phiModTestExpr a f g ζ ψ k n ≤ R) : ¬ Summable a :=
  theorem9_2_diverges ha hf hg hζ hψ hlow hrat
    (tendsto_phi_div_diff_nhds hψ hrat_psi hlim) hP

/-- **Repaired Remark 2(4), convergence**: Theorem 10(1) with the iterated-log difference
replaced by `(ψ(n+1) - ψ(n)) / ∏_{i=0}^{k+1} λ_i(ψ(n))`. -/
theorem remark2_theorem10_converges {a f g : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hf : IsPosSeq f) (hg : IsPosSeq g) (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ)
    (hrat_psi : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    {k N : ℕ} {ω υ : ℝ} (hω : 0 < ω) (hυω : 1 / ω < υ)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦
      g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop (𝓝 ω))
    (hP : ∀ n : ℕ, N < n → υ ≤ phiModOneTestExpr a f g ψ k n) : Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦
      (1 : ℝ) * g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop (𝓝 ω) := by
    simpa only [one_mul] using hlim
  have hdiff : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 ω) := by
    simpa only [one_mul] using tendsto_phi_div_diff_nhds hψ hrat_psi hlim'
  exact theorem10_converges ha hf hg hψ hup hω hυω hrat hdiff hP

/-- **Repaired Remark 2(4), divergence**: Theorem 10(2) with the iterated-log difference replaced by
`(ψ(n+1) - ψ(n)) / ∏_{i=0}^{k+1} λ_i(ψ(n))`. -/
theorem remark2_theorem10_diverges {a f g : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hf : IsPosSeq f) (hg : IsPosSeq g) (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    (hrat_psi : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    {k N : ℕ} {ω υ : ℝ} (hω : 0 < ω) (hυω : υ < 1 / ω)
    (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦
      g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop (𝓝 ω))
    (hP : ∀ n : ℕ, N < n → phiModOneTestExpr a f g ψ k n ≤ υ) : ¬ Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦
      (1 : ℝ) * g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop (𝓝 ω) := by
    simpa only [one_mul] using hlim
  have hdiff : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 ω) := by
    simpa only [one_mul] using tendsto_phi_div_diff_nhds hψ hrat_psi hlim'
  exact theorem10_diverges ha hf hg hψ hlow hω hυω hrat hdiff hP

/-- **Repaired Remark 2(5), convergence**: Theorem 10.1(1) with the iterated-log difference replaced
by `(ψ(n+1) - ψ(n)) / ∏_{i=0}^{k+1} λ_i(ψ(n))`. -/
theorem remark2_theorem10_1_converges {a f g : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hf : IsPosSeq f) (hg : IsPosSeq g) (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ)
    (hrat_psi : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    {k N : ℕ} {υ : ℝ} (hυ : 0 < υ) (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦
      g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop atTop)
    (hP : ∀ n : ℕ, N < n → υ ≤ phiModOneTestExpr a f g ψ k n) : Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦
      (1 : ℝ) * g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop atTop := by
    simpa only [one_mul] using hlim
  have hdiff : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop atTop := by
    simpa only [one_mul] using tendsto_phi_div_diff_atTop hψ hrat_psi hlim'
  exact theorem10_1_converges ha hf hg hψ hup hυ hrat hdiff hP

/-- **Repaired Remark 2(6), divergence**: Theorem 10.2 with the iterated-log difference replaced by
`(ψ(n+1) - ψ(n)) / ∏_{i=0}^{k+1} λ_i(ψ(n))`. -/
theorem remark2_theorem10_2_diverges {a f g : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hf : IsPosSeq f) (hg : IsPosSeq g) (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    (hrat_psi : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    {k N : ℕ} {υ : ℝ} (hrat : Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n : ℕ ↦
      g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop (𝓝 0))
    (hP : ∀ n : ℕ, N < n → phiModOneTestExpr a f g ψ k n ≤ υ) : ¬ Summable a := by
  have hlim' : Tendsto (fun n : ℕ ↦
      (1 : ℝ) * g n / f n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop (𝓝 0) := by
    simpa only [one_mul] using hlim
  have hdiff : Tendsto (fun n : ℕ ↦ g n /
      (f n * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))))
      atTop (𝓝 0) := by
    simpa only [one_mul] using tendsto_phi_div_diff_nhds hψ hrat_psi hlim'
  exact theorem10_2_diverges ha hf hg hψ hlow hrat hdiff hP

/-! ### Non-vacuity: standard weight functions `log`, `x ^ 2`, and `exp` -/

/-- `Real.log` belongs to class `Φ` (witnessed on `[2, ∞)`). -/
theorem isClassPhi_log : IsClassPhi Real.log := by
  refine IsClassPhi.of_deriv (by norm_num : (0 : ℝ) < 2)
    (fun x hx ↦ Real.log_pos (by linarith))
    (fun x hx ↦ Real.differentiableAt_log (by linarith)) ?_
    (fun x hx ↦ ?_) Real.tendsto_log_atTop
  · have heq : Set.EqOn (deriv Real.log) (fun x ↦ x⁻¹) (Set.Ici 2) := fun x hx ↦
      (Real.hasDerivAt_log (by linarith [Set.mem_Ici.mp hx])).deriv
    exact (continuousOn_inv₀.mono fun x hx ↦ ne_of_gt (by linarith [Set.mem_Ici.mp hx])).congr heq
  · rw [(Real.hasDerivAt_log (by linarith)).deriv]
    positivity

/-- `Real.log` satisfies both `HasPhiUpperDeriv` and `HasPhiLowerDeriv`. -/
theorem hasPhiDerivs_log : HasPhiUpperDeriv Real.log ∧ HasPhiLowerDeriv Real.log := by
  refine isClassPhi_log.hasPhiDerivs_of_antitoneOn (σ₀ := 2) fun x hx y hy hxy ↦ ?_
  have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
  have hy0 : 0 < y := by linarith [Set.mem_Ici.mp hy]
  rw [(Real.hasDerivAt_log hx0.ne').deriv, (Real.hasDerivAt_log hy0.ne').deriv]
  exact inv_anti₀ hx0 hxy

/-- `fun x ↦ x ^ 2` belongs to class `Φ` (witnessed on `[1, ∞)`). -/
theorem isClassPhi_sq : IsClassPhi (fun x : ℝ ↦ x ^ 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := fun x ↦ by
    simpa using hasDerivAt_pow 2 x
  have htop : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
    tendsto_pow_atTop (by omega : 2 ≠ 0)
  refine IsClassPhi.of_deriv one_pos (fun x hx ↦ by positivity)
    (fun x _ ↦ (hd x).differentiableAt) ?_ (fun x hx ↦ ?_) htop
  · have heq : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := funext fun t ↦ (hd t).deriv
    rw [heq]
    exact (continuous_const.mul continuous_id).continuousOn
  · rw [(hd x).deriv]
    linarith

/-- `fun x ↦ x ^ 2` satisfies both `HasPhiUpperDeriv` and `HasPhiLowerDeriv`. -/
theorem hasPhiDerivs_sq :
    HasPhiUpperDeriv (fun x : ℝ ↦ x ^ 2) ∧ HasPhiLowerDeriv (fun x : ℝ ↦ x ^ 2) := by
  have hd : ∀ x : ℝ, deriv (fun t : ℝ ↦ t ^ 2) x = 2 * x := fun x ↦ by
    simp
  refine isClassPhi_sq.hasPhiDerivs_of_monotoneOn (σ₀ := 1) (K := 2) (by norm_num) ?_ ?_
  · intro x hx y hy hxy
    rw [hd x, hd y]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hd, hd]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- `Real.exp` belongs to class `Φ` (witnessed on `[1, ∞)`). -/
theorem isClassPhi_exp : IsClassPhi Real.exp := by
  refine IsClassPhi.of_deriv one_pos (fun x _ ↦ Real.exp_pos x)
    (fun x _ ↦ Real.differentiableAt_exp) ?_ (fun x _ ↦ ?_) Real.tendsto_exp_atTop
  · have heq : deriv Real.exp = Real.exp := funext fun x ↦ (Real.hasDerivAt_exp x).deriv
    rw [heq]
    exact Real.continuous_exp.continuousOn
  · rw [(Real.hasDerivAt_exp x).deriv]
    exact Real.exp_pos x

/-- `Real.exp` satisfies both `HasPhiUpperDeriv` and `HasPhiLowerDeriv`. -/
theorem hasPhiDerivs_exp : HasPhiUpperDeriv Real.exp ∧ HasPhiLowerDeriv Real.exp := by
  have hd : ∀ x : ℝ, deriv Real.exp x = Real.exp x := fun x ↦ (Real.hasDerivAt_exp x).deriv
  refine isClassPhi_exp.hasPhiDerivs_of_monotoneOn (σ₀ := 1) (K := Real.exp 1)
    (Real.exp_pos 1) ?_ ?_
  · intro x _ y _ hxy
    rw [hd x, hd y]
    exact Real.exp_le_exp.mpr hxy
  · filter_upwards with n
    rw [hd, hd, Real.exp_add, mul_comm]

/-- Concrete Section 2 convergence test witness using `ψ(x) = x ^ 2` (`k = 1`):
`∑ (2 * n) / (n ^ 2 * (log (n ^ 2)) ^ 2)` converges by `theorem6_converges`. -/
theorem section2_nonvacuity_sq_converges :
    Summable (fun n : ℕ ↦ (2 * (n : ℝ)) / ((n : ℝ) ^ 2 * (Real.log ((n : ℝ) ^ 2)) ^ 2)) := by
  let a : ℕ → ℝ := fun n ↦
    if n ≤ 1 then 1 else (2 * (n : ℝ)) / ((n : ℝ) ^ 2 * (Real.log ((n : ℝ) ^ 2)) ^ 2)
  have ha : IsPosSeq a := isPosSeq_iff.mpr fun n _ ↦ by
    dsimp [a]
    split_ifs with hle
    · exact one_pos
    · have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hsq : (1 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
      have hlog : 0 < Real.log ((n : ℝ) ^ 2) := Real.log_pos hsq
      positivity
  have hsum_a : Summable a := by
    refine theorem6_converges ha isClassPhi_sq hasPhiDerivs_sq.1 (k := 1) (N := 2)
      (δ₅ := 1) one_pos fun n hn ↦ ?_
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 < Real.log ((n : ℝ) ^ 2) := Real.log_pos (by nlinarith)
    have hlog2 : 1 < Real.log ((n : ℝ) ^ 2) := by
      have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hexp_12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at hexp_half
        linarith
      have hexp1 : Real.exp 1 ≤ 4 := by
        have h2 : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [h2]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hlt : Real.exp 1 < (n : ℝ) ^ 2 := by nlinarith
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hlt
    have hloglog : 0 < Real.log (Real.log ((n : ℝ) ^ 2)) := Real.log_pos hlog2
    have hd : deriv (fun x : ℝ ↦ x ^ 2) (n : ℝ) = 2 * (n : ℝ) := by
      simp
    have hnot : ¬ n ≤ 1 := by omega
    have ha_eq : a n = (2 * (n : ℝ)) / ((n : ℝ) ^ 2 * (Real.log ((n : ℝ) ^ 2)) ^ 2) := by
      simp [a, hnot]
    rw [phiLogTestExpr_apply, hd, ha_eq, iterLogProd_one, Real.iteratedLog_succ,
      Real.iteratedLog_one]
    have hnum : (2 * (n : ℝ)) /
        ((2 * (n : ℝ)) / ((n : ℝ) ^ 2 * (Real.log ((n : ℝ) ^ 2)) ^ 2) * (n : ℝ) ^ 2) =
        (Real.log ((n : ℝ) ^ 2)) ^ 2 := by
      field_simp [hlog.ne', (by linarith : (n : ℝ) ≠ 0)]
    rw [hnum, Real.log_pow, Nat.cast_ofNat]
    have hval : 2 * Real.log (Real.log ((n : ℝ) ^ 2)) / Real.log (Real.log ((n : ℝ) ^ 2)) = 2 := by
      field_simp [hloglog.ne']
    linarith
  refine hsum_a.congr_atTop ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnot : ¬ n ≤ 1 := by omega
  simp [a, hnot]

end Papers.arxiv_2502_15753
