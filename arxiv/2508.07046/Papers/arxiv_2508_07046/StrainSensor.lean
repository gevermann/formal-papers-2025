module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Hatifi, "Geometry-Controlled
   Freezing and Revival of Bell Nonlocality through Environmental Memory", arXiv:2508.07046
   (v2), https://arxiv.org/abs/2508.07046, DOI: https://doi.org/10.1103/mycc-r3bx. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2508_07046.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Quantum-Limited Displacement Resolution and Bernoulli Cramér–Rao Bound (`arXiv:2508.07046v2`)

Formalizes the passive geometry-controlled strain sensor from the main text and Appendix D of
`arXiv:2508.07046v2`: exponential dark-branch survival probability `P_s(δd)`, single-shot
Bernoulli Fisher information `I₁(δd)` and its weak-decay limit `4 Λ₀ k₀² T_int`, exact
i.i.d. `N`-repetition Bernoulli likelihood, score, Fisher information `I_N = N I₁`, and
Cramér–Rao bound `δd_min = (1 / (2 k₀)) √(1 / (Λ₀ T_int N))`, together with numerical
verification of the benchmark operating point and an unconditional joint-hypothesis witness.

## Main declarations
- `bernoulliSurvivalProb_hasDerivAt`, `bernoulliSurvivalProb_lt_one`: derivative and strict
  decay bound for `P_s(δd) = exp(-Λ₀ T_int (k₀ δd)²)`.
- `singleShotFisherInfo_eq_deriv_sq_div`, `singleShotFisherInfo_pos`,
  `tendsto_singleShotFisherInfo_zero`: exact Bernoulli Fisher information and its weak-decay
  limit `I₁(δd) → 4 Λ₀ k₀² T_int` as `δd → 0`.
- `bernoulliProdProb`, `bernoulliProdExpect`, `bernoulliProdVar`, `bernoulliProdScore`,
  `bernoulliProdFisherInfo`, `bernoulliProdFisherInfo_eq`, `bernoulli_cramerRao_bound`,
  `cramerRaoMinDisplacement`, `cramerRaoMinDisplacement_sq`: exact `N`-repetition Bernoulli
  Cramér–Rao inequality and minimum resolvable displacement.
- `benchmark_darkDecayPrefactor_div_omega_bounds`, `benchmark_darkDecayPrefactor_bounds`,
  `benchmark_cramerRaoMinDisplacement_oneSec`, `benchmark_cramerRaoMinDisplacement_fast`,
  `nonVacuityWitness`: numerical benchmark verification and joint-hypothesis non-vacuity.

## Source correspondence
- `Manuscript.tex` lines 248, 276–286 and Appendix D lines 831–933, Eqs. `(eq:D1:alpha)`–
  `(eq:D3:CRB)` (`arXiv:2508.07046v2`).

## Formalization Notes
None in this module (in Appendix D line 859, the numerical value `6.9 × 10⁵` has a unit/exponent
misprint for the main-text value `Λ₀ ≈ 6.9 × 10⁴ s⁻¹` at line 283, which is verified here).
-/

namespace Papers.arxiv_2508_07046

open Filter
open scoped Topology

public section

/-- Derivative of the dark-branch survival probability
`P_s(δd) = exp(-Λ₀ T_int (k₀ δd)²)` with respect to displacement `δd`
(`Manuscript.tex`, line 894). -/
theorem bernoulliSurvivalProb_hasDerivAt (lam₀ Tint k₀ δd : ℝ) :
    HasDerivAt (bernoulliSurvivalProb lam₀ Tint k₀)
      (-2 * lam₀ * Tint * k₀ ^ 2 * δd * bernoulliSurvivalProb lam₀ Tint k₀ δd) δd := by
  have harg : HasDerivAt (fun θ : ℝ ↦ -(lam₀ * Tint * (k₀ * θ) ^ 2))
      (-2 * lam₀ * Tint * k₀ ^ 2 * δd) δd := by
    have hlin : HasDerivAt (fun θ : ℝ ↦ k₀ * θ) k₀ δd := by
      simpa using (hasDerivAt_id δd).const_mul k₀
    have hsq := hlin.pow 2
    have hmul := (hsq.const_mul (lam₀ * Tint)).neg
    convert hmul using 1
    simp only [Nat.cast_ofNat]
    ring
  have hexp := harg.exp
  have heq : bernoulliSurvivalProb lam₀ Tint k₀ =
      fun θ ↦ Real.exp (-(lam₀ * Tint * (k₀ * θ) ^ 2)) := rfl
  rw [heq]
  convert hexp using 1
  dsimp only
  change -2 * lam₀ * Tint * k₀ ^ 2 * δd * bernoulliSurvivalProb lam₀ Tint k₀ δd =
    bernoulliSurvivalProb lam₀ Tint k₀ δd * (-2 * lam₀ * Tint * k₀ ^ 2 * δd)
  ring

/-- Strict inequality `P_s(δd) < 1` away from the interference node (`δd ≠ 0`) when
`Λ₀ > 0`, `T_int > 0`, and `k₀ ≠ 0`. -/
theorem bernoulliSurvivalProb_lt_one {lam₀ Tint k₀ δd : ℝ}
    (hlam : 0 < lam₀) (hT : 0 < Tint) (hk : k₀ ≠ 0) (hδ : δd ≠ 0) :
    bernoulliSurvivalProb lam₀ Tint k₀ δd < 1 := by
  rw [bernoulliSurvivalProb_def, Real.exp_lt_one_iff, neg_lt_zero]
  have hkδ : k₀ * δd ≠ 0 := mul_ne_zero hk hδ
  positivity

/-- Exact Bernoulli Fisher information identity `I₁(δd) = (∂_{δd} P_s)² / (P_s (1 - P_s))`
(`Manuscript.tex`, lines 887–903). -/
theorem singleShotFisherInfo_eq_deriv_sq_div {lam₀ Tint k₀ δd : ℝ}
    (hlam : 0 < lam₀) (hT : 0 < Tint) (hk : k₀ ≠ 0) (hδ : δd ≠ 0) :
    singleShotFisherInfo lam₀ Tint k₀ δd =
      (-2 * lam₀ * Tint * k₀ ^ 2 * δd * bernoulliSurvivalProb lam₀ Tint k₀ δd) ^ 2 /
        (bernoulliSurvivalProb lam₀ Tint k₀ δd * (1 - bernoulliSurvivalProb lam₀ Tint k₀ δd)) := by
  have hP_pos : 0 < bernoulliSurvivalProb lam₀ Tint k₀ δd :=
    bernoulliSurvivalProb_pos lam₀ Tint k₀ δd
  have hP_lt : bernoulliSurvivalProb lam₀ Tint k₀ δd < 1 :=
    bernoulliSurvivalProb_lt_one hlam hT hk hδ
  have h1mP : 1 - bernoulliSurvivalProb lam₀ Tint k₀ δd ≠ 0 := sub_ne_zero.mpr hP_lt.ne'
  rw [singleShotFisherInfo_def]
  field_simp [hP_pos.ne', h1mP]
  norm_num

/-- Positivity of the single-shot Fisher information `I₁(δd) > 0` away from `δd = 0`. -/
theorem singleShotFisherInfo_pos {lam₀ Tint k₀ δd : ℝ}
    (hlam : 0 < lam₀) (hT : 0 < Tint) (hk : k₀ ≠ 0) (hδ : δd ≠ 0) :
    0 < singleShotFisherInfo lam₀ Tint k₀ δd := by
  have hP_pos : 0 < bernoulliSurvivalProb lam₀ Tint k₀ δd :=
    bernoulliSurvivalProb_pos lam₀ Tint k₀ δd
  have hP_lt : bernoulliSurvivalProb lam₀ Tint k₀ δd < 1 :=
    bernoulliSurvivalProb_lt_one hlam hT hk hδ
  rw [singleShotFisherInfo_def]
  have hsub : 0 < 1 - bernoulliSurvivalProb lam₀ Tint k₀ δd := sub_pos.mpr hP_lt
  positivity

/-- Weak-decay limit `lim_{δd → 0} I₁(δd) = 4 Λ₀ k₀² T_int` (`Manuscript.tex`, Eq. `eq:D3:I1`,
line 914). -/
theorem tendsto_singleShotFisherInfo_zero {lam₀ Tint k₀ : ℝ}
    (hlam : 0 < lam₀) (hT : 0 < Tint) (hk : k₀ ≠ 0) :
    Tendsto (singleShotFisherInfo lam₀ Tint k₀) (𝓝[≠] 0)
      (𝓝 (4 * lam₀ * k₀ ^ 2 * Tint)) := by
  set c : ℝ := lam₀ * Tint * k₀ ^ 2
  have hc : 0 < c := by positivity
  have hexp_deriv : Tendsto (fun u : ℝ ↦ (Real.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp t - 1)) (𝓝[≠] 0) (𝓝 1) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero] using Real.hasDerivAt_exp 0
    refine h0.congr (fun u ↦ ?_)
    ring
  have hinv : Tendsto (fun u : ℝ ↦ u / (Real.exp u - 1)) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
    simpa using hexp_deriv.inv₀ h1
  have hu_tendsto : Tendsto (fun δd : ℝ ↦ c * δd ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun δd : ℝ ↦ c * δd ^ 2) := by fun_prop
      have h0 : ContinuousAt (fun δd : ℝ ↦ c * δd ^ 2) 0 := hcont.continuousAt
      have hlim : Tendsto (fun δd : ℝ ↦ c * δd ^ 2) (𝓝 (0 : ℝ)) (𝓝 (c * (0 : ℝ) ^ 2)) := h0.tendsto
      have hzero : c * (0 : ℝ) ^ 2 = 0 := by ring
      rw [hzero] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δd hδ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hδ ⊢
      positivity
  have hcomp : Tendsto (fun δd : ℝ ↦ (c * δd ^ 2) / (Real.exp (c * δd ^ 2) - 1))
      (𝓝[≠] 0) (𝓝 1) :=
    hinv.comp hu_tendsto
  have hmul : Tendsto (fun δd : ℝ ↦ (4 * c) * ((c * δd ^ 2) / (Real.exp (c * δd ^ 2) - 1)))
      (𝓝[≠] 0) (𝓝 ((4 * c) * 1)) :=
    hcomp.const_mul (4 * c)
  have hlim_eq : (4 * c) * 1 = 4 * lam₀ * k₀ ^ 2 * Tint := by
    dsimp only [c]
    ring
  rw [hlim_eq] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δd hδ
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hδ
  set u : ℝ := c * δd ^ 2
  have hu_pos : 0 < u := by positivity
  have hexp_ne : Real.exp u - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu_pos).ne'
  have h1m_ne : 1 - Real.exp (-u) ≠ 0 := by
    rw [Real.exp_neg]
    have hgt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu_pos
    have hlt : (Real.exp u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    exact sub_ne_zero.mpr hlt.ne'
  have hP_eq : bernoulliSurvivalProb lam₀ Tint k₀ δd = Real.exp (-u) := by
    rw [bernoulliSurvivalProb_def]
    congr 1
    dsimp only [u, c]
    ring
  rw [singleShotFisherInfo_def, hP_eq, Real.exp_neg]
  field_simp [hexp_ne, h1m_ne, (Real.exp_pos u).ne']
  dsimp only [u, c]
  ring

/-- Product Bernoulli likelihood `L(x; p) = ∏_{i=1}^N p^{x_i} (1 - p)^{1 - x_i}` for `N`
independent survival measurements `x : Fin N → Bool`. -/
@[expose] def bernoulliProdProb (N : ℕ) (p : ℝ) (x : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, if x i then p else 1 - p

theorem bernoulliProdProb_def (N : ℕ) (p : ℝ) (x : Fin N → Bool) :
    bernoulliProdProb N p x = ∏ i : Fin N, if x i then p else 1 - p := rfl

/-- Expectation `𝔼_p[f] = ∑_x L(x; p) f(x)` under the `N`-trial product Bernoulli distribution. -/
@[expose] def bernoulliProdExpect (N : ℕ) (p : ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  ∑ x : Fin N → Bool, bernoulliProdProb N p x * f x

theorem bernoulliProdExpect_def (N : ℕ) (p : ℝ) (f : (Fin N → Bool) → ℝ) :
    bernoulliProdExpect N p f = ∑ x : Fin N → Bool, bernoulliProdProb N p x * f x := rfl

/-- Variance `Var_p(T) = 𝔼_p[(T - 𝔼_p[T])²]` of an estimator `T` under `N` i.i.d. Bernoulli
trials. -/
@[expose] def bernoulliProdVar (N : ℕ) (p : ℝ) (T : (Fin N → Bool) → ℝ) : ℝ :=
  bernoulliProdExpect N p (fun x ↦ (T x - bernoulliProdExpect N p T) ^ 2)

theorem bernoulliProdVar_def (N : ℕ) (p : ℝ) (T : (Fin N → Bool) → ℝ) :
    bernoulliProdVar N p T =
      bernoulliProdExpect N p (fun x ↦ (T x - bernoulliProdExpect N p T) ^ 2) := rfl

/-- Single-trial score function `s₁(b; δd) = ∂_{δd} log p(b; δd)`. -/
@[expose] noncomputable def bernoulliSingleScore (lam₀ Tint k₀ δd : ℝ) (b : Bool) : ℝ :=
  let P := bernoulliSurvivalProb lam₀ Tint k₀ δd
  let dP := -2 * lam₀ * Tint * k₀ ^ 2 * δd * P
  if b then dP / P else -dP / (1 - P)

/-- Total score function `s_N(x; δd) = ∑_{i=1}^N ∂_{δd} log p(x_i; δd)` for `N` i.i.d.
Bernoulli survival trials. -/
@[expose] noncomputable def bernoulliProdScore (N : ℕ) (lam₀ Tint k₀ δd : ℝ)
    (x : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, bernoulliSingleScore lam₀ Tint k₀ δd (x i)

theorem bernoulliProdScore_def (N : ℕ) (lam₀ Tint k₀ δd : ℝ) (x : Fin N → Bool) :
    bernoulliProdScore N lam₀ Tint k₀ δd x =
      ∑ i : Fin N, bernoulliSingleScore lam₀ Tint k₀ δd (x i) := rfl

/-- `N`-shot Fisher information `I_N(δd) = 𝔼_{δd}[s_N(X; δd)²]`. -/
@[expose] noncomputable def bernoulliProdFisherInfo (N : ℕ) (lam₀ Tint k₀ δd : ℝ) : ℝ :=
  bernoulliProdExpect N (bernoulliSurvivalProb lam₀ Tint k₀ δd)
    (fun x ↦ (bernoulliProdScore N lam₀ Tint k₀ δd x) ^ 2)

theorem bernoulliProdFisherInfo_def (N : ℕ) (lam₀ Tint k₀ δd : ℝ) :
    bernoulliProdFisherInfo N lam₀ Tint k₀ δd =
      bernoulliProdExpect N (bernoulliSurvivalProb lam₀ Tint k₀ δd)
        (fun x ↦ (bernoulliProdScore N lam₀ Tint k₀ δd x) ^ 2) := rfl

private lemma bernoulliProdProb_nonneg (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin N → Bool) :
    0 ≤ bernoulliProdProb N p x := by
  rw [bernoulliProdProb_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs <;> linarith

private lemma sum_bernoulliProdProb_eq_one (N : ℕ) (p : ℝ) :
    ∑ x : Fin N → Bool, bernoulliProdProb N p x = 1 := by
  induction N with
  | zero =>
    simp [bernoulliProdProb_def]
  | succ N ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) ↦ Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.consEquiv_apply,
      bernoulliProdProb_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ↓reduceIte,
      Bool.false_eq_true]
    simp only [← Finset.mul_sum, ← bernoulliProdProb_def, ih]
    ring

private lemma bernoulliSingleScore_expect_zero {lam₀ Tint k₀ δd : ℝ}
    (hlam : 0 < lam₀) (hT : 0 < Tint) (hk : k₀ ≠ 0) (hδ : δd ≠ 0) :
    let P := bernoulliSurvivalProb lam₀ Tint k₀ δd
    P * bernoulliSingleScore lam₀ Tint k₀ δd true +
      (1 - P) * bernoulliSingleScore lam₀ Tint k₀ δd false = 0 := by
  intro P
  have hP_pos : 0 < P := bernoulliSurvivalProb_pos lam₀ Tint k₀ δd
  have hP_lt : P < 1 := bernoulliSurvivalProb_lt_one hlam hT hk hδ
  have h1mP : 1 - P ≠ 0 := sub_ne_zero.mpr hP_lt.ne'
  simp only [bernoulliSingleScore, ↓reduceIte, Bool.false_eq_true]
  change P * ((-2 * lam₀ * Tint * k₀ ^ 2 * δd * P) / P) +
    (1 - P) * (-(-2 * lam₀ * Tint * k₀ ^ 2 * δd * P) / (1 - P)) = 0
  field_simp [hP_pos.ne', h1mP]
  ring

private lemma bernoulliSingleScore_sq_expect_eq {lam₀ Tint k₀ δd : ℝ}
    (hlam : 0 < lam₀) (hT : 0 < Tint) (hk : k₀ ≠ 0) (hδ : δd ≠ 0) :
    let P := bernoulliSurvivalProb lam₀ Tint k₀ δd
    P * (bernoulliSingleScore lam₀ Tint k₀ δd true) ^ 2 +
      (1 - P) * (bernoulliSingleScore lam₀ Tint k₀ δd false) ^ 2 =
    singleShotFisherInfo lam₀ Tint k₀ δd := by
  intro P
  have hP_pos : 0 < P := bernoulliSurvivalProb_pos lam₀ Tint k₀ δd
  have hP_lt : P < 1 := bernoulliSurvivalProb_lt_one hlam hT hk hδ
  have h1mP : 1 - P ≠ 0 := sub_ne_zero.mpr hP_lt.ne'
  rw [singleShotFisherInfo_eq_deriv_sq_div hlam hT hk hδ]
  simp only [bernoulliSingleScore, ↓reduceIte, Bool.false_eq_true]
  change P * ((-2 * lam₀ * Tint * k₀ ^ 2 * δd * P) / P) ^ 2 +
    (1 - P) * (-(-2 * lam₀ * Tint * k₀ ^ 2 * δd * P) / (1 - P)) ^ 2 =
    (-2 * lam₀ * Tint * k₀ ^ 2 * δd * P) ^ 2 / (P * (1 - P))
  field_simp [hP_pos.ne', h1mP]
  ring

private def insertBoolEquiv {N : ℕ} (i : Fin (N + 1)) :
    Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) where
  toFun p := i.insertNth p.1 p.2
  invFun x := (x i, i.removeNth x)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv x := Fin.insertNth_self_removeNth i x

private lemma bernoulliProdProb_insertBoolEquiv {N : ℕ} (p : ℝ) (i : Fin (N + 1))
    (b : Bool) (z : Fin N → Bool) :
    bernoulliProdProb (N + 1) p (insertBoolEquiv i (b, z)) =
      (if b then p else 1 - p) * bernoulliProdProb N p z := by
  simp only [bernoulliProdProb_def, insertBoolEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fin.insertNth_apply_succAbove]

private lemma bernoulliProdExpect_coord {N : ℕ} (p : ℝ) (i : Fin N) (g : Bool → ℝ) :
    bernoulliProdExpect N p (fun x ↦ g (x i)) = p * g true + (1 - p) * g false := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ M =>
    rw [bernoulliProdExpect_def, ← (insertBoolEquiv i).sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have happly : ∀ (b : Bool) (z : Fin M → Bool),
        bernoulliProdProb (M + 1) p (insertBoolEquiv i (b, z)) * g (insertBoolEquiv i (b, z) i) =
          (if b then p else 1 - p) * g b * bernoulliProdProb M p z := by
      intro b z
      rw [bernoulliProdProb_insertBoolEquiv]
      simp only [insertBoolEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same]
      ring
    simp only [happly, ↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum,
      sum_bernoulliProdProb_eq_one, mul_one]

private lemma bernoulliProdExpect_two_coords {N : ℕ} (p : ℝ) {i j : Fin N} (hij : i ≠ j)
    (g₁ g₂ : Bool → ℝ) :
    bernoulliProdExpect N p (fun x ↦ g₁ (x i) * g₂ (x j)) =
      (p * g₁ true + (1 - p) * g₁ false) * (p * g₂ true + (1 - p) * g₂ false) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ M =>
    obtain ⟨j', rfl⟩ : ∃ j' : Fin M, i.succAbove j' = j :=
      Fin.exists_succAbove_eq hij.symm
    rw [bernoulliProdExpect_def, ← (insertBoolEquiv i).sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have happly : ∀ (b : Bool) (z : Fin M → Bool),
        bernoulliProdProb (M + 1) p (insertBoolEquiv i (b, z)) *
            (g₁ (insertBoolEquiv i (b, z) i) * g₂ (insertBoolEquiv i (b, z) (i.succAbove j'))) =
          (if b then p else 1 - p) * g₁ b * (bernoulliProdProb M p z * g₂ (z j')) := by
      intro b z
      rw [bernoulliProdProb_insertBoolEquiv]
      simp only [insertBoolEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
      ring
    simp only [happly, ↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum]
    have hrec : ∑ z : Fin M → Bool, bernoulliProdProb M p z * g₂ (z j') =
        p * g₂ true + (1 - p) * g₂ false := by
      simpa [bernoulliProdExpect_def] using bernoulliProdExpect_coord p j' g₂
    rw [hrec]
    ring

/-- Additivity of Fisher information across `N` i.i.d. Bernoulli trials:
`I_N(δd) = N I₁(δd)` (`Manuscript.tex`, line 918). -/
theorem bernoulliProdFisherInfo_eq (N : ℕ) {lam₀ Tint k₀ δd : ℝ}
    (hlam : 0 < lam₀) (hT : 0 < Tint) (hk : k₀ ≠ 0) (hδ : δd ≠ 0) :
    bernoulliProdFisherInfo N lam₀ Tint k₀ δd =
      (N : ℝ) * singleShotFisherInfo lam₀ Tint k₀ δd := by
  set P := bernoulliSurvivalProb lam₀ Tint k₀ δd
  set s₁ := bernoulliSingleScore lam₀ Tint k₀ δd
  have hs_mean : P * s₁ true + (1 - P) * s₁ false = 0 :=
    bernoulliSingleScore_expect_zero hlam hT hk hδ
  have hs_var : P * (s₁ true) ^ 2 + (1 - P) * (s₁ false) ^ 2 =
      singleShotFisherInfo lam₀ Tint k₀ δd :=
    bernoulliSingleScore_sq_expect_eq hlam hT hk hδ
  rw [bernoulliProdFisherInfo_def, bernoulliProdExpect_def]
  have hsq : ∀ x : Fin N → Bool,
      (bernoulliProdScore N lam₀ Tint k₀ δd x) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, s₁ (x i) * s₁ (x j) := by
    intro x
    rw [bernoulliProdScore_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  simp only [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have houter :
      ∑ i : Fin N, ∑ x : Fin N → Bool, ∑ j : Fin N,
        bernoulliProdProb N P x * (s₁ (x i) * s₁ (x j)) =
      ∑ i : Fin N, singleShotFisherInfo lam₀ Tint k₀ δd := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have hdiag :
          ∑ x : Fin N → Bool, bernoulliProdProb N P x * (s₁ (x i) * s₁ (x i)) =
            bernoulliProdExpect N P (fun x ↦ (s₁ (x i)) ^ 2) := by
        simp only [bernoulliProdExpect_def, sq]
      rw [hdiag, bernoulliProdExpect_coord P i (fun b ↦ (s₁ b) ^ 2), hs_var]
    · intro j _ hji
      have hoff :
          ∑ x : Fin N → Bool, bernoulliProdProb N P x * (s₁ (x i) * s₁ (x j)) =
            bernoulliProdExpect N P (fun x ↦ s₁ (x i) * s₁ (x j)) := rfl
      rw [hoff, bernoulliProdExpect_two_coords P hji.symm s₁ s₁, hs_mean, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y ↦ ∏ i ∈ s, f i y)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a s)
    have hfs : HasDerivAt (fun y ↦ ∏ i ∈ s, f i y)
        (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hprod := hfa.mul hfs
    have hfun : (fun y ↦ ∏ i ∈ insert a s, f i y) =
        fun y ↦ f a y * ∏ i ∈ s, f i y := by
      ext y
      exact Finset.prod_insert ha
    rw [hfun]
    convert hprod using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : a ≠ i := (ne_of_mem_of_not_mem hi ha).symm
    rw [Finset.erase_insert_of_ne hia,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

private lemma hasDerivAt_bernoulliProdProb (N : ℕ) {lam₀ Tint k₀ δd : ℝ}
    (hlam : 0 < lam₀) (hT : 0 < Tint) (hk : k₀ ≠ 0) (hδ : δd ≠ 0)
    (x : Fin N → Bool) :
    HasDerivAt (fun θ ↦ bernoulliProdProb N (bernoulliSurvivalProb lam₀ Tint k₀ θ) x)
      (bernoulliProdProb N (bernoulliSurvivalProb lam₀ Tint k₀ δd) x *
        bernoulliProdScore N lam₀ Tint k₀ δd x) δd := by
  set P := bernoulliSurvivalProb lam₀ Tint k₀ δd
  have hP_pos : 0 < P := bernoulliSurvivalProb_pos lam₀ Tint k₀ δd
  have hP_lt : P < 1 := bernoulliSurvivalProb_lt_one hlam hT hk hδ
  have h1mP : 1 - P ≠ 0 := sub_ne_zero.mpr hP_lt.ne'
  have hP_deriv := bernoulliSurvivalProb_hasDerivAt lam₀ Tint k₀ δd
  have hfactor : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun θ ↦ if x i then bernoulliSurvivalProb lam₀ Tint k₀ θ
        else 1 - bernoulliSurvivalProb lam₀ Tint k₀ θ)
        ((if x i then P else 1 - P) * bernoulliSingleScore lam₀ Tint k₀ δd (x i)) δd := by
    intro i _
    cases hxi : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      convert (hasDerivAt_const δd (1 : ℝ)).sub hP_deriv using 1
      have h1mP' : 1 - bernoulliSurvivalProb lam₀ Tint k₀ δd ≠ 0 := h1mP
      simp only [bernoulliSingleScore, Bool.false_eq_true, ↓reduceIte]
      dsimp only [P]
      field_simp [h1mP']
      ring
    · simp only [↓reduceIte]
      convert hP_deriv using 1
      have hP_ne' : bernoulliSurvivalProb lam₀ Tint k₀ δd ≠ 0 := hP_pos.ne'
      simp only [bernoulliSingleScore, ↓reduceIte]
      dsimp only [P]
      field_simp [hP_ne']
  have hprod := hasDerivAt_finset_prod Finset.univ
    (fun i θ ↦ if x i then bernoulliSurvivalProb lam₀ Tint k₀ θ
      else 1 - bernoulliSurvivalProb lam₀ Tint k₀ θ)
    (fun i ↦ (if x i then P else 1 - P) * bernoulliSingleScore lam₀ Tint k₀ δd (x i))
    δd hfactor
  have hfun_eq :
      (fun θ ↦ bernoulliProdProb N (bernoulliSurvivalProb lam₀ Tint k₀ θ) x) =
      fun θ ↦ ∏ i ∈ (Finset.univ : Finset (Fin N)),
        if x i then bernoulliSurvivalProb lam₀ Tint k₀ θ
        else 1 - bernoulliSurvivalProb lam₀ Tint k₀ θ := rfl
  rw [hfun_eq]
  have hrew :
      (∑ i : Fin N,
        ((if x i then P else 1 - P) * bernoulliSingleScore lam₀ Tint k₀ δd (x i)) *
          ∏ j ∈ Finset.univ.erase i, if x j then P else 1 - P) =
      bernoulliProdProb N P x * bernoulliProdScore N lam₀ Tint k₀ δd x := by
    rw [bernoulliProdProb_def, bernoulliProdScore_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul_erase := Finset.mul_prod_erase Finset.univ
      (fun j ↦ if x j then P else 1 - P) (Finset.mem_univ i)
    rw [← hmul_erase]
    ring
  rw [hrew] at hprod
  exact hprod

/-- Exact finite-sample Cramér–Rao bound for `N ≥ 1` independent Bernoulli survival measurements:
`1 / (N I₁(δd)) ≤ Var_{δd}(T)` for any locally unbiased estimator `T`
(`Manuscript.tex`, line 918, Eq. `eq:D3:CRB`). -/
theorem bernoulli_cramerRao_bound {N : ℕ} (hN : 1 ≤ N) {lam₀ Tint k₀ δd : ℝ}
    (hlam : 0 < lam₀) (hT : 0 < Tint) (hk : k₀ ≠ 0) (hδ : δd ≠ 0)
    (T : (Fin N → Bool) → ℝ)
    (hunbiased : HasDerivAt
      (fun θ ↦ bernoulliProdExpect N (bernoulliSurvivalProb lam₀ Tint k₀ θ) T) 1 δd) :
    1 / ((N : ℝ) * singleShotFisherInfo lam₀ Tint k₀ δd) ≤
      bernoulliProdVar N (bernoulliSurvivalProb lam₀ Tint k₀ δd) T := by
  set P := bernoulliSurvivalProb lam₀ Tint k₀ δd
  have hP_pos : 0 < P := bernoulliSurvivalProb_pos lam₀ Tint k₀ δd
  have hP_lt : P < 1 := bernoulliSurvivalProb_lt_one hlam hT hk hδ
  have hsum_deriv :
      HasDerivAt (fun θ ↦ bernoulliProdExpect N (bernoulliSurvivalProb lam₀ Tint k₀ θ) T)
        (∑ x : Fin N → Bool,
          (bernoulliProdProb N P x * bernoulliProdScore N lam₀ Tint k₀ δd x) * T x) δd := by
    have hterm : ∀ x ∈ (Finset.univ : Finset (Fin N → Bool)),
        HasDerivAt (fun θ ↦ bernoulliProdProb N (bernoulliSurvivalProb lam₀ Tint k₀ θ) x * T x)
          ((bernoulliProdProb N P x * bernoulliProdScore N lam₀ Tint k₀ δd x) * T x) δd :=
      fun x _ ↦ (hasDerivAt_bernoulliProdProb N hlam hT hk hδ x).mul_const (T x)
    have hs := HasDerivAt.sum hterm
    have hfun :
        (fun θ ↦ bernoulliProdExpect N (bernoulliSurvivalProb lam₀ Tint k₀ θ) T) =
        ∑ x ∈ (Finset.univ : Finset (Fin N → Bool)),
          fun θ ↦ bernoulliProdProb N (bernoulliSurvivalProb lam₀ Tint k₀ θ) x * T x := by
      ext θ
      simp [bernoulliProdExpect_def]
    rw [hfun]
    exact hs
  have hcov_one :
      ∑ x : Fin N → Bool,
        bernoulliProdProb N P x * bernoulliProdScore N lam₀ Tint k₀ δd x * T x = 1 :=
    hsum_deriv.unique hunbiased
  have hscore_zero :
      ∑ x : Fin N → Bool,
        bernoulliProdProb N P x * bernoulliProdScore N lam₀ Tint k₀ δd x = 0 := by
    simp only [bernoulliProdScore_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ∑ x : Fin N → Bool,
        bernoulliProdProb N P x * bernoulliSingleScore lam₀ Tint k₀ δd (x i) =
        bernoulliProdExpect N P (fun x ↦ bernoulliSingleScore lam₀ Tint k₀ δd (x i)) := rfl
    rw [hi, bernoulliProdExpect_coord, bernoulliSingleScore_expect_zero hlam hT hk hδ]
  set μ : ℝ := bernoulliProdExpect N P T
  have hcov_centered :
      ∑ x : Fin N → Bool,
        bernoulliProdProb N P x * bernoulliProdScore N lam₀ Tint k₀ δd x * (T x - μ) = 1 := by
    have hsplit :
        ∑ x : Fin N → Bool,
          bernoulliProdProb N P x * bernoulliProdScore N lam₀ Tint k₀ δd x * (T x - μ) =
        (∑ x : Fin N → Bool,
          bernoulliProdProb N P x * bernoulliProdScore N lam₀ Tint k₀ δd x * T x) -
        μ * (∑ x : Fin N → Bool,
          bernoulliProdProb N P x * bernoulliProdScore N lam₀ Tint k₀ δd x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsplit, hcov_one, hscore_zero, mul_zero, sub_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
    (fun x ↦ Real.sqrt (bernoulliProdProb N P x) * bernoulliProdScore N lam₀ Tint k₀ δd x)
    (fun x ↦ Real.sqrt (bernoulliProdProb N P x) * (T x - μ))
  have hlhs :
      (∑ x : Fin N → Bool,
        (Real.sqrt (bernoulliProdProb N P x) * bernoulliProdScore N lam₀ Tint k₀ δd x) *
          (Real.sqrt (bernoulliProdProb N P x) * (T x - μ))) ^ 2 = 1 := by
    have hterm_eq : ∀ x : Fin N → Bool,
        (Real.sqrt (bernoulliProdProb N P x) * bernoulliProdScore N lam₀ Tint k₀ δd x) *
          (Real.sqrt (bernoulliProdProb N P x) * (T x - μ)) =
        bernoulliProdProb N P x * bernoulliProdScore N lam₀ Tint k₀ δd x * (T x - μ) := by
      intro x
      have hp_nonneg := bernoulliProdProb_nonneg N hP_pos.le hP_lt.le x
      calc
        (Real.sqrt (bernoulliProdProb N P x) * bernoulliProdScore N lam₀ Tint k₀ δd x) *
            (Real.sqrt (bernoulliProdProb N P x) * (T x - μ))
            = (Real.sqrt (bernoulliProdProb N P x) * Real.sqrt (bernoulliProdProb N P x)) *
                bernoulliProdScore N lam₀ Tint k₀ δd x * (T x - μ) := by ring
        _ = bernoulliProdProb N P x * bernoulliProdScore N lam₀ Tint k₀ δd x * (T x - μ) := by
            rw [Real.mul_self_sqrt hp_nonneg]
    simp only [hterm_eq, hcov_centered, one_pow]
  have hrhs1 :
      ∑ x : Fin N → Bool,
        (Real.sqrt (bernoulliProdProb N P x) * bernoulliProdScore N lam₀ Tint k₀ δd x) ^ 2 =
      (N : ℝ) * singleShotFisherInfo lam₀ Tint k₀ δd := by
    have hterm_eq : ∀ x : Fin N → Bool,
        (Real.sqrt (bernoulliProdProb N P x) * bernoulliProdScore N lam₀ Tint k₀ δd x) ^ 2 =
        bernoulliProdProb N P x * (bernoulliProdScore N lam₀ Tint k₀ δd x) ^ 2 := by
      intro x
      rw [mul_pow, Real.sq_sqrt (bernoulliProdProb_nonneg N hP_pos.le hP_lt.le x)]
    simp only [hterm_eq]
    rw [← bernoulliProdExpect_def, ← bernoulliProdFisherInfo_def,
      bernoulliProdFisherInfo_eq N hlam hT hk hδ]
  have hrhs2 :
      ∑ x : Fin N → Bool,
        (Real.sqrt (bernoulliProdProb N P x) * (T x - μ)) ^ 2 =
      bernoulliProdVar N P T := by
    have hterm_eq : ∀ x : Fin N → Bool,
        (Real.sqrt (bernoulliProdProb N P x) * (T x - μ)) ^ 2 =
        bernoulliProdProb N P x * (T x - μ) ^ 2 := by
      intro x
      rw [mul_pow, Real.sq_sqrt (bernoulliProdProb_nonneg N hP_pos.le hP_lt.le x)]
    simp only [hterm_eq]
    rfl
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hI_pos : 0 < singleShotFisherInfo lam₀ Tint k₀ δd :=
    singleShotFisherInfo_pos hlam hT hk hδ
  rw [div_le_iff₀' (mul_pos hN_pos hI_pos)]
  exact hcs

/-- Quantum-limited minimum resolvable displacement
`δd_min = (1 / (2 k₀)) √(1 / (Λ₀ T_int N))` in the weak-decay regime
(`Manuscript.tex`, lines 280–282 and Eq. `eq:D3:CRB`). -/
@[expose] noncomputable def cramerRaoMinDisplacement (N : ℕ) (lam₀ Tint k₀ : ℝ) : ℝ :=
  (1 / (2 * k₀)) * Real.sqrt (1 / (lam₀ * Tint * (N : ℝ)))

theorem cramerRaoMinDisplacement_def (N : ℕ) (lam₀ Tint k₀ : ℝ) :
    cramerRaoMinDisplacement N lam₀ Tint k₀ =
      (1 / (2 * k₀)) * Real.sqrt (1 / (lam₀ * Tint * (N : ℝ))) := rfl

/-- Exact inverse-Fisher identity `(δd_min)² = 1 / (N · 4 Λ₀ k₀² T_int)`. -/
theorem cramerRaoMinDisplacement_sq {N : ℕ} (hN : 1 ≤ N) {lam₀ Tint k₀ : ℝ}
    (hlam : 0 < lam₀) (hT : 0 < Tint) (hk : 0 < k₀) :
    (cramerRaoMinDisplacement N lam₀ Tint k₀) ^ 2 =
      1 / ((N : ℝ) * (4 * lam₀ * k₀ ^ 2 * Tint)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [cramerRaoMinDisplacement_def, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hk.ne', hlam.ne', hT.ne', hN_pos.ne']
  norm_num

/-- Benchmark ratio verification `2.20 × 10⁻⁶ ω₀ < Λ₀ < 2.21 × 10⁻⁶ ω₀` at the working point
`ω₀ = 2π × 5 GHz`, `g = 0.05 ω₀`, `λ = 0.001 ω₀`, `J = -0.005 ω₀`
(`Manuscript.tex`, line 858). -/
theorem benchmark_darkDecayPrefactor_div_omega_bounds :
    let ω₀ : ℝ := 2 * Real.pi * 5e9
    let g : ℝ := 0.05 * ω₀
    let lam : ℝ := 0.001 * ω₀
    let J : ℝ := -0.005 * ω₀
    2.20e-6 * ω₀ < darkDecayPrefactor ω₀ J g lam ∧
    darkDecayPrefactor ω₀ J g lam < 2.21e-6 * ω₀ := by
  intro ω₀ g lam J
  have hω : 0 < ω₀ := by dsimp only [ω₀]; positivity
  have hsimp : darkDecayPrefactor ω₀ J g lam =
      (2 * 0.05 ^ 2 * (-0.005) ^ 2 * 0.001 /
        ((-0.005) ^ 2 * 0.001 ^ 2 + (0.05 ^ 2 + 2 * (-0.005) - (-0.005) ^ 2) ^ 2)) * ω₀ := by
    rw [darkDecayPrefactor_def]
    dsimp only [g, lam, J]
    field_simp [hω.ne']
  rw [hsimp]
  refine ⟨mul_lt_mul_of_pos_right (by norm_num) hω, mul_lt_mul_of_pos_right (by norm_num) hω⟩

/-- Benchmark decay prefactor bounds `6.9 × 10⁴ < Λ₀ < 7.0 × 10⁴ s⁻¹`
(`Manuscript.tex`, line 283). -/
theorem benchmark_darkDecayPrefactor_bounds :
    let ω₀ : ℝ := 2 * Real.pi * 5e9
    let g : ℝ := 0.05 * ω₀
    let lam : ℝ := 0.001 * ω₀
    let J : ℝ := -0.005 * ω₀
    6.9e4 < darkDecayPrefactor ω₀ J g lam ∧
    darkDecayPrefactor ω₀ J g lam < 7.0e4 := by
  intro ω₀ g lam J
  obtain ⟨hlo, hhi⟩ := benchmark_darkDecayPrefactor_div_omega_bounds
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hω_lo : 2 * (3.1415 : ℝ) * 5e9 < ω₀ := by
    dsimp only [ω₀]
    nlinarith
  have hω_hi : ω₀ < 2 * (3.1416 : ℝ) * 5e9 := by
    dsimp only [ω₀]
    nlinarith
  have hlo' : 2.20e-6 * ω₀ < darkDecayPrefactor ω₀ J g lam := hlo
  have hhi' : darkDecayPrefactor ω₀ J g lam < 2.21e-6 * ω₀ := hhi
  refine ⟨?_, ?_⟩
  · have h1 : (6.9e4 : ℝ) < 2.20e-6 * (2 * 3.1415 * 5e9) := by norm_num
    nlinarith
  · have h2 : 2.21e-6 * (2 * 3.1416 * 5e9) < (7.0e4 : ℝ) := by norm_num
    nlinarith

/-- Benchmark displacement resolution `δd_min < 60 nm` for the `1 s` protocol
(`T_int = 1 s`, `N_rep = 10⁵`, `Manuscript.tex`, line 283). -/
theorem benchmark_cramerRaoMinDisplacement_oneSec :
    let ω₀ : ℝ := 2 * Real.pi * 5e9
    let g : ℝ := 0.05 * ω₀
    let lam : ℝ := 0.001 * ω₀
    let J : ℝ := -0.005 * ω₀
    let k₀ : ℝ := ω₀ / 299792458
    cramerRaoMinDisplacement 100000 (darkDecayPrefactor ω₀ J g lam) 1 k₀ < 60e-9 := by
  intro ω₀ g lam J k₀
  obtain ⟨hlam_lo, _⟩ := benchmark_darkDecayPrefactor_bounds
  have hlam_lo' : 6.9e4 < darkDecayPrefactor ω₀ J g lam := hlam_lo
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hk_lo : (104 : ℝ) < k₀ := by
    dsimp only [k₀, ω₀]
    linarith
  have hsq :
      Real.sqrt (1 / (darkDecayPrefactor ω₀ J g lam * 1 * (100000 : ℕ))) < 1 / 83000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hden : (83000 : ℝ) ^ 2 < darkDecayPrefactor ω₀ J g lam * 1 * (100000 : ℕ) := by
      norm_num
      linarith
    rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [cramerRaoMinDisplacement_def]
  have hk_inv : 1 / (2 * k₀) < 1 / 208 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc
    1 / (2 * k₀) * Real.sqrt (1 / (darkDecayPrefactor ω₀ J g lam * 1 * (100000 : ℕ)))
        < (1 / 208) * (1 / 83000) := by
          exact mul_lt_mul'' hk_inv hsq (by positivity) (Real.sqrt_nonneg _)
    _ < 60e-9 := by norm_num

/-- Benchmark displacement resolution `δd_min < 190 nm` for the high-speed protocol
(`T_int = 100 μs = 10⁻⁴ s`, `N_rep = 10⁸`, `Manuscript.tex`, line 285). -/
theorem benchmark_cramerRaoMinDisplacement_fast :
    let ω₀ : ℝ := 2 * Real.pi * 5e9
    let g : ℝ := 0.05 * ω₀
    let lam : ℝ := 0.001 * ω₀
    let J : ℝ := -0.005 * ω₀
    let k₀ : ℝ := ω₀ / 299792458
    cramerRaoMinDisplacement 100000000 (darkDecayPrefactor ω₀ J g lam) 1e-4 k₀ < 190e-9 := by
  intro ω₀ g lam J k₀
  obtain ⟨hlam_lo, _⟩ := benchmark_darkDecayPrefactor_bounds
  have hlam_lo' : 6.9e4 < darkDecayPrefactor ω₀ J g lam := hlam_lo
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hk_lo : (104 : ℝ) < k₀ := by
    dsimp only [k₀, ω₀]
    linarith
  have hsq :
      Real.sqrt (1 / (darkDecayPrefactor ω₀ J g lam * 1e-4 * (100000000 : ℕ))) < 1 / 26200 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hden : (26200 : ℝ) ^ 2 < darkDecayPrefactor ω₀ J g lam * 1e-4 * (100000000 : ℕ) := by
      norm_num
      linarith
    rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [cramerRaoMinDisplacement_def]
  have hk_inv : 1 / (2 * k₀) < 1 / 208 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc
    1 / (2 * k₀) * Real.sqrt (1 / (darkDecayPrefactor ω₀ J g lam * 1e-4 * (100000000 : ℕ)))
        < (1 / 208) * (1 / 26200) := by
          exact mul_lt_mul'' hk_inv hsq (by positivity) (Real.sqrt_nonneg _)
    _ < 190e-9 := by norm_num

/-- Lithographic tolerance band (`10⁻⁵ ≤ δd / d_node ≤ 10⁻⁴`, `ε = π r`): at the benchmark
parameters, `T_df(10⁻⁴) ∈ (120, 180) s` (`~2.4 min`), `T_df(10⁻⁵) ∈ (12000, 18000) s`
(`~4.06 hours`), and for every `r ∈ [10⁻⁵, 10⁻⁴]`, `T_df > 100 s` (exceeding the `20 μs`
circuit-QED readout duration `T_ro = 20 × 10⁻⁶ s`, `Manuscript.tex` line 273 & Fig. 3(b)). -/
theorem benchmark_Tdf_lithographic_tolerance :
    let ω₀ : ℝ := 2 * Real.pi * 5e9
    let g : ℝ := 0.05 * ω₀
    let lam : ℝ := 0.001 * ω₀
    let J : ℝ := -0.005 * ω₀
    (120 < (darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-4) ^ 2)⁻¹ ∧
      (darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-4) ^ 2)⁻¹ < 180) ∧
    (12000 < (darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-5) ^ 2)⁻¹ ∧
      (darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-5) ^ 2)⁻¹ < 18000) ∧
    ∀ r ∈ Set.Icc (1e-5 : ℝ) 1e-4,
      (100 : ℝ) < (darkDecayPrefactor ω₀ J g lam * (Real.pi * r) ^ 2)⁻¹ := by
  intro ω₀ g lam J
  obtain ⟨hlam_lo, hlam_hi⟩ := benchmark_darkDecayPrefactor_bounds
  have hlam_lo' : (6.9e4 : ℝ) < darkDecayPrefactor ω₀ J g lam := hlam_lo
  have hlam_hi' : darkDecayPrefactor ω₀ J g lam < (7.0e4 : ℝ) := hlam_hi
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have h4_pos : 0 < darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-4) ^ 2 := by positivity
  have h4_lo : (1 / 180 : ℝ) < darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-4) ^ 2 := by
    have hmul : (6.9e4 : ℝ) * ((3.1415 : ℝ) * 1e-4) ^ 2 <
        darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-4) ^ 2 := by
      have hsq : ((3.1415 : ℝ) * 1e-4) ^ 2 < (Real.pi * 1e-4) ^ 2 := by nlinarith
      nlinarith
    linarith [show (1 / 180 : ℝ) < 6.9e4 * ((3.1415 : ℝ) * 1e-4) ^ 2 by norm_num]
  have h4_hi : darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-4) ^ 2 < 1 / 120 := by
    have hmul : darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-4) ^ 2 <
        (7.0e4 : ℝ) * ((3.1416 : ℝ) * 1e-4) ^ 2 := by
      have hsq : (Real.pi * 1e-4) ^ 2 < ((3.1416 : ℝ) * 1e-4) ^ 2 := by nlinarith
      nlinarith
    linarith [show (7.0e4 : ℝ) * ((3.1416 : ℝ) * 1e-4) ^ 2 < 1 / 120 by norm_num]
  have h5_eq : darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-5) ^ 2 =
      (darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-4) ^ 2) / 100 := by ring
  have h120 : (120 : ℝ) < (darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-4) ^ 2)⁻¹ := by
    rw [← one_div, lt_div_iff₀ h4_pos]
    linarith
  have h180 : (darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-4) ^ 2)⁻¹ < 180 := by
    rw [← one_div, div_lt_iff₀ h4_pos]
    linarith
  refine ⟨⟨h120, h180⟩, ⟨?_, ?_⟩, fun r hr ↦ ?_⟩
  · rw [h5_eq, inv_div, div_eq_mul_inv]
    linarith
  · rw [h5_eq, inv_div, div_eq_mul_inv]
    linarith
  · have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    have hden_pos : 0 < darkDecayPrefactor ω₀ J g lam * (Real.pi * r) ^ 2 := by positivity
    have hsq : (Real.pi * r) ^ 2 ≤ (Real.pi * 1e-4) ^ 2 := by
      have h1 : Real.pi * r ≤ Real.pi * 1e-4 := mul_le_mul_of_nonneg_left hr.2 Real.pi_pos.le
      exact pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le hr_pos.le) h1 2
    have hle : darkDecayPrefactor ω₀ J g lam * (Real.pi * r) ^ 2 ≤
        darkDecayPrefactor ω₀ J g lam * (Real.pi * 1e-4) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (darkDecayPrefactor_nonneg ω₀ J g (by positivity))
    have hlt100 : darkDecayPrefactor ω₀ J g lam * (Real.pi * r) ^ 2 < 1 / 100 := by
      linarith
    rw [← one_div, lt_div_iff₀ hden_pos]
    linarith

/-- Unconditional joint-hypothesis non-vacuity witness exhibiting concrete physical parameters
and a Bell-violating single-excitation state satisfying all standing and local hypotheses. -/
theorem nonVacuityWitness :
    ∃ (ω₀ J g lam k₀ Tint : ℝ) (N : ℕ) (α₁ α₂ : ℂ),
      0 < ω₀ ∧ 0 < g ∧ 0 < lam ∧ J ≠ 0 ∧ 0 < k₀ ∧ 0 < Tint ∧ 1 ≤ N ∧
      ‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 ≤ 1 ∧
      2 < singleExcitationSmax (‖α₁‖ ^ 2) (‖α₂‖ ^ 2) := by
  refine ⟨10, -1, 1, 1, 1, 1, 1,
    ((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ), ?_⟩
  have hnorm : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    le_rfl, ?_, ?_⟩
  · rw [hnorm]
    norm_num
  · rw [singleExcitationSmax_def, hnorm]
    norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end

end Papers.arxiv_2508_07046
