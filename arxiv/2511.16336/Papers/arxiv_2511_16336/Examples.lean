module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "Regularized Multiobjective Optimization with
   Directionally Lipschitzian Data", arXiv:2511.16336, https://arxiv.org/abs/2511.16336v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_16336/README.md.
-/

public import Papers.arxiv_2511_16336.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Illustrative Examples and Counterexamples for Directionally Lipschitzian Data

Formalization of Examples `\ref{ex1}`, `\ref{ex(H)}`, and `\ref{exemplo3}` from Sections 3–4 of
Bento, Cruz Neto, Lopes, Mordukhovich, and Silva Filho (`arXiv:2511.16336`), including the
counterexample at `0` and global Lipschitz repair `exHG2` for Example `\ref{ex(H)}`:

- **Example `\ref{ex1}`**: `ex1Fun`, `ex1Dir`, continuity on `ℝ^n`, failure of local Lipschitzness
  at `0` for `0 < n`, directional Lipschitzness along `ex1Dir` at `0`, and global directional
  Lipschitzness on `ℝ^n`.
- **Example `\ref{ex(H)}`**: `exHF1`, `exHF2`, true singular-subdifferential, directional
  Lipschitzness (uniquely along `-1` at `0` for `exHF1`), and local Lipschitz assertions away from
  `0`, counterexamples at `0` (`¬ IsLocallyLipschitzAt`, `-1 ∈ ∂^∞ exHF2(0)`, failure of
  `\eqref{eq:qualification_condition}`, and failure of directional Lipschitzness along every unit
  direction), and the repaired globally Lipschitz function `exHG2` with the limiting
  subdifferential sum rule `exHF1_exHG2_sum_rule`.
- **Example `\ref{exemplo3}`**: `ex3F1`, `ex3F2`, `ex3F`, singular subdifferential calculations,
  global componentwise directional Lipschitzness, exact Pareto set `[-1, -1/2]`, and local
  Lipschitz continuity of `ex3F` along the Pareto set.

## Source correspondence & formalization notes

Anchored to `MainRevised.tex` (`arXiv:2511.16336v1`), Examples
`\ref{ex1}` (`\eqref{f-ex1}`), `\ref{ex(H)}`, and `\ref{exemplo3}`. For the counterexample and
repair of Example `\ref{ex(H)}`, see
`Papers/arxiv_2511_16336/README.md` (`## Formalization Notes`).
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2511_16336

/-! ### Private Analytic Helpers -/

private lemma innerHorizonSubdiff_coe_eq_singleton_zero_of_lip {f : ℝ → ℝ} {x : ℝ}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) x = {0} := by
  ext g
  rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
    VariationalAnalysis.horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt hf,
    Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by simpa using congrArg (· (1 : ℝ)) h, fun h ↦ by simp [h]⟩

private lemma isLocallyLipschitzAt_of_hasStrictDerivAt {f : ℝ → ℝ} {d x : ℝ}
    (hd : HasStrictDerivAt f d x) : VariationalAnalysis.IsLocallyLipschitzAt f x := by
  let L : ℝ →L[ℝ] ℝ := (1 : ℝ →L[ℝ] ℝ).smulRight d
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hd.hasStrictFDerivAt.isLittleO.bound zero_lt_one)
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.2 ⟨‖L‖ + 1,
    VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
      ⟨by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr, fun y hy z hz ↦ ?_⟩⟩
  have hmem : (y, z) ∈ Metric.ball (x, x) r := by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz)
  have hbd : |f y - f z - L (y - z)| ≤ ‖y - z‖ := by
    simpa [L, one_mul, Real.norm_eq_abs] using hball hmem
  have h1 : |f y - f z| ≤ |f y - f z - L (y - z)| + |L (y - z)| := by
    simpa [sub_add_cancel] using abs_add_le (f y - f z - L (y - z)) (L (y - z))
  have h2 : |L (y - z)| ≤ ‖L‖ * ‖y - z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm (y - z)
  linarith

private lemma isLocallyLipschitzAt_of_eventuallyEq {f g : ℝ → ℝ} {x : ℝ}
    (heq : f =ᶠ[𝓝 x] g) (hg : VariationalAnalysis.IsLocallyLipschitzAt g x) :
    VariationalAnalysis.IsLocallyLipschitzAt f x := by
  obtain ⟨K, hK_nn, U, hU, hlip⟩ := hg
  refine ⟨K, hK_nn, U ∩ {y | f y = g y}, Filter.inter_mem hU heq, fun y hy z hz ↦ ?_⟩
  rw [hy.2, hz.2]; exact hlip y hy.1 z hz.1

private lemma hasDerivAt_mem_innerFrechetSubdiff_coe {f : ℝ → ℝ} {d x : ℝ}
    (hd : HasDerivAt f d x) :
    d ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  intro ε hε
  filter_upwards [hd.hasFDerivAt.isLittleO.bound hε] with y hy
  have hlin : (innerSL ℝ d) (y - x) = (ContinuousLinearMap.toSpanSingleton ℝ d) (y - x) := by
    simp [mul_comm]
  rw [Real.norm_eq_abs, ← hlin] at hy; linarith [(abs_le.1 hy).1]

private lemma nonneg_of_mem_innerFrechetSubdiff_of_monoOn {f : ℝ → ℝ} {a x d : ℝ}
    (hax : a < x) (hmono : ∀ u v, a ≤ u → u ≤ v → v ≤ x → f u ≤ f v)
    (hd : d ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x) : 0 ≤ d := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hd
  obtain ⟨_, _, δ, hδ, hball⟩ := hd.1, hd.2.1, hd.2.2 ε hε
  let s : ℝ := min (δ / 2) ((x - a) / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos (sub_pos.2 hax))
  have hs_lt_δ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ha_le : a ≤ x - s := by linarith [min_le_right (δ / 2) ((x - a) / 2)]
  have hineq := EReal.coe_le_coe_iff.1 (hball (x - s) (by
    rw [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, abs_of_pos hs_pos]; exact hs_lt_δ))
  simp only [EReal.toReal_coe, sub_sub_cancel_left, RCLike.inner_apply, conj_trivial,
    norm_neg, Real.norm_eq_abs, abs_of_pos hs_pos] at hineq
  have hf_le : f (x - s) ≤ f x := hmono (x - s) x ha_le (by linarith) le_rfl
  linarith [nonneg_of_mul_nonneg_right (by nlinarith : 0 ≤ s * (d + ε)) hs_pos]

private lemma sin_two_mul_nat_mul_pi (m : ℕ) :
    Real.sin (((2 * m : ℕ) : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi (2 * m)

private lemma cos_two_mul_nat_mul_pi (m : ℕ) :
    Real.cos (((2 * m : ℕ) : ℝ) * Real.pi) = 1 := by
  rw [Real.cos_nat_mul_pi, pow_mul]; norm_num

private lemma sin_add_two_mul_nat_mul_pi (θ : ℝ) (m : ℕ) :
    Real.sin (θ + ((2 * m : ℕ) : ℝ) * Real.pi) = Real.sin θ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : θ + ((2 * (m + 1) : ℕ) : ℝ) * Real.pi =
        (θ + ((2 * m : ℕ) : ℝ) * Real.pi + Real.pi) + Real.pi := by push_cast; ring
    rw [heq, Real.sin_add_pi, Real.sin_add_pi, neg_neg, ih]

private lemma hasStrictDerivAt_x_mul_sin_inv {x : ℝ} (hx : x ≠ 0) :
    HasStrictDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z * Real.sin (1 / z))
      ((1 / 2 : ℝ) * Real.sin (1 / x) - Real.cos (1 / x) / (2 * x)) x := by
  have hinv : HasStrictDerivAt (fun z : ℝ ↦ (1 : ℝ) / z) (-(1 / x ^ 2)) x := by
    simpa [one_div] using hasStrictDerivAt_inv hx
  convert ((hasStrictDerivAt_id x).const_mul (1 / 2 : ℝ)).mul
    ((Real.hasStrictDerivAt_sin (1 / x)).comp x hinv) using 1
  · ext z; simp [Function.comp_def]
  · simp only [Function.comp_apply, id_eq]; field_simp [hx]; ring

private lemma hasStrictDerivAt_x_sq_mul_sin_inv {x : ℝ} (hx : x ≠ 0) :
    HasStrictDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2 * Real.sin (1 / z))
      (x * Real.sin (1 / x) - (1 / 2 : ℝ) * Real.cos (1 / x)) x := by
  have hinv : HasStrictDerivAt (fun z : ℝ ↦ (1 : ℝ) / z) (-(1 / x ^ 2)) x := by
    simpa [one_div] using hasStrictDerivAt_inv hx
  convert ((hasStrictDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).mul
    ((Real.hasStrictDerivAt_sin (1 / x)).comp x hinv) using 1
  · ext z; simp [Function.comp_def]
  · simp only [Function.comp_apply]; field_simp [hx]; ring

/-! ### 1. Example `\ref{ex1}`: Sum of Cube Roots on `ℝ^n` -/

/-- Objective function `f(x) = ∑_{i=1}^n x_i^{1/3}` on `ℝ^n` from Example `\ref{ex1}`. -/
noncomputable def ex1Fun {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, VariationalAnalysis.realCbrt (x.ofLp i)

/-- Definitional unfolding of `ex1Fun`. -/
theorem ex1Fun_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ex1Fun x = ∑ i : Fin n, VariationalAnalysis.realCbrt (x.ofLp i) := by exact rfl

/-- Pointwise evaluation formula for `ex1Fun`. -/
@[simp, grind =]
theorem ex1Fun_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ex1Fun x = ∑ i : Fin n, VariationalAnalysis.realCbrt (x.ofLp i) := by exact rfl

/-- Unit direction `u = (-1/√n, ..., -1/√n)` on `ℝ^n` from Example `\ref{ex1}`. -/
noncomputable def ex1Dir {n : ℕ} : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ ↦ -(1 / Real.sqrt n)

/-- Definitional unfolding of `ex1Dir`. -/
theorem ex1Dir_def {n : ℕ} :
    (ex1Dir : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 fun _ ↦ -(1 / Real.sqrt n) := by
  exact rfl

/-- Coordinate evaluation formula for `ex1Dir`. -/
@[simp, grind =]
theorem ex1Dir_ofLp {n : ℕ} (i : Fin n) :
    (ex1Dir (n := n)).ofLp i = -(1 / Real.sqrt n) := by exact rfl

/-- `ex1Fun` is continuous on `ℝ^n`. -/
theorem continuous_ex1Fun {n : ℕ} : Continuous (ex1Fun (n := n)) := by
  classical
  have hsum : ∀ s : Finset (Fin n),
      Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ i ∈ s, VariationalAnalysis.realCbrt (x.ofLp i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (VariationalAnalysis.continuous_realCbrt.comp (EuclideanSpace.proj a).continuous).add ih
  exact hsum Finset.univ

/-- For `0 < n`, `ex1Fun` is not locally Lipschitz at `0`. -/
theorem not_isLocallyLipschitzAt_ex1Fun_zero {n : ℕ} (hn : 0 < n) :
    ¬ VariationalAnalysis.IsLocallyLipschitzAt (ex1Fun (n := n)) 0 := by
  intro hlip; obtain ⟨K, hK_nn, U, hU, hlipU⟩ := hlip
  let i₀ : Fin n := ⟨0, hn⟩
  let emb : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ WithLp.toLp 2 (Pi.single i₀ t)
  have hemb_zero : emb 0 = 0 := by ext i; simp [emb]
  have hemb_fun (t : ℝ) : ex1Fun (emb t) = VariationalAnalysis.realCbrt t := by
    rw [ex1Fun_apply, Finset.sum_eq_single i₀]
    · simp [emb]
    · intro i _ hi; simp [emb, hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hemb_norm (y z : ℝ) : ‖emb y - emb z‖ = |y - z| := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i₀]
    · simp [emb, Real.sqrt_sq_eq_abs]
    · intro i _ hi; simp [emb, hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hemb_cont : Continuous emb :=
    (Isometry.of_dist_eq fun y z ↦ by
      simpa [dist_eq_norm, Real.dist_eq] using hemb_norm y z).continuous
  apply VariationalAnalysis.not_isLocallyLipschitzAt_realCbrt_zero
  refine ⟨K, hK_nn, emb ⁻¹' U, hemb_cont.continuousAt.preimage_mem_nhds (hemb_zero ▸ hU), ?_⟩
  intro y hy z hz; rw [Real.norm_eq_abs, ← hemb_fun y, ← hemb_fun z, ← hemb_norm y z]
  exact hlipU (emb y) hy (emb z) hz

/-- For `0 < n`, `ex1Dir` has Euclidean norm `1`. -/
theorem norm_ex1Dir_eq_one {n : ℕ} (hn : 0 < n) : ‖ex1Dir (n := n)‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [EuclideanSpace.norm_eq]
  simp only [ex1Dir_ofLp, norm_neg, Real.norm_eq_abs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, one_div]
  rw [sq_abs, inv_pow, Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.sqrt_one]

private lemma isDirectionallyLipschitzAlongAt_ex1Fun {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun z ↦ (ex1Fun z : EReal)) x ex1Dir := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [VariationalAnalysis.isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le]
  refine ⟨Eventually.of_forall fun _ ↦ continuous_ex1Fun.continuousAt.lowerSemicontinuousAt,
    norm_ex1Dir_eq_one hn, 1 / (2 * Real.sqrt n), by positivity, 0, fun v hv z _ _ t ht ↦ ?_⟩
  have hle : ex1Fun (z + t • v) ≤ ex1Fun z := by
    refine Finset.sum_le_sum fun i _ ↦ VariationalAnalysis.strictMono_realCbrt.monotone ?_
    have hv_coord : |v.ofLp i - (ex1Dir (n := n)).ofLp i| < 1 / (2 * Real.sqrt n) := by
      have h1 : ‖v.ofLp i - (ex1Dir (n := n)).ofLp i‖ ≤ ‖v - ex1Dir‖ :=
        PiLp.norm_apply_le (v - ex1Dir) i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hv)
    have hv_neg : v.ofLp i < 0 := by
      rw [abs_lt, ex1Dir_ofLp] at hv_coord
      have hsq : 0 < 1 / (2 * Real.sqrt n) := by positivity
      linarith [show -(1 / Real.sqrt n) = -2 * (1 / (2 * Real.sqrt n)) by ring]
    have hmul_neg : t * v.ofLp i < 0 := mul_neg_of_pos_of_neg ht.1 hv_neg
    change z.ofLp i + t * v.ofLp i ≤ z.ofLp i; linarith
  linarith

/-- For `0 < n`, `ex1Fun` is directionally Lipschitzian at `0` along `ex1Dir`. -/
theorem isDirectionallyLipschitzAlongAt_ex1Fun_zero {n : ℕ} (hn : 0 < n) :
    VariationalAnalysis.IsDirectionallyLipschitzAlongAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦ (ex1Fun z : EReal)) 0 ex1Dir :=
  isDirectionallyLipschitzAlongAt_ex1Fun hn 0

/-- For `0 < n`, `ex1Fun` is globally directionally Lipschitzian on `ℝ^n`. -/
theorem isDirectionallyLipschitz_ex1Fun {n : ℕ} (hn : 0 < n) :
    VariationalAnalysis.IsDirectionallyLipschitz
      (fun z : EuclideanSpace ℝ (Fin n) ↦ (ex1Fun z : EReal)) :=
  fun x ↦ ⟨ex1Dir, isDirectionallyLipschitzAlongAt_ex1Fun hn x⟩

/-! ### 2. Example `\ref{ex(H)}`: True Claims, Counterexample at `0`, and Repair -/

/-- First component function `f₁(x) = x^{1/3}` from Example `\ref{ex(H)}`. -/
noncomputable def exHF1 (x : ℝ) : ℝ := VariationalAnalysis.realCbrt x

/-- Definitional unfolding of `exHF1`. -/
theorem exHF1_def (x : ℝ) : exHF1 x = VariationalAnalysis.realCbrt x := by exact rfl

/-- Pointwise evaluation formula for `exHF1`. -/
@[simp, grind =]
theorem exHF1_apply (x : ℝ) : exHF1 x = VariationalAnalysis.realCbrt x := by exact rfl

/-- Second component function `f₂(x) = (1/2) x sin(1/x)` for `x > 0`, `-x` for `x ≤ 0`,
from Example `\ref{ex(H)}`. -/
noncomputable def exHF2 (x : ℝ) : ℝ :=
  if 0 < x then (1 / 2 : ℝ) * x * Real.sin (1 / x) else -x

/-- Definitional unfolding of `exHF2`. -/
theorem exHF2_def (x : ℝ) :
    exHF2 x = if 0 < x then (1 / 2 : ℝ) * x * Real.sin (1 / x) else -x := by exact rfl

/-- Pointwise evaluation formula for `exHF2`. -/
@[simp, grind =]
theorem exHF2_apply (x : ℝ) :
    exHF2 x = if 0 < x then (1 / 2 : ℝ) * x * Real.sin (1 / x) else -x := by exact rfl

private lemma exHF2_of_pos {x : ℝ} (hx : 0 < x) :
    exHF2 x = (1 / 2 : ℝ) * x * Real.sin (1 / x) := by
  rw [exHF2_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma exHF2_of_nonpos {x : ℝ} (hx : x ≤ 0) : exHF2 x = -x := by
  rw [exHF2_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hx)

/-- `exHF1` is locally Lipschitz at every `x ≠ 0`. -/
theorem isLocallyLipschitzAt_exHF1_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    VariationalAnalysis.IsLocallyLipschitzAt exHF1 x :=
  VariationalAnalysis.isLocallyLipschitzAt_realCbrt_of_ne_zero hx

/-- At every `x ≠ 0`, `∂^∞ exHF1(x) = {0}`. -/
theorem innerHorizonSubdiff_exHF1_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (exHF1 z : EReal)) x = {0} :=
  innerHorizonSubdiff_coe_eq_singleton_zero_of_lip (isLocallyLipschitzAt_exHF1_of_ne_zero hx)

private lemma cbrt_horizon_ray_subset (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hpos_eq : ∀ x, 0 < x → f x = VariationalAnalysis.realCbrt x)
    (hev : ∀ k : ℕ, f =ᶠ[𝓝 (((k : ℝ) + 1)⁻¹ ^ 3)] VariationalAnalysis.realCbrt) :
    Set.Ici (0 : ℝ) ⊆ VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) 0 := by
  intro g hg; rw [Set.mem_Ici] at hg
  rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq]
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹ ^ 3
  let d : ℕ → ℝ := fun k ↦ (1 / 3 : ℝ) * ((k : ℝ) + 1) ^ 2
  let t : ℕ → ℝ := fun k ↦ if g = 0 then ((k : ℝ) + 1)⁻¹ ^ 3 else (3 * g) / ((k : ℝ) + 1) ^ 2
  have hu_pos (k : ℕ) : 0 < u k := by dsimp [u]; positivity
  have hinv_tendsto : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by simpa [u] using hinv_tendsto.pow 3
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, d, t, fun k ↦ ?_, ?_, fun k ↦ ?_,
    hu_tendsto, ?_, ?_⟩
  · dsimp [t]; split_ifs with hg0
    · positivity
    · have hg_pos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0); positivity
  · by_cases hg0 : g = 0
    · simp only [t, hg0, ↓reduceIte]; exact hu_tendsto
    · simp only [t, hg0, ↓reduceIte]
      have h0 : Tendsto (fun k : ℕ ↦ (3 * g) * ((k : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
        simpa using (hinv_tendsto.pow 2).const_mul (3 * g)
      exact h0.congr fun k ↦ by rw [div_eq_mul_inv, inv_pow]
  · have hd_raw := (VariationalAnalysis.hasDerivAt_realCbrt (hu_pos k).ne').congr_of_eventuallyEq
      (hev k)
    refine hasDerivAt_mem_innerFrechetSubdiff_coe ?_; convert hd_raw using 1
    rw [VariationalAnalysis.realCbrt_pow_three ((k : ℝ) + 1)⁻¹]
    dsimp [d]; field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
  · simp only [EReal.toReal_coe, hf0]
    have hlim := (VariationalAnalysis.continuous_realCbrt.tendsto 0).comp hu_tendsto
    rw [VariationalAnalysis.realCbrt_zero] at hlim
    exact hlim.congr fun k ↦ (hpos_eq (u k) (hu_pos k)).symm
  · by_cases hg0 : g = 0
    · subst hg0; simp only [t, ↓reduceIte, smul_eq_mul]
      have h0 : Tendsto (fun k : ℕ ↦ (1 / 3 : ℝ) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa using hinv_tendsto.const_mul (1 / 3 : ℝ)
      exact h0.congr fun k ↦ by dsimp [d]; field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      simp only [t, hg0, ↓reduceIte, smul_eq_mul]; dsimp [d]
      field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]

/-- At `x = 0`, `∂^∞ exHF1(0) = [0, ∞)`. -/
theorem innerHorizonSubdiff_exHF1_zero :
    VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (exHF1 z : EReal)) 0 = Set.Ici (0 : ℝ) := by
  refine Set.Subset.antisymm ?_
    (cbrt_horizon_ray_subset exHF1 VariationalAnalysis.realCbrt_zero (fun _ _ ↦ rfl)
      (fun _ ↦ EventuallyEq.rfl))
  intro g hg; rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq] at hg
  obtain ⟨_, _, u, d, t, ht_pos, _, hmem, _, _, htd⟩ := hg
  rw [Set.mem_Ici]; refine ge_of_tendsto' htd fun k ↦ ?_
  have hd_nn : 0 ≤ d k := nonneg_of_mem_innerFrechetSubdiff_of_monoOn (a := u k - 1)
    (by linarith) (fun p q _ hpq _ ↦ VariationalAnalysis.strictMono_realCbrt.monotone hpq) (hmem k)
  simpa [smul_eq_mul] using mul_nonneg (ht_pos k).le hd_nn

/-- `exHF1` is directionally Lipschitzian at `0` along `-1`. -/
theorem isDirectionallyLipschitzAlongAt_exHF1_zero_neg_one :
    VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun z ↦ (exHF1 z : EReal)) 0 (-1) :=
  VariationalAnalysis.isDirectionallyLipschitzAlongAt_realCbrt_zero_neg_one

/-- `exHF1` is not directionally Lipschitzian at `0` along `+1`, so `-1` is the unique unit
direction along which `exHF1` is directionally Lipschitzian at `0`. -/
theorem not_isDirectionallyLipschitzAlongAt_exHF1_zero_one :
    ¬ VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun z ↦ (exHF1 z : EReal)) 0 1 :=
  VariationalAnalysis.not_isDirectionallyLipschitzAlongAt_realCbrt_zero_one

/-- `exHF2` is locally Lipschitz at every `x ≠ 0`. -/
theorem isLocallyLipschitzAt_exHF2_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    VariationalAnalysis.IsLocallyLipschitzAt exHF2 x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · refine isLocallyLipschitzAt_of_eventuallyEq ?_
      (isLocallyLipschitzAt_of_hasStrictDerivAt (hasStrictDerivAt_id x).neg)
    filter_upwards [Iio_mem_nhds hneg] with y hy; exact exHF2_of_nonpos hy.le
  · refine isLocallyLipschitzAt_of_eventuallyEq ?_
      (isLocallyLipschitzAt_of_hasStrictDerivAt (hasStrictDerivAt_x_mul_sin_inv hx))
    filter_upwards [Ioi_mem_nhds hpos] with y hy; exact exHF2_of_pos hy

/-- At every `x ≠ 0`, `∂^∞ exHF2(x) = {0}`. -/
theorem innerHorizonSubdiff_exHF2_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (exHF2 z : EReal)) x = {0} :=
  innerHorizonSubdiff_coe_eq_singleton_zero_of_lip (isLocallyLipschitzAt_exHF2_of_ne_zero hx)

private lemma exHF2_node_zero (k : ℕ) :
    let x : ℝ := (2 * Real.pi * ((k : ℝ) + 1))⁻¹
    0 < x ∧ exHF2 x = 0 := by
  intro x; have hx : 0 < x := by dsimp [x]; positivity
  refine ⟨hx, ?_⟩; rw [exHF2_of_pos hx,
    show 1 / x = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi by
      dsimp [x]; push_cast; field_simp [Real.pi_ne_zero],
    sin_two_mul_nat_mul_pi, mul_zero]

private lemma exHF2_peak_val (k : ℕ) :
    let y : ℝ := (2 * Real.pi * ((k : ℝ) + 1) + Real.pi / 2)⁻¹
    0 < y ∧ exHF2 y = (1 / 2 : ℝ) * y := by
  intro y; have hy : 0 < y := by dsimp [y]; positivity
  refine ⟨hy, ?_⟩; rw [exHF2_of_pos hy,
    show 1 / y = Real.pi / 2 + ((2 * (k + 1) : ℕ) : ℝ) * Real.pi by
      dsimp [y]; push_cast; field_simp [Real.pi_ne_zero]; ring,
    sin_add_two_mul_nat_mul_pi, Real.sin_pi_div_two, mul_one]

private lemma exHF2_pi_node_zero (k : ℕ) :
    let w : ℝ := (2 * Real.pi * ((k : ℝ) + 1) + Real.pi)⁻¹
    0 < w ∧ exHF2 w = 0 := by
  intro w; have hw : 0 < w := by dsimp [w]; positivity
  refine ⟨hw, ?_⟩; rw [exHF2_of_pos hw,
    show 1 / w = Real.pi + ((2 * (k + 1) : ℕ) : ℝ) * Real.pi by
      dsimp [w]; push_cast; field_simp [Real.pi_ne_zero]; ring,
    sin_add_two_mul_nat_mul_pi, Real.sin_pi, mul_zero]

private lemma two_pi_node_lt_of_gt {r : ℝ} (hr : 0 < r) {k : ℕ}
    (hk : 1 / (2 * Real.pi * r) < (k : ℝ) + 1) :
    (2 * Real.pi * ((k : ℝ) + 1))⁻¹ < r := by
  have h1 : 1 < ((k : ℝ) + 1) * (2 * Real.pi * r) := (div_lt_iff₀ (by positivity)).1 hk
  exact inv_lt_of_inv_lt₀ hr (by rw [← one_div, div_lt_iff₀ hr]; linarith)

/-- Counterexample to Example `\ref{ex(H)}`: `exHF2` is not locally Lipschitz at `0`. -/
theorem not_isLocallyLipschitzAt_exHF2_zero :
    ¬ VariationalAnalysis.IsLocallyLipschitzAt exHF2 0 := by
  intro hlip; obtain ⟨K, _, U, hU, hlipU⟩ := hlip
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / (2 * Real.pi * r)) K)
  have hk_r : 1 / (2 * Real.pi * r) < (k : ℝ) + 1 :=
    (le_max_left _ _).trans_lt (hk.trans (by linarith))
  have hk_K : K < (k : ℝ) + 1 := (le_max_right _ _).trans_lt (hk.trans (by linarith))
  let x : ℝ := (2 * Real.pi * ((k : ℝ) + 1))⁻¹
  let y : ℝ := (2 * Real.pi * ((k : ℝ) + 1) + Real.pi / 2)⁻¹
  obtain ⟨hx_pos, hfx⟩ := exHF2_node_zero k; obtain ⟨hy_pos, hfy⟩ := exHF2_peak_val k
  have hy_lt_x : y < x :=
    (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith [Real.pi_pos])
  have hx_lt_r : x < r := two_pi_node_lt_of_gt hr hk_r
  have hineq := hlipU y (hball (Metric.mem_ball.2
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]; exact hy_lt_x.trans hx_lt_r)))
    x (hball (Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hx_lt_r)))
  rw [hfy, hfx, sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity),
    abs_of_neg (sub_neg.2 hy_lt_x), neg_sub,
    show x - y = (Real.pi / 2) * x * y by dsimp [x, y]; field_simp [Real.pi_ne_zero]; ring]
    at hineq
  have hKx : K * Real.pi * x < 1 := by
    dsimp [x]; rw [← div_eq_mul_inv, div_lt_one (by positivity)]; nlinarith [Real.pi_pos]
  nlinarith [hy_pos]

/-- Counterexample to Example `\ref{ex(H)}`: `-1 ∈ ∂^∞ exHF2(0)`. -/
theorem neg_one_mem_innerHorizonSubdiff_exHF2_zero :
    (-1 : ℝ) ∈ VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (exHF2 z : EReal)) 0 := by
  rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq]
  let u : ℕ → ℝ := fun k ↦ (2 * Real.pi * ((k : ℝ) + 1))⁻¹
  let d : ℕ → ℝ := fun k ↦ -Real.pi * ((k : ℝ) + 1)
  let t : ℕ → ℝ := fun k ↦ (Real.pi * ((k : ℝ) + 1))⁻¹
  have hinv_tendsto : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, d, t, fun k ↦ by dsimp [t]; positivity,
    ?_, fun k ↦ ?_, ?_, ?_, ?_⟩
  · have h0 : Tendsto (fun k : ℕ ↦ Real.pi⁻¹ * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using hinv_tendsto.const_mul Real.pi⁻¹
    exact h0.congr fun k ↦ by dsimp [t]; rw [mul_inv]
  · obtain ⟨hu_pos, _⟩ := exHF2_node_zero k
    have hev : exHF2 =ᶠ[𝓝 (u k)] fun z : ℝ ↦ (1 / 2 : ℝ) * z * Real.sin (1 / z) := by
      filter_upwards [Ioi_mem_nhds hu_pos] with z hz; exact exHF2_of_pos hz
    have hd_raw := (hasStrictDerivAt_x_mul_sin_inv hu_pos.ne').hasDerivAt.congr_of_eventuallyEq hev
    refine hasDerivAt_mem_innerFrechetSubdiff_coe ?_; convert hd_raw using 1
    have h1u : 1 / u k = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi := by
      dsimp [u]; push_cast; field_simp [Real.pi_ne_zero]
    rw [h1u, sin_two_mul_nat_mul_pi, cos_two_mul_nat_mul_pi]
    dsimp [u, d]; field_simp [Real.pi_ne_zero]; ring
  · have h0 : Tendsto (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using hinv_tendsto.const_mul (2 * Real.pi)⁻¹
    exact h0.congr fun k ↦ by dsimp [u]; field_simp [Real.pi_ne_zero]
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    obtain ⟨_, hfu⟩ := exHF2_node_zero k
    simp only [EReal.toReal_coe, exHF2_of_nonpos le_rfl, neg_zero]; exact hfu.symm
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    simp only [smul_eq_mul]; dsimp [t, d]; field_simp [Real.pi_ne_zero]

/-- Counterexample to Example `\ref{ex(H)}`: the singular qualification condition
`\eqref{eq:qualification_condition}` fails for `(exHF1, exHF2)` at `0` (`v₁ = 1`, `v₂ = -1`). -/
theorem not_qualification_exHF1_exHF2_zero :
    ¬ (∀ v₁ ∈ VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (exHF1 z : EReal)) 0,
        ∀ v₂ ∈ VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (exHF2 z : EReal)) 0,
          v₁ + v₂ = 0 → v₁ = 0 ∧ v₂ = 0) := by
  intro hqual
  have hv₁ : (1 : ℝ) ∈ VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (exHF1 z : EReal)) 0 := by
    rw [innerHorizonSubdiff_exHF1_zero]; norm_num
  have h0 := hqual 1 hv₁ (-1) neg_one_mem_innerHorizonSubdiff_exHF2_zero (by norm_num)
  norm_num at h0

private lemma not_exHF2_dirLip_of_node_peak {u : ℝ} (hu : u = -1 ∨ u = 1) :
    ¬ VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun z ↦ (exHF2 z : EReal)) 0 u := by
  intro hdir
  obtain ⟨_, _, δ, hδ, L, hbd⟩ :=
    VariationalAnalysis.isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le.1 hdir
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / (2 * Real.pi * δ)) L)
  have hk_δ : 1 / (2 * Real.pi * δ) < (k : ℝ) + 1 :=
    (le_max_left _ _).trans_lt (hk.trans (by linarith))
  have hk_L : L < (k : ℝ) + 1 := (le_max_right _ _).trans_lt (hk.trans (by linarith))
  have hf0 : exHF2 0 = 0 := by rw [exHF2_of_nonpos le_rfl]; ring
  have hcontr (v a b t : ℝ) (hv : v ∈ Metric.ball u δ) (ha0 : 0 < a) (hb0 : 0 < b)
      (ht : 0 < t) (haδ : a < δ) (htδ : t < δ) (hfa : exHF2 a = 0) (hfb : exHF2 b = (1 / 2 : ℝ) * b)
      (hstep : a + t • v = b) (hdif : t = (Real.pi / 2) * a * b)
      (hLa : Real.pi * a * L < 1) : False := by
    have hineq := hbd v hv a
      (Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero, abs_of_pos ha0]; exact haδ))
      (by rw [hfa, hf0]; exact Metric.mem_ball_self hδ) t ⟨ht, htδ.le⟩
    rw [hstep, hfb, hfa, sub_zero, hdif] at hineq
    have hle1 : 1 ≤ Real.pi * a * L := by nlinarith
    linarith
  let x : ℝ := (2 * Real.pi * ((k : ℝ) + 1))⁻¹
  let y : ℝ := (2 * Real.pi * ((k : ℝ) + 1) + Real.pi / 2)⁻¹
  let w : ℝ := (2 * Real.pi * ((k : ℝ) + 1) + Real.pi)⁻¹
  obtain ⟨hx_pos, hfx⟩ := exHF2_node_zero k; obtain ⟨hy_pos, hfy⟩ := exHF2_peak_val k
  obtain ⟨hw_pos, hfw⟩ := exHF2_pi_node_zero k
  have hy_lt_x : y < x :=
    (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith [Real.pi_pos])
  have hw_lt_y : w < y :=
    (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith [Real.pi_pos])
  have hx_lt_δ : x < δ := two_pi_node_lt_of_gt hδ hk_δ
  rcases hu with rfl | rfl
  · refine hcontr (-1) x y (x - y) (Metric.mem_ball_self hδ) hx_pos hy_pos (sub_pos.2 hy_lt_x)
      hx_lt_δ (by linarith) hfx hfy (by simp [smul_eq_mul])
      (by dsimp [x, y]; field_simp [Real.pi_ne_zero]; ring) ?_
    dsimp [x]; rw [mul_comm, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (by positivity)]
    nlinarith [Real.pi_pos]
  · refine hcontr 1 w y (y - w) (Metric.mem_ball_self hδ) hw_pos hy_pos (sub_pos.2 hw_lt_y)
      (hw_lt_y.trans (hy_lt_x.trans hx_lt_δ)) (by linarith [hy_lt_x.trans hx_lt_δ]) hfw hfy
      (by simp [smul_eq_mul]) (by dsimp [y, w]; field_simp [Real.pi_ne_zero]; ring) ?_
    dsimp [w]; rw [mul_comm, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (by positivity)]
    nlinarith [Real.pi_pos]

/-- Counterexample to Example `\ref{ex(H)}`: `exHF2` is not directionally Lipschitzian at `0`
along `-1`. -/
theorem not_isDirectionallyLipschitzAlongAt_exHF2_zero_neg_one :
    ¬ VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun z ↦ (exHF2 z : EReal)) 0 (-1) :=
  not_exHF2_dirLip_of_node_peak (Or.inl rfl)

/-- Counterexample to Example `\ref{ex(H)}`: `exHF2` is not directionally Lipschitzian at `0`
along `+1`. -/
theorem not_isDirectionallyLipschitzAlongAt_exHF2_zero_one :
    ¬ VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun z ↦ (exHF2 z : EReal)) 0 1 :=
  not_exHF2_dirLip_of_node_peak (Or.inr rfl)

/-- Counterexample to Example `\ref{ex(H)}`: `exHF2` is not directionally Lipschitzian at `0`
along any unit direction `u : ℝ`. -/
theorem not_isDirectionallyLipschitzAt_exHF2_zero :
    ¬ VariationalAnalysis.IsDirectionallyLipschitzAt (fun z ↦ (exHF2 z : EReal)) 0 := by
  rintro ⟨u, hu⟩
  have hnorm : |u| = 1 := by simpa [Real.norm_eq_abs] using hu.norm_eq_one
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hnorm with rfl | rfl
  · exact not_isDirectionallyLipschitzAlongAt_exHF2_zero_one hu
  · exact not_isDirectionallyLipschitzAlongAt_exHF2_zero_neg_one hu

/-- Repaired second component function `g₂(x) = (1/2) x^2 sin(1/x)` for `x > 0`, `-x` for `x ≤ 0`,
which is globally Lipschitz on `ℝ`. -/
noncomputable def exHG2 (x : ℝ) : ℝ :=
  if 0 < x then (1 / 2 : ℝ) * x ^ 2 * Real.sin (1 / x) else -x

/-- Definitional unfolding of `exHG2`. -/
theorem exHG2_def (x : ℝ) :
    exHG2 x = if 0 < x then (1 / 2 : ℝ) * x ^ 2 * Real.sin (1 / x) else -x := by exact rfl

/-- Pointwise evaluation formula for `exHG2`. -/
@[simp, grind =]
theorem exHG2_apply (x : ℝ) :
    exHG2 x = if 0 < x then (1 / 2 : ℝ) * x ^ 2 * Real.sin (1 / x) else -x := by exact rfl

private lemma exHG2_of_pos {x : ℝ} (hx : 0 < x) :
    exHG2 x = (1 / 2 : ℝ) * x ^ 2 * Real.sin (1 / x) := by
  rw [exHG2_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma exHG2_of_nonpos {x : ℝ} (hx : x ≤ 0) : exHG2 x = -x := by
  rw [exHG2_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hx)

private lemma continuousOn_exHG2_Icc : ContinuousOn exHG2 (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  have h0 : exHG2 0 = 0 := by rw [exHG2_of_nonpos le_rfl]; ring
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨min 1 (Real.sqrt (2 * ε)), lt_min zero_lt_one (Real.sqrt_pos.2 (by positivity)), ?_⟩
    intro y hy hdist
    rw [Real.dist_eq, sub_zero] at hdist; rw [Real.dist_eq, h0, sub_zero]
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · simpa [h0] using hε
    · rw [exHG2_of_pos hy_pos, abs_mul, abs_mul, abs_of_pos (by positivity),
        abs_of_pos (sq_pos_of_pos hy_pos)]
      have hy_lt : y < Real.sqrt (2 * ε) := by
        rw [abs_of_pos hy_pos] at hdist; exact hdist.trans_le (min_le_right _ _)
      have hsq : y ^ 2 < 2 * ε := by
        have h1 : y ^ 2 < Real.sqrt (2 * ε) ^ 2 := sq_lt_sq.2 (by
          rw [abs_of_pos hy_pos, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hy_lt)
        rwa [Real.sq_sqrt (by positivity)] at h1
      nlinarith [Real.abs_sin_le_one (1 / y)]
  · refine ContinuousAt.continuousWithinAt ?_
    have hev : exHG2 =ᶠ[𝓝 x] fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2 * Real.sin (1 / z) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with z hz; exact exHG2_of_pos hz
    exact ((hasStrictDerivAt_x_sq_mul_sin_inv
      hx_pos.ne').hasDerivAt.continuousAt).congr_of_eventuallyEq hev

private lemma exHG2_lipschitz_Ioo :
    ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1, |exHG2 y - exHG2 z| ≤ 2 * |y - z| := by
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt exHG2 (x * Real.sin (1 / x) - (1 / 2 : ℝ) * Real.cos (1 / x))
        (Set.Ioo (0 : ℝ) 1) x := by
    intro x hx
    have hev : exHG2 =ᶠ[𝓝 x] fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2 * Real.sin (1 / z) := by
      filter_upwards [Ioi_mem_nhds hx.1] with z hz; exact exHG2_of_pos hz
    exact ((hasStrictDerivAt_x_sq_mul_sin_inv hx.1.ne').hasDerivAt.congr_of_eventuallyEq
      hev).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ‖x * Real.sin (1 / x) - (1 / 2 : ℝ) * Real.cos (1 / x)‖ ≤ (2 : ℝ) := by
    intro x hx; rw [Real.norm_eq_abs]
    have h1 := abs_sub (x * Real.sin (1 / x)) ((1 / 2 : ℝ) * Real.cos (1 / x))
    rw [abs_mul, abs_mul, abs_of_pos hx.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    have hsin_nn := abs_nonneg (Real.sin (1 / x))
    nlinarith [Real.abs_sin_le_one (1 / x), Real.abs_cos_le_one (1 / x), hx.2]
  intro y hy z hz
  simpa [Real.norm_eq_abs] using
    (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hz hy

private lemma exHG2_lipschitz_Icc :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1, |exHG2 y - exHG2 z| ≤ 2 * |y - z| := by
  suffices hlt : ∀ y z, 0 ≤ y → y < z → z ≤ 1 → |exHG2 y - exHG2 z| ≤ 2 * |y - z| by
    intro y hy z hz; rcases lt_trichotomy y z with h1 | rfl | h2
    · exact hlt y z hy.1 h1 hz.2
    · simp
    · rw [abs_sub_comm (exHG2 y), abs_sub_comm y]; exact hlt z y hz.1 h2 hy.2
  intro y z hy0 hyz hz1
  let d : ℝ := z - y; have hd : 0 < d := sub_pos.2 hyz
  let u : ℕ → ℝ := fun k ↦ y + d / ((k : ℝ) + 3)
  let v : ℕ → ℝ := fun k ↦ z - d / ((k : ℝ) + 3)
  have hdiv_tendsto : Tendsto (fun k : ℕ ↦ d / ((k : ℝ) + 3)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h0 : Tendsto (fun k : ℕ ↦ d * ((k + 2 : ℕ) + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (hinv.comp (tendsto_add_atTop_nat 2)).const_mul d
    exact h0.congr fun k ↦ by push_cast; rw [div_eq_mul_inv]; ring
  have hu_tendsto : Tendsto u atTop (𝓝 y) := by simpa [u] using tendsto_const_nhds.add hdiv_tendsto
  have hv_tendsto : Tendsto v atTop (𝓝 z) := by simpa [v] using tendsto_const_nhds.sub hdiv_tendsto
  have hstep (k : ℕ) : 0 < d / ((k : ℝ) + 3) ∧ d / ((k : ℝ) + 3) < d :=
    ⟨div_pos hd (by linarith [Nat.cast_nonneg (α := ℝ) k]),
      div_lt_self hd (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hu_mem (k : ℕ) : u k ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [u]; linarith [(hstep k).1], by dsimp [u, d] at *; linarith [(hstep k).2]⟩
  have hv_mem (k : ℕ) : v k ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [v, d] at *; linarith [(hstep k).2], by dsimp [v]; linarith [(hstep k).1]⟩
  have hfy : Tendsto (fun k ↦ exHG2 (u k)) atTop (𝓝 (exHG2 y)) :=
    (continuousOn_exHG2_Icc y ⟨hy0, hyz.le.trans hz1⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto
        (Eventually.of_forall fun k ↦ Ioo_subset_Icc_self (hu_mem k)))
  have hfz : Tendsto (fun k ↦ exHG2 (v k)) atTop (𝓝 (exHG2 z)) :=
    (continuousOn_exHG2_Icc z ⟨hy0.trans hyz.le, hz1⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tendsto
        (Eventually.of_forall fun k ↦ Ioo_subset_Icc_self (hv_mem k)))
  exact le_of_tendsto_of_tendsto' (hfy.sub hfz).abs
    (((hu_tendsto.sub hv_tendsto).abs).const_mul 2) fun k ↦
      exHG2_lipschitz_Ioo (u k) (hu_mem k) (v k) (hv_mem k)

/-- The repaired function `exHG2` is locally Lipschitz at every `x : ℝ`. -/
theorem isLocallyLipschitzAt_exHG2 (x : ℝ) :
    VariationalAnalysis.IsLocallyLipschitzAt exHG2 x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · refine isLocallyLipschitzAt_of_eventuallyEq ?_
      (isLocallyLipschitzAt_of_hasStrictDerivAt (hasStrictDerivAt_id x).neg)
    filter_upwards [Iio_mem_nhds hneg] with y hy; exact exHG2_of_nonpos hy.le
  · refine ⟨2, by norm_num, Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one, fun y hy z hz ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy hz; rw [Real.norm_eq_abs]
    have h0 : exHG2 0 = 0 := by rw [exHG2_of_nonpos le_rfl]; ring
    have hcross {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : b < 0) :
        |exHG2 a - exHG2 b| ≤ 2 * |a - b| := by
      have h1 := exHG2_lipschitz_Icc a ⟨ha0, ha1⟩ 0 ⟨le_rfl, zero_le_one⟩
      rw [h0, sub_zero, sub_zero, abs_of_nonneg ha0] at h1
      rw [exHG2_of_nonpos hb0.le, sub_neg_eq_add, abs_of_pos (by linarith : 0 < a - b)]
      have htri : |exHG2 a + b| ≤ |exHG2 a| + |b| := abs_add_le _ _
      rw [abs_of_neg hb0] at htri; linarith
    rcases le_or_gt 0 y with hy0 | hy0 <;> rcases le_or_gt 0 z with hz0 | hz0
    · exact exHG2_lipschitz_Icc y ⟨hy0, hy.2.le⟩ z ⟨hz0, hz.2.le⟩
    · exact hcross hy0 hy.2.le hz0
    · rw [abs_sub_comm (exHG2 y), abs_sub_comm y]; exact hcross hz0 hz.2.le hy0
    · rw [exHG2_of_nonpos hy0.le, exHG2_of_nonpos hz0.le]
      have habs : |-y - -z| = |y - z| := by rw [← abs_neg (-y - -z)]; ring_nf
      rw [habs]; linarith [abs_nonneg (y - z)]
  · refine isLocallyLipschitzAt_of_eventuallyEq ?_
      (isLocallyLipschitzAt_of_hasStrictDerivAt (hasStrictDerivAt_x_sq_mul_sin_inv hpos.ne'))
    filter_upwards [Ioi_mem_nhds hpos] with y hy; exact exHG2_of_pos hy

/-- At every `x : ℝ`, `∂^∞ exHG2(x) = {0}`. -/
theorem innerHorizonSubdiff_exHG2 (x : ℝ) :
    VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (exHG2 z : EReal)) x = {0} :=
  innerHorizonSubdiff_coe_eq_singleton_zero_of_lip (isLocallyLipschitzAt_exHG2 x)

/-- The repaired function `exHG2` is directionally Lipschitzian at `0` along `-1`. -/
theorem isDirectionallyLipschitzAlongAt_exHG2_zero_neg_one :
    VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun z ↦ (exHG2 z : EReal)) 0 (-1) :=
  (isLocallyLipschitzAt_exHG2 0).isDirectionallyLipschitzAlongAt_coe (by norm_num)

/-- The singular qualification condition holds for `(exHF1, exHG2)` at every `x : ℝ`. -/
theorem qualification_exHF1_exHG2 (x : ℝ) :
    ∀ v₁ ∈ VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (exHF1 z : EReal)) x,
      ∀ v₂ ∈ VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (exHG2 z : EReal)) x,
        v₁ + v₂ = 0 → v₁ = 0 ∧ v₂ = 0 := by
  intro v₁ _ v₂ hv₂ hsum
  rw [innerHorizonSubdiff_exHG2 x, Set.mem_singleton_iff] at hv₂
  subst hv₂; rw [add_zero] at hsum; exact ⟨hsum, rfl⟩

/-- The limiting subdifferential sum rule holds for `(exHF1, exHG2)` at every `x : ℝ`. -/
theorem exHF1_exHG2_sum_rule (x : ℝ) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((exHF1 z + exHG2 z : ℝ) : EReal)) x ⊆
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (exHF1 z : EReal)) x +
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (exHG2 z : EReal)) x := by
  have hlsc : LowerSemicontinuous (fun z : ℝ ↦ (exHF1 z : EReal)) :=
    (continuous_coe_real_ereal.comp VariationalAnalysis.continuous_realCbrt).lowerSemicontinuous
  simpa only [EReal.coe_add] using
    VariationalAnalysis.innerLimitingSubdiff_add_coe_subset_of_lowerSemicontinuous hlsc
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_bot _) (isLocallyLipschitzAt_exHG2 x)

/-! ### 3. Example `\ref{exemplo3}`: Multiobjective Pareto Set in the Lipschitz Region -/

/-- First component function `f₁(x) = (x + 1)^2` from Example `\ref{exemplo3}`. -/
def ex3F1 (x : ℝ) : ℝ := (x + 1) ^ 2

/-- Definitional unfolding of `ex3F1`. -/
theorem ex3F1_def (x : ℝ) : ex3F1 x = (x + 1) ^ 2 := by exact rfl

/-- Pointwise evaluation formula for `ex3F1`. -/
@[simp, grind =]
theorem ex3F1_apply (x : ℝ) : ex3F1 x = (x + 1) ^ 2 := by exact rfl

/-- Second component function `f₂(x) = x^{1/3}` for `x > 0`, `x^2 + x` for `x ≤ 0`,
from Example `\ref{exemplo3}`. -/
noncomputable def ex3F2 (x : ℝ) : ℝ :=
  if 0 < x then VariationalAnalysis.realCbrt x else x ^ 2 + x

/-- Definitional unfolding of `ex3F2`. -/
theorem ex3F2_def (x : ℝ) :
    ex3F2 x = if 0 < x then VariationalAnalysis.realCbrt x else x ^ 2 + x := by exact rfl

/-- Pointwise evaluation formula for `ex3F2`. -/
@[simp, grind =]
theorem ex3F2_apply (x : ℝ) :
    ex3F2 x = if 0 < x then VariationalAnalysis.realCbrt x else x ^ 2 + x := by exact rfl

private lemma ex3F2_of_pos {x : ℝ} (hx : 0 < x) :
    ex3F2 x = VariationalAnalysis.realCbrt x := by
  rw [ex3F2_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma ex3F2_of_nonpos {x : ℝ} (hx : x ≤ 0) : ex3F2 x = x ^ 2 + x := by
  rw [ex3F2_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hx)

/-- Vector-valued objective mapping `F = (f₁, f₂) : ℝ → Fin 2 → ℝ` from Example `\ref{exemplo3}`. -/
noncomputable def ex3F (x : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then ex3F1 x else ex3F2 x

/-- Definitional unfolding of `ex3F`. -/
theorem ex3F_def (x : ℝ) (i : Fin 2) :
    ex3F x i = if i = 0 then ex3F1 x else ex3F2 x := by exact rfl

/-- Pointwise evaluation formula for `ex3F`. -/
@[simp, grind =]
theorem ex3F_apply (x : ℝ) (i : Fin 2) :
    ex3F x i = if i = 0 then ex3F1 x else ex3F2 x := by exact rfl

/-- `ex3F1` is locally Lipschitz at every `x : ℝ`. -/
theorem isLocallyLipschitzAt_ex3F1 (x : ℝ) :
    VariationalAnalysis.IsLocallyLipschitzAt ex3F1 x := by
  have hd : HasStrictDerivAt ex3F1 (2 * (x + 1)) x := by
    convert (hasStrictDerivAt_pow 2 (x + 1)).comp x ((hasStrictDerivAt_id x).add_const 1) using 1
    · ext z; simp [ex3F1_apply]
    · norm_num
  exact isLocallyLipschitzAt_of_hasStrictDerivAt hd

/-- At every `x : ℝ`, `∂^∞ ex3F1(x) = {0}`. -/
theorem innerHorizonSubdiff_ex3F1 (x : ℝ) :
    VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (ex3F1 z : EReal)) x = {0} :=
  innerHorizonSubdiff_coe_eq_singleton_zero_of_lip (isLocallyLipschitzAt_ex3F1 x)

/-- `ex3F2` is locally Lipschitz at every `x ≠ 0`. -/
theorem isLocallyLipschitzAt_ex3F2_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    VariationalAnalysis.IsLocallyLipschitzAt ex3F2 x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hd : HasStrictDerivAt (fun z : ℝ ↦ z ^ 2 + z) (2 * x + 1) x := by
      convert (hasStrictDerivAt_pow 2 x).add (hasStrictDerivAt_id x) using 1
      · ext z; simp [add_comm]
      · norm_num
    refine isLocallyLipschitzAt_of_eventuallyEq ?_ (isLocallyLipschitzAt_of_hasStrictDerivAt hd)
    filter_upwards [Iio_mem_nhds hneg] with y hy; exact ex3F2_of_nonpos hy.le
  · refine isLocallyLipschitzAt_of_eventuallyEq ?_
      (VariationalAnalysis.isLocallyLipschitzAt_realCbrt_of_ne_zero hx)
    filter_upwards [Ioi_mem_nhds hpos] with y hy; exact ex3F2_of_pos hy

/-- At every `x ≠ 0`, `∂^∞ ex3F2(x) = {0}`. -/
theorem innerHorizonSubdiff_ex3F2_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (ex3F2 z : EReal)) x = {0} :=
  innerHorizonSubdiff_coe_eq_singleton_zero_of_lip (isLocallyLipschitzAt_ex3F2_of_ne_zero hx)

private lemma ex3F2_monoOn_Ici :
    ∀ u v, (-1 / 2 : ℝ) ≤ u → u ≤ v → ex3F2 u ≤ ex3F2 v := by
  intro u v hu huv
  rcases le_or_gt u 0 with hu0 | hu0 <;> rcases le_or_gt v 0 with hv0 | hv0
  · rw [ex3F2_of_nonpos hu0, ex3F2_of_nonpos hv0]; nlinarith
  · rw [ex3F2_of_nonpos hu0, ex3F2_of_pos hv0]
    have hcbrt : 0 ≤ VariationalAnalysis.realCbrt v := by
      simpa using VariationalAnalysis.strictMono_realCbrt.monotone hv0.le
    nlinarith
  · linarith
  · rw [ex3F2_of_pos hu0, ex3F2_of_pos hv0]
    exact VariationalAnalysis.strictMono_realCbrt.monotone huv

/-- `ex3F2` is not locally Lipschitz at `0`. -/
theorem not_isLocallyLipschitzAt_ex3F2_zero :
    ¬ VariationalAnalysis.IsLocallyLipschitzAt ex3F2 0 := by
  intro hlip; obtain ⟨K, _, U, hU, hlipU⟩ := hlip
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  let M : ℝ := max K 0 + 1; have hM : 0 < M := by positivity
  let s : ℝ := min (min (1 / 2) (r / 2)) (1 / (2 * M))
  have hs_pos : 0 < s := lt_min (lt_min (by norm_num) (half_pos hr)) (by positivity)
  have hs_lt_one : s < 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hs3_le_s : s ^ 3 ≤ s := by nlinarith [sq_nonneg s]
  have hs3_lt_r : s ^ 3 < r :=
    hs3_le_s.trans_lt (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr))
  have hineq := hlipU (s ^ 3) (hball <| Metric.mem_ball.2 <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hs_pos 3)]; exact hs3_lt_r)
    0 (hball (Metric.mem_ball_self hr))
  rw [ex3F2_of_pos (pow_pos hs_pos 3), VariationalAnalysis.realCbrt_pow_three,
    ex3F2_of_nonpos le_rfl] at hineq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero,
    Real.norm_eq_abs, abs_of_pos hs_pos, abs_of_pos (pow_pos hs_pos 3)] at hineq
  have hMs : M * s ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le).trans_eq (by field_simp)
  have hKM : K ≤ M := (le_max_left K 0).trans (by dsimp [M]; linarith)
  have hKs3 : K * s ^ 3 < s := by
    have h1 : K * s ^ 3 ≤ M * s ^ 3 :=
      mul_le_mul_of_nonneg_right hKM (pow_nonneg hs_pos.le 3)
    have h2 : M * s ^ 3 = s * (s * (M * s)) := by ring
    have h3 : s * (M * s) ≤ 1 / 2 := by nlinarith
    nlinarith
  linarith

/-- At `x = 0`, `∂^∞ ex3F2(0) = [0, ∞)`. -/
theorem innerHorizonSubdiff_ex3F2_zero :
    VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (ex3F2 z : EReal)) 0 = Set.Ici (0 : ℝ) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro g hg; rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq] at hg
    obtain ⟨_, _, u, d, t, ht_pos, _, hmem, hu, _, htd⟩ := hg
    rw [Set.mem_Ici]; refine ge_of_tendsto htd ?_
    filter_upwards [hu.eventually (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))] with k hk
    have hd_nn : 0 ≤ d k := nonneg_of_mem_innerFrechetSubdiff_of_monoOn (a := -1 / 2) hk
      (fun p q hp hpq _ ↦ ex3F2_monoOn_Ici p q hp hpq) (hmem k)
    simpa [smul_eq_mul] using mul_nonneg (ht_pos k).le hd_nn
  · refine cbrt_horizon_ray_subset ex3F2 (by rw [ex3F2_of_nonpos le_rfl]; ring)
      (fun _ hx ↦ ex3F2_of_pos hx) (fun k ↦ ?_)
    filter_upwards [Ioi_mem_nhds (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ ^ 3)] with z hz
    exact ex3F2_of_pos hz

private lemma continuous_ex3F2 : Continuous ex3F2 := by
  have heq : ex3F2 = fun x ↦ if x ≤ 0 then x ^ 2 + x else VariationalAnalysis.realCbrt x := by
    ext x; rcases le_or_gt x 0 with hx | hx
    · rw [ex3F2_of_nonpos hx, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
    · rw [ex3F2_of_pos hx, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hx))]
  rw [heq]
  refine Continuous.if_le ((continuous_id.pow 2).add continuous_id)
    VariationalAnalysis.continuous_realCbrt continuous_id continuous_const ?_
  rintro x rfl; simp

/-- `ex3F2` is directionally Lipschitzian at `0` along `-1`. -/
theorem isDirectionallyLipschitzAlongAt_ex3F2_zero_neg_one :
    VariationalAnalysis.IsDirectionallyLipschitzAlongAt (fun z ↦ (ex3F2 z : EReal)) 0 (-1) := by
  rw [VariationalAnalysis.isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le]
  refine ⟨Eventually.of_forall fun _ ↦ continuous_ex3F2.continuousAt.lowerSemicontinuousAt,
    by norm_num, 1 / 8, by norm_num, 0, fun v hv z hz _ t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv hz
  have hstep : z + t • v ≤ z := by rw [smul_eq_mul]; nlinarith [ht.1]
  have hge : (-1 / 2 : ℝ) ≤ z + t • v := by rw [smul_eq_mul]; nlinarith [ht.1, ht.2]
  linarith [ex3F2_monoOn_Ici (z + t • v) z hge hstep]

/-- `ex3F` is globally componentwise directionally Lipschitzian on `ℝ`. -/
theorem isDirectionallyLipschitzVec_ex3F : IsDirectionallyLipschitzVec ex3F := by
  rw [isDirectionallyLipschitzVec_iff]; intro x; rw [isDirectionallyLipschitzVecAt_iff]; intro i
  fin_cases i
  · have h0 : (fun z : ℝ ↦ (ex3F z 0 : EReal)) = fun z : ℝ ↦ (ex3F1 z : EReal) := by
      ext z; simp [ex3F_apply]
    simpa [h0] using (isLocallyLipschitzAt_ex3F1 x).isDirectionallyLipschitzAt_coe
  · have h1 : (fun z : ℝ ↦ (ex3F z 1 : EReal)) = fun z : ℝ ↦ (ex3F2 z : EReal) := by
      ext z; simp [ex3F_apply]
    simp only [Fin.mk_one]; rw [h1]
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨-1, isDirectionallyLipschitzAlongAt_ex3F2_zero_neg_one⟩
    · exact (isLocallyLipschitzAt_ex3F2_of_ne_zero hx).isDirectionallyLipschitzAt_coe

/-- The exact Pareto optimal solution set of `ex3F` on `ℝ` is `[-1, -1/2]`. -/
theorem paretoArgmin_ex3F : paretoArgmin Set.univ ex3F = Set.Icc (-1 : ℝ) (-1 / 2) := by
  ext xBar
  rw [mem_paretoArgmin_iff, Multiobjective.isEfficient_iff, Set.mem_Icc]
  simp only [Set.mem_univ, true_and, forall_true_left, Pi.lt_def, Pi.le_def, Fin.forall_fin_two,
    Fin.exists_fin_two, ex3F_apply, ↓reduceIte, one_ne_zero]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx1, hx2⟩ u ⟨⟨hu0, hu1⟩, hor⟩ ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    refine h (-1) ⟨⟨by simp only [ex3F1_apply]; nlinarith, ?_⟩,
      Or.inl (by simp only [ex3F1_apply]; nlinarith)⟩
    rw [ex3F2_of_nonpos (by norm_num), ex3F2_of_nonpos (by linarith)]; nlinarith
  · by_contra hlt; push Not at hlt
    have h2 : ex3F2 (-1 / 2) < ex3F2 xBar := by
      rw [ex3F2_of_nonpos (by norm_num)]
      rcases le_or_gt xBar 0 with hx0 | hx0
      · rw [ex3F2_of_nonpos hx0]; nlinarith
      · rw [ex3F2_of_pos hx0]
        have hcbrt : 0 ≤ VariationalAnalysis.realCbrt xBar := by
          simpa using VariationalAnalysis.strictMono_realCbrt.monotone hx0.le
        nlinarith
    exact h (-1 / 2) ⟨⟨by simp only [ex3F1_apply]; nlinarith, h2.le⟩, Or.inr h2⟩
  · simp only [ex3F1_apply] at hu0
    have hu_le : u ≤ xBar := by nlinarith
    rw [ex3F2_of_nonpos (by linarith), ex3F2_of_nonpos (by linarith)] at hu1
    have hu_eq : u = xBar := by nlinarith
    subst hu_eq; rcases hor with hlt | hlt <;> exact lt_irrefl _ hlt

/-- Every coordinate of `ex3F` is locally Lipschitz at every Pareto optimal point. -/
theorem isLocallyLipschitzAt_ex3F_on_paretoArgmin {x : ℝ}
    (hx : x ∈ paretoArgmin Set.univ ex3F) (i : Fin 2) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ ex3F z i) x := by
  rw [paretoArgmin_ex3F, Set.mem_Icc] at hx
  fin_cases i
  · simpa [ex3F_apply] using isLocallyLipschitzAt_ex3F1 x
  · simpa [ex3F_apply] using isLocallyLipschitzAt_ex3F2_of_ne_zero (by linarith [hx.2])

end Papers.arxiv_2511_16336
