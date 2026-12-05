module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Cesar Jaramillo Quiceno, Plamen
   Neytchev Nechev, "On the Deformed Algebras Applications to Quantum Physics", arXiv:2504.04606
   (v1), https://arxiv.org/abs/2504.04606v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Symmetric
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Integral Equations and Symmetric $q$-Calculus Identities (Section 6)

Formalization of Section 6 (`\section{Integral equations}`, `Quantum-algebras.tex` L181–232) of
`arXiv:2504.04606v1` under standard Lean axioms:
1. Jackson harmonic oscillator ODE (L183–190): `IsSymmQHarmonicSol`, `symmQExp`, `symmQCos`,
   `symmQSin`.
2. FTC 1 (L193) & FTC 2 (L199–202): errata `literal_ftc1_fixed_upper_limit_false` and
   `literal_ftc2_without_f0_false`, with repairs `ftc1_repaired` and `ftc2_repaired`.
3. Antiderivative (L206): `symmJacksonAntideriv` and `symmQDeriv_symmJacksonAntideriv`.
4. Eq. (11) (L212–232): `eq11_nonunique_for_fixed_q_b`, `eq11_unique_forall_b`,
   `eq11_unique_fixed_b_forall_q`, and existence/differentiation equivalence.
-/

public section

namespace Papers.arxiv_2504_04606

open MeasureTheory SchwartzMap
open scoped Topology ContDiff

/-! ### 1. Symmetric $q$-harmonic oscillator ODE (L185–190) -/

/-- Solution predicate for $[D^{(q)}_x]^2 f(x) + a f(x) = 0$ (L185–187). -/
def IsSymmQHarmonicSol (q a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, QCalculus.symmQDeriv q (QCalculus.symmQDeriv q f) x + a * f x = 0

/-- Defining characterization of `IsSymmQHarmonicSol`. -/
theorem isSymmQHarmonicSol_def (q a : ℝ) (f : ℝ → ℝ) : IsSymmQHarmonicSol q a f ↔
    ∀ x : ℝ, QCalculus.symmQDeriv q (QCalculus.symmQDeriv q f) x + a * f x = 0 := Iff.rfl

private lemma symmQDeriv_const_mul_fn (q c : ℝ) (f : ℝ → ℝ) :
    QCalculus.symmQDeriv q (fun t ↦ c * f t) = fun x ↦ c * QCalculus.symmQDeriv q f x :=
  funext fun x ↦ if hx : x = 0 then by subst hx; rw [QCalculus.symmQDeriv_zero,
    QCalculus.symmQDeriv_zero, deriv_const_mul_field]
  else QCalculus.symmQDeriv_const_mul q c f hx

private lemma symmQDeriv_add_all (q : ℝ) {f g : ℝ → ℝ} (hf0 : DifferentiableAt ℝ f 0)
    (hg0 : DifferentiableAt ℝ g 0) (x : ℝ) : QCalculus.symmQDeriv q (fun t ↦ f t + g t) x =
    QCalculus.symmQDeriv q f x + QCalculus.symmQDeriv q g x :=
  if hx : x = 0 then by subst hx; rw [QCalculus.symmQDeriv_zero, QCalculus.symmQDeriv_zero,
    QCalculus.symmQDeriv_zero, deriv_fun_add hf0 hg0]
  else QCalculus.symmQDeriv_add q f g hx

/-- The zero function solves $[D^{(q)}_x]^2 f(x) + a f(x) = 0$. -/
theorem IsSymmQHarmonicSol.zero (q a : ℝ) : IsSymmQHarmonicSol q a (fun _ ↦ 0) := fun x ↦ by
  rw [show QCalculus.symmQDeriv q (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from
    funext (QCalculus.symmQDeriv_const q 0), QCalculus.symmQDeriv_const, mul_zero, add_zero]

/-- Scalar multiples of solutions remain solutions. -/
theorem IsSymmQHarmonicSol.const_mul {q a : ℝ} {f : ℝ → ℝ} (hf : IsSymmQHarmonicSol q a f)
    (c : ℝ) : IsSymmQHarmonicSol q a (fun x ↦ c * f x) := fun x ↦ by
  rw [symmQDeriv_const_mul_fn, symmQDeriv_const_mul_fn]; linear_combination c * hf x

/-- Sums of solutions remain solutions under differentiability at `0`. -/
theorem IsSymmQHarmonicSol.add {q a : ℝ} {f g : ℝ → ℝ} (hf : IsSymmQHarmonicSol q a f)
    (hg : IsSymmQHarmonicSol q a g) (hf0 : DifferentiableAt ℝ f 0) (hg0 : DifferentiableAt ℝ g 0)
    (hfd0 : DifferentiableAt ℝ (QCalculus.symmQDeriv q f) 0)
    (hgd0 : DifferentiableAt ℝ (QCalculus.symmQDeriv q g) 0) :
    IsSymmQHarmonicSol q a (fun x ↦ f x + g x) := fun x ↦ by
  rw [funext (symmQDeriv_add_all q hf0 hg0), symmQDeriv_add_all q hfd0 hgd0]
  linear_combination hf x + hg x

/-- Differences of solutions remain solutions under differentiability at `0`. -/
theorem IsSymmQHarmonicSol.sub {q a : ℝ} {f g : ℝ → ℝ} (hf : IsSymmQHarmonicSol q a f)
    (hg : IsSymmQHarmonicSol q a g) (hf0 : DifferentiableAt ℝ f 0) (hg0 : DifferentiableAt ℝ g 0)
    (hfd0 : DifferentiableAt ℝ (QCalculus.symmQDeriv q f) 0)
    (hgd0 : DifferentiableAt ℝ (QCalculus.symmQDeriv q g) 0) :
    IsSymmQHarmonicSol q a (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.const_mul (-1)) hf0
    (hg0.const_mul (-1)) hfd0 (by rw [symmQDeriv_const_mul_fn]; exact hgd0.const_mul (-1))

/-- Symmetric $q$-exponential $\sum_{k=0}^{\infty} x^k / [k]_q^{\mathrm{sym}}!$
(`Quantum-algebras.tex`, L183). -/
noncomputable def symmQExp (q x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ k / QCalculus.symmQFactorial q k

/-- Defining formula for `symmQExp`. -/
theorem symmQExp_def (q x : ℝ) :
    symmQExp q x = ∑' k : ℕ, x ^ k / QCalculus.symmQFactorial q k := by rw [symmQExp]

/-- `symmQExp q 0 = 1`. -/
@[simp] theorem symmQExp_zero (q : ℝ) : symmQExp q 0 = 1 := by
  rw [symmQExp_def, tsum_eq_single 0] <;> simp +contextual [zero_pow]

/-- Symmetric $q$-cosine $\sum_{k=0}^{\infty} (-a)^k x^{2k} / [2k]_q^{\mathrm{sym}}!$. -/
noncomputable def symmQCos (q a x : ℝ) : ℝ :=
  ∑' k : ℕ, (-a) ^ k * x ^ (2 * k) / QCalculus.symmQFactorial q (2 * k)

/-- Defining formula for `symmQCos`. -/
theorem symmQCos_def (q a x : ℝ) : symmQCos q a x =
    ∑' k : ℕ, (-a) ^ k * x ^ (2 * k) / QCalculus.symmQFactorial q (2 * k) := by rw [symmQCos]

/-- `symmQCos q a 0 = 1`. -/
@[simp] theorem symmQCos_zero (q a : ℝ) : symmQCos q a 0 = 1 := by
  rw [symmQCos_def, tsum_eq_single 0] <;> simp +contextual [zero_pow]

/-- Symmetric $q$-sine $\sum_{k=0}^{\infty} (-a)^k x^{2k+1} / [2k+1]_q^{\mathrm{sym}}!$. -/
noncomputable def symmQSin (q a x : ℝ) : ℝ :=
  ∑' k : ℕ, (-a) ^ k * x ^ (2 * k + 1) / QCalculus.symmQFactorial q (2 * k + 1)

/-- Defining formula for `symmQSin`. -/
theorem symmQSin_def (q a x : ℝ) : symmQSin q a x = ∑' k : ℕ,
    (-a) ^ k * x ^ (2 * k + 1) / QCalculus.symmQFactorial q (2 * k + 1) := by rw [symmQSin]

/-- `symmQSin q a 0 = 0`. -/
@[simp] theorem symmQSin_zero (q a : ℝ) : symmQSin q a 0 = 0 := by
  rw [symmQSin_def]; simp [zero_pow]

private lemma factorial_le_symmQFactorial {q : ℝ} (hq : 0 < q) (n : ℕ) :
    (n.factorial : ℝ) ≤ QCalculus.symmQFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm _ (n.factorial : ℝ),
      QCalculus.symmQFactorial_succ]
    refine mul_le_mul ih ?_ (by positivity) (QCalculus.symmQFactorial_pos hq n).le
    rcases n with _ | n
    · simp
    · by_cases hq1 : q = 1
      · subst hq1; simp
      · exact (QCalculus.lt_symmQInt_of_pos hq hq1 (by omega)).le

private lemma symmQSeries_summable {q : ℝ} (hq : 0 < q) (a x : ℝ) (p : ℕ) :
    Summable fun k : ℕ ↦ (-a) ^ k * x ^ (2 * k + p) / QCalculus.symmQFactorial q (2 * k + p) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (|a| * x ^ 2)).mul_left (|x| ^ p)) fun k ↦ ?_
  have hle := (Nat.cast_le.mpr (Nat.factorial_le (show k ≤ 2 * k + p by omega))).trans
    (factorial_le_symmQFactorial hq (2 * k + p))
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_of_nonneg (QCalculus.symmQFactorial_pos hq _).le, pow_add, pow_mul, sq_abs,
    mul_div_assoc', mul_pow]
  exact (div_le_div_of_nonneg_left (by positivity)
    (Nat.cast_pos.mpr (Nat.factorial_pos k)) hle).trans_eq' (by ring)

/-- Global convergence of `symmQExp q x` for `q > 0` and `x : ℝ`. -/
theorem symmQExp_summable {q : ℝ} (hq : 0 < q) (x : ℝ) :
    Summable fun k : ℕ ↦ x ^ k / QCalculus.symmQFactorial q k := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) fun k ↦ ?_
  rw [norm_div, norm_pow, Real.norm_eq_abs,
    Real.norm_of_nonneg (QCalculus.symmQFactorial_pos hq k).le]
  exact div_le_div_of_nonneg_left (by positivity)
    (Nat.cast_pos.mpr (Nat.factorial_pos k)) (factorial_le_symmQFactorial hq k)

/-- Global convergence of `symmQCos q a x` for `q > 0` and `a, x : ℝ`. -/
theorem symmQCos_summable {q : ℝ} (hq : 0 < q) (a x : ℝ) : Summable fun k : ℕ ↦
    (-a) ^ k * x ^ (2 * k) / QCalculus.symmQFactorial q (2 * k) := by
  simpa using symmQSeries_summable hq a x 0

/-- Global convergence of `symmQSin q a x` for `q > 0` and `a, x : ℝ`. -/
theorem symmQSin_summable {q : ℝ} (hq : 0 < q) (a x : ℝ) : Summable fun k : ℕ ↦
    (-a) ^ k * x ^ (2 * k + 1) / QCalculus.symmQFactorial q (2 * k + 1) :=
  symmQSeries_summable hq a x 1

private lemma symmQTail_hasDerivAt_zero {q : ℝ} (hq : 0 < q) (a : ℝ) (p : ℕ) :
    HasDerivAt (fun x ↦ ∑' k : ℕ, (-a) ^ (k + 1) * x ^ (2 * (k + 1) + p) /
      QCalculus.symmQFactorial q (2 * (k + 1) + p)) 0 0 := by
  let C : ℝ := ∑' k : ℕ, |a| ^ (k + 1) / (k.factorial : ℝ)
  have hC : Summable fun k : ℕ ↦ |a| ^ (k + 1) / (k.factorial : ℝ) := by
    simpa [pow_succ', mul_div_assoc'] using (Real.summable_pow_div_factorial |a|).mul_left |a|
  have hf0 : (∑' k : ℕ, (-a) ^ (k + 1) * (0 : ℝ) ^ (2 * (k + 1) + p) /
      QCalculus.symmQFactorial q (2 * (k + 1) + p)) = 0 := by simp [zero_pow]
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ <| by
    have hc : Continuous (fun x : ℝ ↦ C * |x|) := continuous_const.mul continuous_abs
    simpa using (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Filter.Tendsto (fun x : ℝ ↦ C * |x|) (𝓝[≠] 0) (nhds (C * |0|)))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos),
    self_mem_nhdsWithin] with x hx1 hx0
  have hx0' : x ≠ 0 := hx0
  have hs := (summable_nat_add_iff 1).mpr (symmQSeries_summable hq a x p)
  have hnf : ‖∑' k : ℕ, (-a) ^ (k + 1) * x ^ (2 * (k + 1) + p) /
      QCalculus.symmQFactorial q (2 * (k + 1) + p)‖ ≤ C * x ^ 2 := by
    rw [← tsum_mul_right]
    refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (fun k ↦ ?_)
      (hC.mul_right _))
    have hfac := (Nat.cast_le.mpr (Nat.factorial_le (show k ≤ 2 * (k + 1) + p by omega))).trans
      (factorial_le_symmQFactorial hq (2 * (k + 1) + p))
    have hxpow : |x| ^ (2 * (k + 1) + p) ≤ x ^ 2 := by
      rw [show 2 * (k + 1) + p = 2 + (2 * k + p) by omega, pow_add, ← sq_abs x]
      exact mul_le_of_le_one_right (sq_nonneg |x|) (pow_le_one₀ (abs_nonneg x)
        (by simpa [Real.dist_eq] using (Metric.mem_ball.mp hx1).le))
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg (QCalculus.symmQFactorial_pos hq _).le]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hxpow (by positivity))
      (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac).trans_eq (by ring)
  rw [sub_zero, slope_def_field, sub_zero, hf0, sub_zero, Real.norm_eq_abs, abs_div]
  calc |∑' k : ℕ, _| / |x| ≤ (C * x ^ 2) / |x| := by gcongr; simpa [Real.norm_eq_abs] using hnf
    _ = C * |x| := by rw [← sq_abs x]; field_simp [abs_ne_zero.mpr hx0']

private lemma symmQExpTail_hasDerivAt_zero {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun x ↦ ∑' k : ℕ, x ^ (k + 2) / QCalculus.symmQFactorial q (k + 2)) 0 0 := by
  let C : ℝ := ∑' k : ℕ, (1 : ℝ) ^ k / (k.factorial : ℝ)
  have hC : Summable fun k : ℕ ↦ (1 : ℝ) ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial 1
  have hf0 : (∑' k : ℕ, (0 : ℝ) ^ (k + 2) / QCalculus.symmQFactorial q (k + 2)) = 0 := by
    simp [zero_pow]
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ <| by
    have hc : Continuous (fun x : ℝ ↦ C * |x|) := continuous_const.mul continuous_abs
    simpa using (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Filter.Tendsto (fun x : ℝ ↦ C * |x|) (𝓝[≠] 0) (nhds (C * |0|)))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos),
    self_mem_nhdsWithin] with x hx1 hx0
  have hx0' : x ≠ 0 := hx0
  have hs := (summable_nat_add_iff 2).mpr (symmQExp_summable hq x)
  have hnf : ‖∑' k : ℕ, x ^ (k + 2) / QCalculus.symmQFactorial q (k + 2)‖ ≤ C * x ^ 2 := by
    rw [← tsum_mul_right]
    refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (fun k ↦ ?_)
      (hC.mul_right _))
    have hfac : (k.factorial : ℝ) ≤ QCalculus.symmQFactorial q (k + 2) :=
      (Nat.cast_le.mpr (Nat.factorial_le (by omega : k ≤ k + 2))).trans
        (factorial_le_symmQFactorial hq (k + 2))
    have hxpow : |x| ^ (k + 2) ≤ x ^ 2 := by
      rw [add_comm k 2, pow_add, ← sq_abs x]
      exact mul_le_of_le_one_right (sq_nonneg |x|) (pow_le_one₀ (abs_nonneg x)
        (by simpa [Real.dist_eq] using (Metric.mem_ball.mp hx1).le))
    rw [norm_div, norm_pow, Real.norm_eq_abs,
      Real.norm_of_nonneg (QCalculus.symmQFactorial_pos hq _).le]
    exact (div_le_div₀ (by positivity) hxpow (Nat.cast_pos.mpr (Nat.factorial_pos k))
      hfac).trans_eq (by ring)
  rw [sub_zero, slope_def_field, sub_zero, hf0, sub_zero, Real.norm_eq_abs, abs_div]
  calc |∑' k : ℕ, _| / |x| ≤ (C * x ^ 2) / |x| := by gcongr; simpa [Real.norm_eq_abs] using hnf
    _ = C * |x| := by rw [← sq_abs x]; field_simp [abs_ne_zero.mpr hx0']

/-- `symmQExp q` has classical derivative `1` at `x = 0` for `q > 0`. -/
theorem hasDerivAt_symmQExp_zero {q : ℝ} (hq : 0 < q) : HasDerivAt (symmQExp q) 1 0 := by
  have heq : symmQExp q = fun x ↦ 1 + x +
      ∑' k : ℕ, x ^ (k + 2) / QCalculus.symmQFactorial q (k + 2) := funext fun x ↦ by
    have h1 := (symmQExp_summable hq x).tsum_eq_zero_add
    have h2 := ((summable_nat_add_iff 1).mpr (symmQExp_summable hq x)).tsum_eq_zero_add
    rw [symmQExp_def, h1, h2]
    simp [QCalculus.symmQFactorial_zero, QCalculus.symmQFactorial_one_right, add_assoc]
  rw [heq]
  simpa [Pi.add_def] using
    ((hasDerivAt_id (0 : ℝ)).const_add 1).add (symmQExpTail_hasDerivAt_zero hq)

/-- `symmQCos q a` has classical derivative `0` at `x = 0` for `q > 0`. -/
theorem hasDerivAt_symmQCos_zero {q : ℝ} (hq : 0 < q) (a : ℝ) :
    HasDerivAt (symmQCos q a) 0 0 := by
  rw [show symmQCos q a = fun x ↦ 1 + ∑' k : ℕ, (-a) ^ (k + 1) * x ^ (2 * (k + 1) + 0) /
      QCalculus.symmQFactorial q (2 * (k + 1) + 0) from funext fun x ↦ by
    rw [symmQCos_def, (symmQCos_summable hq a x).tsum_eq_zero_add]; simp]
  exact (symmQTail_hasDerivAt_zero hq a 0).const_add 1

/-- `symmQSin q a` has classical derivative `1` at `x = 0` for `q > 0`. -/
theorem hasDerivAt_symmQSin_zero {q : ℝ} (hq : 0 < q) (a : ℝ) :
    HasDerivAt (symmQSin q a) 1 0 := by
  rw [show symmQSin q a = fun x ↦ x + ∑' k : ℕ, (-a) ^ (k + 1) * x ^ (2 * (k + 1) + 1) /
      QCalculus.symmQFactorial q (2 * (k + 1) + 1) from funext fun x ↦ by
    rw [symmQSin_def, (symmQSin_summable hq a x).tsum_eq_zero_add]; simp]
  simpa [Pi.add_def] using (hasDerivAt_id 0).add (symmQTail_hasDerivAt_zero hq a 1)

private lemma symmQDeriv_term_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (c : ℝ) {m : ℕ}
    (hm : m ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    QCalculus.symmQDeriv q (fun t ↦ c * t ^ m / QCalculus.symmQFactorial q m) x =
      c * x ^ (m - 1) / QCalculus.symmQFactorial q (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [show (fun t ↦ c * t ^ (k + 1) / QCalculus.symmQFactorial q (k + 1)) =
      fun t ↦ (c / QCalculus.symmQFactorial q (k + 1)) * t ^ (k + 1) from funext fun _ ↦ by ring,
    QCalculus.symmQDeriv_const_mul q _ _ hx, QCalculus.symmQDeriv_pow hq0.ne' hq1 (by linarith)
      (k + 1) (Or.inl hx), Nat.add_sub_cancel, QCalculus.symmQFactorial_succ]
  field_simp [(QCalculus.symmQInt_pos hq0 (Nat.succ_pos k)).ne']

/-- $D^{(q)}_x \cos_q(a; x) = -a \sin_q(a; x)$ for all `x : ℝ`, `q > 0`, `q ≠ 1`. -/
theorem symmQDeriv_symmQCos {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (a x : ℝ) :
    QCalculus.symmQDeriv q (symmQCos q a) x = -a * symmQSin q a x := by
  by_cases hx : x = 0
  · subst hx; rw [QCalculus.symmQDeriv_zero, (hasDerivAt_symmQCos_zero hq0 a).deriv,
      symmQSin_zero, mul_zero]
  · have hterm : ∀ m : ℕ, QCalculus.symmQDeriv q (fun t ↦ (-a) ^ (m + 1) * t ^ (2 * (m + 1)) /
        QCalculus.symmQFactorial q (2 * (m + 1))) x =
        -a * ((-a) ^ m * x ^ (2 * m + 1) / QCalculus.symmQFactorial q (2 * m + 1)) := fun m ↦ by
      rw [symmQDeriv_term_succ hq0 hq1 _ (by omega) hx,
        show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ']; ring
    have hs_shift : Summable fun m : ℕ ↦ QCalculus.symmQDeriv q
        (fun t ↦ (-a) ^ (m + 1) * t ^ (2 * (m + 1)) /
          QCalculus.symmQFactorial q (2 * (m + 1))) x :=
      ((symmQSin_summable hq0 a x).mul_left (-a)).congr fun m ↦ (hterm m).symm
    have hs : Summable fun k : ℕ ↦ QCalculus.symmQDeriv q
        (fun t ↦ (-a) ^ k * t ^ (2 * k) / QCalculus.symmQFactorial q (2 * k)) x :=
      (summable_nat_add_iff 1).mp hs_shift
    rw [QCalculus.symmQDeriv_of_ne_zero hx, symmQCos_def, symmQCos_def,
      ← (symmQCos_summable hq0 a (q * x)).tsum_sub (symmQCos_summable hq0 a (q⁻¹ * x)),
      div_eq_mul_inv _ ((q - q⁻¹) * x), ← tsum_mul_right,
      tsum_congr (g := fun k ↦ QCalculus.symmQDeriv q (fun t ↦ (-a) ^ k * t ^ (2 * k) /
        QCalculus.symmQFactorial q (2 * k)) x) fun k ↦ by
        simp only [QCalculus.symmQDeriv_of_ne_zero hx, div_eq_mul_inv],
      hs.tsum_eq_zero_add, show QCalculus.symmQDeriv q (fun t ↦ (-a) ^ 0 * t ^ (2 * 0) /
        QCalculus.symmQFactorial q (2 * 0)) x = 0 by simp [QCalculus.symmQDeriv_const],
      zero_add, tsum_congr hterm, tsum_mul_left, symmQSin_def]

/-- $D^{(q)}_x \sin_q(a; x) = \cos_q(a; x)$ for all `x : ℝ`, `q > 0`, `q ≠ 1`. -/
theorem symmQDeriv_symmQSin {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (a x : ℝ) :
    QCalculus.symmQDeriv q (symmQSin q a) x = symmQCos q a x := by
  by_cases hx : x = 0
  · subst hx
    rw [QCalculus.symmQDeriv_zero, (hasDerivAt_symmQSin_zero hq0 a).deriv, symmQCos_zero]
  · rw [QCalculus.symmQDeriv_of_ne_zero hx, symmQSin_def, symmQSin_def,
      ← (symmQSin_summable hq0 a (q * x)).tsum_sub (symmQSin_summable hq0 a (q⁻¹ * x)),
      div_eq_mul_inv _ ((q - q⁻¹) * x), ← tsum_mul_right, symmQCos_def]
    refine tsum_congr fun k ↦ ?_
    have hk := symmQDeriv_term_succ hq0 hq1 ((-a) ^ k) (m := 2 * k + 1) (by omega) hx
    rw [show 2 * k + 1 - 1 = 2 * k by omega, QCalculus.symmQDeriv_of_ne_zero hx,
      div_eq_mul_inv _ ((q - q⁻¹) * x)] at hk; exact hk

/-- `symmQCos q a` solves $[D^{(q)}_x]^2 f(x) + a f(x) = 0$ for `q ∈ (0, 1)`, `a : ℝ`. -/
theorem symmQCos_isSymmQHarmonicSol {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℝ) :
    IsSymmQHarmonicSol q a (symmQCos q a) := fun x ↦ by
  rw [show QCalculus.symmQDeriv q (symmQCos q a) = fun t ↦ -a * symmQSin q a t from
      funext (symmQDeriv_symmQCos hq0 hq1.ne a), symmQDeriv_const_mul_fn]; dsimp only
  rw [symmQDeriv_symmQSin hq0 hq1.ne a x]; ring

/-- `symmQSin q a` solves $[D^{(q)}_x]^2 f(x) + a f(x) = 0$ for `q ∈ (0, 1)`, `a : ℝ`. -/
theorem symmQSin_isSymmQHarmonicSol {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℝ) :
    IsSymmQHarmonicSol q a (symmQSin q a) := fun x ↦ by
  rw [show QCalculus.symmQDeriv q (symmQSin q a) = symmQCos q a from
      funext (symmQDeriv_symmQSin hq0 hq1.ne a), symmQDeriv_symmQCos hq0 hq1.ne a x]; ring

/-- Linear combinations `c₁ * symmQCos q a x + c₂ * symmQSin q a x` solve the harmonic ODE. -/
theorem symmQHarmonicSol_linear_comb {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a c₁ c₂ : ℝ) :
    IsSymmQHarmonicSol q a (fun x ↦ c₁ * symmQCos q a x + c₂ * symmQSin q a x) := by
  have hc := (hasDerivAt_symmQCos_zero hq0 a).differentiableAt
  have hs := (hasDerivAt_symmQSin_zero hq0 a).differentiableAt
  refine ((symmQCos_isSymmQHarmonicSol hq0 hq1 a).const_mul c₁).add
    ((symmQSin_isSymmQHarmonicSol hq0 hq1 a).const_mul c₂) (hc.const_mul c₁) (hs.const_mul c₂)
    ?_ ?_
  · rw [symmQDeriv_const_mul_fn, show QCalculus.symmQDeriv q (symmQCos q a) =
        fun x ↦ -a * symmQSin q a x from funext (symmQDeriv_symmQCos hq0 hq1.ne a)]
    exact (hs.const_mul (-a)).const_mul c₁
  · rw [symmQDeriv_const_mul_fn, show QCalculus.symmQDeriv q (symmQSin q a) = symmQCos q a from
      funext (symmQDeriv_symmQSin hq0 hq1.ne a)]; exact hc.const_mul c₂

/-- $D^{(q)}_x E_q(x) = E_q(x)$ for all `x : ℝ`, `q > 0`, `q ≠ 1`. -/
theorem symmQDeriv_symmQExp {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (x : ℝ) :
    QCalculus.symmQDeriv q (symmQExp q) x = symmQExp q x := by
  by_cases hx : x = 0
  · subst hx; rw [QCalculus.symmQDeriv_zero, (hasDerivAt_symmQExp_zero hq0).deriv, symmQExp_zero]
  · have hterm : ∀ m : ℕ, QCalculus.symmQDeriv q (fun t ↦ t ^ (m + 1) /
        QCalculus.symmQFactorial q (m + 1)) x = x ^ m / QCalculus.symmQFactorial q m := fun m ↦ by
      simpa using symmQDeriv_term_succ hq0 hq1 1 (m := m + 1) (by omega) hx
    have hs_shift : Summable fun m : ℕ ↦ QCalculus.symmQDeriv q (fun t ↦ t ^ (m + 1) /
        QCalculus.symmQFactorial q (m + 1)) x :=
      (symmQExp_summable hq0 x).congr fun m ↦ (hterm m).symm
    have hs : Summable fun k : ℕ ↦ QCalculus.symmQDeriv q (fun t ↦ t ^ k /
        QCalculus.symmQFactorial q k) x :=
      (summable_nat_add_iff 1).mp hs_shift
    rw [QCalculus.symmQDeriv_of_ne_zero hx, symmQExp_def, symmQExp_def,
      ← (symmQExp_summable hq0 (q * x)).tsum_sub (symmQExp_summable hq0 (q⁻¹ * x)),
      div_eq_mul_inv _ ((q - q⁻¹) * x), ← tsum_mul_right,
      tsum_congr (g := fun k ↦ QCalculus.symmQDeriv q (fun t ↦ t ^ k /
        QCalculus.symmQFactorial q k) x) fun k ↦ by
        simp only [QCalculus.symmQDeriv_of_ne_zero hx, div_eq_mul_inv],
      hs.tsum_eq_zero_add, show QCalculus.symmQDeriv q (fun t ↦ t ^ 0 /
        QCalculus.symmQFactorial q 0) x = 0 by simp [QCalculus.symmQDeriv_const],
      zero_add, tsum_congr hterm, symmQExp_def]

/-- $D^{(q)}_x E_q(c x) = c E_q(c x)$ for all `c, x : ℝ`, `q > 0`, `q ≠ 1`. -/
theorem symmQDeriv_symmQExp_scale {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (c x : ℝ) :
    QCalculus.symmQDeriv q (fun t ↦ symmQExp q (c * t)) x = c * symmQExp q (c * x) := by
  by_cases hx : x = 0
  · subst hx
    have hc0 : HasDerivAt (fun t : ℝ ↦ c * t) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    have hd : HasDerivAt (fun t ↦ symmQExp q (c * t)) (1 * c) 0 :=
      (by simpa using hasDerivAt_symmQExp_zero hq0 :
        HasDerivAt (symmQExp q) 1 (c * 0)).comp 0 hc0
    rw [QCalculus.symmQDeriv_zero, hd.deriv, one_mul, mul_zero, symmQExp_zero, mul_one]
  · rw [QCalculus.symmQDeriv_comp_mul_left q c (symmQExp q) hx, symmQDeriv_symmQExp hq0 hq1]

/-- `fun t ↦ symmQExp q (c * t)` solves $[D^{(q)}_x]^2 f(x) + (-c^2) f(x) = 0$
for `q ∈ (0, 1)`, `c : ℝ`. -/
theorem symmQExp_isSymmQHarmonicSol {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c : ℝ) :
    IsSymmQHarmonicSol q (-c ^ 2) (fun t ↦ symmQExp q (c * t)) := fun x ↦ by
  rw [show QCalculus.symmQDeriv q (fun t ↦ symmQExp q (c * t)) =
      fun t ↦ c * symmQExp q (c * t) from funext (symmQDeriv_symmQExp_scale hq0 hq1.ne c),
    symmQDeriv_const_mul_fn]; dsimp only
  rw [symmQDeriv_symmQExp_scale hq0 hq1.ne c x]; ring

/-! ### 2. First Fundamental Theorem of symmetric $q$-calculus (L193) -/

/-- Real Gaussian Schwartz function $x \mapsto e^{-x^2}$ used as a smooth test witness. -/
noncomputable def symmGaussian : 𝓢(ℝ, ℝ) :=
  (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM

/-- Defining formula for `symmGaussian`. -/
theorem symmGaussian_def : symmGaussian = (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ))
    (by norm_num)).postcompCLM Complex.reCLM := by rw [symmGaussian]

/-- Pointwise evaluation formula for `symmGaussian`. -/
@[simp] theorem symmGaussian_apply (x : ℝ) : symmGaussian x = Real.exp (-x ^ 2) := by
  rw [symmGaussian_def, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply]
  simp only [Complex.reCLM_apply, Real.norm_eq_abs, neg_mul, one_mul]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re, sq_abs]

/-- **Erratum (L193)**: Fixed `b` gives $D_x^{(q)} \int_0^b f\,d_q t = 0 \neq f(x)$ if
`f x ≠ 0`. -/
theorem literal_ftc1_fixed_upper_limit_false (q b x : ℝ) {f : ℝ → ℝ} (hx : f x ≠ 0) :
    QCalculus.symmQDeriv q (fun _ ↦ QCalculus.symmBaseJacksonIntegral q f b) x ≠ f x := by
  rw [QCalculus.symmQDeriv_const]; exact hx.symm

/-- Explicit Gaussian Schwartz witness refuting L193 for every `q, b : ℝ` at `x = 1`. -/
theorem literal_ftc1_fixed_upper_limit_gaussian_false (q b : ℝ) : QCalculus.symmQDeriv q
    (fun _ ↦ QCalculus.symmBaseJacksonIntegral q symmGaussian b) 1 ≠ symmGaussian 1 :=
  literal_ftc1_fixed_upper_limit_false q b 1
    (by rw [symmGaussian_apply]; exact (Real.exp_pos _).ne')

private lemma symmQ_geom_sum_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ q ^ (2 * n + 1)) ∧ (q⁻¹ - q) * ∑' n : ℕ, q ^ (2 * n + 1) = 1 := by
  have hq2 : q ^ 2 < 1 := by nlinarith
  rw [show (fun n : ℕ ↦ q ^ (2 * n + 1)) = fun n : ℕ ↦ q * (q ^ 2) ^ n from funext fun n ↦ by
    rw [pow_add, pow_mul, pow_one]; ring]
  refine ⟨(summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left q, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2]
  field_simp [hq0.ne', sub_ne_zero.mpr hq2.ne']

/-- At `x = 0`, the symmetric Jackson integral of `f` continuous at `0` has derivative `f 0`. -/
theorem hasDerivAt_symmBaseJacksonIntegral_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℝ → ℝ} (hf0 : ContinuousAt f 0) :
    HasDerivAt (QCalculus.symmBaseJacksonIntegral q f) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf0 (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun x hx0 hx_dist ↦ ?_⟩
  have hxne : x ≠ 0 := hx0
  have hdiff : ∀ n : ℕ, |f (x * q ^ (2 * n + 1)) - f 0| < ε / 2 := fun n ↦ by
    simpa [Real.dist_eq] using hδ (by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (pow_pos hq0 _)]
      exact (mul_le_of_le_one_right (abs_nonneg x) (pow_le_one₀ hq0.le hq1.le)).trans_lt
        (by simpa [Real.dist_eq] using hx_dist))
  obtain ⟨hgeom, hgeom_sum⟩ := symmQ_geom_sum_eq hq0 hq1
  have hsf := QCalculus.summable_symmBaseJacksonIntegral_of_bounded (q := q)
    (by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1) f x (M := |f 0| + ε / 2) fun n ↦ by
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (f (x * q ^ (2 * n + 1))) (f 0), hdiff n]
  have hs_diff : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * (f (x * q ^ (2 * n + 1)) - f 0) :=
    (hsf.sub (hgeom.mul_right (f 0))).congr fun n ↦ by ring
  have hslope : slope (QCalculus.symmBaseJacksonIntegral q f) 0 x - f 0 =
      (q⁻¹ - q) * ∑' n : ℕ, q ^ (2 * n + 1) * (f (x * q ^ (2 * n + 1)) - f 0) := by
    rw [slope_def_field, sub_zero, QCalculus.symmBaseJacksonIntegral_zero_right, sub_zero,
      QCalculus.symmBaseJacksonIntegral_def, show x * (q⁻¹ - q) * (∑' n : ℕ, q ^ (2 * n + 1) *
        f (x * q ^ (2 * n + 1))) / x = (q⁻¹ - q) * ∑' n : ℕ, q ^ (2 * n + 1) *
        f (x * q ^ (2 * n + 1)) by field_simp [hxne]]
    have hf0' : (q⁻¹ - q) * ∑' n : ℕ, q ^ (2 * n + 1) * f 0 = f 0 := by
      rw [tsum_mul_right, ← mul_assoc, hgeom_sum, one_mul]
    conv_lhs => rw [← hf0', ← mul_sub, ← hsf.tsum_sub (hgeom.mul_right (f 0))]
    exact congr_arg ((q⁻¹ - q) * ·) (tsum_congr fun n ↦ by ring)
  have hnorm : |∑' n : ℕ, q ^ (2 * n + 1) * (f (x * q ^ (2 * n + 1)) - f 0)| ≤
      (∑' n : ℕ, q ^ (2 * n + 1)) * (ε / 2) := by
    rw [← Real.norm_eq_abs, ← tsum_mul_right]
    refine (norm_tsum_le_tsum_norm hs_diff.norm).trans (hs_diff.norm.tsum_le_tsum (fun n ↦ ?_)
      (hgeom.mul_right (ε / 2)))
    rw [norm_mul, Real.norm_of_nonneg (pow_pos hq0 _).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hdiff n).le (pow_pos hq0 _).le
  have hpos : 0 < q⁻¹ - q := sub_pos.mpr ((one_lt_inv₀ hq0).mpr hq1 |>.trans_le' hq1.le)
  rw [Real.dist_eq, hslope, abs_mul, abs_of_pos hpos]
  calc (q⁻¹ - q) * |∑' n : ℕ, q ^ (2 * n + 1) * (f (x * q ^ (2 * n + 1)) - f 0)|
    _ ≤ (q⁻¹ - q) * ((∑' n : ℕ, q ^ (2 * n + 1)) * (ε / 2)) := by gcongr
    _ = ε / 2 := by rw [← mul_assoc, hgeom_sum, one_mul]
    _ < ε := half_lt_self hε

/-- Repaired First Fundamental Theorem at `x = 0` for any `f` continuous at `0`. -/
theorem symmQDeriv_symmBaseJacksonIntegral_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℝ → ℝ} (hf0 : ContinuousAt f 0) :
    QCalculus.symmQDeriv q (QCalculus.symmBaseJacksonIntegral q f) 0 = f 0 := by
  rw [QCalculus.symmQDeriv_zero]
  exact (hasDerivAt_symmBaseJacksonIntegral_zero hq0 hq1 hf0).deriv

private lemma summable_even_of_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ} {x M : ℝ}
    (hM : ∀ n : ℕ, |f (x * q ^ (2 * n))| ≤ M) :
    Summable fun n : ℕ ↦ q ^ (2 * n) * f (x * q ^ (2 * n)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (sq_nonneg q) (by nlinarith)).mul_right M) fun n ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hq0.le _), Real.norm_eq_abs]; nth_rw 1 [pow_mul]
  exact mul_le_mul le_rfl (hM n) (abs_nonneg _) (pow_nonneg (sq_nonneg q) n)

/-- Repaired First Fundamental Theorem away from `0` (`x ≠ 0`) for bounded functions. -/
theorem ftc1_repaired_of_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    {M : ℝ} (hM : ∀ t : ℝ, |f t| ≤ M) {x : ℝ} (hx : x ≠ 0) :
    QCalculus.symmQDeriv q (QCalculus.symmBaseJacksonIntegral q f) x = f x :=
  QCalculus.symmQDeriv_symmBaseJacksonIntegral hq0.ne' (by nlinarith) f hx
    (summable_even_of_bound hq0 hq1 fun _ ↦ hM _)

/-- **Repaired FTC 1**: For `q ∈ (0, 1)` and bounded `f` continuous at `0`,
$D^{(q)}_x \int_0^x f(t)\,d_q t = f(x)$ holds for all `x : ℝ` (including `x = 0`). -/
theorem ftc1_repaired {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hf0 : ContinuousAt f 0) {M : ℝ} (hM : ∀ t : ℝ, |f t| ≤ M) (x : ℝ) :
    QCalculus.symmQDeriv q (QCalculus.symmBaseJacksonIntegral q f) x = f x :=
  if hx : x = 0 then hx ▸ symmQDeriv_symmBaseJacksonIntegral_zero hq0 hq1 hf0
  else ftc1_repaired_of_ne_zero hq0 hq1 hM hx

/-- Repaired FTC 1 for any continuous function `f : ℝ → ℝ` at all `x : ℝ`. -/
theorem ftc1_repaired_of_continuous {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hf : Continuous f) (x : ℝ) :
    QCalculus.symmQDeriv q (QCalculus.symmBaseJacksonIntegral q f) x = f x := by
  by_cases hx : x = 0
  · subst hx; exact symmQDeriv_symmBaseJacksonIntegral_zero hq0 hq1 hf.continuousAt
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|x|) (b := |x|)).exists_bound_of_continuousOn
      hf.continuousOn
    refine QCalculus.symmQDeriv_symmBaseJacksonIntegral hq0.ne' (by nlinarith) f hx
      (summable_even_of_bound (M := M) hq0 hq1 fun n ↦ by
        simpa [Real.norm_eq_abs] using hM _ (abs_le.mp <| by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hq0.le _)]
          exact mul_le_of_le_one_right (abs_nonneg x) (pow_le_one₀ hq0.le hq1.le)))

/-- Repaired FTC 1 specialized to real Schwartz functions `f : 𝓢(ℝ, ℝ)`. -/
theorem ftc1_repaired_schwartz {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    QCalculus.symmQDeriv q (QCalculus.symmBaseJacksonIntegral q f) x = f x :=
  ftc1_repaired_of_continuous hq0 hq1 f.continuous x

/-! ### 3. Second Fundamental Theorem of symmetric $q$-calculus (L199–202) -/

/-- **Repaired FTC 2**: For `q ∈ (0, 1)` and `f` differentiable at `0`,
$\int_0^b D^{(q)}_x f(x)\,d_q x = f(b) - f(0)$ for all `b : ℝ`. -/
theorem ftc2_repaired {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hf0 : DifferentiableAt ℝ f 0) (b : ℝ) :
    QCalculus.symmBaseJacksonIntegral q (QCalculus.symmQDeriv q f) b = f b - f 0 :=
  QCalculus.symmBaseJacksonIntegral_symmQDeriv_of_differentiableAt_zero hq0.ne'
    (by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1) hf0 b

/-- Repaired FTC 2 specialized to real Schwartz functions `f : 𝓢(ℝ, ℝ)`. -/
theorem ftc2_repaired_schwartz {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : 𝓢(ℝ, ℝ)) (b : ℝ) :
    QCalculus.symmBaseJacksonIntegral q (QCalculus.symmQDeriv q f) b = f b - f 0 :=
  ftc2_repaired hq0 hq1 f.differentiableAt b

/-- **Erratum (L199–202)**: Literal $\int_0^b D^{(q)}_x f(x)\,d_q x = f(b)$ without `- f(0)`
fails on constants and on `symmGaussian : 𝓢(ℝ, ℝ)` for every `q ∈ (0, 1)` and `b : ℝ`. -/
theorem literal_ftc2_without_f0_false {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b : ℝ) :
    (QCalculus.symmBaseJacksonIntegral (1 / 2 : ℝ) (QCalculus.symmQDeriv (1 / 2) (fun _ ↦ 1)) 1 =
        0 ∧ (0 : ℝ) ≠ 1) ∧ QCalculus.symmBaseJacksonIntegral q (QCalculus.symmQDeriv q
          symmGaussian) b ≠ symmGaussian b := by
  refine ⟨QCalculus.symmBaseJacksonIntegral_symmQDeriv_const_witness, ?_⟩
  rw [ftc2_repaired_schwartz hq0 hq1 symmGaussian b]
  have h0 : symmGaussian 0 = 1 := by simp;
  linarith

/-! ### 4. Symmetric Jackson antiderivative formula (L206) -/

/-- Symmetric $q$-antiderivative $\int f(x)\,d_q x + C$ (`Quantum-algebras.tex`, L206). -/
noncomputable def symmJacksonAntideriv (q : ℝ) (f : ℝ → ℝ) (C x : ℝ) : ℝ :=
  QCalculus.symmBaseJacksonIntegral q f x + C

/-- Defining formula for `symmJacksonAntideriv`. -/
theorem symmJacksonAntideriv_def (q : ℝ) (f : ℝ → ℝ) (C x : ℝ) :
    symmJacksonAntideriv q f C x = QCalculus.symmBaseJacksonIntegral q f x + C := by
  rw [symmJacksonAntideriv]

/-- Pointwise evaluation formula for `symmJacksonAntideriv`. -/
@[simp] theorem symmJacksonAntideriv_apply (q : ℝ) (f : ℝ → ℝ) (C x : ℝ) :
    symmJacksonAntideriv q f C x = QCalculus.symmBaseJacksonIntegral q f x + C :=
  symmJacksonAntideriv_def q f C x

private lemma symmQDeriv_symmJacksonAntideriv_eq (q : ℝ) (f : ℝ → ℝ) (C x : ℝ) :
    QCalculus.symmQDeriv q (symmJacksonAntideriv q f C) x =
      QCalculus.symmQDeriv q (QCalculus.symmBaseJacksonIntegral q f) x := by
  rw [show symmJacksonAntideriv q f C = fun t ↦ QCalculus.symmBaseJacksonIntegral q f t + C from
    funext (symmJacksonAntideriv_apply q f C)]
  by_cases hx : x = 0
  · subst hx; rw [QCalculus.symmQDeriv_zero, QCalculus.symmQDeriv_zero, deriv_add_const]
  · rw [QCalculus.symmQDeriv_add q _ (fun _ ↦ C) hx, QCalculus.symmQDeriv_const, add_zero]

/-- Differentiation of `symmJacksonAntideriv` recovers `f x` at all `x : ℝ` (L206). -/
theorem symmQDeriv_symmJacksonAntideriv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hf0 : ContinuousAt f 0) {M : ℝ} (hM : ∀ t : ℝ, |f t| ≤ M) (C x : ℝ) :
    QCalculus.symmQDeriv q (symmJacksonAntideriv q f C) x = f x := by
  rw [symmQDeriv_symmJacksonAntideriv_eq]; exact ftc1_repaired hq0 hq1 hf0 hM x

/-- Antiderivative formula specialized to continuous functions `f : ℝ → ℝ`. -/
theorem symmQDeriv_symmJacksonAntideriv_of_continuous {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℝ → ℝ} (hf : Continuous f) (C x : ℝ) :
    QCalculus.symmQDeriv q (symmJacksonAntideriv q f C) x = f x := by
  rw [symmQDeriv_symmJacksonAntideriv_eq]; exact ftc1_repaired_of_continuous hq0 hq1 hf x

/-- Antiderivative formula specialized to Schwartz functions `f : 𝓢(ℝ, ℝ)`. -/
theorem symmQDeriv_symmJacksonAntideriv_schwartz {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (f : 𝓢(ℝ, ℝ)) (C x : ℝ) : QCalculus.symmQDeriv q (symmJacksonAntideriv q f C) x = f x :=
  symmQDeriv_symmJacksonAntideriv_of_continuous hq0 hq1 f.continuous C x

/-! ### 5. Integral equation `\eqref{eq:11}`: non-uniqueness & repairs (L212–232) -/

private lemma exists_schwartz_bump {c r : ℝ} (hr : 0 < r) :
    ∃ φ : 𝓢(ℝ, ℝ), φ c = 1 ∧ ∀ y, y ∉ Set.Ioo (c - r) (c + r) → φ y = 0 := by
  obtain ⟨g, hgt, hgc, hgcd, -, hgv⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Ioo_mem_nhds (sub_lt_self c hr) (lt_add_of_pos_right c hr))
  exact ⟨hgc.toSchwartzMap hgcd, by simpa using hgv, fun y hy ↦ by
    simpa using Function.notMem_support.mp fun hg ↦ hy (hgt (subset_tsupport g hg))⟩

/-- For fixed `q ∈ (0, 1)` and `b ≠ 0`, there is `h : 𝓢(ℝ, ℝ)` with zero integral on `[0, b]`
and `h (b * q) = 1`. -/
theorem exists_schwartz_symmBaseJacksonIntegral_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b : ℝ} (hb : b ≠ 0) :
    ∃ h : 𝓢(ℝ, ℝ), QCalculus.symmBaseJacksonIntegral q h b = 0 ∧ h (b * q) = 1 := by
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hq3 : q ^ 3 < q := by nlinarith
  have hq5 : q ^ 5 < q ^ 3 := by have : 0 < q ^ 3 := pow_pos hq0 3; nlinarith
  let r : ℝ := |b| * (q ^ 3 - q ^ 5) / 2
  have hr : 0 < r := mul_pos (mul_pos (abs_pos.mpr hb) (sub_pos.mpr hq5)) (by norm_num)
  obtain ⟨φ₀, hφ₀_val, hφ₀_out⟩ := exists_schwartz_bump (c := b * q) hr
  obtain ⟨φ₁, hφ₁_val, hφ₁_out⟩ := exists_schwartz_bump (c := b * q ^ 3) hr
  let h : 𝓢(ℝ, ℝ) := φ₀ - (q ^ 2)⁻¹ • φ₁
  have hnot : ∀ u v : ℝ, q ^ 3 - q ^ 5 ≤ |u - v| →
      b * v ∉ Set.Ioo (b * u - r) (b * u + r) := by
    intro u v huv hm
    have hlt : |b * u - b * v| < r := abs_lt.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have hge : 2 * r ≤ |b * u - b * v| := by
      rw [← mul_sub, abs_mul]
      exact (by dsimp [r]; ring : 2 * r = |b| * (q ^ 3 - q ^ 5)).trans_le
        (mul_le_mul_of_nonneg_left huv (abs_nonneg b))
    linarith
  have hh0 : h (b * q) = 1 := by
    change φ₀ (b * q) - (q ^ 2)⁻¹ * φ₁ (b * q) = 1
    rw [hφ₁_out _ (hnot (q ^ 3) q (by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hq3)]; nlinarith)),
      hφ₀_val, mul_zero, sub_zero]
  have hh1 : h (b * q ^ 3) = -(q ^ 2)⁻¹ := by
    change φ₀ (b * q ^ 3) - (q ^ 2)⁻¹ * φ₁ (b * q ^ 3) = -(q ^ 2)⁻¹
    rw [hφ₀_out _ (hnot q (q ^ 3) (by rw [abs_of_pos (sub_pos.mpr hq3)]; nlinarith)),
      hφ₁_val, zero_sub, mul_one]
  refine ⟨h, ?_, hh0⟩
  rw [QCalculus.symmBaseJacksonIntegral_def, tsum_eq_sum (s := Finset.range 2) fun n hn ↦ ?_,
    Finset.sum_range_succ, Finset.sum_range_one]
  · simp only [mul_zero, zero_add, pow_one, mul_one, hh0, hh1]
    rw [show q + q ^ (2 + 1) * -(q ^ 2)⁻¹ = 0 by field_simp [hq0.ne']; ring, mul_zero]
  · have hn2 : 2 ≤ n := Finset.mem_range.not.mp hn |> not_lt.mp
    have hp : q ^ (2 * n + 1) ≤ q ^ 5 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    change q ^ (2 * n + 1) * (φ₀ (b * q ^ (2 * n + 1)) -
      (q ^ 2)⁻¹ * φ₁ (b * q ^ (2 * n + 1))) = 0
    rw [hφ₀_out _ (hnot q _ (by rw [abs_of_pos (sub_pos.mpr (by linarith))]; linarith)),
      hφ₁_out _ (hnot (q ^ 3) _ (by rw [abs_of_pos (sub_pos.mpr (by linarith))]; linarith)),
      mul_zero, sub_zero, mul_zero]

/-- **Erratum (L219–229)**: For fixed `q ∈ (0, 1)`, `b ≠ 0`, `f : 𝓢(ℝ, ℝ)`, there is `g`
with equal Jackson integral on `[0, b]` and `g (b * q) ≠ f (b * q)`. -/
theorem eq11_nonunique_for_fixed_q_b {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℝ} (hb : b ≠ 0)
    (f : 𝓢(ℝ, ℝ)) : ∃ g : 𝓢(ℝ, ℝ), QCalculus.symmBaseJacksonIntegral q g b =
      QCalculus.symmBaseJacksonIntegral q f b ∧ g (b * q) ≠ f (b * q) := by
  obtain ⟨h, hh_int, hh_val⟩ := exists_schwartz_symmBaseJacksonIntegral_eq_zero hq0 hq1 hb
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1
  refine ⟨f + h, ?_, ?_⟩
  · change QCalculus.symmBaseJacksonIntegral q (fun x ↦ f x + h x) b = _
    rw [QCalculus.symmBaseJacksonIntegral_add q b
      (QCalculus.summable_symmBaseJacksonIntegral_of_bounded hq_norm f b
        (M := SchwartzMap.seminorm ℝ 0 0 f) fun _ ↦ f.norm_le_seminorm ℝ _)
      (QCalculus.summable_symmBaseJacksonIntegral_of_bounded hq_norm h b
        (M := SchwartzMap.seminorm ℝ 0 0 h) fun _ ↦ h.norm_le_seminorm ℝ _), hh_int, add_zero]
  · change f (b * q) + h (b * q) ≠ f (b * q); rw [hh_val]; linarith

/-- **Repair A for `\eqref{eq:11}`**: If `q ∈ (0, 1)` is fixed and bounded `f, g : ℝ → ℝ` have
equal symmetric Jackson integrals for all `b : ℝ`, then `f x = g x` for every `x ≠ 0`. -/
theorem eq11_unique_forall_b {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f g : ℝ → ℝ}
    {Mf Mg : ℝ} (hfM : ∀ t : ℝ, |f t| ≤ Mf) (hgM : ∀ t : ℝ, |g t| ≤ Mg)
    (heq : ∀ b : ℝ, QCalculus.symmBaseJacksonIntegral q f b =
      QCalculus.symmBaseJacksonIntegral q g b) {x : ℝ} (hx : x ≠ 0) : f x = g x := by
  rw [← ftc1_repaired_of_ne_zero hq0 hq1 hfM hx, ← ftc1_repaired_of_ne_zero hq0 hq1 hgM hx,
    show QCalculus.symmBaseJacksonIntegral q f = QCalculus.symmBaseJacksonIntegral q g from
      funext heq]

/-- Under continuity at `0`, Repair A extends equality in `\eqref{eq:11}` to all `x : ℝ`. -/
theorem eq11_unique_forall_b_of_continuousAt_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f g : ℝ → ℝ} (hf0 : ContinuousAt f 0) (hg0 : ContinuousAt g 0)
    {Mf Mg : ℝ} (hfM : ∀ t : ℝ, |f t| ≤ Mf) (hgM : ∀ t : ℝ, |g t| ≤ Mg)
    (heq : ∀ b : ℝ, QCalculus.symmBaseJacksonIntegral q f b =
      QCalculus.symmBaseJacksonIntegral q g b) (x : ℝ) : f x = g x := by
  rw [← ftc1_repaired hq0 hq1 hf0 hfM x, ← ftc1_repaired hq0 hq1 hg0 hgM x,
    show QCalculus.symmBaseJacksonIntegral q f = QCalculus.symmBaseJacksonIntegral q g from
      funext heq]

/-- Repair A specialized to Schwartz functions: `f = g` in `𝓢(ℝ, ℝ)`. -/
theorem eq11_unique_forall_b_schwartz {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f g : 𝓢(ℝ, ℝ)}
    (heq : ∀ b : ℝ, QCalculus.symmBaseJacksonIntegral q f b =
      QCalculus.symmBaseJacksonIntegral q g b) : f = g := by
  ext x; rw [← ftc1_repaired_schwartz hq0 hq1 f x, ← ftc1_repaired_schwartz hq0 hq1 g x,
    show QCalculus.symmBaseJacksonIntegral q f = QCalculus.symmBaseJacksonIntegral q g from
      funext heq]

private lemma eq_zero_on_Ioo_of_forall_symmBase_zero {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 1)) (hsum : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Summable fun n : ℕ ↦ u ^ (2 * n + 1) * h (u ^ (2 * n + 1)))
    (hzero : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, u ^ (2 * n + 1) * h (u ^ (2 * n + 1))) = 0) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, h u = 0 := by
  have hrel : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      h u = - ∑' n : ℕ, u ^ (2 * n + 2) * h (u ^ (2 * n + 3)) := fun u hu ↦ by
    have hsplit := (hsum u hu).tsum_eq_zero_add
    rw [hzero u hu, show u ^ (2 * 0 + 1) * h (u ^ (2 * 0 + 1)) = u * h u by simp,
      show (∑' n : ℕ, u ^ (2 * (n + 1) + 1) * h (u ^ (2 * (n + 1) + 1))) =
        u * ∑' n : ℕ, u ^ (2 * n + 2) * h (u ^ (2 * n + 3)) by
        rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by
          have hp : u ^ (2 * (n + 1) + 1) = u * u ^ (2 * n + 2) := by
            rw [show 2 * (n + 1) + 1 = 1 + (2 * n + 2) by omega, pow_add, pow_one]
          nth_rw 1 [hp]
          rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega, mul_assoc]] at hsplit
    rcases mul_eq_zero.mp (by linarith :
      u * (h u + ∑' n : ℕ, u ^ (2 * n + 2) * h (u ^ (2 * n + 3))) = 0) with _ | _ <;>
      linarith [hu.1]
  have htail_bound : ∀ {u B : ℝ}, 0 < u → u ≤ 1 / 2 →
      (∀ n : ℕ, |h (u ^ (2 * n + 3))| ≤ B) → |h u| ≤ 4 / 3 * B * u ^ 2 := by
    intro u B hu0 hu_half hB
    have hu1 : u < 1 := by linarith
    have hs : Summable fun n : ℕ ↦ u ^ (2 * n + 2) * h (u ^ (2 * n + 3)) := by
      refine (((hsum u ⟨hu0, hu1⟩).comp_injective Nat.succ_injective).mul_left u⁻¹).congr
        fun n ↦ ?_
      change u⁻¹ * (u ^ (2 * (n + 1) + 1) * h (u ^ (2 * (n + 1) + 1))) = _
      rw [show 2 * (n + 1) + 1 = 1 + (2 * n + 2) by omega, pow_add, pow_one, ← mul_assoc,
        ← mul_assoc, inv_mul_cancel₀ hu0.ne', one_mul,
        show u * u ^ (2 * n + 2) = u ^ (2 * n + 3) by rw [← pow_succ']]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have hgeom : Summable fun n : ℕ ↦ (B * u ^ 2) * (1 / 4 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (B * u ^ 2)
    rw [hrel u ⟨hu0, hu1⟩, abs_neg, ← Real.norm_eq_abs]
    have hts := (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (fun n ↦ by
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hu0.le _), Real.norm_eq_abs, pow_add,
        show u ^ (2 * n) = (u ^ 2) ^ n by rw [pow_mul]]
      have hpow : (u ^ 2) ^ n ≤ (1 / 4 : ℝ) ^ n :=
        pow_le_pow_left₀ (sq_nonneg u) (by nlinarith) n
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hpow (sq_nonneg u)) (hB n)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)) hgeom)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hts; linarith
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hh0 : h 0 = 0 := by
    have h_right : Filter.Tendsto (fun u ↦ |h u|) (𝓝[>] 0) (𝓝 |h 0|) :=
      (hc 0 (Set.left_mem_Icc.mpr zero_le_one)).abs.tendsto.mono_left (le_inf nhdsWithin_le_nhds
        (Filter.le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
          Set.Ioo_subset_Icc_self)))
    have h_zero : Filter.Tendsto (fun u ↦ |h u|) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' (g := fun u : ℝ ↦ 4 / 3 * K * u ^ 2)
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
        refine htail_bound hu.1 hu.2.le fun n ↦ ?_
        simpa [Real.norm_eq_abs] using
          hK _ ⟨pow_nonneg hu.1.le _, pow_le_one₀ hu.1.le (by linarith [hu.2])⟩
      · have hc2 : Continuous (fun u : ℝ ↦ 4 / 3 * K * u ^ 2) :=
          continuous_const.mul (continuous_pow 2)
        simpa using (hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
          Filter.Tendsto (fun u : ℝ ↦ 4 / 3 * K * u ^ 2) (𝓝[>] 0) (nhds (4 / 3 * K * 0 ^ 2)))
    exact abs_eq_zero.mp (tendsto_nhds_unique h_right h_zero)
  have hh_half : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ), h u = 0 := by
    have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right (by norm_num)
    obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num)) (continuous_abs.comp_continuousOn (hc.mono hsub))
    have hM_le : |h u₀| ≤ 1 / 3 * |h u₀| := by
      rcases eq_or_lt_of_le hu₀_mem.1 with hu0 | hu0_pos
      · simp [← hu0, hh0]
      · have hbound : |h u₀| ≤ 4 / 3 * |h u₀| * u₀ ^ 2 := htail_bound hu0_pos hu₀_mem.2 fun n ↦
          hu₀_max ⟨pow_nonneg hu0_pos.le _, (pow_le_pow_of_le_one hu0_pos.le
            (by linarith [hu₀_mem.2]) (by omega : 1 ≤ 2 * n + 3)).trans
            (by simpa using hu₀_mem.2)⟩
        have hsq : u₀ ^ 2 ≤ 1 / 4 := by nlinarith [hu₀_mem.1, hu₀_mem.2]
        nlinarith [abs_nonneg (h u₀)]
    have hM0 : |h u₀| = 0 := by linarith [abs_nonneg (h u₀)]
    exact fun u hu ↦ abs_eq_zero.mp (le_antisymm ((hu₀_max hu).trans_eq hM0) (abs_nonneg _))
  have hboot : ∀ m : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ^ (3 ^ m) ≤ 1 / 2 → h u = 0 := by
    intro m; induction m with
    | zero => exact fun u hu hm ↦ hh_half u ⟨hu.1.le, by simpa using hm⟩
    | succ m ih =>
      intro u hu hm
      have htz : ∀ n : ℕ, h (u ^ (2 * n + 3)) = 0 := fun n ↦ ih _
        ⟨pow_pos hu.1 _, pow_lt_one₀ hu.1.le hu.2 (by omega)⟩ <| by
        rw [← pow_mul]
        exact (pow_le_pow_of_le_one hu.1.le hu.2.le
          (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega))).trans hm
      rw [hrel u hu]; simp [htz]
  intro u hu
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hu.1.le hu.2).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact hboot N u hu <|
    (pow_le_pow_of_le_one hu.1.le hu.2.le (Nat.lt_pow_self (by norm_num : 1 < 3)).le).trans hN

/-- **Repair B for `\eqref{eq:11}`**: If `b ≠ 0` is fixed and `f, g : ℝ → ℝ` are continuous on
`segment ℝ 0 b` with $\int_0^b f\,d_q x = \int_0^b g\,d_q x$ for all `q ∈ (0, 1)`, then
`f x = g x` for every `x ∈ openSegment ℝ 0 b`. -/
theorem eq11_unique_fixed_b_forall_q {b : ℝ} (hb : b ≠ 0) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (segment ℝ 0 b)) (hg : ContinuousOn g (segment ℝ 0 b))
    (heq : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      QCalculus.symmBaseJacksonIntegral q f b = QCalculus.symmBaseJacksonIntegral q g b) :
    ∀ x ∈ openSegment ℝ 0 b, f x = g x := by
  have hmaps : Set.MapsTo (fun u : ℝ ↦ b * u) (Set.Icc 0 1) (segment ℝ 0 b) := fun u hu ↦ by
    rw [segment_eq_image]; exact ⟨u, hu, by simp [smul_eq_mul, mul_comm]⟩
  have hcomp : IsCompact (segment ℝ 0 b) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  have hsb : ∀ k : ℝ → ℝ, ContinuousOn k (segment ℝ 0 b) → ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Summable fun n : ℕ ↦ u ^ (2 * n + 1) * k (b * u ^ (2 * n + 1)) := fun k hk u hu ↦ by
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hk
    exact QCalculus.summable_symmBaseJacksonIntegral_of_bounded
      (by simpa [Real.norm_eq_abs, abs_of_pos hu.1] using hu.2) k b (M := M) fun _ ↦
        hM _ (hmaps ⟨pow_nonneg hu.1.le _, pow_le_one₀ hu.1.le hu.2.le⟩)
  let h : ℝ → ℝ := fun u ↦ f (b * u) - g (b * u)
  have hzero_h : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, u ^ (2 * n + 1) * h (u ^ (2 * n + 1))) = 0 := fun u hu ↦ by
    have hequ := heq u hu
    rw [QCalculus.symmBaseJacksonIntegral_def, QCalculus.symmBaseJacksonIntegral_def] at hequ
    have hsub := (hsb f hf u hu).tsum_sub (hsb g hg u hu)
    have hne : b * (u⁻¹ - u) ≠ 0 := mul_ne_zero hb
      (sub_pos.mpr ((one_lt_inv₀ hu.1).mpr hu.2 |>.trans_le' hu.2.le)).ne'
    rw [mul_left_cancel₀ hne hequ, sub_self] at hsub; simpa [h, mul_sub] using hsub
  have hh_zero := eq_zero_on_Ioo_of_forall_symmBase_zero
    ((hf.comp (continuous_const.mul continuous_id).continuousOn hmaps).sub
      (hg.comp (continuous_const.mul continuous_id).continuousOn hmaps))
    (fun u hu ↦ by simpa [h, mul_sub] using (hsb f hf u hu).sub (hsb g hg u hu)) hzero_h
  intro x hx; rw [openSegment_eq_image] at hx; obtain ⟨u, hu, hux⟩ := hx
  have hhu : f (b * u) - g (b * u) = 0 := hh_zero u hu
  rw [show b * u = x by simpa [smul_eq_mul, mul_comm] using hux] at hhu; exact sub_eq_zero.mp hhu

/-- Lattice-point consequence of Repair B matching `Quantum-algebras.tex` L226. -/
theorem eq11_unique_fixed_b_forall_q_nodes {b : ℝ} (hb : b ≠ 0) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (segment ℝ 0 b)) (hg : ContinuousOn g (segment ℝ 0 b))
    (heq : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      QCalculus.symmBaseJacksonIntegral q f b = QCalculus.symmBaseJacksonIntegral q g b) :
    ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
      f (b * q ^ (2 * n + 1)) = g (b * q ^ (2 * n + 1)) := fun q hq n ↦
  eq11_unique_fixed_b_forall_q hb hf hg heq _ <| by
    rw [openSegment_eq_image]; exact ⟨q ^ (2 * n + 1),
      ⟨pow_pos hq.1 _, pow_lt_one₀ hq.1.le hq.2 (by omega)⟩, by simp [smul_eq_mul, mul_comm]⟩

/-- Repair B specialized to Schwartz functions `f, g : 𝓢(ℝ, ℝ)`. -/
theorem eq11_unique_fixed_b_forall_q_schwartz {b : ℝ} (hb : b ≠ 0) {f g : 𝓢(ℝ, ℝ)}
    (heq : ∀ q ∈ Set.Ioo (0 : ℝ) 1, QCalculus.symmBaseJacksonIntegral q f b =
      QCalculus.symmBaseJacksonIntegral q g b) : ∀ x ∈ openSegment ℝ 0 b, f x = g x :=
  eq11_unique_fixed_b_forall_q hb f.continuous.continuousOn g.continuous.continuousOn heq

/-- Existence for `\eqref{eq:11}` (L231–232): if `F` is differentiable at `0` with `F 0 = 0`,
then `h := QCalculus.symmQDeriv q F` solves `\eqref{eq:11}` for all `q ∈ (0, 1)` and `b : ℝ`. -/
theorem eq11_exists_of_differentiableAt_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {F : ℝ → ℝ}
    (hF0 : DifferentiableAt ℝ F 0) (hF_zero : F 0 = 0) (b : ℝ) :
    QCalculus.symmBaseJacksonIntegral q (QCalculus.symmQDeriv q F) b = F b := by
  rw [ftc2_repaired hq0 hq1 hF0 b, hF_zero, sub_zero]

/-- Conversely, differentiating `\eqref{eq:11}` recovers `h = QCalculus.symmQDeriv q F` whenever
`h` is bounded and continuous at `0` (L231–232). -/
theorem eq11_eq_symmQDeriv_of_forall_b {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {h F : ℝ → ℝ}
    (hh0 : ContinuousAt h 0) {M : ℝ} (hM : ∀ t : ℝ, |h t| ≤ M)
    (hsol : ∀ b : ℝ, QCalculus.symmBaseJacksonIntegral q h b = F b) :
    F 0 = 0 ∧ ∀ x : ℝ, QCalculus.symmQDeriv q F x = h x := by
  refine ⟨by simpa using (hsol 0).symm, fun x ↦ ?_⟩
  rw [show F = QCalculus.symmBaseJacksonIntegral q h from funext fun b ↦ (hsol b).symm]
  exact ftc1_repaired hq0 hq1 hh0 hM x

end Papers.arxiv_2504_04606
