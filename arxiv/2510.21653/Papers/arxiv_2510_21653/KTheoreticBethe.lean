module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2510_21653.Combinatorics
public import Papers.arxiv_2510_21653.QuantumKPieri
public import Papers.arxiv_2510_21653.SymmetricPolynomials

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# K-Theoretic Bethe Ansatz Equations for Grassmannians

Formalization of the K-theoretic $q$-Pochhammer logarithmic derivative asymptotics and
saddle-point derivation of the XXZ Bethe ansatz equations (`Subsection 4.4`, `Proposition 4.7`
and `Lemma 4.8`, lines 1166–1248) of Xingyu Cheng, Reese Lance, Nikhil Nagabandi, and Andrey
Smirnov, *Quantum Difference Equations for Grassmannians* (`arXiv:2510.21653v1`), together with
the complex and real `HasDerivAt` / logarithmic derivative link from `qPochhammerInf`
(`Lemma 4.5` `\label{pochsplit}` in `QuantumKPieri`) to `kLogDerivQPochC`, `kLogDerivQPoch`, and
`kLogDerivQPoch₀`. The off-shell K-theoretic Bethe vectors and eigenvector theorems for $M(z)^T$
(`Subsection 4.4`, lines 1250–1262) are formalized in
`Papers.arxiv_2510_21653.KTheoreticBetheVectors`. All results are proved under standard Lean
axioms.

## Main declarations

- **K-theoretic $q$-Pochhammer derivative & asymptotics (`Subsection 4.4`, `Lemma 4.8`)**:
  `qPochhammerInf_eq_tprod`, `tprod_one_sub_mul_pow_eq_one_sub_mul_qPochhammerInf`,
  `qPochhammerInf_ofReal`, `tprod_one_sub_mul_pow_succ_pos`, `tprod_one_sub_mul_pow_succ_ne_zero`,
  `differentiable_qPochhammerInf`, `hasSum_logDeriv_qPochhammerInf`, `hasDerivAt_qPochhammerInf`,
  `hasDerivAt_tprod_one_sub_mul_pow_succ`, `mul_deriv_qPochhammerInf_div_eq_kLogDerivQPochC`,
  `mul_deriv_tprod_one_sub_mul_pow_succ_div_eq_kLogDerivQPochC`,
  `mul_deriv_tprod_one_sub_mul_pow_div_eq_kLogDerivQPochC`,
  `hasDerivAt_tprod_one_sub_mul_pow_succ_real`, `hasDerivAt_log_tprod_one_sub_mul_pow_succ`,
  `mul_deriv_log_tprod_one_sub_mul_pow_succ_eq_kLogDerivQPoch`,
  `mul_deriv_log_qPochhammerInf_re_eq_kLogDerivQPoch`,
  `hasDerivAt_log_tprod_one_sub_mul_pow`,
  `mul_deriv_log_tprod_one_sub_mul_pow_eq_kLogDerivQPoch₀`,
  `kLogDerivQPoch`, `kLogDerivQPoch_def`, `kLogDerivQPoch₀`, `kLogDerivQPoch₀_def`,
  `kLogDerivQPochC`, `kLogDerivQPochC_def`, `tendsto_log_mul_kLogDerivQPochC`,
  `tendsto_log_mul_kLogDerivQPoch_of_lt_one`, `tendsto_log_mul_kLogDerivQPoch`,
  `tendsto_log_mul_kLogDerivQPoch₀`.
- **K-theoretic Bethe equations & saddle-point limit (`Subsection 4.4`, `Proposition 4.7`)**:
  `KBetheEq`, `kBetheEq_def`, `kBetheEq_iff`, `kSaddlePointExpr`, `tendsto_kSaddlePointExpr`,
  `kComplexSaddlePointExpr`, `tendsto_kComplexSaddlePointExpr`, `kBetheEq_of_complex_saddlePoint`,
  `kBetheEq_of_complex_saddlePoint_limit`, `kBetheEq_of_saddlePoint_limit`,
  `exists_kBetheEq_saddlePoint_witness`, `exists_kBetheEq_complex_saddlePoint_witness`.

## Source correspondence

- `maindraft.tex`:
  - Section 4.1–4.3 (`Proposition 4.1` `\label{kpieri}`, `Example 4.2`, `Proposition 4.3`,
    `Theorem 4.4` `\label{mainthm}`, `Lemma 4.5` `\label{pochsplit}`, `Lemma 4.6`
    `\label{gkpieri}`): `QuantumKPieri` and `QuantumKTheory`.
  - Section 4.4 (`Proposition 4.7`, lines 1169–1248): `KBetheEq`, `tendsto_kSaddlePointExpr`,
    `tendsto_kComplexSaddlePointExpr`, `kBetheEq_of_complex_saddlePoint`,
    `kBetheEq_of_complex_saddlePoint_limit`, `kBetheEq_of_saddlePoint_limit`,
    `exists_kBetheEq_saddlePoint_witness`, `exists_kBetheEq_complex_saddlePoint_witness`.
  - Section 4.4 (`Lemma 4.8`, lines 1183–1201): `hasDerivAt_qPochhammerInf`,
    `mul_deriv_qPochhammerInf_div_eq_kLogDerivQPochC`,
    `hasDerivAt_log_tprod_one_sub_mul_pow_succ`,
    `mul_deriv_log_tprod_one_sub_mul_pow_succ_eq_kLogDerivQPoch`, `kLogDerivQPoch`,
    `kLogDerivQPoch₀`, `kLogDerivQPochC`, `tendsto_log_mul_kLogDerivQPoch`,
    `tendsto_log_mul_kLogDerivQPoch_of_lt_one`, `tendsto_log_mul_kLogDerivQPoch₀`,
    `tendsto_log_mul_kLogDerivQPochC`.
  - Section 4.4 (lines 1250–1262): K-theoretic Bethe vectors and eigenvectors of $M(z)^T$ are
    in `Papers.arxiv_2510_21653.KTheoreticBetheVectors`.

## Formalization notes

- See `Papers/arxiv_2510_21653/README.md` (`## Formalization Notes`, Item 3 on `Lemma 4.8`).
-/

public section

namespace Papers.arxiv_2510_21653

/-! ### Private combinatorics & limit helpers -/

private lemma kFallingFact_eq_prod {K : Type*} [Field K] (x : K) (u : ℕ → K) (b : ℕ) :
    kFallingFact x u b = ∏ m ∈ Finset.range b, (1 - x / u m) := by
  induction b with
  | zero => simp
  | succ b ih => simp [ih, Finset.prod_range_succ]

private lemma tendsto_sum_finset {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Subsection 4.4: K-Theoretic `q`-Pochhammer Asymptotics and Bethe Equations -/

/-- Logarithmic derivative $x \frac{\partial}{\partial x} \ln (x, q)_\infty =
-\sum_{a = 1}^\infty \frac{x q^a}{1 - x q^a}$ (`Subsection 4.4`, `Lemma 4.8`, line 1183). -/
noncomputable def kLogDerivQPoch (x q : ℝ) : ℝ :=
  -∑' a : ℕ, x * q ^ (a + 1) / (1 - x * q ^ (a + 1))

/-- Unfolds `kLogDerivQPoch`. -/
theorem kLogDerivQPoch_def (x q : ℝ) :
    kLogDerivQPoch x q = -∑' a : ℕ, x * q ^ (a + 1) / (1 - x * q ^ (a + 1)) := by
  simp [kLogDerivQPoch]

/-- Full $m \ge 0$ K-theoretic $q$-Pochhammer logarithmic derivative
$-\sum_{m = 0}^\infty \frac{x q^m}{1 - x q^m}$ (`Subsection 4.4`, `Lemma 4.8`, line 1191). -/
noncomputable def kLogDerivQPoch₀ (x q : ℝ) : ℝ :=
  -∑' a : ℕ, x * q ^ a / (1 - x * q ^ a)

/-- Unfolds `kLogDerivQPoch₀`. -/
theorem kLogDerivQPoch₀_def (x q : ℝ) :
    kLogDerivQPoch₀ x q = -∑' a : ℕ, x * q ^ a / (1 - x * q ^ a) := by
  simp [kLogDerivQPoch₀]

/-- Complex K-theoretic $q$-Pochhammer logarithmic derivative
$-\sum_{a = 1}^\infty \frac{w q^a}{1 - w q^a}$ (`Subsection 4.4`, `Lemma 4.8`, line 1183). -/
noncomputable def kLogDerivQPochC (w q : ℂ) : ℂ :=
  -∑' a : ℕ, w * q ^ (a + 1) / (1 - w * q ^ (a + 1))

/-- Unfolds `kLogDerivQPochC`. -/
theorem kLogDerivQPochC_def (w q : ℂ) :
    kLogDerivQPochC w q = -∑' a : ℕ, w * q ^ (a + 1) / (1 - w * q ^ (a + 1)) := by
  simp [kLogDerivQPochC]

/-! #### Analytic link between `qPochhammerInf` and `kLogDerivQPochC` / `kLogDerivQPoch` -/

/-- Unfolds `qPochhammerInf x q` into the infinite product `∏' a : ℕ, (1 - x * q ^ (a + 1))`. -/
theorem qPochhammerInf_eq_tprod (x q : ℂ) :
    qPochhammerInf x q = ∏' a : ℕ, (1 - x * q ^ (a + 1)) :=
  qPochhammerInf_def x q

/-- Splitting off the $m = 0$ factor of `∏' a : ℕ, (1 - x * q ^ a)` relates the $m \ge 0$
convention to `qPochhammerInf`. -/
theorem tprod_one_sub_mul_pow_eq_one_sub_mul_qPochhammerInf (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' a : ℕ, (1 - x * q ^ a)) = (1 - x) * qPochhammerInf x q := by
  have hm : Multipliable fun a : ℕ ↦ 1 - x * q ^ (a + 1) :=
    multipliable_qPochhammerInf x hq
  have hp := tprod_eq_zero_mul' (f := fun a : ℕ ↦ 1 - x * q ^ a) hm
  simpa [pow_zero, mul_one, qPochhammerInf_eq_tprod] using hp

/-- Compatibility of `qPochhammerInf` with the real infinite product
`∏' a : ℕ, (1 - t * q ^ (a + 1))`. -/
theorem qPochhammerInf_ofReal (t : ℝ) {q : ℝ} (hq : |q| < 1) :
    qPochhammerInf (t : ℂ) (q : ℂ) = ((∏' a : ℕ, (1 - t * q ^ (a + 1)) : ℝ) : ℂ) := by
  have hqr : ‖q‖ < 1 := by simpa [Real.norm_eq_abs] using hq
  have hm : Multipliable fun a : ℕ ↦ 1 - t * q ^ (a + 1) := by
    simpa only [mul_comm t] using TauCeti.multipliable_one_sub_pow_mul hqr t
  have hprod :
      HasProd (fun a : ℕ ↦ (1 - (t : ℂ) * (q : ℂ) ^ (a + 1)))
        ((∏' a : ℕ, (1 - t * q ^ (a + 1)) : ℝ) : ℂ) := by
    have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hm.hasProd
    refine hcomp.congr fun s ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    push_cast; rfl
  rw [qPochhammerInf_eq_tprod, hprod.tprod_eq]

/-- For `|q| < 1`, the real infinite product `∏' a : ℕ, (1 - t * q ^ (a + 1))` is nonzero whenever
every factor `1 - t * q ^ (a + 1)` is nonzero. -/
theorem tprod_one_sub_mul_pow_succ_ne_zero {t q : ℝ} (hq : |q| < 1)
    (ht : ∀ a : ℕ, t * q ^ (a + 1) ≠ 1) :
    (∏' a : ℕ, (1 - t * q ^ (a + 1))) ≠ 0 := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have htC : ∀ a : ℕ, (t : ℂ) * (q : ℂ) ^ (a + 1) ≠ 1 := fun a h ↦
    ht a (Complex.ofReal_injective (by simpa using h))
  have hne := qPochhammerInf_ne_zero hqC htC
  rw [qPochhammerInf_ofReal t hq] at hne
  exact fun h0 ↦ hne (by simp [h0])

/-- For `|q| < 1` and `∀ a, t * q ^ (a + 1) < 1`, the real infinite product
`∏' a : ℕ, (1 - t * q ^ (a + 1))` is strictly positive. -/
theorem tprod_one_sub_mul_pow_succ_pos {t q : ℝ} (hq : |q| < 1)
    (ht : ∀ a : ℕ, t * q ^ (a + 1) < 1) :
    0 < ∏' a : ℕ, (1 - t * q ^ (a + 1)) := by
  have hqr : ‖q‖ < 1 := by simpa [Real.norm_eq_abs] using hq
  have hm : Multipliable fun a : ℕ ↦ 1 - t * q ^ (a + 1) := by
    simpa only [mul_comm t] using TauCeti.multipliable_one_sub_pow_mul hqr t
  have hnonneg : 0 ≤ ∏' a : ℕ, (1 - t * q ^ (a + 1)) :=
    hm.hasProd.nonneg fun a ↦ sub_nonneg.mpr (ht a).le
  exact lt_of_le_of_ne hnonneg (Ne.symm (tprod_one_sub_mul_pow_succ_ne_zero hq fun a ↦ (ht a).ne))

/-- For `‖q‖ < 1`, `z ↦ qPochhammerInf z q` is entire on `ℂ`. -/
theorem differentiable_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ (fun z : ℂ ↦ qPochhammerInf z q) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ ∏' a : ℕ, (1 - q ^ (a + 1) * z)) Set.univ :=
    TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_univ (differentiableOn_const q)
      (fun _ _ ↦ hq) differentiableOn_id
  rw [differentiableOn_univ] at hdiff
  intro z
  refine (hdiff z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only [qPochhammerInf_eq_tprod, mul_comm w]

/-- For `‖q‖ < 1` and `∀ a, w * q ^ (a + 1) ≠ 1`, the logarithmic derivative series
`∑' a, -q ^ (a + 1) / (1 - w * q ^ (a + 1))` converges to `logDeriv (qPochhammerInf · q) w`. -/
theorem hasSum_logDeriv_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) {w : ℂ}
    (hw : ∀ a : ℕ, w * q ^ (a + 1) ≠ 1) :
    HasSum (fun a : ℕ ↦ -q ^ (a + 1) / (1 - w * q ^ (a + 1)))
      (logDeriv (fun z : ℂ ↦ qPochhammerInf z q) w) := by
  have hloc :
      TendstoLocallyUniformlyOn (fun (s : Finset ℕ) (z : ℂ) ↦ ∏ a ∈ s, (1 - z * q ^ (a + 1)))
        (fun z : ℂ ↦ qPochhammerInf z q) Filter.atTop Set.univ := by
    have hprod := (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn).mp
      (TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul (q := fun _ ↦ q) (w := id)
        isOpen_univ continuousOn_const (fun _ _ ↦ hq) continuousOn_id)
    simpa only [id_eq, mul_comm _ (q ^ _), qPochhammerInf_eq_tprod] using hprod
  have hlog := Complex.logDeriv_tendsto isOpen_univ (Set.mem_univ w) hloc
    (Filter.Eventually.of_forall fun s ↦ by
      have hfd :
          DifferentiableOn ℂ (∏ a ∈ s, fun z : ℂ ↦ 1 - z * q ^ (a + 1)) Set.univ :=
        DifferentiableOn.finsetProd fun a _ ↦
          (differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.mul_const _)
      simpa [Finset.prod_fn] using hfd)
    (qPochhammerInf_ne_zero hq hw)
  rw [HasSum]
  refine hlog.congr fun s ↦ ?_
  have hprod_ld :
      logDeriv (fun z : ℂ ↦ ∏ a ∈ s, (1 - z * q ^ (a + 1))) w =
        ∑ a ∈ s, logDeriv (fun z : ℂ ↦ 1 - z * q ^ (a + 1)) w := by
    simpa [Finset.prod_fn] using
      (logDeriv_prod (s := s) (f := fun a z ↦ 1 - z * q ^ (a + 1)) (x := w)
        (fun a _ ↦ sub_ne_zero.mpr (hw a).symm)
        (fun a _ ↦ (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.mul_const _)))
  rw [hprod_ld]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hderiv : HasDerivAt (fun z : ℂ ↦ 1 - z * q ^ (a + 1)) (-q ^ (a + 1)) w := by
    simpa using ((hasDerivAt_id w).mul_const (q ^ (a + 1))).const_sub (1 : ℂ)
  rw [logDeriv_apply, hderiv.deriv]

/-- **Complex `HasDerivAt` for `qPochhammerInf`** (`Lemma 4.8`, line 1183): for `‖q‖ < 1` and
`∀ a, w * q ^ (a + 1) ≠ 1`, `z ↦ qPochhammerInf z q` has derivative
`qPochhammerInf w q * (-∑' a, q ^ (a + 1) / (1 - w * q ^ (a + 1)))` at `w`. -/
theorem hasDerivAt_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ)
    (hw : ∀ a : ℕ, w * q ^ (a + 1) ≠ 1) :
    HasDerivAt (fun z : ℂ ↦ qPochhammerInf z q)
      (qPochhammerInf w q * (-∑' a : ℕ, q ^ (a + 1) / (1 - w * q ^ (a + 1)))) w := by
  have hsum := hasSum_logDeriv_qPochhammerInf hq hw
  have hld : logDeriv (fun z : ℂ ↦ qPochhammerInf z q) w =
      -∑' a : ℕ, q ^ (a + 1) / (1 - w * q ^ (a + 1)) := by
    rw [← hsum.tsum_eq, ← tsum_neg]
    refine tsum_congr fun a ↦ ?_
    ring
  rw [logDeriv_apply] at hld
  have hd : deriv (fun z : ℂ ↦ qPochhammerInf z q) w =
      qPochhammerInf w q * (-∑' a : ℕ, q ^ (a + 1) / (1 - w * q ^ (a + 1))) := by
    rw [← hld, mul_div_cancel₀ _ (qPochhammerInf_ne_zero hq hw)]
  rw [← hd]
  exact (differentiable_qPochhammerInf hq w).hasDerivAt

/-- **Complex `HasDerivAt` for the infinite product `∏' a, (1 - z * q ^ (a + 1))`**. -/
theorem hasDerivAt_tprod_one_sub_mul_pow_succ {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ)
    (hw : ∀ a : ℕ, w * q ^ (a + 1) ≠ 1) :
    HasDerivAt (fun z : ℂ ↦ ∏' a : ℕ, (1 - z * q ^ (a + 1)))
      ((∏' a : ℕ, (1 - w * q ^ (a + 1))) *
        (-∑' a : ℕ, q ^ (a + 1) / (1 - w * q ^ (a + 1)))) w := by
  simpa only [qPochhammerInf_eq_tprod] using hasDerivAt_qPochhammerInf hq w hw

/-- **Complex logarithmic derivative identity (`Lemma 4.8`, line 1183)**: for `‖q‖ < 1` and
`∀ a, w * q ^ (a + 1) ≠ 1`,
`w * deriv (fun z ↦ qPochhammerInf z q) w / qPochhammerInf w q = kLogDerivQPochC w q`. -/
theorem mul_deriv_qPochhammerInf_div_eq_kLogDerivQPochC {q : ℂ} (hq : ‖q‖ < 1) {w : ℂ}
    (hw : ∀ a : ℕ, w * q ^ (a + 1) ≠ 1) :
    w * deriv (fun z : ℂ ↦ qPochhammerInf z q) w / qPochhammerInf w q = kLogDerivQPochC w q := by
  have hsum := (hasSum_logDeriv_qPochhammerInf hq hw).mul_left w
  have htsum :
      w * logDeriv (fun z : ℂ ↦ qPochhammerInf z q) w =
        -∑' a : ℕ, w * q ^ (a + 1) / (1 - w * q ^ (a + 1)) := by
    rw [← hsum.tsum_eq, ← tsum_neg]
    refine tsum_congr fun a ↦ ?_
    ring
  rw [logDeriv_apply, mul_div_assoc'] at htsum
  simpa only [kLogDerivQPochC_def] using htsum

/-- **Complex logarithmic derivative identity in infinite-product form (`Lemma 4.8`, line 1183)**:
`w * deriv (fun z ↦ ∏' a, (1 - z * q ^ (a + 1))) w / (∏' a, (1 - w * q ^ (a + 1))) =
kLogDerivQPochC w q`. -/
theorem mul_deriv_tprod_one_sub_mul_pow_succ_div_eq_kLogDerivQPochC {q : ℂ} (hq : ‖q‖ < 1)
    {w : ℂ} (hw : ∀ a : ℕ, w * q ^ (a + 1) ≠ 1) :
    w * deriv (fun z : ℂ ↦ ∏' a : ℕ, (1 - z * q ^ (a + 1))) w /
        (∏' a : ℕ, (1 - w * q ^ (a + 1))) =
      kLogDerivQPochC w q := by
  simpa only [qPochhammerInf_eq_tprod] using mul_deriv_qPochhammerInf_div_eq_kLogDerivQPochC hq hw

/-- **Complex $m \ge 0$ logarithmic derivative identity (`Lemma 4.8`, line 1191)**:
for `‖q‖ < 1`, `w ≠ 1`, and `∀ a, w * q ^ (a + 1) ≠ 1`,
`w * deriv (fun z ↦ ∏' a, (1 - z * q ^ a)) w / (∏' a, (1 - w * q ^ a)) =
-w / (1 - w) + kLogDerivQPochC w q`. -/
theorem mul_deriv_tprod_one_sub_mul_pow_div_eq_kLogDerivQPochC {q : ℂ} (hq : ‖q‖ < 1) {w : ℂ}
    (hw0 : w ≠ 1) (hw : ∀ a : ℕ, w * q ^ (a + 1) ≠ 1) :
    w * deriv (fun z : ℂ ↦ ∏' a : ℕ, (1 - z * q ^ a)) w / (∏' a : ℕ, (1 - w * q ^ a)) =
      -w / (1 - w) + kLogDerivQPochC w q := by
  have hfun : (fun z : ℂ ↦ ∏' a : ℕ, (1 - z * q ^ a)) =
      (fun z : ℂ ↦ (1 - z) * qPochhammerInf z q) :=
    funext fun z ↦ tprod_one_sub_mul_pow_eq_one_sub_mul_qPochhammerInf z hq
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw0.symm
  have hld := logDeriv_mul (f := fun z : ℂ ↦ 1 - z) (g := fun z : ℂ ↦ qPochhammerInf z q)
    w h1w (qPochhammerInf_ne_zero hq hw)
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
    (differentiable_qPochhammerInf hq w)
  have h1z : deriv (fun z : ℂ ↦ 1 - z) w = -1 :=
    ((hasDerivAt_id w).const_sub (1 : ℂ)).deriv
  rw [hfun, tprod_one_sub_mul_pow_eq_one_sub_mul_qPochhammerInf w hq]
  have hmul : w * logDeriv (fun z : ℂ ↦ (1 - z) * qPochhammerInf z q) w =
      w * logDeriv (fun z : ℂ ↦ 1 - z) w + w * logDeriv (fun z : ℂ ↦ qPochhammerInf z q) w := by
    rw [show (fun z : ℂ ↦ (1 - z) * qPochhammerInf z q) =
        (fun z : ℂ ↦ 1 - z) * (fun z : ℂ ↦ qPochhammerInf z q) from rfl, hld, mul_add]
  rw [logDeriv_apply, mul_div_assoc'] at hmul
  rw [hmul, logDeriv_apply, logDeriv_apply, h1z, ← mul_div_assoc, ← mul_div_assoc,
    mul_deriv_qPochhammerInf_div_eq_kLogDerivQPochC hq hw]
  ring

/-- **Real `HasDerivAt` for the infinite product `∏' a, (1 - s * q ^ (a + 1))`**. -/
theorem hasDerivAt_tprod_one_sub_mul_pow_succ_real {q : ℝ} (hq : |q| < 1) (t : ℝ)
    (ht : ∀ a : ℕ, t * q ^ (a + 1) ≠ 1) :
    HasDerivAt (fun s : ℝ ↦ ∏' a : ℕ, (1 - s * q ^ (a + 1)))
      ((∏' a : ℕ, (1 - t * q ^ (a + 1))) *
        (-∑' a : ℕ, q ^ (a + 1) / (1 - t * q ^ (a + 1)))) t := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have htC : ∀ a : ℕ, (t : ℂ) * (q : ℂ) ^ (a + 1) ≠ 1 := fun a h ↦
    ht a (Complex.ofReal_injective (by simpa using h))
  have hC := (hasDerivAt_qPochhammerInf hqC (t : ℂ) htC).comp_ofReal
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hC
  have hfun : (Complex.reCLM ∘ fun y : ℝ ↦ qPochhammerInf (y : ℂ) (q : ℂ)) =
      fun s : ℝ ↦ ∏' a : ℕ, (1 - s * q ^ (a + 1)) := by
    ext s
    simp [qPochhammerInf_ofReal s hq]
  have hval :
      Complex.reCLM
          (qPochhammerInf (t : ℂ) (q : ℂ) *
            (-∑' a : ℕ, (q : ℂ) ^ (a + 1) / (1 - (t : ℂ) * (q : ℂ) ^ (a + 1)))) =
        (∏' a : ℕ, (1 - t * q ^ (a + 1))) *
          (-∑' a : ℕ, q ^ (a + 1) / (1 - t * q ^ (a + 1))) := by
    have htsum :
        (∑' a : ℕ, (q : ℂ) ^ (a + 1) / (1 - (t : ℂ) * (q : ℂ) ^ (a + 1))) =
          ((∑' a : ℕ, q ^ (a + 1) / (1 - t * q ^ (a + 1)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun a ↦ ?_
      push_cast; rfl
    rw [qPochhammerInf_ofReal t hq, htsum]
    simp [Complex.reCLM_apply]
  rw [hfun, hval] at hre
  exact hre

/-- **Real `HasDerivAt` for `Real.log (∏' a, (1 - s * q ^ (a + 1)))` (`Lemma 4.8`, line 1183)**:
for `|q| < 1` and `∀ a, t * q ^ (a + 1) ≠ 1`,
`Real.log (∏' a, (1 - s * q ^ (a + 1)))` has derivative
`-∑' a, q ^ (a + 1) / (1 - t * q ^ (a + 1))` at `t`. -/
theorem hasDerivAt_log_tprod_one_sub_mul_pow_succ {q : ℝ} (hq : |q| < 1) (t : ℝ)
    (ht : ∀ a : ℕ, t * q ^ (a + 1) ≠ 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log (∏' a : ℕ, (1 - s * q ^ (a + 1))))
      (-∑' a : ℕ, q ^ (a + 1) / (1 - t * q ^ (a + 1))) t := by
  have hne := tprod_one_sub_mul_pow_succ_ne_zero hq ht
  have hlog := (hasDerivAt_tprod_one_sub_mul_pow_succ_real hq t ht).log hne
  rwa [mul_div_cancel_left₀ _ hne] at hlog

/-- **Real logarithmic derivative identity (`Lemma 4.8`, line 1183)**: for `|q| < 1` and
`∀ a, t * q ^ (a + 1) ≠ 1`,
`t * deriv (fun s ↦ Real.log (∏' a, (1 - s * q ^ (a + 1)))) t = kLogDerivQPoch t q`. -/
theorem mul_deriv_log_tprod_one_sub_mul_pow_succ_eq_kLogDerivQPoch {q : ℝ} (hq : |q| < 1) {t : ℝ}
    (ht : ∀ a : ℕ, t * q ^ (a + 1) ≠ 1) :
    t * deriv (fun s : ℝ ↦ Real.log (∏' a : ℕ, (1 - s * q ^ (a + 1)))) t = kLogDerivQPoch t q := by
  have hd := (hasDerivAt_log_tprod_one_sub_mul_pow_succ hq t ht).deriv
  rw [hd]
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have htC : ∀ a : ℕ, (t : ℂ) * (q : ℂ) ^ (a + 1) ≠ 1 := fun a h ↦
    ht a (Complex.ofReal_injective (by simpa using h))
  have hsum := hasSum_logDeriv_qPochhammerInf hqC htC
  have htsumC :
      (t : ℂ) * (-∑' a : ℕ, (q : ℂ) ^ (a + 1) / (1 - (t : ℂ) * (q : ℂ) ^ (a + 1))) =
        kLogDerivQPochC (t : ℂ) (q : ℂ) := by
    have hld : logDeriv (fun z : ℂ ↦ qPochhammerInf z (q : ℂ)) (t : ℂ) =
        -∑' a : ℕ, (q : ℂ) ^ (a + 1) / (1 - (t : ℂ) * (q : ℂ) ^ (a + 1)) := by
      rw [← hsum.tsum_eq, ← tsum_neg]
      refine tsum_congr fun a ↦ ?_
      ring
    rw [← hld, logDeriv_apply, mul_div_assoc',
      mul_deriv_qPochhammerInf_div_eq_kLogDerivQPochC hqC htC]
  have hre := congrArg Complex.re htsumC
  have hlhs :
      ((t : ℂ) * (-∑' a : ℕ, (q : ℂ) ^ (a + 1) / (1 - (t : ℂ) * (q : ℂ) ^ (a + 1)))).re =
        t * (-∑' a : ℕ, q ^ (a + 1) / (1 - t * q ^ (a + 1))) := by
    have h1 :
        (∑' a : ℕ, (q : ℂ) ^ (a + 1) / (1 - (t : ℂ) * (q : ℂ) ^ (a + 1))) =
          ((∑' a : ℕ, q ^ (a + 1) / (1 - t * q ^ (a + 1)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun a ↦ ?_
      push_cast; rfl
    rw [h1]
    simp
  have hrhs : (kLogDerivQPochC (t : ℂ) (q : ℂ)).re = kLogDerivQPoch t q := by
    dsimp only [kLogDerivQPochC, kLogDerivQPoch]
    have h1 :
        (∑' a : ℕ, (t : ℂ) * (q : ℂ) ^ (a + 1) / (1 - (t : ℂ) * (q : ℂ) ^ (a + 1))) =
          ((∑' a : ℕ, t * q ^ (a + 1) / (1 - t * q ^ (a + 1)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun a ↦ ?_
      push_cast; rfl
    rw [h1, ← Complex.ofReal_neg, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  exact hre

/-- **Real logarithmic derivative identity via `qPochhammerInf` (`Lemma 4.8`, line 1183)**:
`t * deriv (fun s ↦ Real.log (qPochhammerInf (s : ℂ) (q : ℂ)).re) t = kLogDerivQPoch t q`. -/
theorem mul_deriv_log_qPochhammerInf_re_eq_kLogDerivQPoch {q : ℝ} (hq : |q| < 1) {t : ℝ}
    (ht : ∀ a : ℕ, t * q ^ (a + 1) ≠ 1) :
    t * deriv (fun s : ℝ ↦ Real.log (qPochhammerInf (s : ℂ) (q : ℂ)).re) t =
      kLogDerivQPoch t q := by
  have hfun : (fun s : ℝ ↦ Real.log (qPochhammerInf (s : ℂ) (q : ℂ)).re) =
      fun s : ℝ ↦ Real.log (∏' a : ℕ, (1 - s * q ^ (a + 1))) := by
    ext s
    simp [qPochhammerInf_ofReal s hq]
  rw [hfun]
  exact mul_deriv_log_tprod_one_sub_mul_pow_succ_eq_kLogDerivQPoch hq ht

/-- **Real $m \ge 0$ `HasDerivAt` (`Lemma 4.8`, line 1191)**: for `|q| < 1`, `t ≠ 1`, and
`∀ a, t * q ^ (a + 1) ≠ 1`, `Real.log (∏' a, (1 - s * q ^ a))` has derivative
`-1 / (1 - t) + (-∑' a, q ^ (a + 1) / (1 - t * q ^ (a + 1)))` at `t`. -/
theorem hasDerivAt_log_tprod_one_sub_mul_pow {q : ℝ} (hq : |q| < 1) (t : ℝ) (ht0 : t ≠ 1)
    (ht : ∀ a : ℕ, t * q ^ (a + 1) ≠ 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log (∏' a : ℕ, (1 - s * q ^ a)))
      (-1 / (1 - t) + (-∑' a : ℕ, q ^ (a + 1) / (1 - t * q ^ (a + 1)))) t := by
  have hqr : ‖q‖ < 1 := by simpa [Real.norm_eq_abs] using hq
  have hfun : (fun s : ℝ ↦ ∏' a : ℕ, (1 - s * q ^ a)) =
      fun s : ℝ ↦ (1 - s) * ∏' a : ℕ, (1 - s * q ^ (a + 1)) := by
    ext s
    have hm : Multipliable fun a : ℕ ↦ 1 - s * q ^ (a + 1) := by
      simpa only [mul_comm s] using TauCeti.multipliable_one_sub_pow_mul hqr s
    have hp := tprod_eq_zero_mul' (f := fun a : ℕ ↦ 1 - s * q ^ a) hm
    simpa [pow_zero, mul_one] using hp
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht0.symm
  have hprod_ne := tprod_one_sub_mul_pow_succ_ne_zero hq ht
  have hmul :
      HasDerivAt (fun s : ℝ ↦ (1 - s) * ∏' a : ℕ, (1 - s * q ^ (a + 1)))
        ((-1) * (∏' a : ℕ, (1 - t * q ^ (a + 1))) +
          (1 - t) * ((∏' a : ℕ, (1 - t * q ^ (a + 1))) *
            (-∑' a : ℕ, q ^ (a + 1) / (1 - t * q ^ (a + 1))))) t :=
    ((hasDerivAt_id t).const_sub (1 : ℝ)).mul (hasDerivAt_tprod_one_sub_mul_pow_succ_real hq t ht)
  have hlog := hmul.log (mul_ne_zero h1t hprod_ne)
  have hfun_log : (fun s : ℝ ↦ Real.log (∏' a : ℕ, (1 - s * q ^ a))) =
      fun s : ℝ ↦ Real.log ((1 - s) * ∏' a : ℕ, (1 - s * q ^ (a + 1))) := by
    ext s; rw [congrFun hfun s]
  rw [hfun_log]
  refine hlog.congr_deriv ?_
  field_simp [h1t, hprod_ne]

/-- **Real $m \ge 0$ logarithmic derivative identity (`Lemma 4.8`, line 1191)**:
`t * deriv (fun s ↦ Real.log (∏' a, (1 - s * q ^ a))) t = kLogDerivQPoch₀ t q`. -/
theorem mul_deriv_log_tprod_one_sub_mul_pow_eq_kLogDerivQPoch₀ {q : ℝ} (hq : |q| < 1) {t : ℝ}
    (ht0 : t ≠ 1) (ht : ∀ a : ℕ, t * q ^ (a + 1) ≠ 1) :
    t * deriv (fun s : ℝ ↦ Real.log (∏' a : ℕ, (1 - s * q ^ a))) t = kLogDerivQPoch₀ t q := by
  have hd := (hasDerivAt_log_tprod_one_sub_mul_pow hq t ht0 ht).deriv
  have hd1 := (hasDerivAt_log_tprod_one_sub_mul_pow_succ hq t ht).deriv
  have hmul1 := mul_deriv_log_tprod_one_sub_mul_pow_succ_eq_kLogDerivQPoch hq ht
  rw [hd1] at hmul1
  rw [hd, mul_add, hmul1]
  have hsum : Summable (fun a : ℕ ↦ t * q ^ a / (1 - t * q ^ a)) := by
    have hlim : Filter.Tendsto (fun a : ℕ ↦ ‖1 - t * q ^ a‖) Filter.atTop (nhds 1) := by
      have hq0 : Filter.Tendsto (fun a : ℕ ↦ t * q ^ a) Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq0).norm
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    have htail : Summable (fun a : ℕ ↦ t * q ^ (a + N) / (1 - t * q ^ (a + N))) := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (abs_nonneg q) hq).mul_left (2 * |t|)) fun a ↦ ?_
      have hden : (1 / 2 : ℝ) ≤ |1 - t * q ^ (a + N)| := by
        simpa [Real.norm_eq_abs] using (hN (a + N) (Nat.le_add_left N a)).le
      have hqa : |q ^ (a + N)| ≤ |q| ^ a := by
        rw [abs_pow]
        exact pow_le_pow_of_le_one (abs_nonneg q) hq.le (Nat.le_add_right a N)
      rw [Real.norm_eq_abs, abs_div, abs_mul]
      calc |t| * |q ^ (a + N)| / |1 - t * q ^ (a + N)|
          ≤ |t| * |q| ^ a / (1 / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
              hden |>.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hqa (abs_nonneg _)) (by norm_num))
        _ = 2 * |t| * |q| ^ a := by ring
    exact (summable_nat_add_iff N).mp htail
  have hsplit := hsum.tsum_eq_zero_add
  simp only [pow_zero, mul_one] at hsplit
  dsimp only [kLogDerivQPoch₀, kLogDerivQPoch]
  rw [hsplit]
  ring

private lemma one_sub_mul_mem_slitPlane_of_notMem_Ici {w : ℂ}
    (hw : w ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - w * (t : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨hre, him⟩ := h
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
    zero_add, zero_sub, neg_eq_zero] at hre him
  have ht_ne : t ≠ 0 := by rintro rfl; simp at hre; linarith
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 ht_ne.symm
  have hw_im : w.im = 0 := (mul_eq_zero.mp him).resolve_right ht_ne
  have hw_re_pos : 0 < w.re := by nlinarith
  have hw_re_ge : 1 ≤ w.re := by nlinarith
  exact hw ⟨w.re, hw_re_ge, Complex.ext rfl hw_im.symm⟩

private lemma exists_pos_norm_one_sub_mul_le {w : ℂ}
    (hw : w ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → δ ≤ ‖1 - w * (t : ℂ)‖ := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖1 - w * (t : ℂ)‖) (Set.Icc 0 1) :=
    (continuous_norm.comp
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))).continuousOn
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  refine ⟨‖1 - w * (t₀ : ℂ)‖, norm_pos_iff.mpr
    (Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane_of_notMem_Ici hw ht₀_mem.1 ht₀_mem.2)),
    fun t ht0 ht1 ↦ ht₀_min ⟨ht0, ht1⟩⟩

private lemma integral_neg_div_one_sub_mul {w : ℂ}
    (hw : w ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℕ) :
    (∫ t in (q ^ (a + 1))..(q ^ a), (-w / (1 - w * (t : ℂ)))) =
      Complex.log (1 - w * (q : ℂ) ^ a) - Complex.log (1 - w * (q : ℂ) ^ (a + 1)) := by
  have hqa0 : 0 ≤ q ^ (a + 1) := pow_nonneg hq0.le _
  have hqa_le : q ^ (a + 1) ≤ q ^ a := pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ a)
  have hqa1 : q ^ a ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hderiv : ∀ t ∈ Set.uIcc (q ^ (a + 1)) (q ^ a),
      HasDerivAt (fun s : ℝ ↦ Complex.log (1 - w * (s : ℂ))) (-w / (1 - w * (t : ℂ))) t := by
    intro t ht
    rw [Set.uIcc_of_le hqa_le] at ht
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - w * (s : ℂ)) (-w) t := by
      simpa using (hs.const_mul w).const_sub (1 : ℂ)
    exact hlin.clog_real
      (one_sub_mul_mem_slitPlane_of_notMem_Ici hw (hqa0.trans ht.1) (ht.2.trans hqa1))
  have hint : IntervalIntegrable (fun t : ℝ ↦ -w / (1 - w * (t : ℂ)))
      MeasureTheory.volume (q ^ (a + 1)) (q ^ a) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      fun t ht ↦ ?_
    rw [Set.uIcc_of_le hqa_le] at ht
    exact Complex.slitPlane_ne_zero
      (one_sub_mul_mem_slitPlane_of_notMem_Ici hw (hqa0.trans ht.1) (ht.2.trans hqa1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  push_cast
  rfl

private lemma norm_log_sub_add_step_le {w : ℂ}
    (hw : w ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → δ ≤ ‖1 - w * (t : ℂ)‖)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℕ) :
    ‖(Complex.log (1 - w * (q : ℂ) ^ a) - Complex.log (1 - w * (q : ℂ) ^ (a + 1))) +
        (((1 - q) / q : ℝ) : ℂ) *
          (w * (q : ℂ) ^ (a + 1) / (1 - w * (q : ℂ) ^ (a + 1)))‖ ≤
      (‖w‖ ^ 2 / δ ^ 2) * ((1 - q) ^ 2 * (q ^ 2) ^ a) := by
  have hqa0 : 0 ≤ q ^ (a + 1) := pow_nonneg hq0.le _
  have hqa_le : q ^ (a + 1) ≤ q ^ a := pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ a)
  have hqa1 : q ^ (a + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hqa_norm : δ ≤ ‖1 - w * (q : ℂ) ^ (a + 1)‖ := by
    simpa using hmin (q ^ (a + 1)) hqa0 hqa1
  have hqa_ne : 1 - w * (q : ℂ) ^ (a + 1) ≠ 0 := norm_pos_iff.mp (hδ.trans_le hqa_norm)
  let c : ℂ := -w / (1 - w * (q : ℂ) ^ (a + 1))
  have hint_f : IntervalIntegrable (fun t : ℝ ↦ -w / (1 - w * (t : ℂ)))
      MeasureTheory.volume (q ^ (a + 1)) (q ^ a) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      fun t ht ↦ ?_
    rw [Set.uIcc_of_le hqa_le] at ht
    exact Complex.slitPlane_ne_zero
      (one_sub_mul_mem_slitPlane_of_notMem_Ici hw
        (hqa0.trans ht.1) (ht.2.trans (pow_le_one₀ hq0.le hq1.le)))
  have hc_int : (∫ _ in (q ^ (a + 1))..(q ^ a), c) =
      -((((1 - q) / q : ℝ) : ℂ) * (w * (q : ℂ) ^ (a + 1) / (1 - w * (q : ℂ) ^ (a + 1)))) := by
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    dsimp only [c]
    have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    field_simp [hqC, hqa_ne]
    ring
  have hrew : (Complex.log (1 - w * (q : ℂ) ^ a) - Complex.log (1 - w * (q : ℂ) ^ (a + 1))) +
      (((1 - q) / q : ℝ) : ℂ) * (w * (q : ℂ) ^ (a + 1) / (1 - w * (q : ℂ) ^ (a + 1))) =
      ∫ t in (q ^ (a + 1))..(q ^ a), (-w / (1 - w * (t : ℂ)) - c) := by
    rw [← integral_neg_div_one_sub_mul hw hq0 hq1 a,
      intervalIntegral.integral_sub hint_f (continuous_const.intervalIntegrable _ _), hc_int,
      sub_neg_eq_add]
  rw [hrew]
  have hbound : ∀ t ∈ Set.uIoc (q ^ (a + 1)) (q ^ a),
      ‖-w / (1 - w * (t : ℂ)) - c‖ ≤ (‖w‖ ^ 2 / δ ^ 2) * (q ^ a - q ^ (a + 1)) := by
    intro t ht
    rw [Set.uIoc_of_le hqa_le] at ht
    have ht0 : 0 ≤ t := hqa0.trans ht.1.le
    have ht1 : t ≤ 1 := ht.2.trans (pow_le_one₀ hq0.le hq1.le)
    have ht_norm : δ ≤ ‖1 - w * (t : ℂ)‖ := hmin t ht0 ht1
    have ht_ne : 1 - w * (t : ℂ) ≠ 0 := norm_pos_iff.mp (hδ.trans_le ht_norm)
    have hdiff : -w / (1 - w * (t : ℂ)) - c =
        -w ^ 2 * ((t : ℂ) - (q : ℂ) ^ (a + 1)) /
          ((1 - w * (t : ℂ)) * (1 - w * (q : ℂ) ^ (a + 1))) := by
      dsimp only [c]
      field_simp [ht_ne, hqa_ne]
      ring
    rw [hdiff, norm_div, norm_mul, norm_mul, norm_neg, norm_pow]
    have hsub_norm : ‖(t : ℂ) - (q : ℂ) ^ (a + 1)‖ ≤ q ^ a - q ^ (a + 1) := by
      have hcast : (t : ℂ) - (q : ℂ) ^ (a + 1) = ((t - q ^ (a + 1) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    have hden_le : δ ^ 2 ≤ ‖1 - w * (t : ℂ)‖ * ‖1 - w * (q : ℂ) ^ (a + 1)‖ := by
      rw [sq]
      exact mul_le_mul ht_norm hqa_norm hδ.le (norm_nonneg _)
    calc ‖w‖ ^ 2 * ‖(t : ℂ) - (q : ℂ) ^ (a + 1)‖ /
          (‖1 - w * (t : ℂ)‖ * ‖1 - w * (q : ℂ) ^ (a + 1)‖)
        ≤ ‖w‖ ^ 2 * (q ^ a - q ^ (a + 1)) / δ ^ 2 := by
          refine div_le_div_of_nonneg_left
            (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (sq_pos_of_pos hδ) hden_le |>.trans ?_
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsub_norm (sq_nonneg _)) (sq_nonneg _)
      _ = (‖w‖ ^ 2 / δ ^ 2) * (q ^ a - q ^ (a + 1)) := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hqa_le)] at hint_le
  refine hint_le.trans_eq ?_
  have hsq : (q ^ a - q ^ (a + 1)) * (q ^ a - q ^ (a + 1)) = (1 - q) ^ 2 * (q ^ 2) ^ a := by
    rw [pow_succ]; ring
  rw [mul_assoc, hsq]

/-- **Complex K-theoretic $q$-Pochhammer asymptotic (`Lemma 4.8`, line 1183)**: for
$w \in \mathbb{C} \setminus [1, \infty)$,
$\ln q \cdot w \frac{\partial}{\partial w} \ln (w, q)_\infty \to -\ln(1 - w)$ as $q \to 1^-$. -/
theorem tendsto_log_mul_kLogDerivQPochC {w : ℂ}
    (hw : w ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    Filter.Tendsto (fun q : ℝ ↦ (Real.log q : ℂ) * kLogDerivQPochC w (q : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-Complex.log (1 - w))) := by
  obtain ⟨δ, hδ, hmin⟩ := exists_pos_norm_one_sub_mul_le hw
  have hq_bound : ∀ q : ℝ, 0 < q → q < 1 →
      ‖Complex.log (1 - w) -
          (((1 - q) / q : ℝ) : ℂ) * kLogDerivQPochC w (q : ℂ)‖ ≤
        (‖w‖ ^ 2 / δ ^ 2) * ((1 - q) / (1 + q)) := by
    intro q hq0 hq1
    let term : ℕ → ℂ := fun a ↦ w * (q : ℂ) ^ (a + 1) / (1 - w * (q : ℂ) ^ (a + 1))
    have hsum_term : Summable term := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one hq0.le hq1).mul_left (‖w‖ * q / δ)) fun a ↦ ?_
      have hqa_le : q ^ (a + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have hden : δ ≤ ‖1 - w * (q : ℂ) ^ (a + 1)‖ := by
        simpa using hmin (q ^ (a + 1)) (pow_nonneg hq0.le _) hqa_le
      dsimp only [term]
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      calc ‖w‖ * q ^ (a + 1) / ‖1 - w * (q : ℂ) ^ (a + 1)‖
          ≤ ‖w‖ * q ^ (a + 1) / δ :=
            div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (pow_nonneg hq0.le _)) hδ hden
        _ = (‖w‖ * q / δ) * q ^ a := by rw [pow_succ]; ring
    let fN : ℕ → ℂ := fun N ↦
      ∑ a ∈ Finset.range N,
        ((Complex.log (1 - w * (q : ℂ) ^ a) - Complex.log (1 - w * (q : ℂ) ^ (a + 1))) +
          (((1 - q) / q : ℝ) : ℂ) * term a)
    have hfN_eq : ∀ N : ℕ, fN N =
        (Complex.log (1 - w) - Complex.log (1 - w * (q : ℂ) ^ N)) +
          (((1 - q) / q : ℝ) : ℂ) * ∑ a ∈ Finset.range N, term a := fun N ↦ by
      dsimp only [fN]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      simpa using Finset.sum_range_sub' (fun a ↦ Complex.log (1 - w * (q : ℂ) ^ a)) N
    have hqC_norm : ‖(q : ℂ)‖ < 1 := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq1
    have hlog_N : Filter.Tendsto (fun N : ℕ ↦ Complex.log (1 - w * (q : ℂ) ^ N))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ ↦ 1 - w * (q : ℂ) ^ N) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqC_norm))
      have hclog1 : ContinuousAt Complex.log (1 : ℂ) :=
        continuousAt_id.clog Complex.one_mem_slitPlane
      have hcomp := hclog1.tendsto.comp h1
      rw [Complex.log_one] at hcomp
      exact hcomp
    have hfN_lim : Filter.Tendsto fN Filter.atTop
        (nhds (Complex.log (1 - w) - (((1 - q) / q : ℝ) : ℂ) * kLogDerivQPochC w (q : ℂ))) := by
      have hsub :=
        ((tendsto_const_nhds (x := Complex.log (1 - w))).sub hlog_N).add
          ((tendsto_const_nhds (x := (((1 - q) / q : ℝ) : ℂ))).mul
            hsum_term.hasSum.tendsto_sum_nat)
      have hlim_eq : Complex.log (1 - w) - 0 +
          (((1 - q) / q : ℝ) : ℂ) * ∑' a : ℕ, term a =
          Complex.log (1 - w) - (((1 - q) / q : ℝ) : ℂ) * kLogDerivQPochC w (q : ℂ) := by
        rw [kLogDerivQPochC_def]
        dsimp only [term]
        ring
      rw [hlim_eq] at hsub
      exact hsub.congr fun N ↦ (hfN_eq N).symm
    have hfN_le : ∀ N : ℕ, ‖fN N‖ ≤ (‖w‖ ^ 2 / δ ^ 2) * ((1 - q) / (1 + q)) := fun N ↦ by
      refine (norm_sum_le _ _).trans ?_
      have hstep : ∑ a ∈ Finset.range N,
          ‖(Complex.log (1 - w * (q : ℂ) ^ a) - Complex.log (1 - w * (q : ℂ) ^ (a + 1))) +
            (((1 - q) / q : ℝ) : ℂ) * term a‖ ≤
          ∑ a ∈ Finset.range N, (‖w‖ ^ 2 / δ ^ 2) * ((1 - q) ^ 2 * (q ^ 2) ^ a) :=
        Finset.sum_le_sum fun a _ ↦ norm_log_sub_add_step_le hw hδ hmin hq0 hq1 a
      refine hstep.trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hq2_nonneg : 0 ≤ q ^ 2 := sq_nonneg q
      have hq2_lt : q ^ 2 < 1 := by nlinarith
      have hsum_le : ∑ a ∈ Finset.range N, (q ^ 2) ^ a ≤ (1 - q ^ 2)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hq2_nonneg hq2_lt]
        exact (summable_geometric_of_lt_one hq2_nonneg hq2_lt).sum_le_tsum
          (Finset.range N) (fun a _ ↦ pow_nonneg hq2_nonneg a)
      have hpref : 0 ≤ (‖w‖ ^ 2 / δ ^ 2) * (1 - q) ^ 2 :=
        mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_left hsum_le hpref).trans_eq ?_
      have h1q : 1 - q ≠ 0 := by linarith
      have h1pq : 1 + q ≠ 0 := by linarith
      field_simp [h1q, h1pq]
      ring
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hfN_lim)
      (Filter.Eventually.of_forall hfN_le)
  have hgt0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id (lt_mem_nhds zero_lt_one)
  have hdiff_zero : Filter.Tendsto
      (fun q : ℝ ↦ Complex.log (1 - w) -
        (((1 - q) / q : ℝ) : ℂ) * kLogDerivQPochC w (q : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrhs : Filter.Tendsto (fun q : ℝ ↦ (‖w‖ ^ 2 / δ ^ 2) * ((1 - q) / (1 + q)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hcont : ContinuousAt (fun q : ℝ ↦ (‖w‖ ^ 2 / δ ^ 2) * ((1 - q) / (1 + q))) 1 :=
        continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.add continuousAt_id) (by norm_num))
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) hcont.tendsto
    refine squeeze_zero_norm' ?_ hrhs
    filter_upwards [self_mem_nhdsWithin, hgt0] with q (hq1 : q < 1) hq0
    rw [norm_norm]
    exact hq_bound q hq0 hq1
  have hpart1 : Filter.Tendsto
      (fun q : ℝ ↦ (((1 - q) / q : ℝ) : ℂ) * kLogDerivQPochC w (q : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Complex.log (1 - w))) := by
    have hsub := (tendsto_const_nhds (x := Complex.log (1 - w))).sub hdiff_zero
    simpa using hsub
  have hslope_real : Filter.Tendsto (fun q : ℝ ↦ q * Real.log q / (1 - q))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-1)) := by
    have hslope : Filter.Tendsto (slope Real.log 1) (nhdsWithin 1 {1}ᶜ) (nhds (1 : ℝ)⁻¹) :=
      hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero)
    have hmono : nhdsWithin (1 : ℝ) (Set.Iio 1) ≤ nhdsWithin (1 : ℝ) {1}ᶜ :=
      nhdsWithin_mono 1 fun _ (hx : _ < 1) ↦ hx.ne
    have hdiv : Filter.Tendsto (fun q : ℝ ↦ Real.log q / (1 - q))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (-1)) := by
      have hneg := (hslope.mono_left hmono).neg
      rw [inv_one] at hneg
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q (hq1 : q < 1)
      rw [slope_def_field, Real.log_one, sub_zero]
      field_simp [show q - 1 ≠ 0 by linarith, show 1 - q ≠ 0 by linarith]
      ring
    have hmul := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) Filter.tendsto_id).mul hdiv
    rw [one_mul] at hmul
    exact hmul.congr fun q ↦ by dsimp only [id_eq]; ring
  have hpart2 : Filter.Tendsto (fun q : ℝ ↦ ((q * Real.log q / (1 - q) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-1 : ℂ)) := by
    have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hslope_real
    rw [Complex.ofReal_neg, Complex.ofReal_one] at hcomp
    exact hcomp
  have hprod := hpart2.mul hpart1
  rw [neg_one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgt0] with q (hq1 : q < 1) hq0
  have h1q : (1 - (q : ℂ)) ≠ 0 := by exact_mod_cast (show 1 - q ≠ 0 by linarith)
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  push_cast
  field_simp [h1q, hqC]

/-- **Extended real K-theoretic $q$-Pochhammer asymptotic (`Lemma 4.8`, line 1183)**: for all
$x < 1$, $\ln q \cdot x \frac{\partial}{\partial x} \ln (x, q)_\infty \to -\ln(1 - x)$ as
$q \to 1^-$. -/
theorem tendsto_log_mul_kLogDerivQPoch_of_lt_one {x : ℝ} (hx : x < 1) :
    Filter.Tendsto (fun q : ℝ ↦ Real.log q * kLogDerivQPoch x q)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-Real.log (1 - x))) := by
  have hxC : (x : ℂ) ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
    rintro ⟨r, hr, hrx⟩
    exact absurd (hr.trans_eq (Complex.ofReal_injective hrx)) hx.not_ge
  have hC := tendsto_log_mul_kLogDerivQPochC hxC
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hC
  have h1x : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  rw [h1x, ← Complex.ofReal_log (by linarith)] at hre
  refine hre.congr fun q ↦ ?_
  dsimp only [Function.comp_apply]
  have htsum : ((kLogDerivQPoch x q : ℝ) : ℂ) = kLogDerivQPochC (x : ℂ) (q : ℂ) := by
    dsimp only [kLogDerivQPoch, kLogDerivQPochC]
    rw [Complex.ofReal_neg, Complex.ofReal_tsum]
    refine congrArg Neg.neg (tsum_congr fun a ↦ ?_)
    push_cast; rfl
  rw [← htsum, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **K-theoretic $q$-Pochhammer asymptotic (`Lemma 4.8`, line 1183)**: for $x \in (0, 1)$,
$\ln q \cdot x \frac{\partial}{\partial x} \ln (x, q)_\infty \to -\ln(1 - x)$ as $q \to 1^-$. -/
theorem tendsto_log_mul_kLogDerivQPoch {x : ℝ} (_hx0 : 0 < x) (hx1 : x < 1) :
    Filter.Tendsto (fun q : ℝ ↦ Real.log q * kLogDerivQPoch x q)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-Real.log (1 - x))) :=
  tendsto_log_mul_kLogDerivQPoch_of_lt_one hx1

/-- **Full $m \ge 0$ K-theoretic $q$-Pochhammer asymptotic (`Lemma 4.8`, line 1191)**: for all
$x < 1$, $\ln q \cdot \left(-\sum_{m = 0}^\infty \frac{x q^m}{1 - x q^m}\right) \to
-\ln(1 - x)$ as $q \to 1^-$. -/
theorem tendsto_log_mul_kLogDerivQPoch₀ {x : ℝ} (hx : x < 1) :
    Filter.Tendsto (fun q : ℝ ↦ Real.log q * kLogDerivQPoch₀ x q)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-Real.log (1 - x))) := by
  have hgt0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id (lt_mem_nhds zero_lt_one)
  have h0 : Filter.Tendsto (fun q : ℝ ↦ Real.log q * (-x / (1 - x)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hcont : ContinuousAt (fun q : ℝ ↦ Real.log q * (-x / (1 - x))) 1 :=
      (Real.continuousAt_log one_ne_zero).mul continuousAt_const
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) hcont.tendsto
  have hadd := h0.add (tendsto_log_mul_kLogDerivQPoch_of_lt_one hx)
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgt0] with q (hq1 : q < 1) hq0
  let c : ℝ := min (1 - x) 1
  have hc : 0 < c := lt_min (by linarith) zero_lt_one
  have hsum : Summable (fun a : ℕ ↦ x * q ^ a / (1 - x * q ^ a)) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left (|x| / c)) fun a ↦ ?_
    have hqa0 : 0 ≤ q ^ a := pow_nonneg hq0.le a
    have hqa1 : q ^ a ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hden : c ≤ 1 - x * q ^ a := by
      rcases le_or_gt 0 x with hx0 | hx0
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hqa0,
      abs_of_pos (hc.trans_le hden)]
    calc |x| * q ^ a / (1 - x * q ^ a)
        ≤ |x| * q ^ a / c :=
          div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hqa0) hc hden
      _ = (|x| / c) * q ^ a := by ring
  have hsplit := hsum.tsum_eq_zero_add
  simp only [pow_zero, mul_one] at hsplit
  dsimp only [kLogDerivQPoch₀, kLogDerivQPoch]
  rw [hsplit]
  ring

/-- **K-theoretic Bethe ansatz equations** for $\mathrm{Gr}(k, n)$ (`Subsection 4.4`,
`Proposition 4.7`, line 1173): $z \prod_{i \neq j} (-x_j / x_i) =
\prod_{\ell = 0}^{n - 1} (1 - x_j / u_\ell)$ for each $j \in \mathrm{Fin}\,k$. -/
def KBetheEq {K : Type*} [Field K] (k n : ℕ) (x : Fin k → K) (u : ℕ → K) (z : K) : Prop :=
  ∀ j : Fin k,
    z * ∏ i ∈ Finset.univ.filter (· ≠ j), (-x j / x i) =
      ∏ l ∈ Finset.range n, (1 - x j / u l)

/-- Unfolds `KBetheEq`. -/
theorem kBetheEq_def {K : Type*} [Field K] (k n : ℕ) (x : Fin k → K) (u : ℕ → K) (z : K) :
    KBetheEq k n x u z ↔
      ∀ j : Fin k, z * ∏ i ∈ Finset.univ.filter (· ≠ j), (-x j / x i) =
        ∏ l ∈ Finset.range n, (1 - x j / u l) :=
  Iff.rfl

/-- Characterization of `KBetheEq` via the K-theoretic falling factorial `(x_j | u)^n`. -/
@[simp, grind =] theorem kBetheEq_iff {K : Type*} [Field K] (k n : ℕ)
    (x : Fin k → K) (u : ℕ → K) (z : K) :
    KBetheEq k n x u z ↔
      ∀ j : Fin k, z * ∏ i ∈ Finset.univ.filter (· ≠ j), (-x j / x i) = kFallingFact (x j) u n := by
  simp only [KBetheEq, kFallingFact_eq_prod]

/-- Scaled logarithmic derivative of the real K-theoretic QDE integrand at $q \in (0, 1)$
(`Subsection 4.4`, `Proposition 4.7`, line 1179). -/
noncomputable def kSaddlePointExpr (k n : ℕ) (x : Fin k → ℝ) (u : ℕ → ℝ) (z : ℝ)
    (j : Fin k) (q : ℝ) : ℝ :=
  Real.log q *
    (∑ c ∈ Finset.univ.filter (· ≠ j), kLogDerivQPoch (x j / x c) q +
      ∑ b ∈ Finset.univ.filter (· ≠ j), (-kLogDerivQPoch (x b / x j) q) +
      ∑ l ∈ Finset.range n, (-kLogDerivQPoch (x j / u l) q)) -
    Real.log z

/-- **Real K-theoretic saddle-point asymptotics (`Proposition 4.7`, lines 1169–1245)**: for
nonzero $x_j$ with $x_b / x_c < 1$ ($b \neq c$) and $x_j / u_\ell < 1$ ($\ell < n$), as $q \to 1^-$
the scaled logarithmic derivative converges to
$\sum_{c \neq j} (-\ln(1 - x_j / x_c)) + \sum_{b \neq j} \ln(1 - x_b / x_j) +
\sum_{\ell < n} \ln(1 - x_j / u_\ell) - \ln z$. -/
theorem tendsto_kSaddlePointExpr {k n : ℕ} {x : Fin k → ℝ}
    (_hx0 : ∀ j : Fin k, x j ≠ 0) (hx_pair : ∀ b c : Fin k, b ≠ c → x b / x c < 1)
    {u : ℕ → ℝ} (hu : ∀ j : Fin k, ∀ l ∈ Finset.range n, x j / u l < 1)
    (z : ℝ) (j : Fin k) :
    Filter.Tendsto (kSaddlePointExpr k n x u z j) (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ c ∈ Finset.univ.filter (· ≠ j), (-Real.log (1 - x j / x c)) +
        ∑ b ∈ Finset.univ.filter (· ≠ j), Real.log (1 - x b / x j) +
        ∑ l ∈ Finset.range n, Real.log (1 - x j / u l) - Real.log z)) := by
  have hc_lim : Filter.Tendsto (fun q : ℝ ↦ ∑ c ∈ Finset.univ.filter (· ≠ j),
      Real.log q * kLogDerivQPoch (x j / x c) q)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ c ∈ Finset.univ.filter (· ≠ j), (-Real.log (1 - x j / x c)))) := by
    refine tendsto_sum_finset _ fun c hc ↦ ?_
    have hne := (Finset.mem_filter.mp hc).2
    exact tendsto_log_mul_kLogDerivQPoch_of_lt_one (hx_pair j c hne.symm)
  have hb_lim : Filter.Tendsto (fun q : ℝ ↦ ∑ b ∈ Finset.univ.filter (· ≠ j),
      Real.log q * (-kLogDerivQPoch (x b / x j) q))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ b ∈ Finset.univ.filter (· ≠ j), Real.log (1 - x b / x j))) := by
    refine tendsto_sum_finset _ fun b hb ↦ ?_
    have hne := (Finset.mem_filter.mp hb).2
    have h1 := (tendsto_log_mul_kLogDerivQPoch_of_lt_one (hx_pair b j hne)).neg
    rw [neg_neg] at h1
    refine h1.congr fun q ↦ by ring
  have hl_lim : Filter.Tendsto (fun q : ℝ ↦ ∑ l ∈ Finset.range n,
      Real.log q * (-kLogDerivQPoch (x j / u l) q))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ l ∈ Finset.range n, Real.log (1 - x j / u l))) := by
    refine tendsto_sum_finset _ fun l hl ↦ ?_
    have h1 := (tendsto_log_mul_kLogDerivQPoch_of_lt_one (hu j l hl)).neg
    rw [neg_neg] at h1
    refine h1.congr fun q ↦ by ring
  refine (((hc_lim.add hb_lim).add hl_lim).sub tendsto_const_nhds).congr fun q ↦ ?_
  simp only [kSaddlePointExpr, mul_add, Finset.mul_sum]

/-- Scaled logarithmic derivative of the complex K-theoretic QDE integrand at $q \in (0, 1)$
(`Subsection 4.4`, `Proposition 4.7`, line 1179). -/
noncomputable def kComplexSaddlePointExpr (k n : ℕ) (x : Fin k → ℂ) (u : ℕ → ℂ) (z : ℂ)
    (j : Fin k) (q : ℝ) : ℂ :=
  (Real.log q : ℂ) *
    (∑ c ∈ Finset.univ.filter (· ≠ j), kLogDerivQPochC (x j / x c) (q : ℂ) +
      ∑ b ∈ Finset.univ.filter (· ≠ j), (-kLogDerivQPochC (x b / x j) (q : ℂ)) +
      ∑ l ∈ Finset.range n, (-kLogDerivQPochC (x j / u l) (q : ℂ))) -
    Complex.log z

/-- **Complex K-theoretic saddle-point asymptotics (`Proposition 4.7`, lines 1169–1245)**: when
$x_b / x_c \notin [1, \infty)$ ($b \neq c$) and $x_j / u_\ell \notin [1, \infty)$ ($\ell < n$), as
$q \to 1^-$ the scaled logarithmic derivative converges to
$\sum_{c \neq j} (-\ln(1 - x_j / x_c)) + \sum_{b \neq j} \ln(1 - x_b / x_j) +
\sum_{\ell < n} \ln(1 - x_j / u_\ell) - \ln z$. -/
theorem tendsto_kComplexSaddlePointExpr {k n : ℕ} {x : Fin k → ℂ}
    (hx_pair : ∀ b c : Fin k, b ≠ c → x b / x c ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    {u : ℕ → ℂ}
    (hu : ∀ j : Fin k, ∀ l ∈ Finset.range n, x j / u l ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (z : ℂ) (j : Fin k) :
    Filter.Tendsto (kComplexSaddlePointExpr k n x u z j) (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ c ∈ Finset.univ.filter (· ≠ j), (-Complex.log (1 - x j / x c)) +
        ∑ b ∈ Finset.univ.filter (· ≠ j), Complex.log (1 - x b / x j) +
        ∑ l ∈ Finset.range n, Complex.log (1 - x j / u l) - Complex.log z)) := by
  have hc_lim : Filter.Tendsto (fun q : ℝ ↦ ∑ c ∈ Finset.univ.filter (· ≠ j),
      (Real.log q : ℂ) * kLogDerivQPochC (x j / x c) (q : ℂ))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ c ∈ Finset.univ.filter (· ≠ j), (-Complex.log (1 - x j / x c)))) := by
    refine tendsto_sum_finset _ fun c hc ↦ ?_
    have hne := (Finset.mem_filter.mp hc).2
    exact tendsto_log_mul_kLogDerivQPochC (hx_pair j c hne.symm)
  have hb_lim : Filter.Tendsto (fun q : ℝ ↦ ∑ b ∈ Finset.univ.filter (· ≠ j),
      (Real.log q : ℂ) * (-kLogDerivQPochC (x b / x j) (q : ℂ)))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ b ∈ Finset.univ.filter (· ≠ j), Complex.log (1 - x b / x j))) := by
    refine tendsto_sum_finset _ fun b hb ↦ ?_
    have hne := (Finset.mem_filter.mp hb).2
    have h1 := (tendsto_log_mul_kLogDerivQPochC (hx_pair b j hne)).neg
    rw [neg_neg] at h1
    refine h1.congr fun q ↦ by ring
  have hl_lim : Filter.Tendsto (fun q : ℝ ↦ ∑ l ∈ Finset.range n,
      (Real.log q : ℂ) * (-kLogDerivQPochC (x j / u l) (q : ℂ)))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ l ∈ Finset.range n, Complex.log (1 - x j / u l))) := by
    refine tendsto_sum_finset _ fun l hl ↦ ?_
    have h1 := (tendsto_log_mul_kLogDerivQPochC (hu j l hl)).neg
    rw [neg_neg] at h1
    refine h1.congr fun q ↦ by ring
  refine (((hc_lim.add hb_lim).add hl_lim).sub tendsto_const_nhds).congr fun q ↦ ?_
  simp only [kComplexSaddlePointExpr, mul_add, Finset.mul_sum]

/-- Complex saddle-point logarithmic equation implies `KBetheEq` in $\mathbb{C}$
(`Subsection 4.4`, `Proposition 4.7`, lines 1241–1245). -/
theorem kBetheEq_of_complex_saddlePoint {k n : ℕ} {x : Fin k → ℂ}
    (hx : Function.Injective x) (hx0 : ∀ j : Fin k, x j ≠ 0)
    {u : ℕ → ℂ} (hu : ∀ j : Fin k, ∀ l ∈ Finset.range n, 1 - x j / u l ≠ 0)
    {z : ℂ} (hz : z ≠ 0)
    (hsaddle : ∀ j : Fin k,
      ∑ c ∈ Finset.univ.filter (· ≠ j), (-Complex.log (1 - x j / x c)) +
        ∑ b ∈ Finset.univ.filter (· ≠ j), Complex.log (1 - x b / x j) +
        ∑ l ∈ Finset.range n, Complex.log (1 - x j / u l) - Complex.log z = 0) :
    KBetheEq k n x u z := by
  intro j
  have hexp := congrArg Complex.exp (hsaddle j)
  rw [Complex.exp_zero, Complex.exp_sub, Complex.exp_add, Complex.exp_add,
    Complex.exp_sum, Complex.exp_sum, Complex.exp_sum, Complex.exp_log hz] at hexp
  have h1_c : ∀ c ∈ Finset.univ.filter (· ≠ j), 1 - x j / x c ≠ 0 := fun c hc ↦
    sub_ne_zero.mpr (fun h ↦ hx.ne (Finset.mem_filter.mp hc).2.symm
      ((div_eq_one_iff_eq (hx0 c)).mp h.symm))
  have h1_b : ∀ b ∈ Finset.univ.filter (· ≠ j), 1 - x b / x j ≠ 0 := fun b hb ↦
    sub_ne_zero.mpr (fun h ↦ hx.ne (Finset.mem_filter.mp hb).2
      ((div_eq_one_iff_eq (hx0 j)).mp h.symm))
  have hlog_c : ∏ c ∈ Finset.univ.filter (· ≠ j), Complex.exp (-Complex.log (1 - x j / x c)) =
      ∏ c ∈ Finset.univ.filter (· ≠ j), (1 - x j / x c)⁻¹ :=
    Finset.prod_congr rfl fun c hc ↦ by rw [Complex.exp_neg, Complex.exp_log (h1_c c hc)]
  have hlog_b : ∏ b ∈ Finset.univ.filter (· ≠ j), Complex.exp (Complex.log (1 - x b / x j)) =
      ∏ b ∈ Finset.univ.filter (· ≠ j), (1 - x b / x j) :=
    Finset.prod_congr rfl fun b hb ↦ Complex.exp_log (h1_b b hb)
  have hlog_l : ∏ l ∈ Finset.range n, Complex.exp (Complex.log (1 - x j / u l)) =
      ∏ l ∈ Finset.range n, (1 - x j / u l) :=
    Finset.prod_congr rfl fun l hl ↦ Complex.exp_log (hu j l hl)
  rw [hlog_c, hlog_b, hlog_l, ← Finset.prod_mul_distrib, div_eq_iff hz, one_mul] at hexp
  have hcancel : (∏ i ∈ Finset.univ.filter (· ≠ j), ((1 - x j / x i)⁻¹ * (1 - x i / x j))) *
      (∏ i ∈ Finset.univ.filter (· ≠ j), (-x j / x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne := (Finset.mem_filter.mp hi).2
    have hsub : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hne)
    field_simp [hx0 i, hx0 j, hsub]; ring
  have hmul := congrArg (· * ∏ i ∈ Finset.univ.filter (· ≠ j), (-x j / x i)) hexp
  calc z * ∏ i ∈ Finset.univ.filter (· ≠ j), (-x j / x i)
      = ((∏ i ∈ Finset.univ.filter (· ≠ j), ((1 - x j / x i)⁻¹ * (1 - x i / x j))) *
          ∏ l ∈ Finset.range n, (1 - x j / u l)) *
          ∏ i ∈ Finset.univ.filter (· ≠ j), (-x j / x i) := hmul.symm
    _ = ((∏ i ∈ Finset.univ.filter (· ≠ j), ((1 - x j / x i)⁻¹ * (1 - x i / x j))) *
          ∏ i ∈ Finset.univ.filter (· ≠ j), (-x j / x i)) *
          ∏ l ∈ Finset.range n, (1 - x j / u l) := by ring
    _ = ∏ l ∈ Finset.range n, (1 - x j / u l) := by rw [hcancel, one_mul]

/-- **Complex K-theoretic Bethe equations from saddle-point limit (`Proposition 4.7`,
lines 1169–1248)**: for $k \ge 1$ and nonzero $\mathbf{x}, z$ in the slit-plane domain
$x_b / x_c \notin [1, \infty)$ ($b \neq c$), $x_j / u_\ell \notin [1, \infty)$ ($\ell < n$), if
`kComplexSaddlePointExpr k n x u z j q → 0` as $q \to 1^-$ for every $j \in \mathrm{Fin}\,k$, then
`KBetheEq k n x u z` holds. -/
theorem kBetheEq_of_complex_saddlePoint_limit {k n : ℕ} {x : Fin k → ℂ}
    (hx0 : ∀ j : Fin k, x j ≠ 0)
    (hx_pair : ∀ b c : Fin k, b ≠ c → x b / x c ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    {u : ℕ → ℂ}
    (hu : ∀ j : Fin k, ∀ l ∈ Finset.range n, x j / u l ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    {z : ℂ} (hz : z ≠ 0)
    (hlim : ∀ j : Fin k,
      Filter.Tendsto (kComplexSaddlePointExpr k n x u z j)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) :
    KBetheEq k n x u z := by
  have _ : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Iio 1)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp)
  have hsaddle : ∀ j : Fin k,
      ∑ c ∈ Finset.univ.filter (· ≠ j), (-Complex.log (1 - x j / x c)) +
        ∑ b ∈ Finset.univ.filter (· ≠ j), Complex.log (1 - x b / x j) +
        ∑ l ∈ Finset.range n, Complex.log (1 - x j / u l) - Complex.log z = 0 :=
    fun j ↦ tendsto_nhds_unique (tendsto_kComplexSaddlePointExpr hx_pair hu z j) (hlim j)
  have hx_inj : Function.Injective x := fun b c hbc ↦ by
    by_contra hne
    have h1 : x b / x c = 1 := by rw [hbc, div_self (hx0 c)]
    exact hx_pair b c hne ⟨1, le_rfl, by simp [h1]⟩
  have hu_ne : ∀ j : Fin k, ∀ l ∈ Finset.range n, 1 - x j / u l ≠ 0 := fun j l hl h0 ↦
    hu j l hl ⟨1, le_rfl, by simp [(sub_eq_zero.mp h0).symm]⟩
  exact kBetheEq_of_complex_saddlePoint hx_inj hx0 hu_ne hz hsaddle

/-- **Real K-theoretic Bethe equations from saddle-point vanishing (`Proposition 4.7`,
line 1245)**: vanishing of the $q \to 1^-$ saddle-point limit implies `KBetheEq k n x u z`. -/
theorem kBetheEq_of_saddlePoint_limit {k n : ℕ} {x : Fin k → ℝ}
    (hx0 : ∀ j : Fin k, x j ≠ 0) (hx_pair : ∀ b c : Fin k, b ≠ c → x b / x c < 1)
    {u : ℕ → ℝ} (hu : ∀ j : Fin k, ∀ l ∈ Finset.range n, x j / u l < 1)
    {z : ℝ} (hz : 0 < z)
    (hvanish : ∀ j : Fin k,
      ∑ c ∈ Finset.univ.filter (· ≠ j), (-Real.log (1 - x j / x c)) +
        ∑ b ∈ Finset.univ.filter (· ≠ j), Real.log (1 - x b / x j) +
        ∑ l ∈ Finset.range n, Real.log (1 - x j / u l) - Real.log z = 0) :
    KBetheEq k n x u z := by
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    by_contra hne
    have hlt := hx_pair i j hne
    rw [hij, div_self (hx0 j)] at hlt; linarith
  have hu_ne : ∀ j : Fin k, ∀ l ∈ Finset.range n, 1 - x j / u l ≠ 0 := fun j l hl ↦
    by linarith [hu j l hl]
  have hc := kBetheEq_of_complex_saddlePoint
    (fun i j h ↦ hx_inj (Complex.ofReal_injective h))
    (fun j ↦ Complex.ofReal_ne_zero.mpr (hx0 j))
    (fun j l hl ↦ by
      have : (1 - (x j : ℂ) / (u l : ℂ)) = ((1 - x j / u l : ℝ) : ℂ) := by push_cast; rfl
      rw [this]; exact Complex.ofReal_ne_zero.mpr (hu_ne j l hl))
    (Complex.ofReal_ne_zero.mpr hz.ne')
    (fun j ↦ by
      have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) (hvanish j)
      simp only [Complex.ofReal_zero, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_sum, Complex.ofReal_neg] at hcast
      rw [Complex.ofReal_log hz.le] at hcast
      have h1 : ∀ c ∈ Finset.univ.filter (· ≠ j),
          -((Real.log (1 - x j / x c) : ℝ) : ℂ) = -Complex.log (1 - (x j : ℂ) / (x c : ℂ)) :=
        fun c hc ↦ by
          rw [Complex.ofReal_log
            (by linarith [hx_pair j c (Finset.mem_filter.mp hc).2.symm])]
          push_cast; rfl
      have h2 : ∀ b ∈ Finset.univ.filter (· ≠ j),
          ((Real.log (1 - x b / x j) : ℝ) : ℂ) = Complex.log (1 - (x b : ℂ) / (x j : ℂ)) :=
        fun b hb ↦ by
          rw [Complex.ofReal_log (by linarith [hx_pair b j (Finset.mem_filter.mp hb).2])]
          push_cast; rfl
      have h3 : ∀ l ∈ Finset.range n,
          ((Real.log (1 - x j / u l) : ℝ) : ℂ) = Complex.log (1 - (x j : ℂ) / (u l : ℂ)) :=
        fun l hl ↦ by
          rw [Complex.ofReal_log (by linarith [hu j l hl])]; push_cast; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3] at hcast
      exact hcast)
  intro j
  apply Complex.ofReal_injective
  push_cast
  exact hc j

/-- Real non-vacuity witness for `Proposition 4.7`: for $k = 2, n = 3$, the configuration
$x = (1, -2)$, $u = (2, 2, -3)$, $z = 2/3$ satisfies all real saddle-point hypotheses and solves
`KBetheEq`. -/
theorem exists_kBetheEq_saddlePoint_witness :
    ∃ (x : Fin 2 → ℝ) (u : ℕ → ℝ) (z : ℝ),
      (∀ j : Fin 2, x j ≠ 0) ∧
      (∀ b c : Fin 2, b ≠ c → x b / x c < 1) ∧
      (∀ j : Fin 2, ∀ l ∈ Finset.range 3, x j / u l < 1) ∧
      (∀ l : ℕ, u l ≠ 0) ∧
      0 < z ∧
      (∀ j : Fin 2,
        ∑ c ∈ Finset.univ.filter (· ≠ j), (-Real.log (1 - x j / x c)) +
          ∑ b ∈ Finset.univ.filter (· ≠ j), Real.log (1 - x b / x j) +
          ∑ l ∈ Finset.range 3, Real.log (1 - x j / u l) - Real.log z = 0) ∧
      KBetheEq 2 3 x u z := by
  let x : Fin 2 → ℝ := ![1, -2]
  let u : ℕ → ℝ := fun l ↦ if l = 2 then -3 else 2
  let z : ℝ := 2 / 3
  have hx0 : ∀ j : Fin 2, x j ≠ 0 := fun j ↦ by fin_cases j <;> simp [x]
  have hx_pair : ∀ b c : Fin 2, b ≠ c → x b / x c < 1 := fun b c hbc ↦ by
    fin_cases b <;> fin_cases c <;> simp_all [x] <;> norm_num
  have hu : ∀ j : Fin 2, ∀ l ∈ Finset.range 3, x j / u l < 1 := fun j l hl ↦ by
    rw [Finset.mem_range] at hl
    fin_cases j <;> interval_cases l <;> simp [x, u] <;> norm_num
  have hu0 : ∀ l : ℕ, u l ≠ 0 := fun l ↦ by dsimp only [u]; split_ifs <;> norm_num
  have hz : 0 < z := by norm_num [z]
  have hvanish : ∀ j : Fin 2,
      ∑ c ∈ Finset.univ.filter (· ≠ j), (-Real.log (1 - x j / x c)) +
        ∑ b ∈ Finset.univ.filter (· ≠ j), Real.log (1 - x b / x j) +
        ∑ l ∈ Finset.range 3, Real.log (1 - x j / u l) - Real.log z = 0 := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hf0 : (Finset.univ.filter (· ≠ (0 : Fin 2))) = {1} := by
        ext i; fin_cases i <;> simp
      rw [hf0, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [x, u, z, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceEqDiff, ↓reduceIte]
      have h1 : 1 - (1 : ℝ) / (-2) = 3 / 2 := by norm_num
      have h2 : 1 - (-2 : ℝ) / 1 = 3 := by norm_num
      have h3 : 1 - (1 : ℝ) / 2 = 1 / 2 := by norm_num
      have h4 : 1 - (1 : ℝ) / (-3) = 4 / 3 := by norm_num
      rw [h1, h2, h3, h4, Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
        Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat,
        Real.log_div (by norm_num) (by norm_num)]
      ring
    · have hf1 : (Finset.univ.filter (· ≠ (1 : Fin 2))) = {0} := by
        ext i; fin_cases i <;> simp
      rw [hf1, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [x, u, z, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceEqDiff, ↓reduceIte]
      have h1 : 1 - (-2 : ℝ) / 1 = 3 := by norm_num
      have h2 : 1 - (1 : ℝ) / (-2) = 3 / 2 := by norm_num
      have h3 : 1 - (-2 : ℝ) / 2 = 2 := by norm_num
      have h4 : 1 - (-2 : ℝ) / (-3) = 1 / 3 := by norm_num
      rw [h1, h2, h3, h4, Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
        Real.log_div (by norm_num) (by norm_num)]
      ring
  exact ⟨x, u, z, hx0, hx_pair, hu, hu0, hz, hvanish,
    kBetheEq_of_saddlePoint_limit hx0 hx_pair hu hz hvanish⟩

/-- Complex non-vacuity witness on $\mathrm{Gr}(2, 4)$ (`Proposition 4.7`): for $k = 2, n = 4$,
the configuration $x = (1, -1)$, $u_\ell = 2 (-1)^\ell$, $z = 9 / 16$ satisfies all hypotheses of
`tendsto_kComplexSaddlePointExpr` and `kBetheEq_of_complex_saddlePoint_limit` and solves
`KBetheEq 2 4 x u z`. -/
theorem exists_kBetheEq_complex_saddlePoint_witness :
    ∃ (x : Fin 2 → ℂ) (u : ℕ → ℂ) (z : ℂ),
      Function.Injective x ∧
      (∀ j : Fin 2, x j ≠ 0) ∧
      (∀ b c : Fin 2, b ≠ c → x b / x c ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) ∧
      (∀ j : Fin 2, ∀ l ∈ Finset.range 4,
        x j / u l ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) ∧
      (∀ l : ℕ, u l ≠ 0) ∧
      z ≠ 0 ∧
      (∀ j : Fin 2,
        Filter.Tendsto (kComplexSaddlePointExpr 2 4 x u z j)
          (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) ∧
      KBetheEq 2 4 x u z := by
  let x : Fin 2 → ℂ := ![1, -1]
  let u : ℕ → ℂ := fun l ↦ if Even l then 2 else -2
  let z : ℂ := 9 / 16
  have hx_inj : Function.Injective x := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [x] <;> norm_num at hab
  have hx0 : ∀ j : Fin 2, x j ≠ 0 := fun j ↦ by fin_cases j <;> simp [x]
  have hx_pair : ∀ b c : Fin 2, b ≠ c → x b / x c ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
    intro b c hbc
    rintro ⟨r, hr, hrc⟩
    rw [Set.mem_Ici] at hr
    have hre := congrArg Complex.re hrc
    simp only [Complex.ofReal_re] at hre
    fin_cases b <;> fin_cases c <;> simp_all [x] <;> linarith
  have hu : ∀ j : Fin 2, ∀ l ∈ Finset.range 4,
      x j / u l ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
    intro j l hl
    rw [Finset.mem_range] at hl
    rintro ⟨r, hr, hrc⟩
    rw [Set.mem_Ici] at hr
    have hre := congrArg Complex.re hrc
    simp only [Complex.ofReal_re] at hre
    fin_cases j <;> interval_cases l <;>
      simp [x, u, show ¬ Even (3 : ℕ) by decide] at hre <;> norm_num at hre <;> linarith
  have hu0 : ∀ l : ℕ, u l ≠ 0 := fun l ↦ by dsimp only [u]; split_ifs <;> norm_num
  have hz : z ≠ 0 := by norm_num [z]
  have hlog_id : (Complex.log (1 / 2 : ℂ) + Complex.log (3 / 2 : ℂ) +
      Complex.log (1 / 2 : ℂ) + Complex.log (3 / 2 : ℂ)) - Complex.log (9 / 16 : ℂ) = 0 := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    have h32 : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
    have h916 : (9 / 16 : ℂ) = ((9 / 16 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, h32, h916, ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_log (by norm_num),
      ← Complex.ofReal_log (by norm_num)]
    norm_cast
    rw [one_div, Real.log_inv, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
      Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    ring
  have hvanish : ∀ j : Fin 2,
      ∑ c ∈ Finset.univ.filter (· ≠ j), (-Complex.log (1 - x j / x c)) +
        ∑ b ∈ Finset.univ.filter (· ≠ j), Complex.log (1 - x b / x j) +
        ∑ l ∈ Finset.range 4, Complex.log (1 - x j / u l) - Complex.log z = 0 := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hf0 : (Finset.univ.filter (· ≠ (0 : Fin 2))) = {1} := by
        ext i; fin_cases i <;> simp
      rw [hf0, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [x, u, z, Matrix.cons_val_zero, Matrix.cons_val_one, Even.zero, ↓reduceIte,
        Nat.not_even_one, show Even (2 : ℕ) by decide, show ¬ Even (3 : ℕ) by decide]
      have hsub1 : (1 : ℂ) - 1 / (-1) = 2 := by norm_num
      have hsub2 : (1 : ℂ) - (-1) / 1 = 2 := by norm_num
      have hsub3 : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
      have hsub4 : (1 : ℂ) - 1 / (-2) = 3 / 2 := by norm_num
      rw [hsub1, hsub2, hsub3, hsub4, neg_add_cancel, zero_add]
      exact hlog_id
    · have hf1 : (Finset.univ.filter (· ≠ (1 : Fin 2))) = {0} := by
        ext i; fin_cases i <;> simp
      rw [hf1, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [x, u, z, Matrix.cons_val_zero, Matrix.cons_val_one, Even.zero, ↓reduceIte,
        Nat.not_even_one, show Even (2 : ℕ) by decide, show ¬ Even (3 : ℕ) by decide]
      have hsub1 : (1 : ℂ) - (-1) / 1 = 2 := by norm_num
      have hsub2 : (1 : ℂ) - 1 / (-1) = 2 := by norm_num
      have hsub3 : (1 : ℂ) - (-1) / 2 = 3 / 2 := by norm_num
      have hsub4 : (1 : ℂ) - (-1) / (-2) = 1 / 2 := by norm_num
      rw [hsub1, hsub2, hsub3, hsub4, neg_add_cancel, zero_add]
      calc Complex.log (3 / 2 : ℂ) + Complex.log (1 / 2 : ℂ) +
            Complex.log (3 / 2 : ℂ) + Complex.log (1 / 2 : ℂ) - Complex.log (9 / 16 : ℂ)
          = (Complex.log (1 / 2 : ℂ) + Complex.log (3 / 2 : ℂ) +
              Complex.log (1 / 2 : ℂ) + Complex.log (3 / 2 : ℂ)) - Complex.log (9 / 16 : ℂ) := by
            ring
        _ = 0 := hlog_id
  have hlim : ∀ j : Fin 2,
      Filter.Tendsto (kComplexSaddlePointExpr 2 4 x u z j)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    intro j
    simpa only [hvanish j] using tendsto_kComplexSaddlePointExpr hx_pair hu z j
  exact ⟨x, u, z, hx_inj, hx0, hx_pair, hu, hu0, hz, hlim,
    kBetheEq_of_complex_saddlePoint_limit hx0 hx_pair hu hz hlim⟩

end Papers.arxiv_2510_21653
