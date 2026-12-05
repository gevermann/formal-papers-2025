module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan B. Hill, "Symmetrization for high
   dimensional dependent random variables", arXiv:2506.00547v1, https://arxiv.org/abs/2506.00547v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions, Convex Loss Class, and Remainder Functionals

Core definitions, block-partition identities, Kolmogorov approximation distances, convex loss
functionals ($\Psi$), Edmundson–Madansky upper bounds, and symmetrization remainder terms for
high-dimensional dependent random vectors (`arXiv:2506.00547v1`).

## Main declarations

- `sampleMean`, `centeredSampleMean`, `blockIndex`, `blockSum`, `blockMultiplier`,
  `normPartialSum`, `normBlockPartialSum`, `symmSampleMean`: sample averages, block-wise
  multipliers, and normalized sums (`\label{sec:intro}`, `\label{sec:dep_b}`).
- `coordMaxAbs`, `kolmogorovMaxDist`: coordinate-wise $\ell_\infty$ maximum and Kolmogorov
  distances $\rho_n, \rho_n^*$ (`\label{rhos}`).
- `IsConvexLoss`, `HasLossDeriv`, `IsConvexLoss.integral_abs_le`, `isConvexLoss_rpow`,
  `hasLossDeriv_rpow`, `isConvexLoss_exp_rpow_sub_one`, `hasLossDeriv_exp_rpow_sub_one`:
  non-decreasing convex loss class $\Psi$ and Edmundson–Madansky bound (`\label{sec:symm}`).
- `boundedRemainder`, `truncationBlockingRemainder`, `lpNormReal`, `truncationTailRemainder`,
  `symmTruncationTailRemainder`: blocking and truncation remainder terms (`\label{Rn}`,
  `\label{Rn2}`).

## Source correspondence

`symm_convex_dep_v12.tex`: `\label{sec:intro}`, `\label{sec:symm}`,
`\label{sec:dep_b}`, `\label{X_sig}`, `\label{rhos}`, `\label{Rn}`, `\label{sec:dep_ub}`,
`\label{Rn2}`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2506_00547

/-! ### 1. Sample Means and Block-Wise Multipliers -/

section SampleAndBlocks

variable {Ω : Type*} {p n N b : ℕ}

/-- Coordinate-wise sample mean $\bar{x}_{i,n} = n^{-1} \sum_{t=1}^n x_{i,t}$. -/
def sampleMean (x : Fin p → Fin n → Ω → ℝ) (i : Fin p) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t : Fin n, x i t ω

/-- Definitional unfolding of `sampleMean`. -/
lemma sampleMean_def (x : Fin p → Fin n → Ω → ℝ) (i : Fin p) :
    sampleMean x i = fun ω ↦ (n : ℝ)⁻¹ * ∑ t : Fin n, x i t ω := rfl

/-- Evaluation of `sampleMean` at $\omega$. -/
@[simp, grind =] lemma sampleMean_apply (x : Fin p → Fin n → Ω → ℝ) (i : Fin p) (ω : Ω) :
    sampleMean x i ω = (n : ℝ)⁻¹ * ∑ t : Fin n, x i t ω := rfl

/-- Centered coordinate-wise sample mean
$n^{-1} \sum_{t=1}^n (x_{i,t} - \mathbb{E}[x_{i,t}])$. -/
def centeredSampleMean [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Fin p → Fin n → Ω → ℝ) (i : Fin p) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t : Fin n, (x i t ω - ∫ ω', x i t ω' ∂μ)

/-- Definitional unfolding of `centeredSampleMean`. -/
lemma centeredSampleMean_def [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Fin p → Fin n → Ω → ℝ) (i : Fin p) :
    centeredSampleMean μ x i = fun ω ↦ (n : ℝ)⁻¹ * ∑ t : Fin n, (x i t ω - ∫ ω', x i t ω' ∂μ) := rfl

/-- Evaluation of `centeredSampleMean` at $\omega$. -/
@[simp, grind =] lemma centeredSampleMean_apply [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Fin p → Fin n → Ω → ℝ) (i : Fin p) (ω : Ω) :
    centeredSampleMean μ x i ω = (n : ℝ)⁻¹ * ∑ t : Fin n, (x i t ω - ∫ ω', x i t ω' ∂μ) := rfl

/-- When every observation has zero expectation, `centeredSampleMean` equals `sampleMean`. -/
lemma centeredSampleMean_eq_sampleMean [MeasurableSpace Ω] {μ : Measure Ω}
    {x : Fin p → Fin n → Ω → ℝ} (hzero : ∀ i t, ∫ ω', x i t ω' ∂μ = 0) :
    centeredSampleMean μ x = sampleMean x := by
  ext i ω; simp [centeredSampleMean_apply, sampleMean_apply, hzero]

/-- Sample index $l \cdot b + k \in \mathrm{Fin}(N \cdot b)$ for block $l \in \mathrm{Fin}\,N$ and
within-block offset $k \in \mathrm{Fin}\,b$. -/
def blockIndex (l : Fin N) (k : Fin b) : Fin (N * b) :=
  ⟨l.1 * b + k.1, by
    calc l.1 * b + k.1 < l.1 * b + b := Nat.add_lt_add_left k.2 _
      _ = (l.1 + 1) * b := by ring
      _ ≤ N * b := Nat.mul_le_mul_right b l.2⟩

/-- Definitional value of `blockIndex`. -/
@[simp, grind =] lemma val_blockIndex (l : Fin N) (k : Fin b) :
    (blockIndex l k).1 = l.1 * b + k.1 := rfl

/-- Equivalence between `Fin N × Fin b` and `Fin (N * b)` induced by `blockIndex`. -/
def blockIndexEquiv (hb : 0 < b) : Fin N × Fin b ≃ Fin (N * b) where
  toFun lk := blockIndex lk.1 lk.2
  invFun t :=
    (⟨t.1 / b, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, t.2])⟩,
     ⟨t.1 % b, Nat.mod_lt t.1 hb⟩)
  left_inv := by
    rintro ⟨l, k⟩
    ext
    · simp only [val_blockIndex]
      rw [mul_comm l.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt k.2, add_zero]
    · simp only [val_blockIndex]
      rw [mul_comm l.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
  right_inv t := by
    ext
    simp only [val_blockIndex]
    rw [mul_comm (t.1 / b) b, Nat.div_add_mod]

/-- Evaluation of `blockIndexEquiv`. -/
@[simp, grind =] lemma blockIndexEquiv_apply (hb : 0 < b) (lk : Fin N × Fin b) :
    blockIndexEquiv hb lk = blockIndex lk.1 lk.2 := rfl

/-- Block partial sum $\mathcal{S}_{n,l}(i) = \sum_{k=0}^{b-1} x_{i, l b + k}$. -/
def blockSum (x : Fin p → Fin (N * b) → Ω → ℝ) (l : Fin N) (i : Fin p) (ω : Ω) : ℝ :=
  ∑ k : Fin b, x i (blockIndex l k) ω

/-- Definitional unfolding of `blockSum`. -/
lemma blockSum_def (x : Fin p → Fin (N * b) → Ω → ℝ) (l : Fin N) (i : Fin p) :
    blockSum x l i = fun ω ↦ ∑ k : Fin b, x i (blockIndex l k) ω := rfl

/-- Evaluation of `blockSum` at $\omega$. -/
@[simp, grind =] lemma blockSum_apply (x : Fin p → Fin (N * b) → Ω → ℝ)
    (l : Fin N) (i : Fin p) (ω : Ω) :
    blockSum x l i ω = ∑ k : Fin b, x i (blockIndex l k) ω := rfl

/-- Block-wise multiplier $\eta_t = \varepsilon_l$ for $t \in \mathfrak{B}_l$. -/
def blockMultiplier (ε : Fin N → Ω → ℝ) (t : Fin (N * b)) (ω : Ω) : ℝ :=
  ε ⟨t.1 / b, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, t.2])⟩ ω

/-- Definitional unfolding of `blockMultiplier`. -/
lemma blockMultiplier_def (ε : Fin N → Ω → ℝ) (t : Fin (N * b)) :
    blockMultiplier ε t =
      fun ω ↦ ε ⟨t.1 / b, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, t.2])⟩ ω := rfl

/-- Evaluation of `blockMultiplier` at $\omega$. -/
@[simp, grind =] lemma blockMultiplier_apply (ε : Fin N → Ω → ℝ)
    (t : Fin (N * b)) (ω : Ω) :
    blockMultiplier ε t ω =
      ε ⟨t.1 / b, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, t.2])⟩ ω := rfl

/-- On block $l$, `blockMultiplier ε (blockIndex l k)` equals `ε l`. -/
lemma blockMultiplier_blockIndex (hb : 0 < b) (ε : Fin N → Ω → ℝ)
    (l : Fin N) (k : Fin b) (ω : Ω) :
    blockMultiplier ε (blockIndex l k) ω = ε l ω := by
  simp only [blockMultiplier_apply]
  congr 1; ext
  simp only [val_blockIndex]
  rw [mul_comm l.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt k.2, add_zero]

/-- Identity $\sum_{t=1}^n \eta_t x_{i,t} = \sum_{l=1}^{\mathcal{N}_n} \varepsilon_l
\mathcal{S}_{n,l}(i)$. -/
theorem sum_blockMultiplier_mul_eq_sum_blockSum (hb : 0 < b)
    (x : Fin p → Fin (N * b) → Ω → ℝ) (ε : Fin N → Ω → ℝ) (i : Fin p) (ω : Ω) :
    ∑ t : Fin (N * b), blockMultiplier ε t ω * x i t ω =
      ∑ l : Fin N, ε l ω * blockSum x l i ω := by
  rw [← Equiv.sum_comp (blockIndexEquiv hb)]
  simp only [blockIndexEquiv_apply, blockMultiplier_blockIndex hb, blockSum_apply,
    Fintype.sum_prod_type, Finset.mul_sum]

/-- Normalized partial sum $\mathcal{X}_n(i) = n^{-1/2} \sum_{t=1}^n x_{i,t}$. -/
def normPartialSum (x : Fin p → Fin n → Ω → ℝ) (i : Fin p) (ω : Ω) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ t : Fin n, x i t ω

/-- Definitional unfolding of `normPartialSum`. -/
lemma normPartialSum_def (x : Fin p → Fin n → Ω → ℝ) (i : Fin p) :
    normPartialSum x i = fun ω ↦ (Real.sqrt n)⁻¹ * ∑ t : Fin n, x i t ω := rfl

/-- Evaluation of `normPartialSum` at $\omega$. -/
@[simp, grind =] lemma normPartialSum_apply (x : Fin p → Fin n → Ω → ℝ)
    (i : Fin p) (ω : Ω) :
    normPartialSum x i ω = (Real.sqrt n)⁻¹ * ∑ t : Fin n, x i t ω := rfl

/-- Relation $\mathcal{X}_n(i) = \sqrt{n}\,\bar{x}_{i,n}$. -/
lemma normPartialSum_eq_sqrt_mul_sampleMean (x : Fin p → Fin n → Ω → ℝ)
    (i : Fin p) (ω : Ω) :
    normPartialSum x i ω = Real.sqrt n * sampleMean x i ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normPartialSum_apply, sampleMean_apply]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq : (Real.sqrt n)⁻¹ = Real.sqrt n * (n : ℝ)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hpos.ne', inv_mul_eq_div,
        div_eq_iff (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hpos.le]
    rw [normPartialSum_apply, sampleMean_apply, hsq, mul_assoc]

/-- Normalized block-multiplied partial sum
$\mathcal{X}_n^*(i) = n^{-1/2} \sum_{l=1}^{\mathcal{N}_n} \varepsilon_l \mathcal{S}_{n,l}(i)$. -/
def normBlockPartialSum (x : Fin p → Fin (N * b) → Ω → ℝ)
    (ε : Fin N → Ω → ℝ) (i : Fin p) (ω : Ω) : ℝ :=
  (Real.sqrt (N * b : ℕ))⁻¹ * ∑ l : Fin N, ε l ω * blockSum x l i ω

/-- Definitional unfolding of `normBlockPartialSum`. -/
lemma normBlockPartialSum_def (x : Fin p → Fin (N * b) → Ω → ℝ)
    (ε : Fin N → Ω → ℝ) (i : Fin p) :
    normBlockPartialSum x ε i =
      fun ω ↦ (Real.sqrt (N * b : ℕ))⁻¹ * ∑ l : Fin N, ε l ω * blockSum x l i ω := rfl

/-- Evaluation of `normBlockPartialSum` at $\omega$. -/
@[simp, grind =] lemma normBlockPartialSum_apply (x : Fin p → Fin (N * b) → Ω → ℝ)
    (ε : Fin N → Ω → ℝ) (i : Fin p) (ω : Ω) :
    normBlockPartialSum x ε i ω =
      (Real.sqrt (N * b : ℕ))⁻¹ * ∑ l : Fin N, ε l ω * blockSum x l i ω := rfl

/-- Block-symmetrized sample average
$n^{-1} \sum_{l=1}^{\mathcal{N}_n} \varepsilon_l \mathcal{S}_{n,l}(i)$. -/
def symmSampleMean (x : Fin p → Fin (N * b) → Ω → ℝ)
    (ε : Fin N → Ω → ℝ) (i : Fin p) (ω : Ω) : ℝ :=
  ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, ε l ω * blockSum x l i ω

/-- Definitional unfolding of `symmSampleMean`. -/
lemma symmSampleMean_def (x : Fin p → Fin (N * b) → Ω → ℝ)
    (ε : Fin N → Ω → ℝ) (i : Fin p) :
    symmSampleMean x ε i =
      fun ω ↦ ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, ε l ω * blockSum x l i ω := rfl

/-- Evaluation of `symmSampleMean` at $\omega$. -/
@[simp, grind =] lemma symmSampleMean_apply (x : Fin p → Fin (N * b) → Ω → ℝ)
    (ε : Fin N → Ω → ℝ) (i : Fin p) (ω : Ω) :
    symmSampleMean x ε i ω =
      ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, ε l ω * blockSum x l i ω := rfl

/-- Relation $\mathcal{X}_n^*(i) = \sqrt{n}\, \mathrm{symmSampleMean}(x, \varepsilon)(i)$. -/
lemma normBlockPartialSum_eq_sqrt_mul_symmSampleMean (x : Fin p → Fin (N * b) → Ω → ℝ)
    (ε : Fin N → Ω → ℝ) (i : Fin p) (ω : Ω) :
    normBlockPartialSum x ε i ω = Real.sqrt (N * b : ℕ) * symmSampleMean x ε i ω := by
  rcases Nat.eq_zero_or_pos (N * b) with h0 | hn
  · simp [normBlockPartialSum_apply, symmSampleMean_apply, h0]
  · have hpos : (0 : ℝ) < ((N * b : ℕ) : ℝ) := Nat.cast_pos.mpr hn
    have hsq : (Real.sqrt (N * b : ℕ))⁻¹ = Real.sqrt (N * b : ℕ) * ((N * b : ℕ) : ℝ)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hpos.ne', inv_mul_eq_div,
        div_eq_iff (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hpos.le]
    rw [normBlockPartialSum_apply, symmSampleMean_apply, hsq, mul_assoc]

end SampleAndBlocks

/-! ### 2. Coordinate Maximum and Kolmogorov Distances -/

section CoordMaxAndKolmogorov

variable {Ω : Type*} {p : ℕ} [NeZero p]

/-- Coordinate-wise $\ell_\infty$ norm $\max_{1 \le i \le p} |v_i|$ for $p \ge 1$. -/
def coordMaxAbs (v : Fin p → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ |v i|)

/-- Definitional unfolding of `coordMaxAbs`. -/
lemma coordMaxAbs_def (v : Fin p → ℝ) :
    coordMaxAbs v = Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ |v i|) := rfl

/-- `coordMaxAbs v` is always non-negative. -/
lemma coordMaxAbs_nonneg (v : Fin p → ℝ) : 0 ≤ coordMaxAbs v := by
  obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin p)
  exact (abs_nonneg (v i₀)).trans (Finset.le_sup' (fun i ↦ |v i|) hi₀)

/-- Every coordinate satisfies $|v_i| \le \max_{1 \le j \le p} |v_j|$. -/
lemma abs_apply_le_coordMaxAbs (v : Fin p → ℝ) (i : Fin p) : |v i| ≤ coordMaxAbs v :=
  Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)

/-- Characterization `coordMaxAbs v ≤ c ↔ ∀ i, |v i| ≤ c`. -/
@[simp, grind =] lemma coordMaxAbs_le_iff (v : Fin p → ℝ) (c : ℝ) :
    coordMaxAbs v ≤ c ↔ ∀ i : Fin p, |v i| ≤ c := by
  simp [coordMaxAbs_def]

/-- Positive homogeneity of `coordMaxAbs`: $\max_i |a v_i| = |a| \max_i |v_i|$. -/
lemma coordMaxAbs_const_mul (a : ℝ) (v : Fin p → ℝ) :
    coordMaxAbs (fun i ↦ a * v i) = |a| * coordMaxAbs v := by
  apply le_antisymm
  · rw [coordMaxAbs_le_iff]; intro i
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_coordMaxAbs v i) (abs_nonneg a)
  · rcases eq_or_lt_of_le (abs_nonneg a) with ha0 | hapos
    · simp [← ha0, coordMaxAbs_nonneg]
    · rw [← le_div_iff₀' hapos, coordMaxAbs_le_iff]; intro i
      rw [le_div_iff₀' hapos, ← abs_mul]
      exact abs_apply_le_coordMaxAbs (fun j ↦ a * v j) i

/-- Triangle inequality for `coordMaxAbs`. -/
lemma coordMaxAbs_add_le (u v : Fin p → ℝ) :
    coordMaxAbs (fun i ↦ u i + v i) ≤ coordMaxAbs u + coordMaxAbs v := by
  rw [coordMaxAbs_le_iff]; intro i
  exact (abs_add_le _ _).trans (add_le_add (abs_apply_le_coordMaxAbs u i)
    (abs_apply_le_coordMaxAbs v i))

/-- Finite-sum triangle inequality for `coordMaxAbs`. -/
lemma coordMaxAbs_sum_le {ι : Type*} (s : Finset ι) (u : ι → Fin p → ℝ) :
    coordMaxAbs (fun i ↦ ∑ t ∈ s, u t i) ≤ ∑ t ∈ s, coordMaxAbs (u t) := by
  rw [coordMaxAbs_le_iff]; intro i
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun t _ ↦ abs_apply_le_coordMaxAbs (u t) i)

/-- Sample-average bound $\max_i |\bar{x}_{i,n}| \le n^{-1} \sum_{t=1}^n \max_i |x_{i,t}|$. -/
lemma coordMaxAbs_sampleMean_le {n : ℕ} (x : Fin p → Fin n → Ω → ℝ) (ω : Ω) :
    coordMaxAbs (fun i ↦ sampleMean x i ω) ≤
      (n : ℝ)⁻¹ * ∑ t : Fin n, coordMaxAbs (fun i ↦ x i t ω) := by
  have hrew : (fun i ↦ sampleMean x i ω) = fun i ↦ (n : ℝ)⁻¹ * ∑ t : Fin n, x i t ω := rfl
  rw [hrew, coordMaxAbs_const_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact mul_le_mul_of_nonneg_left
    (coordMaxAbs_sum_le Finset.univ (fun t i ↦ x i t ω))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Kolmogorov distance between the laws of $\max_i |X_i|$ and $\max_i |Y_i|$ on $[0, \infty)$:
$\sup_{z \ge 0} |\mathbb{P}(\max_i |X_i| \le z) - \mathbb{P}(\max_i |Y_i| \le z)|$. -/
def kolmogorovMaxDist [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Fin p → Ω → ℝ) : ℝ :=
  sSup {d : ℝ | ∃ z : ℝ, 0 ≤ z ∧
    d = |μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ z} -
         μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ z}|}

/-- Definitional unfolding of `kolmogorovMaxDist`. -/
lemma kolmogorovMaxDist_def [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Fin p → Ω → ℝ) :
    kolmogorovMaxDist μ X Y =
      sSup {d : ℝ | ∃ z : ℝ, 0 ≤ z ∧
        d = |μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ z} -
             μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ z}|} := rfl

private lemma kolmogorovMaxDist_bddAbove [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X Y : Fin p → Ω → ℝ) :
    BddAbove {d : ℝ | ∃ z : ℝ, 0 ≤ z ∧
      d = |μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ z} -
           μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ z}|} := by
  refine ⟨μ.real univ + μ.real univ, ?_⟩
  rintro d ⟨z, _, rfl⟩
  have h1 : |μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ z}| ≤ μ.real univ := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _) (measure_ne_top μ _)
  have h2 : |μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ z}| ≤ μ.real univ := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _) (measure_ne_top μ _)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Nonnegativity of `kolmogorovMaxDist` on a finite measure space. -/
lemma kolmogorovMaxDist_nonneg [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X Y : Fin p → Ω → ℝ) :
    0 ≤ kolmogorovMaxDist μ X Y :=
  (abs_nonneg _).trans (le_csSup (kolmogorovMaxDist_bddAbove X Y) ⟨0, le_rfl, rfl⟩)

/-- Pointwise CDF difference bound from `kolmogorovMaxDist`. -/
lemma abs_probReal_le_sub_le_kolmogorovMaxDist [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (X Y : Fin p → Ω → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    |μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ z} -
     μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ z}| ≤ kolmogorovMaxDist μ X Y :=
  le_csSup (kolmogorovMaxDist_bddAbove X Y) ⟨z, hz, rfl⟩

/-- Symmetry of `kolmogorovMaxDist`. -/
lemma kolmogorovMaxDist_symm [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Fin p → Ω → ℝ) :
    kolmogorovMaxDist μ X Y = kolmogorovMaxDist μ Y X := by
  simp only [kolmogorovMaxDist_def, abs_sub_comm]

/-- Triangle inequality for `kolmogorovMaxDist`. -/
lemma kolmogorovMaxDist_triangle [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X Y Z : Fin p → Ω → ℝ) :
    kolmogorovMaxDist μ X Z ≤ kolmogorovMaxDist μ X Y + kolmogorovMaxDist μ Y Z := by
  refine csSup_le ⟨|μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ 0} -
      μ.real {ω | coordMaxAbs (fun i ↦ Z i ω) ≤ 0}|, 0, le_rfl, rfl⟩ ?_
  rintro d ⟨z, hz, rfl⟩
  calc |μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ z} -
        μ.real {ω | coordMaxAbs (fun i ↦ Z i ω) ≤ z}|
      ≤ |μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ z} -
         μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ z}| +
        |μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ z} -
         μ.real {ω | coordMaxAbs (fun i ↦ Z i ω) ≤ z}| := abs_sub_le _ _ _
    _ ≤ kolmogorovMaxDist μ X Y + kolmogorovMaxDist μ Y Z :=
        add_le_add (abs_probReal_le_sub_le_kolmogorovMaxDist X Y hz)
          (abs_probReal_le_sub_le_kolmogorovMaxDist Y Z hz)

end CoordMaxAndKolmogorov

/-! ### 3. Convex Loss Class $\Psi$ and Edmundson–Madansky Bound -/

section ConvexLoss

/-- The class $\Psi$ of non-decreasing convex functions $\psi : [0, \infty) \to \mathbb{R}$
satisfying $\psi(0) = 0$. -/
structure IsConvexLoss (ψ : ℝ → ℝ) : Prop where
  /-- Normalization at the origin: $\psi(0) = 0$. -/
  zero_eq : ψ 0 = 0
  /-- Monotonicity on $[0, \infty)$. -/
  mono_on : MonotoneOn ψ (Set.Ici 0)
  /-- Convexity on $[0, \infty)$. -/
  convex_on : ConvexOn ℝ (Set.Ici 0) ψ

/-- A function $\psi \in \Psi$ equipped with a continuous derivative $\psi'$ on $[0, \infty)$. -/
structure HasLossDeriv (ψ ψ' : ℝ → ℝ) : Prop extends IsConvexLoss ψ where
  /-- Pointwise derivative on $[0, \infty)$. -/
  hasDerivAt_nonneg : ∀ x : ℝ, 0 ≤ x → HasDerivAt ψ (ψ' x) x
  /-- Continuity of the derivative on $[0, \infty)$. -/
  continuousOn_deriv : ContinuousOn ψ' (Set.Ici 0)

namespace IsConvexLoss

variable {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ)

include hψ

/-- Nonnegativity of $\psi(x)$ for $x \ge 0$. -/
lemma nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ψ x := by
  rw [← hψ.zero_eq]
  exact hψ.mono_on le_rfl hx hx

/-- Convex scaling inequality $\psi(t x) \le t \psi(x)$ for $t \in [0, 1]$ and $x \ge 0$. -/
lemma mul_le {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) :
    ψ (t * x) ≤ t * ψ x := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hconv := hψ.convex_on.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) h1t ht0 (by ring)
  simpa [hψ.zero_eq] using hconv

/-- Midpoint convexity inequality $\psi(x + y) \le \frac{1}{2}\psi(2x) + \frac{1}{2}\psi(2y)$
for $x, y \ge 0$. -/
lemma add_le_half_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ψ (x + y) ≤ (1 / 2 : ℝ) * ψ (2 * x) + (1 / 2 : ℝ) * ψ (2 * y) := by
  have h2x : 0 ≤ 2 * x := by linarith
  have h2y : 0 ≤ 2 * y := by linarith
  have hconv := hψ.convex_on.2 (mem_Ici.mpr h2x) (mem_Ici.mpr h2y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlin : (1 / 2 : ℝ) • (2 * x) + (1 / 2 : ℝ) • (2 * y) = x + y := by
    simp only [smul_eq_mul]; ring
  rw [hlin] at hconv
  simpa [smul_eq_mul] using hconv

/-- Pointwise Edmundson–Madansky secant bound: for $0 < b$ and $0 \le x \le b$,
$\psi(x) \le (\psi(b) / b) x$. -/
lemma le_div_mul_of_mem_Icc {b x : ℝ} (hb : 0 < b) (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    ψ x ≤ (ψ b / b) * x := by
  have ht0 : 0 ≤ x / b := div_nonneg hx0 hb.le
  have ht1 : x / b ≤ 1 := (div_le_one hb).mpr hxb
  have hmul := hψ.mul_le ht0 ht1 hb.le
  rw [div_mul_cancel₀ x hb.ne'] at hmul
  calc ψ x ≤ (x / b) * ψ b := hmul
    _ = (ψ b / b) * x := by ring

/-- Expected Edmundson–Madansky bound (`\label{sec:symm}`): if $\mathbb{P}(|X| \le b) = 1$ with
$b > 0$ and $\psi \in \Psi$, then $\mathbb{E}[\psi(|X|)] \le [\psi(b) / b]\,\mathbb{E}[|X|]$. -/
theorem integral_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {b : ℝ} (hb : 0 < b) (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ b)
    (hintΨ : Integrable (fun ω ↦ ψ |X ω|) μ) (hintX : Integrable (fun ω ↦ |X ω|) μ) :
    ∫ ω, ψ |X ω| ∂μ ≤ (ψ b / b) * ∫ ω, |X ω| ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_ae hintΨ (hintX.const_mul (ψ b / b)) ?_
  filter_upwards [hbound] with ω hω
  exact hψ.le_div_mul_of_mem_Icc hb (abs_nonneg _) hω

end IsConvexLoss

namespace HasLossDeriv

variable {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')

include hψ

/-- Continuity of $\psi$ on $[0, \infty)$ implied by `HasLossDeriv`. -/
lemma continuousOn_nonneg : ContinuousOn ψ (Set.Ici 0) :=
  fun x hx ↦ (hψ.hasDerivAt_nonneg x hx).continuousAt.continuousWithinAt

/-- Nonnegativity of $\psi'(x)$ for $x \ge 0$ from monotonicity of $\psi$. -/
lemma deriv_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ψ' x := by
  have htend := (hasDerivAt_iff_tendsto_slope_zero.mp (hψ.hasDerivAt_nonneg x hx)).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ (ht : 0 < _) ↦ ht.ne')
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.le)
    (sub_nonneg.mpr (hψ.mono_on (mem_Ici.mpr hx) (mem_Ici.mpr (by linarith)) (by linarith)))

end HasLossDeriv

/-- The power function $x \mapsto x^q$ ($q \ge 1$) belongs to $\Psi$. -/
theorem isConvexLoss_rpow {q : ℝ} (hq : 1 ≤ q) :
    IsConvexLoss (fun x : ℝ ↦ x ^ q) where
  zero_eq := Real.zero_rpow (by linarith)
  mono_on _ hx _ hy hxy := Real.rpow_le_rpow hx hxy (by linarith)
  convex_on := convexOn_rpow hq

/-- Derivative structure for $x \mapsto x^q$ ($q \ge 1$) on $[0, \infty)$. -/
theorem hasLossDeriv_rpow {q : ℝ} (hq : 1 ≤ q) :
    HasLossDeriv (fun x : ℝ ↦ x ^ q) (fun x : ℝ ↦ q * x ^ (q - 1)) where
  toIsConvexLoss := isConvexLoss_rpow hq
  hasDerivAt_nonneg x hx := by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · by_cases hq1 : q = 1
      · subst hq1
        simpa using (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by simp)
      · have hqgt : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
        have hderiv : HasDerivAt (fun y : ℝ ↦ y ^ q) 0 0 := by
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have hsub : (fun t : ℝ ↦ t⁻¹ • ((0 + t) ^ q - (0 : ℝ) ^ q)) =
              fun t : ℝ ↦ t ^ (q - 1) := by
            ext t
            rcases eq_or_ne t 0 with rfl | ht
            · simp [Real.zero_rpow (by linarith : q ≠ 0),
                Real.zero_rpow (by linarith : q - 1 ≠ 0)]
            · rw [zero_add, Real.zero_rpow (by linarith : q ≠ 0), sub_zero, smul_eq_mul,
                Real.rpow_sub_one ht]; ring
          rw [hsub]
          simpa [Real.zero_rpow (by linarith : q - 1 ≠ 0)] using
            ((Real.continuousAt_rpow_const (0 : ℝ) (q - 1)
              (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds)
        simpa [Real.zero_rpow (by linarith : q - 1 ≠ 0)] using hderiv
    · exact Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  continuousOn_deriv := by
    refine ContinuousOn.mul continuousOn_const ?_
    intro x _
    exact (Real.continuousAt_rpow_const x (q - 1)
      (Or.inr (by linarith : 0 ≤ q - 1))).continuousWithinAt

/-- The centered exponential loss $x \mapsto \exp(a x^b) - 1$ ($a > 0$, $b \ge 1$) belongs to
$\Psi$. -/
theorem isConvexLoss_exp_rpow_sub_one {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) :
    IsConvexLoss (fun x : ℝ ↦ Real.exp (a * x ^ b) - 1) where
  zero_eq := by simp [Real.zero_rpow (by linarith : b ≠ 0)]
  mono_on _ hx _ _ hxy :=
    sub_le_sub_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy (by linarith)) ha.le)) 1
  convex_on := by
    have h1 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ a * x ^ b) :=
      (convexOn_rpow hb).smul ha.le
    refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hlin : a * (u • x + v • y) ^ b ≤ u * (a * x ^ b) + v * (a * y ^ b) := by
      simpa [smul_eq_mul] using h1.2 hx hy hu hv huv
    have hexp := (Real.exp_le_exp.mpr hlin).trans
      (convexOn_exp.2 (mem_univ _) (mem_univ _) hu hv huv)
    simp only [smul_eq_mul] at hexp ⊢
    linarith

/-- Derivative structure for the centered exponential loss $x \mapsto \exp(a x^b) - 1$
($a > 0$, $b \ge 1$) on $[0, \infty)$. -/
theorem hasLossDeriv_exp_rpow_sub_one {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) :
    HasLossDeriv (fun x : ℝ ↦ Real.exp (a * x ^ b) - 1)
      (fun x : ℝ ↦ a * (b * x ^ (b - 1)) * Real.exp (a * x ^ b)) where
  toIsConvexLoss := isConvexLoss_exp_rpow_sub_one ha hb
  hasDerivAt_nonneg x hx := by
    have hpow := ((hasLossDeriv_rpow hb).hasDerivAt_nonneg x hx).const_mul a
    have hexp := (Real.hasDerivAt_exp (a * x ^ b)).comp x hpow
    have hsub := hexp.sub_const (1 : ℝ)
    refine hsub.congr_deriv ?_
    ring
  continuousOn_deriv := by
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
    · refine ContinuousOn.mul continuousOn_const ?_
      intro x _
      exact (Real.continuousAt_rpow_const x (b - 1)
        (Or.inr (by linarith : 0 ≤ b - 1))).continuousWithinAt
    · intro x _
      have harg : ContinuousAt (fun y : ℝ ↦ a * y ^ b) x :=
        continuousAt_const.mul
          (Real.continuousAt_rpow_const x b (Or.inr (by linarith : 0 ≤ b)))
      exact (Real.continuous_exp.continuousAt.comp harg).continuousWithinAt

end ConvexLoss

/-! ### 4. Blocking and Truncation Remainders -/

section Remainders

variable {Ω : Type*} {p n : ℕ} [NeZero p]

/-- Blocking remainder $\mathcal{R}_n = n^{-1/2} (\rho_n + \rho_n^*) \int_0^{\sqrt{n}\mathcal{U}_n}
\psi'(v/\sqrt{n})\,dv$ (`\label{Rn}`). -/
def boundedRemainder (ρ ρStar U : ℝ) (n : ℕ) (ψ' : ℝ → ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * (ρ + ρStar) * ∫ v in (0 : ℝ)..(Real.sqrt n * U), ψ' (v / Real.sqrt n)

/-- Definitional unfolding of `boundedRemainder`. -/
lemma boundedRemainder_def (ρ ρStar U : ℝ) (n : ℕ) (ψ' : ℝ → ℝ) :
    boundedRemainder ρ ρStar U n ψ' =
      (Real.sqrt n)⁻¹ * (ρ + ρStar) *
        ∫ v in (0 : ℝ)..(Real.sqrt n * U), ψ' (v / Real.sqrt n) := rfl

/-- Fundamental theorem of calculus evaluation
$\mathcal{R}_n = (\rho_n + \rho_n^*)\psi(\mathcal{U}_n)$ for $n \ge 1$, $\mathcal{U}_n \ge 0$,
and $\psi \in \Psi$. -/
theorem boundedRemainder_eq {ρ ρStar U : ℝ} {n : ℕ} (hn : 1 ≤ n) (hU : 0 ≤ U)
    {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ') :
    boundedRemainder ρ ρStar U n ψ' = (ρ + ρStar) * ψ U := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hderiv : ∀ v ∈ uIcc (0 : ℝ) (Real.sqrt n * U),
      HasDerivAt (fun t ↦ Real.sqrt n * ψ (t / Real.sqrt n)) (ψ' (v / Real.sqrt n)) v := by
    intro v hv
    rw [uIcc_of_le (mul_nonneg hsq_pos.le hU)] at hv
    have hv0 : 0 ≤ v / Real.sqrt n := div_nonneg hv.1 hsq_pos.le
    have hcomp := (hψ.hasDerivAt_nonneg (v / Real.sqrt n) hv0).comp v
      ((hasDerivAt_id v).div_const (Real.sqrt n))
    have hsmul := hcomp.const_mul (Real.sqrt n)
    have heq : Real.sqrt n * (ψ' (v / Real.sqrt n) * (Real.sqrt n)⁻¹) =
        ψ' (v / Real.sqrt n) := by field_simp [hsq_pos.ne']
    simpa [Function.comp_def, heq] using hsmul
  have hint : IntervalIntegrable (fun v ↦ ψ' (v / Real.sqrt n)) volume 0 (Real.sqrt n * U) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (mul_nonneg hsq_pos.le hU)]
    exact hψ.continuousOn_deriv.comp (continuous_id.div_const _).continuousOn
      (fun v hv ↦ div_nonneg hv.1 hsq_pos.le)
  rw [boundedRemainder_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_div, hψ.zero_eq, mul_zero, sub_zero,
    mul_div_cancel_left₀ U hsq_pos.ne']
  calc (Real.sqrt n)⁻¹ * (ρ + ρStar) * (Real.sqrt n * ψ U)
      = ((Real.sqrt n)⁻¹ * Real.sqrt n) * ((ρ + ρStar) * ψ U) := by ring
    _ = (ρ + ρStar) * ψ U := by rw [inv_mul_cancel₀ hsq_pos.ne', one_mul]

/-- Nonnegativity of `boundedRemainder` when $\rho_n, \rho_n^*, \mathcal{U}_n \ge 0$. -/
lemma boundedRemainder_nonneg {ρ ρStar U : ℝ} (hρ : 0 ≤ ρ) (hρs : 0 ≤ ρStar)
    {n : ℕ} (hn : 1 ≤ n) (hU : 0 ≤ U) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ') :
    0 ≤ boundedRemainder ρ ρStar U n ψ' := by
  rw [boundedRemainder_eq hn hU hψ]
  exact mul_nonneg (add_nonneg hρ hρs) (hψ.nonneg hU)

/-- Truncation blocking remainder
$\mathcal{R}_{n,1}' = \frac{1}{2}(\rho_n + \rho_n^*) n^{-1/2} \int_0^{\sqrt{n}\mathcal{U}_n}
\psi'(2v/\sqrt{n})\,dv$ (`\label{sec:dep_ub}`). -/
def truncationBlockingRemainder (ρ ρStar U : ℝ) (n : ℕ) (ψ' : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ρ + ρStar) *
    ((Real.sqrt n)⁻¹ * ∫ v in (0 : ℝ)..(Real.sqrt n * U), ψ' (2 * v / Real.sqrt n))

/-- Definitional unfolding of `truncationBlockingRemainder`. -/
lemma truncationBlockingRemainder_def (ρ ρStar U : ℝ) (n : ℕ) (ψ' : ℝ → ℝ) :
    truncationBlockingRemainder ρ ρStar U n ψ' =
      (1 / 2 : ℝ) * (ρ + ρStar) *
        ((Real.sqrt n)⁻¹ * ∫ v in (0 : ℝ)..(Real.sqrt n * U), ψ' (2 * v / Real.sqrt n)) := rfl

/-- Fundamental theorem of calculus evaluation
$\mathcal{R}_{n,1}' = \frac{1}{4} (\rho_n + \rho_n^*) \psi(2 \mathcal{U}_n)$. -/
theorem truncationBlockingRemainder_eq {ρ ρStar U : ℝ} {n : ℕ} (hn : 1 ≤ n) (hU : 0 ≤ U)
    {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ') :
    truncationBlockingRemainder ρ ρStar U n ψ' = (1 / 4 : ℝ) * (ρ + ρStar) * ψ (2 * U) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hderiv : ∀ v ∈ uIcc (0 : ℝ) (Real.sqrt n * U),
      HasDerivAt (fun t ↦ (Real.sqrt n / 2) * ψ (2 * t / Real.sqrt n))
        (ψ' (2 * v / Real.sqrt n)) v := by
    intro v hv
    rw [uIcc_of_le (mul_nonneg hsq_pos.le hU)] at hv
    have hv0 : 0 ≤ 2 * v / Real.sqrt n := div_nonneg (mul_nonneg zero_le_two hv.1) hsq_pos.le
    have hinner : HasDerivAt (fun t : ℝ ↦ 2 * t / Real.sqrt n) (2 / Real.sqrt n) v := by
      simpa using ((hasDerivAt_id v).const_mul (2 : ℝ)).div_const (Real.sqrt n)
    have hcomp := (hψ.hasDerivAt_nonneg (2 * v / Real.sqrt n) hv0).comp v hinner
    have hsmul := hcomp.const_mul (Real.sqrt n / 2)
    have heq : (Real.sqrt n / 2) * (ψ' (2 * v / Real.sqrt n) * (2 / Real.sqrt n)) =
        ψ' (2 * v / Real.sqrt n) := by field_simp [hsq_pos.ne']
    simpa [Function.comp_def, heq] using hsmul
  have hint : IntervalIntegrable (fun v ↦ ψ' (2 * v / Real.sqrt n)) volume 0 (Real.sqrt n * U) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (mul_nonneg hsq_pos.le hU)]
    exact hψ.continuousOn_deriv.comp
      ((continuous_const.mul continuous_id).div_const _).continuousOn
      (fun v hv ↦ div_nonneg (mul_nonneg zero_le_two hv.1) hsq_pos.le)
  rw [truncationBlockingRemainder_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2U : 2 * (Real.sqrt n * U) / Real.sqrt n = 2 * U := by
    field_simp [hsq_pos.ne']
  simp only [mul_zero, zero_div, hψ.zero_eq, sub_zero, h2U]
  calc (1 / 2 : ℝ) * (ρ + ρStar) * ((Real.sqrt n)⁻¹ * (Real.sqrt n / 2 * ψ (2 * U)))
      = ((Real.sqrt n)⁻¹ * Real.sqrt n) * ((1 / 4 : ℝ) * (ρ + ρStar) * ψ (2 * U)) := by ring
    _ = (1 / 4 : ℝ) * (ρ + ρStar) * ψ (2 * U) := by
        rw [inv_mul_cancel₀ hsq_pos.ne', one_mul]

/-- Scalar $\mathcal{L}_r$-norm $\|X\|_r = (\mathbb{E}|X|^r)^{1/r}$ for $r > 0$. -/
def lpNormReal [MeasurableSpace Ω] (μ : Measure Ω) (r : ℝ) (X : Ω → ℝ) : ℝ :=
  (∫ ω, |X ω| ^ r ∂μ) ^ (1 / r)

/-- Definitional unfolding of `lpNormReal`. -/
lemma lpNormReal_def [MeasurableSpace Ω] (μ : Measure Ω) (r : ℝ) (X : Ω → ℝ) :
    lpNormReal μ r X = (∫ ω, |X ω| ^ r ∂μ) ^ (1 / r) := rfl

/-- Nonnegativity of `lpNormReal`. -/
lemma lpNormReal_nonneg [MeasurableSpace Ω] (μ : Measure Ω) (r : ℝ) (X : Ω → ℝ) :
    0 ≤ lpNormReal μ r X :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r) _

/-- Truncation tail remainder
$\mathcal{R}_{n,2}' = \frac{1}{2} \mathbb{P}(\max_i |\bar{x}_{i,n}| \ge \mathcal{U}_n)^{(r-1)/r}
\max_t \|\psi(2 \max_i |x_{i,t}|)\|_r$ (`\label{Rn2}`). -/
def truncationTailRemainder [MeasurableSpace Ω] [NeZero n] (μ : Measure Ω)
    (x : Fin p → Fin n → Ω → ℝ) (ψ : ℝ → ℝ) (U r : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)}) ^ ((r - 1) / r) *
    Finset.sup' Finset.univ Finset.univ_nonempty
      (fun t : Fin n ↦ lpNormReal μ r (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ x i t ω))))

/-- Definitional unfolding of `truncationTailRemainder`. -/
lemma truncationTailRemainder_def [MeasurableSpace Ω] [NeZero n] (μ : Measure Ω)
    (x : Fin p → Fin n → Ω → ℝ) (ψ : ℝ → ℝ) (U r : ℝ) :
    truncationTailRemainder μ x ψ U r =
      (1 / 2 : ℝ) *
        (μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)}) ^ ((r - 1) / r) *
        Finset.sup' Finset.univ Finset.univ_nonempty
          (fun t : Fin n ↦ lpNormReal μ r (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ x i t ω)))) := rfl

/-- Symmetrized truncation tail remainder $\tilde{\mathcal{R}}_{n,2}'$ replacing $\bar{x}_{i,n}$ and
$x_{i,t}$ by the block-multiplied average and $\eta_t x_{i,t}$. -/
def symmTruncationTailRemainder [MeasurableSpace Ω] {N b : ℕ} [NeZero N] [NeZero b]
    (μ : Measure Ω) (x : Fin p → Fin (N * b) → Ω → ℝ) (ε : Fin N → Ω → ℝ)
    (ψ : ℝ → ℝ) (U r : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (μ.real {ω | U ≤ coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)}) ^ ((r - 1) / r) *
    Finset.sup' Finset.univ Finset.univ_nonempty
      (fun t : Fin (N * b) ↦
        lpNormReal μ r (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ blockMultiplier ε t ω * x i t ω))))

/-- Definitional unfolding of `symmTruncationTailRemainder`. -/
lemma symmTruncationTailRemainder_def [MeasurableSpace Ω] {N b : ℕ} [NeZero N] [NeZero b]
    (μ : Measure Ω) (x : Fin p → Fin (N * b) → Ω → ℝ) (ε : Fin N → Ω → ℝ)
    (ψ : ℝ → ℝ) (U r : ℝ) :
    symmTruncationTailRemainder μ x ε ψ U r =
      (1 / 2 : ℝ) *
        (μ.real {ω | U ≤ coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)}) ^ ((r - 1) / r) *
        Finset.sup' Finset.univ Finset.univ_nonempty
          (fun t : Fin (N * b) ↦
            lpNormReal μ r
              (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ blockMultiplier ε t ω * x i t ω)))) := rfl

end Remainders

end Papers.arxiv_2506_00547
