module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Armstrong-Goodall, Yvain Bruned,
   "Birkhoff normal form via decorated trees", arXiv:2505.04547 (arXiv:2505.04547v1),
   https://arxiv.org/abs/2505.04547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import TauCeti.Analysis.PSeries

/-!
# Analytic-Sobolev Sequence Spaces and Discrete Convolution Hilbert Algebras

Formalizes the analytic-Sobolev sequence spaces on `ℤ^d` and the Kuksin–Pöschel discrete
convolution Hilbert algebra estimate from Section 3 of Jacob Armstrong-Goodall and Yvain Bruned,
*Birkhoff normal form via decorated trees* (`arXiv:2505.04547v1`), under standard Lean axioms.

## Source correspondence

* `latticeNorm`, `sobolevWeight`, `SobolevSeq`, `sobolevSeqToL2Equiv`, `norm_sq_sobolevSeq` —
  Definition 4, complex Hilbert space structure via `WeightedLp 2` and `lp`.
* `summable_sobolevWeight_inv_sq`, `sobolevConvConst`, `sobolevConv`,
  `sobolevSeq_hilbert_algebra_bound`, `sobolevSeq_hilbert_algebra_bound_dim_one` — Lemma 1
  (`[KP96, Lemma 2]`) with sharp threshold `p > d / 2` and `a`-independent constant.
* `sobolevConj`, `quarticNLSConv`, `nlsInteractionHamiltonian`,
  `norm_nlsInteractionHamiltonian_le` — quartic cubic-NLS interaction `O(‖u‖_{a,p}^4)` bound.
* `not_summable_sobolevWeight_inv_sq_half`, `sobolevSeq_endpoint_half_unbounded` — critical
  endpoint `p = 1 / 2` counterexample in dimension `d = 1`, `a = 0`.
-/

public section

open scoped ENNReal DiscreteConvolution

namespace Papers.arxiv_2505_04547

/-! ### Euclidean frequency norm and Kuksin–Pöschel analytic-Sobolev weight -/

/-- Euclidean norm `|k| = √(∑ᵢ kᵢ²)` of an integer frequency vector `k : Fin d → ℤ`. -/
noncomputable def latticeNorm {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ((k i : ℝ) ^ 2))

/-- Unapplied definitional equation for `latticeNorm`. -/
theorem latticeNorm_def {d : ℕ} :
    latticeNorm (d := d) = fun k ↦ Real.sqrt (∑ i : Fin d, ((k i : ℝ) ^ 2)) := by rfl

/-- Coordinate sum-of-squares formula for `latticeNorm k`. -/
theorem latticeNorm_eq_sqrt {d : ℕ} (k : Fin d → ℤ) :
    latticeNorm k = Real.sqrt (∑ i : Fin d, ((k i : ℝ) ^ 2)) := by rfl

/-- The Euclidean frequency norm at the origin vanishes. -/
@[simp] theorem latticeNorm_zero {d : ℕ} : latticeNorm (0 : Fin d → ℤ) = 0 := by
  simp [latticeNorm_eq_sqrt]

/-- The Euclidean frequency norm is invariant under negation. -/
@[simp] theorem latticeNorm_neg {d : ℕ} (k : Fin d → ℤ) : latticeNorm (-k) = latticeNorm k := by
  simp [latticeNorm_eq_sqrt]

/-- The Euclidean frequency norm is nonnegative. -/
theorem latticeNorm_nonneg {d : ℕ} (k : Fin d → ℤ) : 0 ≤ latticeNorm k := Real.sqrt_nonneg _

/-- Squaring `latticeNorm k` recovers `∑ᵢ kᵢ²`. -/
theorem latticeNorm_sq {d : ℕ} (k : Fin d → ℤ) :
    (latticeNorm k) ^ 2 = ∑ i : Fin d, ((k i : ℝ) ^ 2) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Each coordinate magnitude `|k i|` is bounded by `latticeNorm k`. -/
theorem abs_coord_le_latticeNorm {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    |(k i : ℝ)| ≤ latticeNorm k := by
  rw [← Real.sqrt_sq_eq_abs, latticeNorm_eq_sqrt]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i))

/-- Every nonzero integer lattice vector has Euclidean norm at least `1`. -/
theorem one_le_latticeNorm_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ latticeNorm k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  exact (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(k i : ℝ)|).trans
    (abs_coord_le_latticeNorm k i)

/-- Every nonzero integer lattice vector has strictly positive Euclidean norm. -/
theorem latticeNorm_pos_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : 0 < latticeNorm k :=
  lt_of_lt_of_le zero_lt_one (one_le_latticeNorm_of_ne_zero hk)

/-- Euclidean triangle inequality for integer frequency vectors. -/
theorem latticeNorm_add_le {d : ℕ} (j m : Fin d → ℤ) :
    latticeNorm (j + m) ≤ latticeNorm j + latticeNorm m := by
  let e (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (k i : ℝ)
  have hnorm (k : Fin d → ℤ) : ‖e k‖ = latticeNorm k := by
    simp [e, EuclideanSpace.norm_eq, latticeNorm_eq_sqrt, sq_abs]
  have hadd : e (j + m) = e j + e m := by ext i; simp [e]
  rw [← hnorm (j + m), ← hnorm j, ← hnorm m, hadd]; exact norm_add_le _ _

/-- Analytic-Sobolev sequence weight equal to `1` at `k = 0` and `|k|^p exp(a |k|)` for `k ≠ 0`. -/
noncomputable def sobolevWeight {d : ℕ} (a p : ℝ) (k : Fin d → ℤ) : ℝ :=
  if k = 0 then 1 else (latticeNorm k) ^ p * Real.exp (a * latticeNorm k)

/-- Unapplied definitional equation for `sobolevWeight`. -/
theorem sobolevWeight_def {d : ℕ} (a p : ℝ) : sobolevWeight (d := d) a p =
    fun k ↦ if k = 0 then 1 else (latticeNorm k) ^ p * Real.exp (a * latticeNorm k) := by rfl

/-- Conditional formula for `sobolevWeight a p k`. -/
theorem sobolevWeight_eq_ite {d : ℕ} (a p : ℝ) (k : Fin d → ℤ) : sobolevWeight a p k =
    if k = 0 then 1 else (latticeNorm k) ^ p * Real.exp (a * latticeNorm k) := by rfl

/-- At the zero mode, `sobolevWeight a p 0 = 1`. -/
@[simp] theorem sobolevWeight_zero {d : ℕ} (a p : ℝ) : sobolevWeight (d := d) a p 0 = 1 := by
  simp [sobolevWeight_eq_ite]

/-- At any nonzero mode `k ≠ 0`, `sobolevWeight a p k = |k|^p exp(a |k|)`. -/
theorem sobolevWeight_of_ne_zero {d : ℕ} (a p : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    sobolevWeight a p k = (latticeNorm k) ^ p * Real.exp (a * latticeNorm k) := by
  simp [sobolevWeight_eq_ite, hk]

/-- Reflection symmetry `sobolevWeight a p (-k) = sobolevWeight a p k`. -/
@[simp] theorem sobolevWeight_neg {d : ℕ} (a p : ℝ) (k : Fin d → ℤ) :
    sobolevWeight a p (-k) = sobolevWeight a p k := by simp [sobolevWeight_eq_ite]

/-- Strict positivity of `sobolevWeight a p k` for all `a, p : ℝ` and `k : Fin d → ℤ`. -/
theorem sobolevWeight_pos {d : ℕ} (a p : ℝ) (k : Fin d → ℤ) : 0 < sobolevWeight a p k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [sobolevWeight_of_ne_zero a p hk]; have := latticeNorm_pos_of_ne_zero hk; positivity

/-- Factorization separating the polynomial Sobolev factor from the analytic exponential factor. -/
theorem sobolevWeight_eq_zero_mul_exp {d : ℕ} (a p : ℝ) (k : Fin d → ℤ) :
    sobolevWeight a p k = sobolevWeight 0 p k * Real.exp (a * latticeNorm k) := by
  by_cases hk : k = 0 <;> simp [hk, sobolevWeight_eq_ite]

/-- Lower bound `1 ≤ sobolevWeight a p k` whenever `0 ≤ a` and `0 ≤ p`. -/
theorem one_le_sobolevWeight {d : ℕ} {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (k : Fin d → ℤ) :
    1 ≤ sobolevWeight a p k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [sobolevWeight_of_ne_zero a p hk]; have h1 := one_le_latticeNorm_of_ne_zero hk
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h1 hp)
      (Real.one_le_exp (mul_nonneg ha (zero_le_one.trans h1)))

/-! ### Analytic-Sobolev Hilbert sequence space -/

/-- Complex analytic-Sobolev sequence space on `ℤ^d` with weight `sobolevWeight a p`. -/
abbrev SobolevSeq (d : ℕ) (a p : ℝ) : Type :=
  SequenceSpace.WeightedLp 2 (sobolevWeight (d := d) a p) (sobolevWeight_pos a p) ℂ

private theorem hasSum_sobolevSeq_sq {d : ℕ} {a p : ℝ} (u : SobolevSeq d a p) :
    HasSum (fun k : Fin d → ℤ ↦ (sobolevWeight a p k * ‖u k‖) ^ 2) (‖u‖ ^ 2) := by
  have h := SequenceSpace.WeightedLp.hasSum_mul_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h; simpa only [Real.rpow_two] using h

private theorem summable_inv_sobolevWeight_mul {d : ℕ} {a p : ℝ}
    (h : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    Summable fun k : Fin d → ℤ ↦
      (sobolevWeight a p k * ‖(sobolevWeight a p k : ℂ)⁻¹ * h k‖) ^ (2 : ℝ≥0∞).toReal :=
  (h.2.summable (by norm_num)).congr fun k ↦ by
    have hw := sobolevWeight_pos a p k
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw.le, ← mul_assoc,
      mul_inv_cancel₀ hw.ne', one_mul]

/-- Canonical linear isometric equivalence `SobolevSeq d a p ≃ₗᵢ[ℂ] ℓ²(ℤ^d, ℂ)` multiplying mode
`k` by `sobolevWeight a p k`. -/
noncomputable def sobolevSeqToL2Equiv {d : ℕ} {a p : ℝ} :
    SobolevSeq d a p ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun k ↦ (sobolevWeight a p k : ℂ) * u k, by
    change Memℓp (fun k : Fin d → ℤ ↦ (sobolevWeight a p k : ℂ) * u k) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact (SequenceSpace.WeightedLp.summable_mul_norm_rpow (by norm_num) u).congr fun k ↦ by
      simp [Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos a p k).le]⟩
  invFun h := SequenceSpace.WeightedLp.ofSummableRpow
    (fun k ↦ (sobolevWeight a p k : ℂ)⁻¹ * h k) (by norm_num) (summable_inv_sobolevWeight_mul h)
  left_inv u := by
    ext k; rw [SequenceSpace.WeightedLp.ofSummableRpow_apply]
    exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (sobolevWeight_pos a p k).ne') (u k)
  right_inv h := lp.ext (funext fun k ↦ by
    change (sobolevWeight a p k : ℂ) * SequenceSpace.WeightedLp.ofSummableRpow _ _ _ k = h k
    rw [SequenceSpace.WeightedLp.ofSummableRpow_apply]
    exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (sobolevWeight_pos a p k).ne') (h k))
  map_add' u v := lp.ext (funext fun k ↦ by
    change (sobolevWeight a p k : ℂ) * (u k + v k) = _ * u k + _ * v k; exact mul_add _ _ _)
  map_smul' c u := lp.ext (funext fun k ↦ by simp [lp.coeFn_smul, Pi.smul_apply, mul_left_comm])
  norm_map' u := by
    rw [lp.norm_eq_tsum_rpow (by norm_num),
      SequenceSpace.WeightedLp.norm_eq_tsum_rpow_mul (by norm_num)]
    exact congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal)) (tsum_congr fun k ↦ by
      simp [Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos a p k).le])

/-- Coordinate evaluation of `sobolevSeqToL2Equiv`. -/
@[simp] theorem sobolevSeqToL2Equiv_apply {d : ℕ} {a p : ℝ} (u : SobolevSeq d a p)
    (k : Fin d → ℤ) : sobolevSeqToL2Equiv u k = (sobolevWeight a p k : ℂ) * u k := by rfl

/-- Coordinate evaluation of `sobolevSeqToL2Equiv.symm`. -/
@[simp] theorem sobolevSeqToL2Equiv_symm_apply {d : ℕ} {a p : ℝ}
    (h : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (k : Fin d → ℤ) :
    (sobolevSeqToL2Equiv (d := d) (a := a) (p := p)).symm h k =
      (sobolevWeight a p k : ℂ)⁻¹ * h k :=
  SequenceSpace.WeightedLp.ofSummableRpow_apply _ (by norm_num) (summable_inv_sobolevWeight_mul h) k

/-- Complex Hilbert space structure on `SobolevSeq d a p` transferred isometrically from
`ℓ²(ℤ^d, ℂ)` without modifying the underlying `WeightedLp` norm or scalar action. -/
noncomputable instance instInnerProductSpaceSobolevSeq {d : ℕ} {a p : ℝ} :
    InnerProductSpace ℂ (SobolevSeq d a p) where
  inner u v := inner ℂ (sobolevSeqToL2Equiv u) (sobolevSeqToL2Equiv v)
  norm_sq_eq_re_inner u := by
    rw [← sobolevSeqToL2Equiv.norm_map u]; exact norm_sq_eq_re_inner (sobolevSeqToL2Equiv u)
  conj_inner_symm u v := inner_conj_symm (sobolevSeqToL2Equiv u) (sobolevSeqToL2Equiv v)
  add_left u v w := by
    change inner ℂ (sobolevSeqToL2Equiv (u + v)) _ = _; rw [map_add, inner_add_left]
  smul_left u v r := by
    change inner ℂ (sobolevSeqToL2Equiv (r • u)) _ = _; rw [map_smul, inner_smul_left]

/-- Explicit series representation of the complex inner product on `SobolevSeq d a p`. -/
theorem inner_sobolevSeq_eq_tsum {d : ℕ} {a p : ℝ} (u v : SobolevSeq d a p) :
    inner ℂ u v =
      ∑' k : Fin d → ℤ, ((sobolevWeight a p k : ℂ) ^ 2) * (starRingEnd ℂ (u k) * v k) := by
  change inner ℂ (sobolevSeqToL2Equiv u) (sobolevSeqToL2Equiv v) = _
  rw [lp.inner_eq_tsum]; refine tsum_congr fun k ↦ ?_
  simp only [sobolevSeqToL2Equiv_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

/-- Squared-norm decomposition `‖u‖² = ‖u 0‖² + ∑_{k ≠ 0} ‖u k‖² |k|^{2p} exp(2 a |k|)`. -/
theorem norm_sq_sobolevSeq {d : ℕ} {a p : ℝ} (u : SobolevSeq d a p) :
    ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ∑' k : {k : Fin d → ℤ // k ≠ 0},
      ‖u k.1‖ ^ 2 * (latticeNorm k.1) ^ (2 * p) * Real.exp (2 * a * latticeNorm k.1) := by
  have hhas := hasSum_sobolevSeq_sq u
  rw [← hhas.tsum_eq, hhas.summable.tsum_eq_add_tsum_ite 0]; congr 1; · simp
  symm; refine (tsum_subtype {k : Fin d → ℤ | k ≠ 0}
    (fun k ↦ ‖u k‖ ^ 2 * (latticeNorm k) ^ (2 * p) * Real.exp (2 * a * latticeNorm k))).trans
    (tsum_congr fun k ↦ ?_)
  by_cases hk : k = 0; · simp [hk]
  rw [Set.indicator_of_mem (show k ∈ {k : Fin d → ℤ | k ≠ 0} from hk)]
  simp only [hk, ↓reduceIte, sobolevWeight_of_ne_zero a p hk, mul_pow]
  rw [← Real.rpow_natCast (latticeNorm k ^ p) 2, ← Real.rpow_mul (latticeNorm_nonneg k),
    ← Real.exp_nat_mul]; ring_nf

/-! ### Lattice `p`-series convergence and weight submultiplicativity -/

/-- For `d ≥ 1` and `p > d / 2`, `(sobolevWeight 0 p k)^(-2)` is summable over `ℤ^d`. -/
theorem summable_sobolevWeight_rpow_neg_two {d : ℕ} {p : ℝ} (hd : 0 < d) (hp : (d : ℝ) / 2 < p) :
    Summable fun k : Fin d → ℤ ↦ (sobolevWeight (d := d) 0 p k) ^ (-2 : ℝ) := by
  let r : (Fin d → ℤ) → ℝ := sobolevWeight (d := d) 0 1
  let box (N : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsub (R : ℝ) : {k : Fin d → ℤ | r k ≤ R} ⊆ (box ⌈R⌉₊ : Set (Fin d → ℤ)) := fun k hk ↦ by
    rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i
    have hki := (abs_coord_le_latticeNorm k i).trans ((by
      by_cases hk0 : k = 0 <;> simp [r, hk0, sobolevWeight_eq_ite] : latticeNorm k ≤ r k).trans
      (hk.trans (Nat.le_ceil R)))
    exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hki))
  have hfinite (R : ℝ) : {k : Fin d → ℤ | r k ≤ R}.Finite := (box ⌈R⌉₊).finite_toSet.subset (hsub R)
  have hp0 : 0 ≤ 2 * p := by have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; linarith
  have hcount : ∀ᶠ R : ℝ in Filter.atTop,
      (∑' _ : {k : Fin d → ℤ | r k ≤ R}, (1 : ℝ)) ≤ (5 : ℝ) ^ d * R ^ (d : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR; classical
    let _ : Fintype {k : Fin d → ℤ | r k ≤ R} := (hfinite R).fintype
    have hcard : Fintype.card {k : Fin d → ℤ | r k ≤ R} ≤ (2 * ⌈R⌉₊ + 1) ^ d := by
      rw [← Set.Finite.card_toFinset (hfinite R)]
      refine (Finset.card_le_card ((hfinite R).toFinset_subset.mpr (hsub R))).trans_eq ?_
      simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]; congr 1; omega
    have hbase : ((2 * ⌈R⌉₊ + 1 : ℕ) : ℝ) ≤ 5 * R := by
      have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ R)).le; push_cast; linarith
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Real.rpow_natCast, ← mul_pow]
    exact (by exact_mod_cast hcard : _ ≤ ((2 * ⌈R⌉₊ + 1 : ℕ) : ℝ) ^ d).trans
      (pow_le_pow_left₀ (by positivity) hbase d)
  refine (TauCeti.summable_mul_rpow_of_count_growth r (fun _ ↦ 1)
    (one_le_sobolevWeight le_rfl zero_le_one) (fun _ ↦ zero_le_one) hfinite hp0 (by linarith)
    hcount).congr fun k ↦ ?_
  rw [one_mul]; by_cases hk : k = 0; · simp [r, hk]
  simp only [r, sobolevWeight_of_ne_zero _ _ hk, zero_mul, Real.exp_zero, mul_one, Real.rpow_one]
  rw [← Real.rpow_mul (latticeNorm_nonneg k)]; ring_nf

/-- Summability of `(sobolevWeight 0 p k)⁻¹ ^ 2` over `ℤ^d` for `d ≥ 1` and `p > d / 2`. -/
theorem summable_sobolevWeight_inv_sq {d : ℕ} {p : ℝ} (hd : 0 < d) (hp : (d : ℝ) / 2 < p) :
    Summable fun k : Fin d → ℤ ↦ (sobolevWeight (d := d) 0 p k)⁻¹ ^ 2 :=
  (summable_sobolevWeight_rpow_neg_two hd hp).congr fun k ↦ by
    rw [Real.rpow_neg (sobolevWeight_pos 0 p k).le, Real.rpow_two, inv_pow]

/-- Subadditivity up to `2^p` for the pure Sobolev weight `sobolevWeight 0 p`. -/
theorem sobolevWeight_zero_add_le {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (j m : Fin d → ℤ) :
    sobolevWeight 0 p (j + m) ≤ (2 : ℝ) ^ p * (sobolevWeight 0 p j + sobolevWeight 0 p m) := by
  have hrpow_le (k : Fin d → ℤ) : (latticeNorm k) ^ p ≤ sobolevWeight 0 p k := by
    by_cases hk : k = 0
    · subst hk; rw [latticeNorm_zero, sobolevWeight_zero]
      rcases eq_or_lt_of_le hp with rfl | hp'; · simp
      rw [Real.zero_rpow hp'.ne']; exact zero_le_one
    · simp [sobolevWeight_of_ne_zero 0 p hk]
  by_cases hjm : j + m = 0
  · rw [hjm, sobolevWeight_zero]; nlinarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hp,
      one_le_sobolevWeight le_rfl hp j, sobolevWeight_pos 0 p m]
  · rw [sobolevWeight_of_ne_zero 0 p hjm, zero_mul, Real.exp_zero, mul_one]
    let M : ℝ := max (latticeNorm j) (latticeNorm m)
    have hle : latticeNorm (j + m) ≤ 2 * M := by
      linarith [latticeNorm_add_le j m, le_max_left (latticeNorm j) (latticeNorm m),
        le_max_right (latticeNorm j) (latticeNorm m)]
    have hMpow : M ^ p ≤ sobolevWeight 0 p j + sobolevWeight 0 p m := by
      dsimp only [M]; rcases max_choice (latticeNorm j) (latticeNorm m) with h | h <;> rw [h]
      · linarith [hrpow_le j, sobolevWeight_pos 0 p m]
      · linarith [hrpow_le m, sobolevWeight_pos 0 p j]
    exact (Real.rpow_le_rpow (latticeNorm_nonneg _) hle hp).trans
      ((Real.mul_rpow zero_le_two (le_trans (latticeNorm_nonneg j) (le_max_left _ _))).trans_le
        (mul_le_mul_of_nonneg_left hMpow (by positivity)))

/-- Pointwise squared weight-ratio inequality for `0 ≤ a` and `0 ≤ p`. -/
theorem sobolevWeight_ratio_sq_le {d : ℕ} {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (j m : Fin d → ℤ) :
    (sobolevWeight a p (j + m) / (sobolevWeight a p j * sobolevWeight a p m)) ^ 2 ≤
      (2 : ℝ) ^ (2 * p + 1) * ((sobolevWeight 0 p m)⁻¹ ^ 2 + (sobolevWeight 0 p j)⁻¹ ^ 2) := by
  have hj0 := sobolevWeight_pos 0 p j; have hm0 := sobolevWeight_pos 0 p m
  have hexp : Real.exp (a * latticeNorm (j + m)) ≤
      Real.exp (a * latticeNorm j) * Real.exp (a * latticeNorm m) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [latticeNorm_add_le j m])
  have hrat : sobolevWeight a p (j + m) / (sobolevWeight a p j * sobolevWeight a p m) ≤
      (2 : ℝ) ^ p * ((sobolevWeight 0 p m)⁻¹ + (sobolevWeight 0 p j)⁻¹) := by
    rw [sobolevWeight_eq_zero_mul_exp a p (j + m), sobolevWeight_eq_zero_mul_exp a p j,
      sobolevWeight_eq_zero_mul_exp a p m]
    refine (div_le_div_of_nonneg_right (mul_le_mul (sobolevWeight_zero_add_le hp j m) hexp
      (by positivity) (by positivity)) (by positivity)).trans_eq ?_
    have hexpj := Real.exp_ne_zero (a * latticeNorm j)
    have hexpm := Real.exp_ne_zero (a * latticeNorm m)
    field_simp [hj0.ne', hm0.ne', hexpj, hexpm]
  have hnn := div_nonneg (sobolevWeight_pos a p (j + m)).le
    (mul_nonneg (sobolevWeight_pos a p j).le (sobolevWeight_pos a p m).le)
  have h2pow : 2 * ((2 : ℝ) ^ p) ^ 2 = (2 : ℝ) ^ (2 * p + 1) := by
    rw [Real.rpow_add two_pos, Real.rpow_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
    ring_nf
  refine (pow_le_pow_left₀ hnn hrat 2).trans ?_
  rw [← h2pow]; nlinarith [sq_nonneg ((sobolevWeight 0 p m)⁻¹ - (sobolevWeight 0 p j)⁻¹)]

/-! ### Kuksin–Pöschel Hilbert convolution algebra theorem -/

/-- Explicit `a`-independent Hilbert convolution algebra constant
`c(d, p) = √(2^(2p + 2) ∑_{k ∈ ℤ^d} sobolevWeight 0 p k⁻²)`. -/
noncomputable def sobolevConvConst (d : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ (2 * p + 2) * ∑' k : Fin d → ℤ, (sobolevWeight (d := d) 0 p k)⁻¹ ^ 2)

/-- Unapplied definitional equation for `sobolevConvConst`. -/
theorem sobolevConvConst_def (d : ℕ) (p : ℝ) : sobolevConvConst d p = Real.sqrt
    ((2 : ℝ) ^ (2 * p + 2) * ∑' k : Fin d → ℤ, (sobolevWeight (d := d) 0 p k)⁻¹ ^ 2) := by rfl

/-- Nonnegativity of `sobolevConvConst d p`. -/
theorem sobolevConvConst_nonneg (d : ℕ) (p : ℝ) : 0 ≤ sobolevConvConst d p := Real.sqrt_nonneg _

private theorem sq_tsum_le_sobolevWeight_inv_sq_mul {d : ℕ} (p : ℝ) (f : (Fin d → ℤ) → ℝ≥0∞) :
    (∑' k : Fin d → ℤ, f k) ^ 2 ≤
      (∑' k : Fin d → ℤ, ENNReal.ofReal ((sobolevWeight 0 p k)⁻¹ ^ 2)) *
        ∑' k : Fin d → ℤ, (ENNReal.ofReal (sobolevWeight 0 p k) * f k) ^ 2 := by
  have hsplit (k : Fin d → ℤ) : f k =
      ENNReal.ofReal ((sobolevWeight 0 p k)⁻¹) * (ENNReal.ofReal (sobolevWeight 0 p k) * f k) := by
    have hw := sobolevWeight_pos 0 p k
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le), inv_mul_cancel₀ hw.ne',
      ENNReal.ofReal_one, one_mul]
  have hCS := ENNReal.inner_le_Lp_mul_Lq_tsum (fun k ↦ ENNReal.ofReal ((sobolevWeight 0 p k)⁻¹))
    (fun k ↦ ENNReal.ofReal (sobolevWeight 0 p k) * f k) Real.HolderConjugate.two_two
  have hsq (k : Fin d → ℤ) : ENNReal.ofReal ((sobolevWeight 0 p k)⁻¹) ^ (2 : ℝ) =
      ENNReal.ofReal ((sobolevWeight 0 p k)⁻¹ ^ 2) := by
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (inv_nonneg.mpr (sobolevWeight_pos 0 p k).le)]
  simp only [hsq, ENNReal.rpow_two, ← hsplit] at hCS
  refine (pow_le_pow_left₀ zero_le hCS 2).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast]; norm_num

private theorem tsum_ofReal_sobolevSeq_sq {d : ℕ} {a p : ℝ} (w : SobolevSeq d a p) :
    (∑' k : Fin d → ℤ, (ENNReal.ofReal (sobolevWeight 0 p k) *
      ENNReal.ofReal (Real.exp (a * latticeNorm k) * ‖w k‖)) ^ 2) = ENNReal.ofReal (‖w‖ ^ 2) := by
  have hhas := hasSum_sobolevSeq_sq w
  rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas.summable]
  refine tsum_congr fun k ↦ ?_; have hw0 := (sobolevWeight_pos 0 p k).le
  rw [← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_pow (mul_nonneg hw0 (by positivity)),
    sobolevWeight_eq_zero_mul_exp a p k, mul_assoc]

/-- Every element of `SobolevSeq d a p` with `d ≥ 1`, `a ≥ 0`, `p > d / 2` lies in `ℓ¹(ℤ^d, ℂ)`. -/
theorem summable_norm_sobolevSeq {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hp : (d : ℝ) / 2 < p) (u : SobolevSeq d a p) : Summable fun k : Fin d → ℤ ↦ ‖u k‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((summable_sobolevWeight_inv_sq hd hp).add (hasSum_sobolevSeq_sq u).summable).div_const 2)
  have hw0 := sobolevWeight_pos 0 p k
  have h1 : 1 ≤ (sobolevWeight 0 p k)⁻¹ * sobolevWeight a p k := by
    rw [sobolevWeight_eq_zero_mul_exp a p k, ← mul_assoc, inv_mul_cancel₀ hw0.ne', one_mul]
    exact Real.one_le_exp (mul_nonneg ha (latticeNorm_nonneg k))
  nlinarith [sq_nonneg ((sobolevWeight 0 p k)⁻¹ - sobolevWeight a p k * ‖u k‖),
    mul_le_mul_of_nonneg_right h1 (norm_nonneg (u k)), norm_nonneg (u k)]

/-- Pointwise absolute summability of `∑_j ‖u (k - j) * v j‖` for `u, v : SobolevSeq d a p`. -/
theorem summable_norm_mul_sub_sobolevSeq {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hp : (d : ℝ) / 2 < p) (u v : SobolevSeq d a p) (k : Fin d → ℤ) :
    Summable fun j : Fin d → ℤ ↦ ‖u (k - j) * v j‖ := by
  have hp0 : 0 ≤ p := by have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_norm_sobolevSeq hd ha hp v).mul_left ‖u‖)
  rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  nlinarith [one_le_sobolevWeight ha hp0 (k - j),
    SequenceSpace.WeightedLp.norm_mul_apply_le_norm (by simp) u (k - j), norm_nonneg (u (k - j))]

/-- Existence of the discrete additive ring convolution `⇑u ⋆ᵣ₊ ⇑v` on `SobolevSeq d a p`. -/
theorem addConvolutionExists_sobolevSeq {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hp : (d : ℝ) / 2 < p) (u v : SobolevSeq d a p) :
    DiscreteConvolution.AddConvolutionExists (.mul ℕ ℂ) ⇑u ⇑v := fun k ↦ by
  change Summable fun ab : DiscreteConvolution.addFiber k ↦ u ab.1.1 * v ab.1.2
  rw [← (DiscreteConvolution.addFiberEquivSub k).summable_iff]
  exact (summable_norm_mul_sub_sobolevSeq hd ha hp u v k).of_norm.congr fun j ↦ by
    simp [Function.comp_apply, DiscreteConvolution.coe_addFiberEquivSub_apply]

private theorem ofReal_tsum_sobolevConv_sq_le {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hp : (d : ℝ) / 2 < p) (u v : SobolevSeq d a p) :
    ∑' k : Fin d → ℤ, ENNReal.ofReal ((sobolevWeight a p k * ‖(⇑u ⋆ᵣ₊ ⇑v) k‖) ^ 2) ≤
      ENNReal.ofReal ((sobolevConvConst d p * ‖u‖ * ‖v‖) ^ 2) := by
  have hp0 : 0 ≤ p := by have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; linarith
  let ω (k : Fin d → ℤ) : ℝ≥0∞ := ENNReal.ofReal (sobolevWeight 0 p k)
  let f (k : Fin d → ℤ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (a * latticeNorm k) * ‖u k‖)
  let g (k : Fin d → ℤ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (a * latticeNorm k) * ‖v k‖)
  let K : ℝ≥0∞ := ∑' k : Fin d → ℤ, ENNReal.ofReal ((sobolevWeight (d := d) 0 p k)⁻¹ ^ 2)
  have hω (x y : Fin d → ℤ) : ω (x + y) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (ω x + ω y) := by
    simp only [ω, ← ENNReal.ofReal_add (sobolevWeight_pos 0 p x).le (sobolevWeight_pos 0 p y).le,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p)]
    exact ENNReal.ofReal_le_ofReal (sobolevWeight_zero_add_le hp0 x y)
  have hpt (k : Fin d → ℤ) :
      ENNReal.ofReal (sobolevWeight a p k * ‖(⇑u ⋆ᵣ₊ ⇑v) k‖) ≤ ω k * (f ⋆ᵣ₊ g) k := by
    rw [sobolevWeight_eq_zero_mul_exp a p k, mul_assoc,
      ENNReal.ofReal_mul (sobolevWeight_pos 0 p k).le]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub,
      DiscreteConvolution.addRingConvolution_eq_tsum_sub]
    have hsum := summable_norm_mul_sub_sobolevSeq hd ha hp u v k
    have hle_norm : Real.exp (a * latticeNorm k) * ‖∑' j, u (k - j) * v j‖ ≤
        ∑' j, Real.exp (a * latticeNorm k) * ‖u (k - j) * v j‖ := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum) (by positivity)
    refine (ENNReal.ofReal_le_ofReal hle_norm).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum.mul_left _)]
    refine _root_.tsum_le_tsum fun j ↦ ?_
    dsimp only [f, g]; rw [← ENNReal.ofReal_mul (by positivity), norm_mul]
    have htri := sub_add_cancel k j ▸ latticeNorm_add_le (k - j) j
    have hexp : Real.exp (a * latticeNorm k) ≤
        Real.exp (a * latticeNorm (k - j)) * Real.exp (a * latticeNorm j) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hexp
      (by positivity)).trans_eq (by ring))
  have hc_const : 2 * ENNReal.ofReal ((2 : ℝ) ^ p) ^ 2 * 2 * K =
      ENNReal.ofReal ((sobolevConvConst d p) ^ 2) := by
    have hsum_nn : 0 ≤ ∑' k : Fin d → ℤ, (sobolevWeight (d := d) 0 p k)⁻¹ ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    have hpow2 : (2 : ℝ) ^ (2 * p + 2) = 2 * ((2 : ℝ) ^ p) ^ 2 * 2 := by
      rw [Real.rpow_add two_pos, ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
      norm_num; ring
    have hK_eq : K = ENNReal.ofReal (∑' k : Fin d → ℤ, (sobolevWeight (d := d) 0 p k)⁻¹ ^ 2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        (summable_sobolevWeight_inv_sq hd hp)).symm
    rw [sobolevConvConst_def, Real.sq_sqrt (by positivity), hpow2, hK_eq,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  calc ∑' k : Fin d → ℤ, ENNReal.ofReal ((sobolevWeight a p k * ‖(⇑u ⋆ᵣ₊ ⇑v) k‖) ^ 2)
      ≤ ∑' k : Fin d → ℤ, (ω k * (f ⋆ᵣ₊ g) k) ^ 2 := _root_.tsum_le_tsum fun k ↦ by
        rw [ENNReal.ofReal_pow (mul_nonneg (sobolevWeight_pos a p k).le (norm_nonneg _))]
        exact pow_le_pow_left₀ zero_le (hpt k) 2
    _ ≤ 2 * ENNReal.ofReal ((2 : ℝ) ^ p) ^ 2 *
          ((∑' k, g k) ^ 2 * (∑' k, (ω k * f k) ^ 2) + (∑' k, f k) ^ 2 * ∑' k, (ω k * g k) ^ 2) :=
        DiscreteConvolution.tsum_sq_mul_addRingConvolution_le hω f g
    _ ≤ 2 * ENNReal.ofReal ((2 : ℝ) ^ p) ^ 2 *
          (K * (∑' k, (ω k * g k) ^ 2) * (∑' k, (ω k * f k) ^ 2) +
            K * (∑' k, (ω k * f k) ^ 2) * ∑' k, (ω k * g k) ^ 2) := by
        gcongr
        · exact sq_tsum_le_sobolevWeight_inv_sq_mul p g
        · exact sq_tsum_le_sobolevWeight_inv_sq_mul p f
    _ = ENNReal.ofReal ((sobolevConvConst d p * ‖u‖ * ‖v‖) ^ 2) := by
        simp only [ω, f, g]; rw [tsum_ofReal_sobolevSeq_sq u, tsum_ofReal_sobolevSeq_sq v]
        rw [show 2 * ENNReal.ofReal ((2 : ℝ) ^ p) ^ 2 *
          (K * ENNReal.ofReal (‖v‖ ^ 2) * ENNReal.ofReal (‖u‖ ^ 2) +
            K * ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2)) =
          (2 * ENNReal.ofReal ((2 : ℝ) ^ p) ^ 2 * 2 * K) *
            ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) by ring,
          hc_const, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Discrete convolution product on `SobolevSeq d a p` for `d ≥ 1`, `a ≥ 0`, and `p > d / 2`. -/
noncomputable def sobolevConv {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hp : (d : ℝ) / 2 < p) (u v : SobolevSeq d a p) : SobolevSeq d a p :=
  SequenceSpace.WeightedLp.ofSummableRpow (⇑u ⋆ᵣ₊ ⇑v) (by norm_num) <| by
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ofReal_tsum_sobolevConv_sq_le hd ha hp u v)
    simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
      (ENNReal.summable_toReal hfin).congr fun k ↦
        ENNReal.toReal_ofReal (sq_nonneg (sobolevWeight a p k * ‖(⇑u ⋆ᵣ₊ ⇑v) k‖))

/-- Coordinatewise evaluation of `sobolevConv` agrees with `addRingConvolution`. -/
@[simp] theorem sobolevConv_apply {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hp : (d : ℝ) / 2 < p) (u v : SobolevSeq d a p) (k : Fin d → ℤ) :
    sobolevConv hd ha hp u v k = (⇑u ⋆ᵣ₊ ⇑v) k :=
  SequenceSpace.WeightedLp.ofSummableRpow_apply _ _ _ k

/-- Function coercion of `sobolevConv` is `⇑u ⋆ᵣ₊ ⇑v`. -/
theorem coe_sobolevConv {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hp : (d : ℝ) / 2 < p)
    (u v : SobolevSeq d a p) : ⇑(sobolevConv hd ha hp u v) = ⇑u ⋆ᵣ₊ ⇑v := by
  ext k; exact sobolevConv_apply hd ha hp u v k

/-- Kuksin–Pöschel Hilbert convolution algebra estimate on `ℤ^d` with `a`-independent constant. -/
theorem sobolevSeq_hilbert_algebra_bound {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hp : (d : ℝ) / 2 < p) (u v : SobolevSeq d a p) :
    ‖sobolevConv hd ha hp u v‖ ≤ sobolevConvConst d p * ‖u‖ * ‖v‖ := by
  have hhas := hasSum_sobolevSeq_sq (sobolevConv hd ha hp u v)
  have hsum : Summable fun k : Fin d → ℤ ↦ (sobolevWeight a p k * ‖(⇑u ⋆ᵣ₊ ⇑v) k‖) ^ 2 := by
    simpa only [sobolevConv_apply] using hhas.summable
  refine le_of_sq_le_sq ?_
    (mul_nonneg (mul_nonneg (sobolevConvConst_nonneg d p) (norm_nonneg u)) (norm_nonneg v))
  rw [← hhas.tsum_eq]; simp only [sobolevConv_apply]
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
  exact ofReal_tsum_sobolevConv_sq_le hd ha hp u v

/-- One-dimensional (`d = 1`, `p > 1 / 2`) specialization of the Hilbert algebra estimate. -/
theorem sobolevSeq_hilbert_algebra_bound_dim_one {a p : ℝ} (ha : 0 ≤ a) (hp : (1 : ℝ) / 2 < p)
    (u v : SobolevSeq 1 a p) :
    ‖sobolevConv Nat.one_pos ha (by simpa using hp) u v‖ ≤ sobolevConvConst 1 p * ‖u‖ * ‖v‖ :=
  sobolevSeq_hilbert_algebra_bound Nat.one_pos ha (by simpa using hp) u v

/-- Commutativity of discrete convolution on `SobolevSeq d a p`. -/
theorem sobolevConv_comm {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hp : (d : ℝ) / 2 < p)
    (u v : SobolevSeq d a p) : sobolevConv hd ha hp u v = sobolevConv hd ha hp v u := by
  ext k; rw [sobolevConv_apply, sobolevConv_apply, DiscreteConvolution.addRingConvolution_comm]

/-- Left distributivity of `sobolevConv` over addition. -/
theorem sobolevConv_add {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hp : (d : ℝ) / 2 < p)
    (u v w : SobolevSeq d a p) :
    sobolevConv hd ha hp u (v + w) = sobolevConv hd ha hp u v + sobolevConv hd ha hp u w := by
  ext k; simp only [sobolevConv_apply, SequenceSpace.WeightedLp.add_apply,
    SequenceSpace.WeightedLp.coe_add]
  rw [DiscreteConvolution.addRingConvolution_add ⇑u ⇑v ⇑w
    (addConvolutionExists_sobolevSeq hd ha hp u v)
    (addConvolutionExists_sobolevSeq hd ha hp u w)]; rfl

/-- Right distributivity of `sobolevConv` over addition. -/
theorem add_sobolevConv {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hp : (d : ℝ) / 2 < p)
    (u v w : SobolevSeq d a p) :
    sobolevConv hd ha hp (u + v) w = sobolevConv hd ha hp u w + sobolevConv hd ha hp v w := by
  rw [sobolevConv_comm hd ha hp (u + v) w, sobolevConv_add,
    sobolevConv_comm hd ha hp w u, sobolevConv_comm hd ha hp w v]

/-- Scalar linearity of `sobolevConv` in the first argument. -/
theorem smul_sobolevConv {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hp : (d : ℝ) / 2 < p)
    (c : ℂ) (u v : SobolevSeq d a p) :
    sobolevConv hd ha hp (c • u) v = c • sobolevConv hd ha hp u v := by
  ext k; simp only [sobolevConv_apply, SequenceSpace.WeightedLp.smul_apply,
    SequenceSpace.WeightedLp.coe_smul]
  rw [DiscreteConvolution.smul_addRingConvolution c ⇑u ⇑v
    (addConvolutionExists_sobolevSeq hd ha hp u v)]; rfl

/-- Scalar linearity of `sobolevConv` in the second argument. -/
theorem sobolevConv_smul {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hp : (d : ℝ) / 2 < p)
    (c : ℂ) (u v : SobolevSeq d a p) :
    sobolevConv hd ha hp u (c • v) = c • sobolevConv hd ha hp u v := by
  rw [sobolevConv_comm hd ha hp u (c • v), smul_sobolevConv, sobolevConv_comm hd ha hp v u]

/-- Associativity of discrete convolution on `SobolevSeq d a p`. -/
theorem sobolevConv_assoc {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hp : (d : ℝ) / 2 < p)
    (u v w : SobolevSeq d a p) :
    sobolevConv hd ha hp (sobolevConv hd ha hp u v) w =
      sobolevConv hd ha hp u (sobolevConv hd ha hp v w) := by
  ext k; simp only [sobolevConv_apply, coe_sobolevConv]
  refine congrFun (DiscreteConvolution.addRingConvolution_assoc
    (addConvolutionExists_sobolevSeq hd ha hp u v)
    (addConvolutionExists_sobolevSeq hd ha hp v w) fun x ↦ ?_) k
  let emb : (Σ p : DiscreteConvolution.addFiber x, DiscreteConvolution.addFiber p.1.1) →
      (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ) := fun σ ↦ (σ.2.1.1, σ.2.1.2, σ.1.1.2)
  have hinj : Function.Injective emb := by
    rintro ⟨⟨⟨m₁, c₁⟩, hm₁⟩, ⟨⟨a₁, b₁⟩, hab₁⟩⟩ ⟨⟨⟨m₂, c₂⟩, hm₂⟩, ⟨⟨a₂, b₂⟩, hab₂⟩⟩ h
    simp only [emb, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have h1 := DiscreteConvolution.mem_addFiber.mp hab₁
    have h2 := DiscreteConvolution.mem_addFiber.mp hab₂; subst h1; subst h2; rfl
  have hvw := (summable_norm_sobolevSeq hd ha hp v).mul_of_nonneg
    (summable_norm_sobolevSeq hd ha hp w) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have huvw := (summable_norm_sobolevSeq hd ha hp u).mul_of_nonneg hvw
    (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
  exact Summable.of_norm_bounded (huvw.comp_injective hinj) fun _ ↦ by
    simp only [Function.comp_apply, emb, norm_mul, mul_assoc, le_refl]

/-! ### Quartic cubic-NLS interaction estimate -/

/-- Fourier-space complex conjugation `uBar k = conj (u (-k))` on `SobolevSeq d a p`. -/
noncomputable def sobolevConj {d : ℕ} {a p : ℝ} (u : SobolevSeq d a p) : SobolevSeq d a p :=
  SequenceSpace.WeightedLp.ofSummableRpow (fun k ↦ starRingEnd ℂ (u (-k))) (by norm_num) <|
    ((Equiv.neg (Fin d → ℤ)).summable_iff.mpr
      (SequenceSpace.WeightedLp.summable_mul_norm_rpow (by norm_num) u)).congr fun k ↦ by simp

/-- Coordinatewise evaluation of `sobolevConj`. -/
@[simp] theorem sobolevConj_apply {d : ℕ} {a p : ℝ} (u : SobolevSeq d a p) (k : Fin d → ℤ) :
    sobolevConj u k = starRingEnd ℂ (u (-k)) :=
  SequenceSpace.WeightedLp.ofSummableRpow_apply _ _ _ k

/-- Function coercion of `sobolevConj`. -/
theorem coe_sobolevConj {d : ℕ} {a p : ℝ} (u : SobolevSeq d a p) :
    ⇑(sobolevConj u) = fun k ↦ starRingEnd ℂ (u (-k)) := by ext k; exact sobolevConj_apply u k

/-- Isometric invariance `‖sobolevConj u‖ = ‖u‖` on `SobolevSeq d a p`. -/
@[simp] theorem norm_sobolevConj {d : ℕ} {a p : ℝ} (u : SobolevSeq d a p) :
    ‖sobolevConj u‖ = ‖u‖ := by
  rw [SequenceSpace.WeightedLp.norm_eq_tsum_rpow_mul (by norm_num),
    SequenceSpace.WeightedLp.norm_eq_tsum_rpow_mul (by norm_num)]
  congr 1; simpa using (Equiv.neg (Fin d → ℤ)).tsum_eq
    fun k ↦ (sobolevWeight a p k * ‖u k‖) ^ (2 : ℝ≥0∞).toReal

/-- Four-fold convolution `(u ⋆ uBar ⋆ u ⋆ uBar)` encoding the cubic NLS nonlinearity. -/
noncomputable def quarticNLSConv {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hp : (d : ℝ) / 2 < p) (u : SobolevSeq d a p) : SobolevSeq d a p :=
  sobolevConv hd ha hp
    (sobolevConv hd ha hp (sobolevConv hd ha hp u (sobolevConj u)) u) (sobolevConj u)

/-- Unapplied definitional equation for `quarticNLSConv`. -/
theorem quarticNLSConv_def {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hp : (d : ℝ) / 2 < p) :
    quarticNLSConv hd ha hp = fun u ↦ sobolevConv hd ha hp
      (sobolevConv hd ha hp (sobolevConv hd ha hp u (sobolevConj u)) u) (sobolevConj u) := by rfl

/-- Quartic Sobolev norm bound `‖u ⋆ uBar ⋆ u ⋆ uBar‖_{a,p} ≤ c(d, p)³ ‖u‖_{a,p}⁴`. -/
theorem norm_quarticNLSConv_le {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hp : (d : ℝ) / 2 < p) (u : SobolevSeq d a p) :
    ‖quarticNLSConv hd ha hp u‖ ≤ (sobolevConvConst d p) ^ 3 * ‖u‖ ^ 4 := by
  have hC := sobolevConvConst_nonneg d p
  have h1 := sobolevSeq_hilbert_algebra_bound hd ha hp u (sobolevConj u)
  have h2 := sobolevSeq_hilbert_algebra_bound hd ha hp (sobolevConv hd ha hp u (sobolevConj u)) u
  have h3 := sobolevSeq_hilbert_algebra_bound hd ha hp
    (sobolevConv hd ha hp (sobolevConv hd ha hp u (sobolevConj u)) u) (sobolevConj u)
  rw [norm_sobolevConj] at h1 h3
  refine h3.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC)
    (norm_nonneg u)).trans ?_)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) (norm_nonneg u)) hC)
    (norm_nonneg u)).trans_eq (by ring)

/-- Zero-mode quartic NLS interaction bound `‖(u ⋆ uBar ⋆ u ⋆ uBar) 0‖ ≤ c(d, p)³ ‖u‖_{a,p}⁴`. -/
theorem norm_quarticNLSConv_zero_le {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hp : (d : ℝ) / 2 < p) (u : SobolevSeq d a p) :
    ‖quarticNLSConv hd ha hp u 0‖ ≤ (sobolevConvConst d p) ^ 3 * ‖u‖ ^ 4 := by
  have h0 := SequenceSpace.WeightedLp.norm_mul_apply_le_norm (by simp) (quarticNLSConv hd ha hp u) 0
  rw [sobolevWeight_zero, one_mul] at h0; exact h0.trans (norm_quarticNLSConv_le hd ha hp u)

/-- Quartic interaction Hamiltonian
`(i / 4) ∑_{k₁ - k₂ + k₃ - k₄ = 0} u_{k₁} ū_{k₂} u_{k₃} ū_{k₄}` on `SobolevSeq d a p`. -/
noncomputable def nlsInteractionHamiltonian {d : ℕ} {a p : ℝ} (u : SobolevSeq d a p) : ℂ :=
  (Complex.I / 4) * ∑' k : {k : Fin 4 → (Fin d → ℤ) // k 0 - k 1 + k 2 - k 3 = 0},
    u (k.1 0) * starRingEnd ℂ (u (k.1 1)) * u (k.1 2) * starRingEnd ℂ (u (k.1 3))

/-- Unapplied definitional equation for `nlsInteractionHamiltonian`. -/
theorem nlsInteractionHamiltonian_def {d : ℕ} {a p : ℝ} :
    nlsInteractionHamiltonian (d := d) (a := a) (p := p) = fun u ↦
      (Complex.I / 4) * ∑' k : {k : Fin 4 → (Fin d → ℤ) // k 0 - k 1 + k 2 - k 3 = 0},
        u (k.1 0) * starRingEnd ℂ (u (k.1 1)) * u (k.1 2) * starRingEnd ℂ (u (k.1 3)) := by rfl

/-- The momentum-conserving quartic interaction Hamiltonian equals `(i / 4)` times the zero mode
of `quarticNLSConv`. -/
theorem nlsInteractionHamiltonian_eq_quarticNLSConv_zero {d : ℕ} {a p : ℝ} (hd : 0 < d)
    (ha : 0 ≤ a) (hp : (d : ℝ) / 2 < p) (u : SobolevSeq d a p) :
    nlsInteractionHamiltonian u = (Complex.I / 4) * quarticNLSConv hd ha hp u 0 := by
  rw [nlsInteractionHamiltonian_def]; dsimp only; congr 1
  let e : ((Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) ≃
      {k : Fin 4 → (Fin d → ℤ) // k 0 - k 1 + k 2 - k 3 = 0} :=
    { toFun t := ⟨![t.1 - t.2.1 + t.2.2, t.2.2, t.2.1, t.1], by simp⟩
      invFun k := (k.1 3, k.1 2, k.1 1)
      left_inv t := by simp
      right_inv k := by
        ext i m; fin_cases i
        · have h := congrFun k.2 m
          simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h; dsimp; omega
        · rfl
        · rfl
        · rfl }
  rw [← e.tsum_eq]
  simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hu := summable_norm_sobolevSeq hd ha hp u
  have hprod2 := hu.mul_of_nonneg hu (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  let emb3 : ((Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) →
      ((Fin d → ℤ) × (Fin d → ℤ)) × ((Fin d → ℤ) × (Fin d → ℤ)) :=
    fun t ↦ ((t.1 - t.2.1 + t.2.2, t.2.2), (t.2.1, t.1))
  have hinj3 : Function.Injective emb3 := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h; simp only [emb3, Prod.mk.injEq] at h
    obtain ⟨⟨_, rfl⟩, rfl, rfl⟩ := h; rfl
  have hprod3 : Summable fun t : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ) ↦
      ‖u (t.1 - t.2.1 + t.2.2)‖ * ‖u t.2.2‖ * ‖u t.2.1‖ * ‖u t.1‖ :=
    ((hprod2.mul_of_nonneg hprod2 (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).comp_injective hinj3).congr fun t ↦ by simp [emb3]; ring
  have hF : Summable fun t : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ) ↦
      u (t.1 - t.2.1 + t.2.2) * starRingEnd ℂ (u t.2.2) * u t.2.1 * starRingEnd ℂ (u t.1) :=
    hprod3.of_norm_bounded fun _ ↦ by simp [mul_assoc]
  rw [hF.tsum_prod]; symm
  simp only [quarticNLSConv, sobolevConv_apply, coe_sobolevConv,
    DiscreteConvolution.addRingConvolution_eq_tsum_sub, zero_sub]
  rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]; refine tsum_congr fun k₄ ↦ ?_
  have hk₄ : (∑' c : (Fin d → ℤ) × (Fin d → ℤ),
      u (k₄ - c.1 + c.2) * starRingEnd ℂ (u c.2) * u c.1 * starRingEnd ℂ (u k₄)) =
      ∑' k₃ : Fin d → ℤ, ∑' k₁ : Fin d → ℤ,
        u (k₄ - k₃ + k₁) * starRingEnd ℂ (u k₁) * u k₃ * starRingEnd ℂ (u k₄) :=
    (hF.prod_factor k₄).tsum_prod
  rw [hk₄]; simp only [Equiv.neg_apply, neg_neg, sobolevConj_apply, ← tsum_mul_right]
  refine tsum_congr fun k₃ ↦ ?_; rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  exact tsum_congr fun k₁ ↦ by simp [sub_neg_eq_add]

/-- Quartic `O(‖u‖_{a,p}⁴)` bound on `nlsInteractionHamiltonian`. -/
theorem norm_nlsInteractionHamiltonian_le {d : ℕ} {a p : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hp : (d : ℝ) / 2 < p) (u : SobolevSeq d a p) :
    ‖nlsInteractionHamiltonian u‖ ≤ (1 / 4 : ℝ) * (sobolevConvConst d p) ^ 3 * ‖u‖ ^ 4 := by
  rw [nlsInteractionHamiltonian_eq_quarticNLSConv_zero hd ha hp u, norm_mul, norm_div,
    Complex.norm_I, Complex.norm_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_quarticNLSConv_zero_le hd ha hp u) (by norm_num)

/-! ### Endpoint counterexample at `p = 1 / 2` in dimension `d = 1` -/

private def finOneEquiv : ℤ ≃ (Fin 1 → ℤ) :=
  { toFun z _ := z, invFun k := k 0, left_inv _ := rfl, right_inv k := by ext i; fin_cases i; rfl }

private theorem sobolevWeight_finOne_nat {m : ℕ} (hm : 1 ≤ m) :
    sobolevWeight 0 (1 / 2 : ℝ) (finOneEquiv (m : ℤ)) = Real.sqrt (m : ℝ) := by
  have hne : finOneEquiv (m : ℤ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [finOneEquiv] at h0; omega
  rw [sobolevWeight_of_ne_zero 0 (1 / 2 : ℝ) hne, zero_mul, Real.exp_zero, mul_one,
    ← Real.sqrt_eq_rpow, latticeNorm_eq_sqrt]
  simp [finOneEquiv, Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) m)]

/-- Divergence of `∑_{k ∈ ℤ} sobolevWeight 0 (1/2) k⁻²` at the critical exponent `p = 1 / 2`. -/
theorem not_summable_sobolevWeight_inv_sq_half :
    ¬ Summable fun k : Fin 1 → ℤ ↦ (sobolevWeight (d := 1) 0 (1 / 2 : ℝ) k)⁻¹ ^ 2 := by
  intro hsum
  have hinj : Function.Injective (fun n : ℕ ↦ finOneEquiv ((n + 1 : ℕ) : ℤ)) := fun a b h ↦ by
    have := finOneEquiv.injective h; omega
  have hharm : Summable fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) :=
    (hsum.comp_injective hinj).congr fun n ↦ by
      change (sobolevWeight 0 (1 / 2 : ℝ) (finOneEquiv ((n + 1 : ℕ) : ℤ)))⁻¹ ^ 2 = _
      rw [sobolevWeight_finOne_nat (by omega), inv_pow, Real.sq_sqrt (by positivity),
        Nat.cast_add, Nat.cast_one, one_div]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp
    Real.tendsto_sum_range_one_div_nat_succ_atTop (∑' n : ℕ, (1 / ((n : ℝ) + 1)) + 1))
  linarith [hN N le_rfl, hharm.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity]

private noncomputable def harmonicSum (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1))
private theorem harmonicSum_nonneg (N : ℕ) : 0 ≤ harmonicSum N :=
  Finset.sum_nonneg fun _ _ ↦ by positivity
private theorem harmonicSum_cube_le (N : ℕ) :
    (harmonicSum N) ^ 3 ≤ 3 * ∑ i ∈ Finset.range N, (harmonicSum (i + 1)) ^ 2 / ((i : ℝ) + 1) := by
  induction N with
  | zero => simp [harmonicSum]
  | succ n ih =>
    have hsucc : harmonicSum (n + 1) = harmonicSum n + 1 / ((n : ℝ) + 1) :=
      Finset.sum_range_succ _ n
    rw [Finset.sum_range_succ, mul_add]; set a := harmonicSum n; set b := harmonicSum (n + 1)
    have ha0 := harmonicSum_nonneg n
    have hab : a ≤ b := by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith [hsucc]
    have hstep : b ^ 3 - a ^ 3 ≤ 3 * (b ^ 2 / ((n : ℝ) + 1)) :=
      calc b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + a * b + a ^ 2) := by ring
        _ ≤ (b - a) * (3 * b ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.mpr hab)
        _ = 3 * (b ^ 2 / ((n : ℝ) + 1)) := by
            rw [show b - a = 1 / ((n : ℝ) + 1) by linarith [hsucc]]; ring
    linarith

private noncomputable def truncRecipReal (N : ℕ) (z : ℤ) : ℝ :=
  if 1 ≤ z ∧ z ≤ (N : ℤ) then 1 / (z : ℝ) else 0
private theorem truncRecipReal_nat {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    truncRecipReal N (m : ℤ) = 1 / (m : ℝ) := by
  rw [truncRecipReal, Int.cast_natCast]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h
private theorem truncRecipReal_nonneg (N : ℕ) (z : ℤ) : 0 ≤ truncRecipReal N z := by
  simp only [truncRecipReal]; split_ifs with h
  · have : (0 : ℝ) < z := by exact_mod_cast lt_of_lt_of_le Int.zero_lt_one h.1
    positivity
  · exact le_rfl
private noncomputable def truncRecipSeq (N : ℕ) (k : Fin 1 → ℤ) : ℂ := (truncRecipReal N (k 0) : ℂ)
private theorem truncRecipSeq_eq_zero_of_notMem (N : ℕ) {k : Fin 1 → ℤ}
    (hk : k ∉ (Finset.Icc (1 : ℤ) (N : ℤ)).image finOneEquiv) : truncRecipSeq N k = 0 := by
  simp only [truncRecipSeq, truncRecipReal, Complex.ofReal_eq_zero, ite_eq_right_iff]
  exact fun h ↦ absurd (Finset.mem_image.mpr ⟨k 0, Finset.mem_Icc.mpr h,
    finOneEquiv.apply_symm_apply k⟩) hk
private noncomputable def endpointWitnessU (N : ℕ) : SobolevSeq 1 0 (1 / 2 : ℝ) :=
  SequenceSpace.WeightedLp.ofSummableRpow (truncRecipSeq N) (by norm_num) <|
    summable_of_ne_finset_zero (s := (Finset.Icc (1 : ℤ) (N : ℤ)).image finOneEquiv)
      fun k hk ↦ by simp [truncRecipSeq_eq_zero_of_notMem N hk]
private theorem norm_sq_endpointWitnessU (N : ℕ) : ‖endpointWitnessU N‖ ^ 2 = harmonicSum N := by
  rw [← (hasSum_sobolevSeq_sq (endpointWitnessU N)).tsum_eq]
  simp only [endpointWitnessU, SequenceSpace.WeightedLp.ofSummableRpow_apply]
  rw [tsum_eq_sum (s := (Finset.range N).image fun i : ℕ ↦ finOneEquiv ((i + 1 : ℕ) : ℤ))]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ by have := finOneEquiv.injective hab; omega),
      harmonicSum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN := Finset.mem_range.mp hi; have hpos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    rw [sobolevWeight_finOne_nat (by omega), truncRecipSeq]
    change (Real.sqrt ((i + 1 : ℕ) : ℝ) * ‖(truncRecipReal N ((i + 1 : ℕ) : ℤ) : ℂ)‖) ^ 2 = _
    rw [truncRecipReal_nat (by omega) (by omega), Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt hpos.le, Nat.cast_add,
      Nat.cast_one]; field_simp
  · intro k hk
    have hk' : k ∉ (Finset.Icc (1 : ℤ) (N : ℤ)).image finOneEquiv := fun hmem ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hmem; obtain ⟨hz1, hzN⟩ := Finset.mem_Icc.mp hz
      refine hk (Finset.mem_image.mpr ⟨(z - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩)
      congr 1; omega
    simp [truncRecipSeq_eq_zero_of_notMem N hk']
private theorem conv_truncRecipSeq_eq_zero_of_notMem (N : ℕ) {k : Fin 1 → ℤ}
    (hk : k ∉ (Finset.Icc (2 : ℤ) (2 * (N : ℤ))).image finOneEquiv) :
    (truncRecipSeq N ⋆ᵣ₊ truncRecipSeq N) k = 0 := by
  rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub]
  refine (tsum_congr fun j ↦ ?_).trans tsum_zero
  by_cases hj : 1 ≤ j 0 ∧ j 0 ≤ (N : ℤ)
  · by_cases hkj : 1 ≤ (k - j) 0 ∧ (k - j) 0 ≤ (N : ℤ)
    · exfalso; refine hk (Finset.mem_image.mpr ⟨k 0, Finset.mem_Icc.mpr ?_,
        finOneEquiv.apply_symm_apply k⟩); simp only [Pi.sub_apply] at hkj; omega
    · simp only [truncRecipSeq, truncRecipReal, ite_eq_right_iff.mpr fun h ↦ absurd h hkj,
        Complex.ofReal_zero, zero_mul]
  · simp only [truncRecipSeq, truncRecipReal, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
      Complex.ofReal_zero, mul_zero]
private noncomputable def endpointWitnessW (N : ℕ) : SobolevSeq 1 0 (1 / 2 : ℝ) :=
  SequenceSpace.WeightedLp.ofSummableRpow (truncRecipSeq N ⋆ᵣ₊ truncRecipSeq N) (by norm_num) <|
    summable_of_ne_finset_zero (s := (Finset.Icc (2 : ℤ) (2 * (N : ℤ))).image finOneEquiv)
      fun k hk ↦ by rw [conv_truncRecipSeq_eq_zero_of_notMem N hk, norm_zero, mul_zero,
        Real.zero_rpow (by norm_num)]
private theorem lower_bound_endpointWitnessW_mode {N i : ℕ} (hiN : i < N) :
    harmonicSum (i + 1) / ((i + 2 : ℕ) : ℝ) ≤
      ‖endpointWitnessW N (finOneEquiv ((i + 2 : ℕ) : ℤ))‖ := by
  have hsum_c : Summable fun j : Fin 1 → ℤ ↦
      truncRecipSeq N (finOneEquiv ((i + 2 : ℕ) : ℤ) - j) * truncRecipSeq N j :=
    summable_of_ne_finset_zero (s := (Finset.Icc (1 : ℤ) (N : ℤ)).image finOneEquiv)
      fun j hj ↦ by simp [truncRecipSeq_eq_zero_of_notMem N hj]
  have hre : (endpointWitnessW N (finOneEquiv ((i + 2 : ℕ) : ℤ))).re =
      ∑' j : Fin 1 → ℤ, truncRecipReal N (((i + 2 : ℕ) : ℤ) - j 0) * truncRecipReal N (j 0) := by
    rw [endpointWitnessW, SequenceSpace.WeightedLp.ofSummableRpow_apply,
      DiscreteConvolution.addRingConvolution_eq_tsum_sub, ← Complex.reCLM_apply,
      ← (hsum_c.hasSum.mapL Complex.reCLM).tsum_eq]
    exact tsum_congr fun j ↦ by simp [truncRecipSeq, ← Complex.ofReal_mul, finOneEquiv]
  have hsum_r : Summable fun j : Fin 1 → ℤ ↦
      truncRecipReal N (((i + 2 : ℕ) : ℤ) - j 0) * truncRecipReal N (j 0) :=
    summable_of_ne_finset_zero (s := (Finset.Icc (1 : ℤ) (N : ℤ)).image finOneEquiv) fun j hj ↦ by
      have h0 := truncRecipSeq_eq_zero_of_notMem N hj
      simp only [truncRecipSeq, Complex.ofReal_eq_zero] at h0; simp [h0]
  refine (le_trans ?_ (hsum_r.sum_le_tsum
    ((Finset.range (i + 1)).image fun r : ℕ ↦ finOneEquiv ((r + 1 : ℕ) : ℤ))
    fun _ _ ↦ mul_nonneg (truncRecipReal_nonneg _ _) (truncRecipReal_nonneg _ _))).trans
    (hre ▸ Complex.re_le_norm _)
  rw [Finset.sum_image (fun a _ b _ hab ↦ by have := finOneEquiv.injective hab; omega),
    harmonicSum, Finset.sum_div]; refine Finset.sum_le_sum fun r hr ↦ ?_
  have hri := Finset.mem_range.mp hr
  have hr_val : truncRecipReal N ((r + 1 : ℕ) : ℤ) = 1 / ((r : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using truncRecipReal_nat (by omega) (by omega : r + 1 ≤ N)
  change (1 / ((r : ℝ) + 1)) / ((i + 2 : ℕ) : ℝ) ≤
    truncRecipReal N (((i + 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) * truncRecipReal N ((r + 1 : ℕ) : ℤ)
  rw [show ((i + 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) = ((i + 1 - r : ℕ) : ℤ) by omega, hr_val,
    truncRecipReal_nat (by omega : 1 ≤ i + 1 - r) (by omega : i + 1 - r ≤ N), div_eq_inv_mul,
    ← one_div]
  refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ?_ ?_) (by positivity)
  · have : 1 ≤ i + 1 - r := by omega
    positivity
  · exact_mod_cast (Nat.sub_le (i + 1) r).trans (Nat.le_succ (i + 1))

/-- Failure of the Kuksin–Pöschel bilinear convolution bound at the critical endpoint `p = 1 / 2`
in dimension `d = 1`, `a = 0`: no constant `c : ℝ` satisfies `‖u ⋆ u‖_{0, 1/2} ≤ c ‖u‖_{0, 1/2}²`
across `SobolevSeq 1 0 (1 / 2)`. -/
theorem sobolevSeq_endpoint_half_unbounded :
    ¬ ∃ c : ℝ, ∀ (u w : SobolevSeq 1 0 (1 / 2 : ℝ)),
      ⇑w = (⇑u ⋆ᵣ₊ ⇑u) → ‖w‖ ≤ c * ‖u‖ * ‖u‖ := by
  rintro ⟨c, hc⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop (6 * c ^ 2 + 1))
  let N := max N₀ 1
  have hHN_large : 6 * c ^ 2 + 1 ≤ harmonicSum N := hN₀ N (le_max_left N₀ 1)
  have hHN_pos : 0 < harmonicSum N := by linarith [sq_nonneg c]
  have hle_N := hc (endpointWitnessU N) (endpointWitnessW N)
    (by ext k; simp [endpointWitnessU, endpointWitnessW])
  have hw_upper : ‖endpointWitnessW N‖ ^ 2 ≤ c ^ 2 * (harmonicSum N) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hle_N 2).trans_eq
      (by rw [show (c * ‖endpointWitnessU N‖ * ‖endpointWitnessU N‖) ^ 2 =
        c ^ 2 * (‖endpointWitnessU N‖ ^ 2) ^ 2 by ring, norm_sq_endpointWitnessU N])
  have hhas := hasSum_sobolevSeq_sq (endpointWitnessW N)
  have hsum_le : ∑ i ∈ Finset.range N,
      (sobolevWeight 0 (1 / 2 : ℝ) (finOneEquiv ((i + 2 : ℕ) : ℤ)) *
        ‖endpointWitnessW N (finOneEquiv ((i + 2 : ℕ) : ℤ))‖) ^ 2 ≤ ‖endpointWitnessW N‖ ^ 2 := by
    rw [← hhas.tsum_eq, ← Finset.sum_image
      (f := fun k ↦ (sobolevWeight 0 (1 / 2 : ℝ) k * ‖endpointWitnessW N k‖) ^ 2)
      (fun a _ b _ hab ↦ by have := finOneEquiv.injective hab; omega)]
    exact hhas.summable.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hterm : ∑ i ∈ Finset.range N, (harmonicSum (i + 1)) ^ 2 / (2 * ((i : ℝ) + 1)) ≤
      ∑ i ∈ Finset.range N, (sobolevWeight 0 (1 / 2 : ℝ) (finOneEquiv ((i + 2 : ℕ) : ℤ)) *
        ‖endpointWitnessW N (finOneEquiv ((i + 2 : ℕ) : ℤ))‖) ^ 2 :=
    Finset.sum_le_sum fun i hi ↦ by
      have hmode := lower_bound_endpointWitnessW_mode (Finset.mem_range.mp hi)
      rw [sobolevWeight_finOne_nat (by omega), mul_pow, Real.sq_sqrt (by positivity)]
      have hpos2 : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) := by positivity
      have hsq := pow_le_pow_left₀ (div_nonneg (harmonicSum_nonneg _) hpos2.le) hmode 2
      refine (div_le_div_of_nonneg_left (sq_nonneg _) hpos2
        (by push_cast; linarith : ((i + 2 : ℕ) : ℝ) ≤ 2 * ((i : ℝ) + 1))).trans ?_
      rw [show (harmonicSum (i + 1)) ^ 2 / ((i + 2 : ℕ) : ℝ) =
        ((i + 2 : ℕ) : ℝ) * (harmonicSum (i + 1) / ((i + 2 : ℕ) : ℝ)) ^ 2 by field_simp]
      exact mul_le_mul_of_nonneg_left hsq hpos2.le
  have hdiv2 : ∑ i ∈ Finset.range N, (harmonicSum (i + 1)) ^ 2 / ((i : ℝ) + 1) =
      2 * ∑ i ∈ Finset.range N, (harmonicSum (i + 1)) ^ 2 / (2 * ((i : ℝ) + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : ((i : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  nlinarith [harmonicSum_cube_le N, hdiv2, hterm, hsum_le, sq_pos_of_pos hHN_pos]

end Papers.arxiv_2505_04547
