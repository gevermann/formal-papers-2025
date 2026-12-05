module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Wang, Fanhui Meng, Xiao Ma,
   "Systematic Bernoulli Generator Matrix Codes", arXiv:2504.13731 (v1),
   https://arxiv.org/abs/2504.13731. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2504_13731.BIOSChannel
public import Papers.arxiv_2504_13731.BlockDecoding
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Algebra.CharP.Two
import TauCeti.InformationTheory.Hamming
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Finite-Length Bounds and IOWEF for Systematic BGM Codes

Formalization of Section III-C and Section V of Wang, Meng, and Ma,
"Systematic Bernoulli Generator Matrix Codes" (`arXiv:2504.13731v1`), covering:

- **IOWEF (Section V-A, eqs. (39), (42))**: `matrixIOWEPCoeff`, `matrixIOWEF`,
  `matrixIOWEF_eq_double_sum`, `coeff_matrixIOWEF`, `eval_one_matrixIOWEF`,
  `eval₂_matrixIOWEF_X_zero`, `eval₂_map_matrixIOWEF_X_zero`,
  `eval₂_matrixIOWEF_X_zero_eq_weightPolynomial`.
- **BPSK geometry (Section III-C, V-C)**: `bpskBit`, `bpskMap`, `dist_bpskMap`
  ($\Vert s_1 - s_2\Vert = 2\sqrt{d}$), `inner_bpskMap_sub_zero`,
  `inner_bpskMap_sub_zero_eq_zero_iff` (disjoint Hamming supports).
- **Gaussian tails & BPSK-AWGN channel**: `gaussianQ_eq_measureReal_Ici`,
  `measureReal_gaussianReal_{Ioi,Ici,Iic,Iio}`, `map_pi_gaussianReal_support_sums`,
  `measureReal_pi_gaussianReal_support_Ici`, `bpskAwgnBIOSChannel`,
  `bpskAwgnBIOSChannel_isNondegenerate`, `bpskAwgnBIOSChannel_blockMeasure_blockDensity_eq_zero`,
  `sysGeneratorMatrix`.
- **Theorem 4 (`\label{theorem_BER_bound}`, eq. (2)) & Errata Item 2**: `theorem_BER_bound`,
  `theorem_BER_bound_sum`, and `theorem_BER_bound_index_erratum` (at $k = 1, m = 0$, the exact
  BER is $Q(1/\sigma)$, strictly below the paper's $0 \le i \le k$ sum).
- **Theorem 5 (`\label{theorem_FER_bound}`, eq. (3)) & Greedy Selector**:
  `condFrameError_isDensityMLDecoder_eq_zero`, `linearCode_FER_lower_bound`, `theorem_FER_bound`,
  `theorem_FER_bound_finAdd`, `sysRowWeight`, `greedyOrthogonalRows`, `theorem_FER_bound_greedy`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2504_13731

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-! ### 1. Input-Output Weight Enumerating Function (Section V-A, eq. (39)) -/

section IOWEF

/-- Number $A_{i,j}$ of message vectors $\bm u \in \mathbb{F}_2^k$ of Hamming weight `i` whose
parity-check vector $\bm u \mathbf{G} \in \mathbb{F}_2^m$ has Hamming weight `j`. -/
def matrixIOWEPCoeff {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) (i j : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin k → ZMod 2 ↦
    hammingNorm u = i ∧ hammingNorm (u ᵥ* G) = j).card

lemma matrixIOWEPCoeff_def {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) (i j : ℕ) :
    matrixIOWEPCoeff G i j = (Finset.univ.filter fun u : Fin k → ZMod 2 ↦
      hammingNorm u = i ∧ hammingNorm (u ᵥ* G) = j).card := rfl

/-- Input-output weight enumerating function (IOWEF) of a systematic generator matrix
`[I_k | G]` (eq. (39)), with `X 0` tracking input weight and `X 1` tracking parity weight. -/
def matrixIOWEF {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) : MvPolynomial (Fin 2) ℤ :=
  ∑ u : Fin k → ZMod 2,
    MvPolynomial.X 0 ^ hammingNorm u * MvPolynomial.X 1 ^ hammingNorm (u ᵥ* G)

lemma matrixIOWEF_def {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    matrixIOWEF G = ∑ u : Fin k → ZMod 2,
      MvPolynomial.X 0 ^ hammingNorm u * MvPolynomial.X 1 ^ hammingNorm (u ᵥ* G) := rfl

/-- Double-sum expansion of `matrixIOWEF G` (eq. (39)):
$A(X, Y) = \sum_{i=0}^{k} \sum_{j=0}^{m} A_{i,j} X^i Y^j$. -/
theorem matrixIOWEF_eq_double_sum {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    matrixIOWEF G = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (m + 1),
      MvPolynomial.C (matrixIOWEPCoeff G i j : ℤ) * MvPolynomial.X 0 ^ i *
        MvPolynomial.X 1 ^ j := by
  rw [matrixIOWEF_def, ← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin k → ZMod 2 ↦
    hammingNorm u) (t := Finset.range (k + 1)) fun u _ ↦ Finset.mem_range_succ_iff.mpr
      ((hammingNorm_le_card_fintype (x := u)).trans_eq (Fintype.card_fin k))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin k → ZMod 2 ↦ hammingNorm (u ᵥ* G))
    (t := Finset.range (m + 1)) fun u _ ↦ Finset.mem_range_succ_iff.mpr
      ((hammingNorm_le_card_fintype (x := u ᵥ* G)).trans_eq (Fintype.card_fin m))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.filter_filter, Finset.sum_congr rfl (g := fun _ ↦
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ i * MvPolynomial.X 1 ^ j) fun u hu ↦ by
    obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hu).2; rw [hi, hj],
    Finset.sum_const, nsmul_eq_mul, ← matrixIOWEPCoeff_def, map_natCast, mul_assoc]

/-- The `(i, j)`-th coefficient of `matrixIOWEF G` is `matrixIOWEPCoeff G i j`. -/
@[simp] theorem coeff_matrixIOWEF {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (d : Fin 2 →₀ ℕ) : (matrixIOWEF G).coeff d = (matrixIOWEPCoeff G (d 0) (d 1) : ℤ) := by
  rw [matrixIOWEF_def, MvPolynomial.coeff_sum]
  have hiff : ∀ u : Fin k → ZMod 2,
      Finsupp.single 0 (hammingNorm u) + Finsupp.single 1 (hammingNorm (u ᵥ* G)) = d ↔
        hammingNorm u = d 0 ∧ hammingNorm (u ᵥ* G) = d 1 := fun u ↦
    ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1⟩ ↦ by ext a; fin_cases a <;> simp [h0, h1]⟩
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, hiff, Finset.sum_boole, matrixIOWEPCoeff_def]

/-- Evaluating `matrixIOWEF G` at `(1, 1)` counts the $2^k$ codewords. -/
@[simp] theorem eval_one_matrixIOWEF {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    MvPolynomial.eval 1 (matrixIOWEF G) = (2 ^ k : ℤ) := by
  rw [matrixIOWEF_def, map_sum]
  simp only [map_mul, map_pow, MvPolynomial.eval_X, Pi.one_apply, one_pow, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma eval₂_IOWEF_aux {R : Type*} [CommRing R] {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (f : ℤ →+* R) :
    (MvPolynomial.map f (matrixIOWEF G)).eval₂ Polynomial.C ![Polynomial.X, (0 : Polynomial R)] =
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ u ᵥ* G = 0),
        (Polynomial.X : Polynomial R) ^ hammingNorm u := by
  rw [matrixIOWEF_def, map_sum, MvPolynomial.eval₂_sum]
  have hterm : ∀ u : Fin k → ZMod 2,
      ((MvPolynomial.map f) ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ hammingNorm u *
        MvPolynomial.X 1 ^ hammingNorm (u ᵥ* G))).eval₂ Polynomial.C
        ![Polynomial.X, (0 : Polynomial R)] =
      if u ᵥ* G = 0 then (Polynomial.X : Polynomial R) ^ hammingNorm u else 0 := fun u ↦ by
    simp only [map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hu : u ᵥ* G = 0
    · simp [hu]
    · simp [hu, zero_pow (hammingNorm_pos_iff.mpr hu).ne']
  simp_rw [hterm, Finset.sum_filter]

/-- Setting `Y = 0` (`X 1 ↦ 0`) in `matrixIOWEF G` yields the weight enumerator of the Bernoulli
parity-check (BPC) code $\{\bm u \in \mathbb{F}_2^k \mid \bm u \mathbf{G} = \bm 0\}$
(Section V-A, footnote to eq. (42)). -/
theorem eval₂_matrixIOWEF_X_zero {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (matrixIOWEF G).eval₂ Polynomial.C ![Polynomial.X, 0] =
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ u ᵥ* G = 0),
        (Polynomial.X : Polynomial ℤ) ^ hammingNorm u := by
  simpa only [MvPolynomial.map_id] using eval₂_IOWEF_aux G (RingHom.id ℤ)

/-- Real-coefficient specialization of `eval₂_matrixIOWEF_X_zero`. -/
theorem eval₂_map_matrixIOWEF_X_zero {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (MvPolynomial.map (Int.castRingHom ℝ) (matrixIOWEF G)).eval₂ Polynomial.C
        ![Polynomial.X, (0 : Polynomial ℝ)] =
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ u ᵥ* G = 0),
        (Polynomial.X : Polynomial ℝ) ^ hammingNorm u :=
  eval₂_IOWEF_aux G (Int.castRingHom ℝ)

/-- `eval₂_matrixIOWEF_X_zero` agrees with `Set.weightPolynomial` of the parity-check code
`(Gᵀ).checkedBy` over $\mathbb{F}_2$. -/
theorem eval₂_matrixIOWEF_X_zero_eq_weightPolynomial {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (matrixIOWEF G).eval₂ Polynomial.C ![Polynomial.X, 0] =
      Set.weightPolynomial (((Gᵀ).checkedBy : Set (Fin k → ZMod 2))) := by
  classical
  rw [eval₂_matrixIOWEF_X_zero, Set.weightPolynomial_def, Fintype.card_fin]
  have hfin : ((Gᵀ).checkedBy : Set (Fin k → ZMod 2)).Finite := Set.toFinite _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin k → ZMod 2 ↦ hammingNorm u)
    (t := Finset.range (k + 1)) fun u _ ↦ Finset.mem_range_succ_iff.mpr
      ((hammingNorm_le_card_fintype (x := u)).trans_eq (Fintype.card_fin k))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hflt : Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ u ᵥ* G = 0) = hfin.toFinset := by
    ext u; simp [Matrix.mem_checkedBy_iff, Matrix.mulVec_transpose]
  rw [hflt, Finset.sum_congr rfl (g := fun _ ↦ (Polynomial.X : Polynomial ℤ) ^ w) fun u hu ↦ by
    rw [(Finset.mem_filter.mp hu).2], Finset.sum_const, nsmul_eq_mul,
    ← Set.weightDistribution_eq_card_filter hfin w, ← Polynomial.C_eq_natCast,
    Polynomial.C_mul_X_pow_eq_monomial]

end IOWEF

/-! ### 2. BPSK Modulation and Euclidean Geometry (Section III-C, V-C) -/

section BPSKGeometry

/-- Binary phase shift keying (BPSK) scalar map $s_t = 1 - 2c_t$ sending $0 \mapsto 1$ and
$1 \mapsto -1$. -/
def bpskBit (c : ZMod 2) : ℝ := if c = 0 then 1 else -1

lemma bpskBit_def (c : ZMod 2) : bpskBit c = if c = 0 then 1 else -1 := rfl
@[simp] theorem bpskBit_zero : bpskBit 0 = 1 := rfl
@[simp] theorem bpskBit_one : bpskBit 1 = -1 := by simp [bpskBit]

theorem bpskBit_eq_one_sub_two_val (c : ZMod 2) : bpskBit c = 1 - 2 * (c.val : ℝ) := by
  rcases zmod2_cases c with rfl | rfl <;> [norm_num; (rw [bpskBit_one, ZMod.val_one]; norm_num)]

@[simp] theorem bpskBit_sq (c : ZMod 2) : bpskBit c ^ 2 = 1 := by
  rcases zmod2_cases c with rfl | rfl <;> norm_num

@[simp] theorem bpskBit_add_one (c : ZMod 2) : bpskBit (c + 1) = -bpskBit c := by
  rcases zmod2_cases c with rfl | rfl <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]

theorem bpskBit_add (c₁ c₂ : ZMod 2) : bpskBit (c₁ + c₂) = bpskBit c₁ * bpskBit c₂ := by
  rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

theorem bpskBit_injective : Function.Injective bpskBit := fun c₁ c₂ h ↦ by
  rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl <;>
    simp at h ⊢ <;> norm_num at h

/-- Vector BPSK modulation mapping `c : ι → ZMod 2` into `EuclideanSpace ℝ ι`. -/
def bpskMap {ι : Type*} (c : ι → ZMod 2) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ bpskBit (c i))

@[simp] theorem bpskMap_apply {ι : Type*} (c : ι → ZMod 2) (i : ι) :
    bpskMap c i = bpskBit (c i) := rfl

theorem bpskMap_injective {ι : Type*} : Function.Injective (bpskMap (ι := ι)) := fun _ _ h ↦
  funext fun i ↦ bpskBit_injective (congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) h)

/-- Squared Euclidean distance identity $\Vert \phi(c_1) - \phi(c_2) \Vert^2 = 4 d_H(c_1, c_2)$. -/
theorem norm_bpskMap_sub_sq {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 2) :
    ‖bpskMap c₁ - bpskMap c₂‖ ^ 2 = 4 * (hammingDist c₁ c₂ : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [show ∀ i : ι, ‖(bpskMap c₁ - bpskMap c₂) i‖ ^ 2 =
      if c₁ i ≠ c₂ i then (4 : ℝ) else 0 from fun i ↦ by
    change |bpskBit (c₁ i) - bpskBit (c₂ i)| ^ 2 = _; rw [sq_abs]
    rcases zmod2_cases (c₁ i) with h1 | h1 <;> rcases zmod2_cases (c₂ i) with h2 | h2 <;>
      simp [h1, h2] <;> norm_num]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm _ (4 : ℝ), hammingDist]

/-- Exact BPSK Euclidean distance formula (Section III-C, line 289):
$\Vert \phi(\bm c_1) - \phi(\bm c_2)\Vert = 2\sqrt{d_H(\bm c_1, \bm c_2)}$. -/
theorem dist_bpskMap {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 2) :
    dist (bpskMap c₁) (bpskMap c₂) = 2 * Real.sqrt (hammingDist c₁ c₂) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_bpskMap_sub_sq,
    Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Inner product of shifted BPSK vectors $\overrightarrow{\bm s_0 \bm s_1}$ and
$\overrightarrow{\bm s_0 \bm s_2}$ equals $4 \cdot |\{t \mid c_1(t) \ne 0 \land c_2(t) \ne 0\}|$.
-/
theorem inner_bpskMap_sub_zero {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 2) :
    ⟪bpskMap c₁ - bpskMap 0, bpskMap c₂ - bpskMap 0⟫ =
      4 * ((Finset.univ.filter fun t ↦ c₁ t ≠ 0 ∧ c₂ t ≠ 0).card : ℝ) := by
  rw [PiLp.inner_apply]
  simp_rw [show ∀ t : ι, inner ℝ ((bpskMap c₁ - bpskMap 0).ofLp t)
      ((bpskMap c₂ - bpskMap 0).ofLp t) = if c₁ t ≠ 0 ∧ c₂ t ≠ 0 then (4 : ℝ) else 0 from fun t ↦ by
    change (bpskBit (c₂ t) - bpskBit 0) * (bpskBit (c₁ t) - bpskBit 0) = _; simp only [bpskBit_zero]
    rcases zmod2_cases (c₁ t) with h1 | h1 <;> rcases zmod2_cases (c₂ t) with h2 | h2 <;>
      simp [h1, h2]; norm_num]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm _ (4 : ℝ)]

/-- BPSK displacement vectors $\overrightarrow{\bm s_0 \bm s_1}$ and
$\overrightarrow{\bm s_0 \bm s_2}$ are orthogonal if and only if $\bm c_1$ and $\bm c_2$ have
disjoint Hamming supports (Section V-C, line 779). -/
theorem inner_bpskMap_sub_zero_eq_zero_iff {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 2) :
    ⟪bpskMap c₁ - bpskMap 0, bpskMap c₂ - bpskMap 0⟫ = 0 ↔
      Disjoint (Function.support c₁) (Function.support c₂) := by
  rw [inner_bpskMap_sub_zero, mul_eq_zero, or_iff_right (by norm_num), Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, Set.disjoint_left]
  simp [Function.mem_support]

/-- Decidable relation testing disjoint Hamming supports of binary vectors. -/
scoped instance instDecidableRelBpskOrthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] :
    DecidableRel (fun c₁ c₂ : ι → ZMod 2 ↦
      Disjoint (Function.support c₁) (Function.support c₂)) :=
  fun c₁ c₂ ↦ decidable_of_iff ((Finset.univ.filter fun t ↦ c₁ t ≠ 0 ∧ c₂ t ≠ 0) = ∅) (by
    change _ ↔ Disjoint (Function.support c₁) (Function.support c₂)
    rw [Finset.filter_eq_empty_iff, Set.disjoint_left]; simp [Function.mem_support])

end BPSKGeometry

/-! ### 3. Gaussian Tail Scaling and Disjoint-Support Projections -/

section GaussianTailHelpers

private lemma nnreal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 :=
  fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))

private lemma measureReal_Ici_eq_Ioi {μ : Measure ℝ} [NullSingletonClass μ] (x : ℝ) :
    μ.real (Set.Ici x) = μ.real (Set.Ioi x) := by
  have h1 : μ (Set.Ici x) ≤ μ (Set.Ioi x) := (measure_mono (s := Set.Ici x)
    (t := Set.Ioi x ∪ {x}) fun _ (hy : x ≤ _) ↦ hy.lt_or_eq.imp id Eq.symm).trans
    ((measure_union_le (Set.Ioi x) {x}).trans_eq (by rw [measure_singleton, add_zero]))
  simp only [measureReal_def, le_antisymm h1 (measure_mono Set.Ioi_subset_Ici_self)]

private lemma measureReal_Iic_eq_Iio {μ : Measure ℝ} [NullSingletonClass μ] (x : ℝ) :
    μ.real (Set.Iic x) = μ.real (Set.Iio x) := by
  have h1 : μ (Set.Iic x) ≤ μ (Set.Iio x) := (measure_mono (s := Set.Iic x)
    (t := Set.Iio x ∪ {x}) fun _ (hy : _ ≤ x) ↦ hy.lt_or_eq).trans
    ((measure_union_le (Set.Iio x) {x}).trans_eq (by rw [measure_singleton, add_zero]))
  simp only [measureReal_def, le_antisymm h1 (measure_mono Set.Iio_subset_Iic_self)]

/-- `ProbabilityTheory.gaussianQ x` equals `(gaussianReal 0 1).real (Set.Ici x)`. -/
theorem gaussianQ_eq_measureReal_Ici (x : ℝ) :
    ProbabilityTheory.gaussianQ x = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici x) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [gaussianQ_eq_measureReal_Ioi, measureReal_Ici_eq_Ioi]

/-- Upper open tail of $\mathcal{N}(m, \sigma^2)$ in terms of `ProbabilityTheory.gaussianQ`. -/
theorem measureReal_gaussianReal_Ioi (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (ProbabilityTheory.gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ioi a) =
      ProbabilityTheory.gaussianQ ((a - m) / σ) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m (nnreal_sq_ne_zero hσ) a,
    gaussianQ_eq_cdf_neg]
  simp only [NNReal.coe_mk, Real.sqrt_sq hσ.le]; rw [show (m - a) / σ = -((a - m) / σ) by ring]

/-- Upper closed tail of $\mathcal{N}(m, \sigma^2)$ in terms of `ProbabilityTheory.gaussianQ`. -/
theorem measureReal_gaussianReal_Ici (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (ProbabilityTheory.gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ici a) =
      ProbabilityTheory.gaussianQ ((a - m) / σ) := by
  have : NullSingletonClass (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    nullSingletonClass_gaussianReal (nnreal_sq_ne_zero hσ)
  rw [measureReal_Ici_eq_Ioi, measureReal_gaussianReal_Ioi m hσ a]

/-- Lower closed tail of $\mathcal{N}(m, \sigma^2)$ in terms of `ProbabilityTheory.gaussianQ`. -/
theorem measureReal_gaussianReal_Iic (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (ProbabilityTheory.gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Iic a) =
      ProbabilityTheory.gaussianQ ((m - a) / σ) := by
  rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m (nnreal_sq_ne_zero hσ),
    ← neg_sub m a, neg_div, gaussianQ_eq_cdf_neg]; simp [Real.sqrt_sq hσ.le]

/-- Lower open tail of $\mathcal{N}(m, \sigma^2)$ in terms of `ProbabilityTheory.gaussianQ`. -/
theorem measureReal_gaussianReal_Iio (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (ProbabilityTheory.gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Iio a) =
      ProbabilityTheory.gaussianQ ((m - a) / σ) := by
  have : NullSingletonClass (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    nullSingletonClass_gaussianReal (nnreal_sq_ne_zero hσ)
  rw [← measureReal_Iic_eq_Iio, measureReal_gaussianReal_Iic m hσ a]

private lemma gaussianQ_hammingNorm_div {ι : Type*} [Fintype ι] {r : ι → ZMod 2}
    (hr : r ≠ 0) (σ : ℝ) :
    (hammingNorm r : ℝ) / (Real.sqrt (hammingNorm r) * σ) = Real.sqrt (hammingNorm r) / σ := by
  have hs : Real.sqrt (hammingNorm r) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hammingNorm_pos_iff.mpr hr))).ne'
  conv_lhs => arg 1; rw [← Real.mul_self_sqrt (Nat.cast_nonneg (hammingNorm r))]
  rw [mul_div_mul_left _ _ hs]

private lemma gaussianReal_hammingNorm_Iio {ι : Type*} [Fintype ι] {r : ι → ZMod 2}
    (hr : r ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    (gaussianReal 0 (NNReal.mk ((hammingNorm r : ℝ) * σ ^ 2) (by positivity))).real
        (Set.Iio (-(hammingNorm r : ℝ))) =
      gaussianQ (Real.sqrt (hammingNorm r) / σ) := by
  let τ : ℝ := Real.sqrt (hammingNorm r) * σ
  have hτ : 0 < τ := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hammingNorm_pos_iff.mpr hr))) hσ
  rw [show NNReal.mk ((hammingNorm r : ℝ) * σ ^ 2) (by positivity) =
      NNReal.mk (τ ^ 2) (sq_nonneg τ) by ext; simp [τ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)],
    measureReal_gaussianReal_Iio 0 hτ, zero_sub, neg_neg, gaussianQ_hammingNorm_div hr σ]

private lemma sum_ite_one_add {ι : Type*} [Fintype ι] (c : ι → ZMod 2) (z : ι → ℝ) :
    (∑ t : ι, if c t = 0 then (0 : ℝ) else 1 + z t) =
      (hammingNorm c : ℝ) + ∑ t : ι, if c t = 0 then 0 else z t := by
  simp_rw [show ∀ t : ι, (if c t = 0 then (0 : ℝ) else 1 + z t) =
      (if c t = 0 then 0 else 1) + (if c t = 0 then 0 else z t) from
    fun t ↦ by by_cases ht : c t = 0 <;> simp [ht], Finset.sum_add_distrib, hammingNorm,
    Finset.card_filter, Nat.cast_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun t _ ↦ by by_cases ht : c t = 0 <;> simp [ht])

private lemma map_toLp_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) :
    (Measure.pi (fun _ : ι ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))).map
        (WithLp.toLp 2) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) ((σ ^ 2) • (1 : Matrix ι ι ℝ)) := by
  have hscale : (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map (fun z i ↦ σ * z i) =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]; congr 1; funext i
    simpa using TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 σ
  have hpi := TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ ι)
  simp only [PiLp.zero_apply] at hpi
  rw [← hscale, Measure.map_map (by fun_prop) (by fun_prop),
    show ((WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ∘ fun z i ↦ σ * z i) =
      (fun x : EuclideanSpace ℝ ι ↦ (0 : EuclideanSpace ℝ ι) + σ • x) ∘ WithLp.toLp 2 from
      funext fun z ↦ by ext i; simp,
    ← Measure.map_map (by fun_prop) (by fun_prop), ← hpi,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0 σ]; simp

private lemma multivariateGaussian_diagonal_eq_map_pi {L : ℕ} (d : Fin L → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin L)) (Matrix.diagonal d) =
      (Measure.pi (fun i : Fin L ↦ gaussianReal 0 (d i).toNNReal)).map (WithLp.toLp 2) := by
  let D : Matrix (Fin L) (Fin L) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (d i))
  have hcov : D * (1 : Matrix (Fin L) (Fin L) ℝ) * Dᵀ = Matrix.diagonal d := by
    ext i j; simp only [D, Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j <;> [(subst hij; simp [Real.mul_self_sqrt (hd i)]); simp [hij]]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin L)) Matrix.PosSemidef.one D 0
  have hpi := TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin L))
  simp only [map_zero, add_zero, hcov] at hmap; simp only [PiLp.zero_apply] at hpi
  have hscale : (Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)).map
      (fun z i ↦ Real.sqrt (d i) * z i) =
      Measure.pi (fun i : Fin L ↦ gaussianReal 0 (d i).toNNReal) := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]; congr 1; funext i
    have hg := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 (Real.sqrt (d i))
    simp only [zero_add, mul_zero, mul_one, Real.sq_sqrt (hd i)] at hg
    convert hg using 2; ext; simp [hd i]
  rw [← hmap, hpi, Measure.map_map (by fun_prop) (by fun_prop), ← hscale,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext z; ext i; simp [D, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

/-- Disjoint-support sums of i.i.d. $\mathcal{N}(0, \sigma^2)$ random variables have the joint
product Gaussian distribution $\prod_i \mathcal{N}(0, \omega_i \sigma^2)$. -/
theorem map_pi_gaussianReal_support_sums {ι : Type*} [Fintype ι] {L : ℕ}
    (c : Fin L → (ι → ZMod 2))
    (hdisj : ∀ i j : Fin L, i ≠ j → Disjoint (Function.support (c i)) (Function.support (c j)))
    (σ : ℝ) :
    (Measure.pi (fun _ : ι ↦
        ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))).map
        (fun (z : ι → ℝ) (i : Fin L) ↦ ∑ t : ι, if c i t = 0 then 0 else z t) =
      Measure.pi (fun i : Fin L ↦ ProbabilityTheory.gaussianReal 0
        (NNReal.mk ((hammingNorm (c i) : ℝ) * σ ^ 2) (by positivity))) := by
  classical
  let A : Matrix (Fin L) ι ℝ := fun i t ↦ if c i t = 0 then 0 else 1
  let d : Fin L → ℝ := fun i ↦ (hammingNorm (c i) : ℝ) * σ ^ 2
  have hd : ∀ i, 0 ≤ d i := fun i ↦ by positivity
  have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hcov : A * ((σ ^ 2) • (1 : Matrix ι ι ℝ)) * Aᵀ = Matrix.diagonal d := by
    ext i j; simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    rw [show (∑ x : ι, σ ^ 2 * A i x * A j x) = σ ^ 2 * ∑ x : ι, A i x * A j x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring]
    by_cases hij : i = j
    · subst hij; have hsum : (∑ x : ι, A i x * A i x) = hammingNorm (c i) := by
        simp only [hammingNorm, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : c i x = 0 <;> simp [A, hx]
      simp [d, hsum, mul_comm]
    · have h0 : ∑ x : ι, A i x * A j x = 0 := Finset.sum_eq_zero fun t _ ↦ by
        by_cases hci : c i t = 0
        · simp [A, hci]
        · have hcj : c j t = 0 :=
            not_not.mp fun hne ↦ Set.disjoint_left.mp (hdisj i j hij) hci hne
          simp [A, hcj]
      simp [hij, h0]
  have hmap_euc := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hS A 0
  have hlin : (fun (z : ι → ℝ) (i : Fin L) ↦ ∑ t : ι, if c i t = 0 then 0 else z t) =
      WithLp.ofLp ∘ A.toEuclideanLin ∘ WithLp.toLp 2 := funext fun z ↦ funext fun i ↦ by
    have hmul : (A.toEuclideanLin (WithLp.toLp 2 z)).ofLp = A.mulVec z := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A _
    simp [Function.comp_apply, hmul, A, Matrix.mulVec, dotProduct]
  simp only [map_zero, add_zero, hcov] at hmap_euc
  rw [hlin, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), map_toLp_pi_gaussianReal, hmap_euc,
    multivariateGaussian_diagonal_eq_map_pi d hd, Measure.map_map (by fun_prop) (by fun_prop),
    show (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin L → ℝ) → Fin L → ℝ) = id from rfl, Measure.map_id]
  congr 1; funext i; congr 1; ext; simp [d, hd i]

/-- Joint Gaussian survival probability on `Fin L` pairwise-disjoint nonzero supports. -/
theorem measureReal_pi_gaussianReal_support_Ici {ι : Type*} [Fintype ι] {L : ℕ}
    (c : Fin L → (ι → ZMod 2)) (hc_ne : ∀ i, c i ≠ 0)
    (hdisj : ∀ i j : Fin L, i ≠ j → Disjoint (Function.support (c i)) (Function.support (c j)))
    {σ : ℝ} (hσ : 0 < σ) :
    (Measure.pi (fun _ : ι ↦
        ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))).real
        {z : ι → ℝ | ∀ i : Fin L, -(hammingNorm (c i) : ℝ) ≤
          ∑ t : ι, if c i t = 0 then 0 else z t} =
      ∏ i : Fin L, (1 - ProbabilityTheory.gaussianQ (Real.sqrt (hammingNorm (c i)) / σ)) := by
  let f : (ι → ℝ) → (Fin L → ℝ) := fun z i ↦ ∑ t : ι, if c i t = 0 then 0 else z t
  have hf_meas : Measurable f := measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum
    Finset.univ fun t _ ↦ by by_cases hct : c i t = 0 <;> simp [hct, measurable_pi_apply t]
  rw [show {z : ι → ℝ | ∀ i : Fin L, -(hammingNorm (c i) : ℝ) ≤ f z i} =
      f ⁻¹' Set.pi Set.univ (fun i : Fin L ↦ Set.Ici (-(hammingNorm (c i) : ℝ))) from
      Set.ext fun z ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ici, f],
    ← map_measureReal_apply hf_meas (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici),
    map_pi_gaussianReal_support_sums c hdisj σ, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let τ : ℝ := Real.sqrt (hammingNorm (c i)) * σ
  have hτ : 0 < τ :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hammingNorm_pos_iff.mpr (hc_ne i)))) hσ
  rw [← measureReal_def, show NNReal.mk ((hammingNorm (c i) : ℝ) * σ ^ 2) (by positivity) =
      NNReal.mk (τ ^ 2) (sq_nonneg τ) by ext; simp [τ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)],
    measureReal_gaussianReal_Ici 0 hτ, sub_zero, neg_div,
    gaussianQ_hammingNorm_div (hc_ne i) σ, gaussianQ_neg]

end GaussianTailHelpers

/-! ### 4. BPSK-AWGN BIOS Channel and Voronoi Hyperplanes -/

section BpskAwgnChannel

/-- BPSK-AWGN channel with noise standard deviation $\sigma > 0$ ($\sigma^2$ noise variance) as a
continuous `BIOSChannel ℝ` with Lebesgue reference measure and involution $\pi(y) = -y$. -/
def bpskAwgnBIOSChannel (σ : ℝ) (hσ : 0 < σ) : BIOSChannel ℝ where
  baseMeasure := volume
  sigmaFinite_baseMeasure := inferInstance
  condDensity x y := gaussianPDFReal (bpskBit x) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) y
  measurable_condDensity x := measurable_gaussianPDFReal _ _
  condDensity_nonneg x y := gaussianPDFReal_nonneg _ _ _
  integral_condDensity_eq_one x := integral_gaussianPDFReal_eq_one (bpskBit x)
    (fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h)))
  symmMap := Neg.neg
  measurable_symmMap := measurable_neg
  involutive_symmMap := neg_neg
  measurePreserving_symmMap := Measure.measurePreserving_neg volume
  condDensity_one y := by rw [TauCeti.Probability.gaussianPDFReal_neg, bpskBit_one, bpskBit_zero]

@[simp] theorem bpskAwgnBIOSChannel_baseMeasure (σ : ℝ) (hσ : 0 < σ) :
    (bpskAwgnBIOSChannel σ hσ).baseMeasure = MeasureTheory.volume := rfl

@[simp] theorem bpskAwgnBIOSChannel_condDensity (σ : ℝ) (hσ : 0 < σ) (x : ZMod 2) (y : ℝ) :
    (bpskAwgnBIOSChannel σ hσ).condDensity x y =
      ProbabilityTheory.gaussianPDFReal (bpskBit x) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) y := rfl

@[simp] theorem bpskAwgnBIOSChannel_symmMap (σ : ℝ) (hσ : 0 < σ) (y : ℝ) :
    (bpskAwgnBIOSChannel σ hσ).symmMap y = -y := rfl

/-- `bpskAwgnBIOSChannel σ hσ` is nondegenerate for every $\sigma > 0$. -/
theorem bpskAwgnBIOSChannel_isNondegenerate (σ : ℝ) (hσ : 0 < σ) :
    (bpskAwgnBIOSChannel σ hσ).IsNondegenerate := by
  rw [BIOSChannel.isNondegenerate_iff, bpskAwgnBIOSChannel_baseMeasure]
  have hsub : Set.Ioi (0 : ℝ) ⊆ {y | (bpskAwgnBIOSChannel σ hσ).condDensity 0 y ≠
      (bpskAwgnBIOSChannel σ hσ).condDensity 1 y} := fun y hy heq ↦ by
    simp only [bpskAwgnBIOSChannel_condDensity, bpskBit_zero, bpskBit_one, gaussianPDFReal] at heq
    have hc : (Real.sqrt (2 * Real.pi * (σ ^ 2 : ℝ)))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq := (div_left_inj₀ (by positivity : (2 * σ ^ 2 : ℝ) ≠ 0)).mp
      (Real.exp_injective (mul_left_cancel₀ hc heq))
    exact (Set.mem_Ioi.mp hy).ne' (by linarith)
  exact fun hzero ↦ ENNReal.top_ne_zero (Real.volume_Ioi ▸ measure_mono_null hsub hzero)

theorem bpskAwgnBIOSChannel_blockMeasure {ι : Type*} [Fintype ι] (σ : ℝ) (hσ : 0 < σ) :
    (bpskAwgnBIOSChannel σ hσ).blockMeasure ι = MeasureTheory.volume := by
  rw [BIOSChannel.blockMeasure_def, bpskAwgnBIOSChannel_baseMeasure, volume_pi]

/-- Exact Gaussian density formula for `bpskAwgnBIOSChannel`:
$P_{\bm Y|\bm C}(\bm y \mid \bm c) =
(2\pi\sigma^2)^{-|\iota|/2} \exp(-\Vert \bm y - \phi(\bm c)\Vert^2 / (2\sigma^2))$. -/
theorem bpskAwgnBIOSChannel_blockDensity_eq {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) (c : ι → ZMod 2) (y : ι → ℝ) :
    (bpskAwgnBIOSChannel σ hσ).blockDensity c y =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ Fintype.card ι *
        Real.exp (-dist (WithLp.toLp 2 y) (bpskMap c) ^ 2 / (2 * σ ^ 2)) := by
  rw [BIOSChannel.blockDensity_def]
  simp only [bpskAwgnBIOSChannel_condDensity, gaussianPDFReal, NNReal.coe_mk,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 2; rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib]
  congr 2; exact Finset.sum_congr rfl fun t _ ↦ by
    change (y t - bpskBit (c t)) ^ 2 = ‖(WithLp.toLp 2 y - bpskMap c : EuclideanSpace ℝ ι) t‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]; rfl

/-- Nearest-neighbor equivalence for BPSK-AWGN block densities:
$P(\bm y \mid \bm c_1) \le P(\bm y \mid \bm c_2) \iff
\Vert \bm y - \phi(\bm c_2)\Vert \le \Vert \bm y - \phi(\bm c_1)\Vert$. -/
theorem bpskAwgnBIOSChannel_blockDensity_le_iff {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) (c₁ c₂ : ι → ZMod 2) (y : ι → ℝ) :
    (bpskAwgnBIOSChannel σ hσ).blockDensity c₁ y ≤
        (bpskAwgnBIOSChannel σ hσ).blockDensity c₂ y ↔
      dist (WithLp.toLp 2 y) (bpskMap c₂) ≤ dist (WithLp.toLp 2 y) (bpskMap c₁) := by
  rw [bpskAwgnBIOSChannel_blockDensity_eq, bpskAwgnBIOSChannel_blockDensity_eq,
    mul_le_mul_iff_right₀ (by positivity), Real.exp_le_exp,
    div_le_div_iff_of_pos_right (by positivity : 0 < 2 * σ ^ 2), neg_le_neg_iff,
    sq_le_sq₀ dist_nonneg dist_nonneg]

/-- Strict likelihood ordering in BPSK-AWGN equals strict nearest-neighbor Euclidean distance. -/
theorem bpskAwgnBIOSChannel_blockDensity_lt_iff {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) (c₁ c₂ : ι → ZMod 2) (y : ι → ℝ) :
    (bpskAwgnBIOSChannel σ hσ).blockDensity c₁ y <
        (bpskAwgnBIOSChannel σ hσ).blockDensity c₂ y ↔
      dist (WithLp.toLp 2 y) (bpskMap c₂) < dist (WithLp.toLp 2 y) (bpskMap c₁) := by
  rw [← not_le, ← not_le, bpskAwgnBIOSChannel_blockDensity_le_iff]

/-- Likelihood ties `blockDensity c₁ y = blockDensity c₂ y` define a hyperplane equation. -/
theorem bpskAwgnBIOSChannel_blockDensity_eq_iff_sum {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) (c₁ c₂ : ι → ZMod 2) (y : ι → ℝ) :
    (bpskAwgnBIOSChannel σ hσ).blockDensity c₁ y =
        (bpskAwgnBIOSChannel σ hσ).blockDensity c₂ y ↔
      ∑ t : ι, (bpskBit (c₂ t) - bpskBit (c₁ t)) * y t = 0 := by
  rw [le_antisymm_iff, bpskAwgnBIOSChannel_blockDensity_le_iff,
    bpskAwgnBIOSChannel_blockDensity_le_iff, ← le_antisymm_iff, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
    dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [show ∀ t : ι, (‖(WithLp.toLp 2 y - bpskMap c₂ : EuclideanSpace ℝ ι) t‖ ^ 2 -
      ‖(WithLp.toLp 2 y - bpskMap c₁ : EuclideanSpace ℝ ι) t‖ ^ 2) =
      -2 * ((bpskBit (c₂ t) - bpskBit (c₁ t)) * y t) from fun t ↦ by
    change |y t - bpskBit (c₂ t)| ^ 2 - |y t - bpskBit (c₁ t)| ^ 2 = _
    rw [sq_abs, sq_abs, sub_sq, sub_sq, bpskBit_sq (c₁ t), bpskBit_sq (c₂ t)]; ring,
    ← Finset.mul_sum]; simp

/-- Voronoi half-space characterization around $\bm s_0 = \phi(\bm 0)$:
$P(\bm y \mid \bm c) \le P(\bm y \mid \bm 0) \iff \sum_{t : c_t \neq 0} y_t \ge 0$. -/
theorem bpskAwgnBIOSChannel_blockDensity_le_zero_iff {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) (c : ι → ZMod 2) (y : ι → ℝ) :
    (bpskAwgnBIOSChannel σ hσ).blockDensity c y ≤
        (bpskAwgnBIOSChannel σ hσ).blockDensity 0 y ↔
      0 ≤ ∑ t : ι, if c t = 0 then 0 else y t := by
  rw [bpskAwgnBIOSChannel_blockDensity_le_iff, ← sq_le_sq₀ dist_nonneg dist_nonneg,
    dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← sub_nonneg, ← Finset.sum_sub_distrib]
  simp_rw [show ∀ t : ι, (‖(WithLp.toLp 2 y - bpskMap c : EuclideanSpace ℝ ι) t‖ ^ 2 -
      ‖(WithLp.toLp 2 y - bpskMap 0 : EuclideanSpace ℝ ι) t‖ ^ 2) =
      4 * (if c t = 0 then 0 else y t) from fun t ↦ by
    change |y t - bpskBit (c t)| ^ 2 - |y t - 1| ^ 2 = _; rw [sq_abs, sq_abs]
    rcases zmod2_cases (c t) with h | h <;> [simp [h]; (simp [h]; ring)],
    ← Finset.mul_sum]; exact mul_nonneg_iff_of_pos_left (by norm_num)

/-- Strict opposite Voronoi half-space around $\bm s_0$:
$P(\bm y \mid \bm 0) < P(\bm y \mid \bm c) \iff \sum_{t : c_t \neq 0} y_t < 0$. -/
theorem bpskAwgnBIOSChannel_blockDensity_zero_lt_iff {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) (c : ι → ZMod 2) (y : ι → ℝ) :
    (bpskAwgnBIOSChannel σ hσ).blockDensity 0 y <
        (bpskAwgnBIOSChannel σ hσ).blockDensity c y ↔
      (∑ t : ι, if c t = 0 then 0 else y t) < 0 := by
  rw [← not_le, ← not_le, bpskAwgnBIOSChannel_blockDensity_le_zero_iff]

/-- **Measure-zero hyperplane tie lemma**: for distinct binary words `c₁ ≠ c₂`, the likelihood-tie
hyperplane $\{ \bm y \mid P(\bm y \mid \bm c_1) = P(\bm y \mid \bm c_2) \}$ has measure zero. -/
theorem bpskAwgnBIOSChannel_blockMeasure_blockDensity_eq_zero {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) {c₁ c₂ : ι → ZMod 2} (hne : c₁ ≠ c₂) :
    (bpskAwgnBIOSChannel σ hσ).blockMeasure ι
      {y : ι → ℝ | (bpskAwgnBIOSChannel σ hσ).blockDensity c₁ y =
        (bpskAwgnBIOSChannel σ hσ).blockDensity c₂ y} = 0 := by
  classical
  rw [bpskAwgnBIOSChannel_blockMeasure]
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ t : ι, (bpskBit (c₂ t) - bpskBit (c₁ t)) * y t
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by ring }
  have hproper : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
    obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hne
    have hmem : Pi.single t₀ (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    simp only [LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmem
    exact ht₀ (bpskBit_injective (sub_eq_zero.mp hmem).symm)
  rw [show {y : ι → ℝ | (bpskAwgnBIOSChannel σ hσ).blockDensity c₁ y =
        (bpskAwgnBIOSChannel σ hσ).blockDensity c₂ y} = (LinearMap.ker L : Set (ι → ℝ)) from
      Set.ext fun y ↦ by simp [L, bpskAwgnBIOSChannel_blockDensity_eq_iff_sum]]
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hproper

private lemma withDensity_bpskAwgn_blockDensity_zero {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) :
    ((bpskAwgnBIOSChannel σ hσ).blockMeasure ι).withDensity
        (fun y ↦ ENNReal.ofReal ((bpskAwgnBIOSChannel σ hσ).blockDensity 0 y)) =
      Measure.pi (fun _ : ι ↦ gaussianReal 1 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ); have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  change _ = Measure.pi fun _ : ι ↦ gaussianReal 1 v
  have h1 : (Measure.pi fun _ : ι ↦ gaussianReal 1 v) = Measure.pi fun _ : ι ↦
      (volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal 1 v y)) := by
    congr 1; funext _; rw [gaussianReal_of_var_ne_zero 1 hv, gaussianPDF_def]
  rw [h1, TauCeti.pi_withDensity (fun _ : ι ↦ (volume : Measure ℝ))
      (fun _ ↦ (measurable_gaussianPDFReal _ _).ennreal_ofReal),
    BIOSChannel.blockMeasure_def, bpskAwgnBIOSChannel_baseMeasure]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [BIOSChannel.blockDensity_def, bpskAwgnBIOSChannel_condDensity, Pi.zero_apply,
    bpskBit_zero]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _

private lemma integral_indicator_bpskAwgn_blockDensity_zero_shift {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    ∫ y, S.indicator ((bpskAwgnBIOSChannel σ hσ).blockDensity 0) y
        ∂(bpskAwgnBIOSChannel σ hσ).blockMeasure ι =
      (Measure.pi (fun _ : ι ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))).real
        {z : ι → ℝ | (fun t ↦ 1 + z t) ∈ S} := by
  let C := bpskAwgnBIOSChannel σ hσ; let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  change _ = (Measure.pi fun _ : ι ↦ gaussianReal 0 v).real _
  have hnn : ∀ y, 0 ≤ S.indicator (C.blockDensity 0) y := fun y ↦
    Set.indicator_nonneg (fun _ _ ↦ C.blockDensity_nonneg 0 y) y
  rw [← ENNReal.toReal_ofReal (integral_nonneg hnn), ofReal_integral_eq_lintegral_ofReal
    ((C.integrable_blockDensity 0).indicator hS) (ae_of_all _ hnn)]
  have hlin : (∫⁻ y, ENNReal.ofReal (S.indicator (C.blockDensity 0) y) ∂C.blockMeasure ι) =
      ((C.blockMeasure ι).withDensity (fun y ↦ ENNReal.ofReal (C.blockDensity 0 y))) S := by
    rw [withDensity_apply _ hS, ← lintegral_indicator hS]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ S <;> simp [hy]
  have hshift : (Measure.pi fun _ : ι ↦ gaussianReal 0 v).map (fun z t ↦ 1 + z t) =
      Measure.pi fun _ : ι ↦ gaussianReal 1 v := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]; congr 1; funext _
    simpa using TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 v 1 1
  rw [hlin, withDensity_bpskAwgn_blockDensity_zero σ hσ, ← measureReal_def]
  change (Measure.pi fun _ : ι ↦ gaussianReal 1 v).real S = _
  rw [← hshift, map_measureReal_apply (measurable_pi_iff.mpr fun t ↦ by fun_prop) hS]; rfl

/-- Systematic generator matrix `[I_k | G]` reindexed to `Fin k → Fin (k + m) → ZMod 2`. -/
def sysGeneratorMatrix {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    Matrix (Fin k) (Fin (k + m)) (ZMod 2) :=
  (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).submatrix id finSumFinEquiv.symm

@[simp] theorem vecMul_sysGeneratorMatrix {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (u : Fin k → ZMod 2) : u ᵥ* sysGeneratorMatrix G = Fin.append u (u ᵥ* G) := by
  ext t; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective t
  rw [sysGeneratorMatrix, ← Equiv.coe_refl (α := Fin k), Matrix.submatrix_vecMul_equiv]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_id, Matrix.vecMul_fromCols]; cases s <;> simp

@[simp] theorem hammingNorm_row_sysGeneratorMatrix {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (i : Fin k) :
    hammingNorm ((sysGeneratorMatrix G).row i) =
      hammingNorm ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row i) :=
  Equiv.hammingNorm_comp _ _

theorem injective_vecMul_fromCols_one {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    Function.Injective (fun u : Fin k → ZMod 2 ↦
      u ᵥ* Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G) := fun _ _ h ↦
  funext fun i ↦ by simpa [Matrix.vecMul_fromCols] using congrFun h (.inl i)

theorem injective_vecMul_sysGeneratorMatrix {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    Function.Injective (fun u : Fin k → ZMod 2 ↦ u ᵥ* sysGeneratorMatrix G) := fun _ _ h ↦ by
  simp only [vecMul_sysGeneratorMatrix] at h
  exact funext fun i ↦ by simpa using congrFun h (Fin.castAdd m i)

end BpskAwgnChannel

/-! ### 5. Theorem 4: Genie-Aided BER Lower Bound and Source Discrepancy Item 2 -/

section BERBound

private lemma bitErrorRate_eq {k : ℕ} {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (W : (Fin k → ZMod 2) → Z → ℝ) (dec : Z → Fin k → ZMod 2) : bitErrorRate μ W dec =
    (∑ u : Fin k → ZMod 2, ∫ z, (hammingNorm (dec z + u) : ℝ) * W u z ∂μ) /
      ((2 ^ k : ℝ) * (k : ℝ)) := rfl

private lemma integral_min_blockDensity_zero {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) (r : ι → ZMod 2) :
    ∫ y, min ((bpskAwgnBIOSChannel σ hσ).blockDensity 0 y)
        ((bpskAwgnBIOSChannel σ hσ).blockDensity r y)
        ∂(bpskAwgnBIOSChannel σ hσ).blockMeasure ι =
      2 * ProbabilityTheory.gaussianQ (Real.sqrt (hammingNorm r) / σ) := by
  let C := bpskAwgnBIOSChannel σ hσ; let μ := C.blockMeasure ι
  by_cases hr : r = 0
  · subst hr; simp only [min_self, hammingNorm_zero, Nat.cast_zero, Real.sqrt_zero, zero_div,
      ProbabilityTheory.gaussianQ_zero]; rw [C.integral_blockDensity_eq_one 0]; norm_num
  · let B₁ : Set (ι → ℝ) := {y | C.blockDensity r y ≤ C.blockDensity 0 y}
    let B₂ : Set (ι → ℝ) := {y | C.blockDensity 0 y < C.blockDensity r y}
    have hB₁_m := measurableSet_le (C.measurable_blockDensity r) (C.measurable_blockDensity 0)
    have hB₂_m := measurableSet_lt (C.measurable_blockDensity 0) (C.measurable_blockDensity r)
    have hsplit : (fun y ↦ min (C.blockDensity 0 y) (C.blockDensity r y)) =
        fun y ↦ B₁.indicator (C.blockDensity r) y + B₂.indicator (C.blockDensity 0) y :=
      funext fun y ↦ by
        by_cases hy : C.blockDensity r y ≤ C.blockDensity 0 y
        · rw [min_eq_right hy, Set.indicator_of_mem hy,
            Set.indicator_of_notMem (not_lt_of_ge hy), add_zero]
        · rw [min_eq_left (le_of_not_ge hy), Set.indicator_of_notMem hy,
            Set.indicator_of_mem (lt_of_not_ge hy), zero_add]
    have hsym_eq : ∫ y, B₁.indicator (C.blockDensity r) y ∂μ =
        ∫ y, {y | C.blockDensity 0 y ≤ C.blockDensity r y}.indicator (C.blockDensity 0) y ∂μ := by
      have hcomp : B₁.indicator (C.blockDensity r) = fun y ↦
          {y | C.blockDensity 0 y ≤ C.blockDensity r y}.indicator (C.blockDensity 0)
            (C.blockSymm_MeasurableEquiv r y) := funext fun y ↦ by
        have hd1 : C.blockDensity r y = C.blockDensity 0 (C.blockSymm r y) := by
          simpa using C.blockDensity_add 0 r y
        have hd2 : C.blockDensity 0 y = C.blockDensity r (C.blockSymm r y) := by
          simpa [TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) r] using C.blockDensity_add r r y
        by_cases hy : C.blockDensity r y ≤ C.blockDensity 0 y
        · have hy' : C.blockDensity 0 (C.blockSymm r y) ≤ C.blockDensity r (C.blockSymm r y) := by
            rwa [← hd1, ← hd2]
          rw [Set.indicator_of_mem (show y ∈ B₁ from hy), Set.indicator_of_mem hy', hd1]; rfl
        · have hy' : ¬ C.blockDensity 0 (C.blockSymm r y) ≤ C.blockDensity r (C.blockSymm r y) :=
            by rwa [← hd1, ← hd2]
          rw [Set.indicator_of_notMem (show y ∉ B₁ from hy), Set.indicator_of_notMem hy']
      rw [hcomp, (C.measurePreserving_blockSymm (ι := ι) r).integral_comp'
        (f := C.blockSymm_MeasurableEquiv r)
        (fun y ↦ {y | C.blockDensity 0 y ≤ C.blockDensity r y}.indicator (C.blockDensity 0) y)]
    have hae_tie : ∀ᵐ y ∂μ, C.blockDensity 0 y ≠ C.blockDensity r y := ae_iff.mpr (by
      simpa [not_not] using bpskAwgnBIOSChannel_blockMeasure_blockDensity_eq_zero σ hσ (Ne.symm hr))
    have hae_eq : {y | C.blockDensity 0 y ≤ C.blockDensity r y}.indicator (C.blockDensity 0) =ᵐ[μ]
        B₂.indicator (C.blockDensity 0) := by
      filter_upwards [hae_tie] with y hy
      by_cases hle : C.blockDensity 0 y ≤ C.blockDensity r y
      · rw [Set.indicator_of_mem hle, Set.indicator_of_mem (lt_of_le_of_ne hle hy)]
      · rw [Set.indicator_of_notMem hle, Set.indicator_of_notMem (not_lt_of_ge (le_of_not_ge hle))]
    rw [hsplit, integral_add ((C.integrable_blockDensity r).indicator hB₁_m)
      ((C.integrable_blockDensity 0).indicator hB₂_m), hsym_eq, integral_congr_ae hae_eq,
      ← two_mul]; congr 1; rw [integral_indicator_bpskAwgn_blockDensity_zero_shift σ hσ hB₂_m]
    let F : (ι → ℝ) → ℝ := fun z ↦ ∑ t : ι, if r t = 0 then 0 else z t
    have hF_m : Measurable F := Finset.measurable_sum Finset.univ fun t _ ↦ by
      by_cases ht : r t = 0 <;> simp [ht, measurable_pi_apply t]
    rw [show {z : ι → ℝ | (fun t ↦ 1 + z t) ∈ B₂} = F ⁻¹' Set.Iio (-(hammingNorm r : ℝ)) from
        Set.ext fun z ↦ by
          simp only [B₂, Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, F]
          rw [bpskAwgnBIOSChannel_blockDensity_zero_lt_iff, sum_ite_one_add]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      ← map_measureReal_apply hF_m measurableSet_Iio,
      show F = (fun w : Fin 1 → ℝ ↦ w 0) ∘ fun z (_ : Fin 1) ↦ F z from funext fun _ ↦ rfl,
      ← Measure.map_map (measurable_pi_apply 0) (measurable_pi_iff.mpr fun _ ↦ hF_m),
      map_pi_gaussianReal_support_sums (fun _ : Fin 1 ↦ r)
        (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) σ,
      (measurePreserving_eval _ 0).map_eq]; exact gaussianReal_hammingNorm_Iio hr hσ

/-- General genie-aided BER lower bound for any binary linear generator matrix `H` over
BPSK-AWGN. -/
theorem linearCode_BER_lower_bound {ι : Type*} [Fintype ι] {k : ℕ} (hk : 0 < k)
    (H : Matrix (Fin k) ι (ZMod 2)) (σ : ℝ) (hσ : 0 < σ)
    {dec : (ι → ℝ) → (Fin k → ZMod 2)} (hdec : Measurable dec) :
    (∑ i : Fin k, ProbabilityTheory.gaussianQ (Real.sqrt (hammingNorm (H.row i)) / σ)) /
        (k : ℝ) ≤
      bitErrorRate ((bpskAwgnBIOSChannel σ hσ).blockMeasure ι)
        (fun u y ↦ (bpskAwgnBIOSChannel σ hσ).blockDensity (u ᵥ* H) y) dec := by
  classical
  let C := bpskAwgnBIOSChannel σ hσ; let μ := C.blockMeasure ι
  let W : (Fin k → ZMod 2) → (ι → ℝ) → ℝ := fun u y ↦ C.blockDensity (u ᵥ* H) y
  let bitErr : Fin k → (Fin k → ZMod 2) → ℝ := fun i u ↦
    ∫ y, ({y : ι → ℝ | dec y i ≠ u i}).indicator (W u) y ∂μ
  have hbit_eq : ∀ u : Fin k → ZMod 2,
      ∫ y, (hammingNorm (dec y + u) : ℝ) * W u y ∂μ = ∑ i : Fin k, bitErr i u := fun u ↦ by
    have hfun : (fun y ↦ (hammingNorm (dec y + u) : ℝ) * W u y) =
        fun y ↦ ∑ i : Fin k, ({y : ι → ℝ | dec y i ≠ u i}).indicator (W u) y := funext fun y ↦ by
      have hwt : (hammingNorm (dec y + u) : ℝ) =
          ∑ i : Fin k, if dec y i ≠ u i then (1 : ℝ) else 0 := by
        simp only [hammingNorm, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : dec y i = u i
        · simp [h, TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) (u i)]
        · have hne : dec y i + u i ≠ 0 :=
            fun h0 ↦ h ((TauCeti.add_eq_zero_iff_eq_of_charTwo (ZMod 2)).mp h0)
          simp [h, hne]
      rw [hwt, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : dec y i ≠ u i <;> simp [Set.indicator, h]
    have hm : ∀ i : Fin k, MeasurableSet {y : ι → ℝ | dec y i ≠ u i} := fun i ↦
      (measurableSet_singleton (u i)).compl.preimage ((measurable_pi_apply i).comp hdec)
    rw [hfun, integral_finsetSum _ fun i _ ↦ (C.integrable_blockDensity _).indicator (hm i)]
  have hpair_ge : ∀ (i : Fin k) (u : Fin k → ZMod 2),
      2 * gaussianQ (Real.sqrt (hammingNorm (H.row i)) / σ) ≤
        bitErr i u + bitErr i (u + Pi.single i (1 : ZMod 2)) := fun i u ↦ by
    let e : Fin k → ZMod 2 := Pi.single i 1; let A : Set (ι → ℝ) := {y | dec y i ≠ u i}
    have hA_m : MeasurableSet A :=
      (measurableSet_singleton (u i)).compl.preimage ((measurable_pi_apply i).comp hdec)
    have hAc : {y | dec y i ≠ (u + e) i} = Aᶜ := by
      ext y; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, Pi.add_apply, e, Pi.single_eq_same]
      rcases zmod2_cases (dec y i) with hd | hd <;> rcases zmod2_cases (u i) with hu | hu <;>
        · simp only [hd, hu]; decide
    have hint1 := (C.integrable_blockDensity (u ᵥ* H)).indicator hA_m
    have hint2 := (C.integrable_blockDensity ((u + e) ᵥ* H)).indicator hA_m.compl
    have hmin_int : Integrable (fun y ↦ min (W u y) (W (u + e) y)) μ :=
      (C.integrable_blockDensity (u ᵥ* H)).mono'
        ((C.measurable_blockDensity _).min (C.measurable_blockDensity _)).aestronglyMeasurable
        (ae_of_all μ fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (le_min
          (C.blockDensity_nonneg _ y) (C.blockDensity_nonneg _ y))]; exact min_le_left _ _)
    have hmin_eq : ∫ y, min (W u y) (W (u + e) y) ∂μ =
        2 * gaussianQ (Real.sqrt (hammingNorm (H.row i)) / σ) := by
      have hvec : (u + e) ᵥ* H = H.row i + u ᵥ* H := by
        rw [Matrix.add_vecMul, add_comm]; congr 1; ext j
        simp [e, Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.row_apply]
      have hcomp : (fun y ↦ min (W u y) (W (u + e) y)) = fun y ↦
          min (C.blockDensity 0 (C.blockSymm_MeasurableEquiv (u ᵥ* H) y))
            (C.blockDensity (H.row i) (C.blockSymm_MeasurableEquiv (u ᵥ* H) y)) := funext fun y ↦ by
        simp only [W, hvec, BIOSChannel.blockSymm_MeasurableEquiv_apply,
          ← C.blockDensity_add 0 (u ᵥ* H) y, zero_add, ← C.blockDensity_add (H.row i) (u ᵥ* H) y]
      rw [hcomp, (C.measurePreserving_blockSymm (ι := ι) (u ᵥ* H)).integral_comp'
        (f := C.blockSymm_MeasurableEquiv (u ᵥ* H))
        (fun y ↦ min (C.blockDensity 0 y) (C.blockDensity (H.row i) y)),
        integral_min_blockDensity_zero σ hσ (H.row i)]
    have h1 : 2 * gaussianQ (Real.sqrt (hammingNorm (H.row i)) / σ) ≤
        ∫ y, (A.indicator (W u) y + Aᶜ.indicator (W (u + e)) y) ∂μ := by
      rw [← hmin_eq]
      exact integral_mono hmin_int (hint1.add hint2) fun y ↦ by by_cases hy : y ∈ A <;> simp [hy]
    exact h1.trans_eq (by rw [integral_add hint1 hint2]; dsimp only [bitErr]; rw [← hAc])
  have hi_ge : ∀ i : Fin k,
      (2 : ℝ) ^ k * gaussianQ (Real.sqrt (hammingNorm (H.row i)) / σ) ≤
        ∑ u : Fin k → ZMod 2, bitErr i u := fun i ↦ by
    let e : Fin k → ZMod 2 := Pi.single i 1
    have hbij : ∑ u : Fin k → ZMod 2, bitErr i (u + e) = ∑ u : Fin k → ZMod 2, bitErr i u :=
      Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ ↦ rfl
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hpair_ge i u
    rw [Finset.sum_add_distrib] at hsum; dsimp only [e] at hbij; rw [hbij, two_mul] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum; linarith
  have hsum_all : (2 : ℝ) ^ k * ∑ i : Fin k, gaussianQ (Real.sqrt (hammingNorm (H.row i)) / σ) ≤
      ∑ u : Fin k → ZMod 2, ∫ y, (hammingNorm (dec y + u) : ℝ) * W u y ∂μ := by
    simp_rw [hbit_eq]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hi_ge i
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [bitErrorRate_eq, div_le_div_iff₀ hk_pos (by positivity)]; nlinarith [hk_pos]

/-- **Theorem 4 (`\label{theorem_BER_bound}`, eq. (2))**: for the BPSK-AWGN channel, the BER of
any measurable decoder for the systematic BGM code $[\mathbf{I}_k~\mathbf{G}]$ of size
$k \times (k + m)$ satisfies
$\mathrm{BER} \ge \frac{1}{k}\sum_{i=0}^{k-1} Q(\sqrt{\omega_i}/\sigma)$. -/
theorem theorem_BER_bound {k m : ℕ} (hk : 0 < k) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (σ : ℝ) (hσ : 0 < σ) {dec : (Fin (k + m) → ℝ) → (Fin k → ZMod 2)}
    (hdec : Measurable dec) :
    (∑ i : Fin k, ProbabilityTheory.gaussianQ
        (Real.sqrt (hammingNorm ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row i))
          / σ)) / (k : ℝ) ≤
      bitErrorRate ((bpskAwgnBIOSChannel σ hσ).blockMeasure (Fin (k + m)))
        (fun u y ↦ (bpskAwgnBIOSChannel σ hσ).blockDensity (Fin.append u (u ᵥ* G)) y) dec := by
  have h := linearCode_BER_lower_bound hk (sysGeneratorMatrix G) σ hσ hdec
  simpa only [hammingNorm_row_sysGeneratorMatrix, vecMul_sysGeneratorMatrix] using h

/-- Equivalent `Fin k ⊕ Fin m` formulation of Theorem 4. -/
theorem theorem_BER_bound_sum {k m : ℕ} (hk : 0 < k) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (σ : ℝ) (hσ : 0 < σ) {dec : (Fin k ⊕ Fin m → ℝ) → (Fin k → ZMod 2)}
    (hdec : Measurable dec) :
    (∑ i : Fin k, ProbabilityTheory.gaussianQ
        (Real.sqrt (hammingNorm ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row i))
          / σ)) / (k : ℝ) ≤
      bitErrorRate ((bpskAwgnBIOSChannel σ hσ).blockMeasure (Fin k ⊕ Fin m))
        (fun u y ↦ (bpskAwgnBIOSChannel σ hσ).blockDensity
          (u ᵥ* Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G) y) dec :=
  linearCode_BER_lower_bound hk (Matrix.fromCols 1 G) σ hσ hdec

/-- **Source Discrepancy Item 2 Counterexample**: at $k = 1$, $m = 0$, the sign-threshold
decoder for
$[\mathbf{I}_1] = (1)$ achieves exact $\mathrm{BER} = Q(1 / \sigma)$, which is strictly less than
the $0 \le i \le k$ sum $\frac{1}{k}\sum_{i=0}^{k} Q(\sqrt{\omega_i} / \sigma)$ printed in
eq. (2) (line 296) of `arXiv:2504.13731v1` for every extension $\omega$ with $\omega_0 = 1$. -/
theorem theorem_BER_bound_index_erratum (σ : ℝ) (hσ : 0 < σ) (ω : ℕ → ℝ) (hω0 : ω 0 = 1) :
    let G : Matrix (Fin 1) (Fin 0) (ZMod 2) := 0
    let dec : (Fin 1 → ℝ) → (Fin 1 → ZMod 2) := fun y _ ↦ if 0 ≤ y 0 then 0 else 1
    bitErrorRate ((bpskAwgnBIOSChannel σ hσ).blockMeasure (Fin 1))
        (fun u y ↦ (bpskAwgnBIOSChannel σ hσ).blockDensity (Fin.append u (u ᵥ* G)) y) dec =
      ProbabilityTheory.gaussianQ (1 / σ) ∧
    bitErrorRate ((bpskAwgnBIOSChannel σ hσ).blockMeasure (Fin 1))
        (fun u y ↦ (bpskAwgnBIOSChannel σ hσ).blockDensity (Fin.append u (u ᵥ* G)) y) dec <
      (∑ i ∈ Finset.range (1 + 1), ProbabilityTheory.gaussianQ (Real.sqrt (ω i) / σ)) /
        (1 : ℝ) := by
  intro G dec; let C := bpskAwgnBIOSChannel σ hσ
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ); have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp_e1 : MeasurePreserving e1 (C.blockMeasure (Fin 1)) volume := by
    rw [bpskAwgnBIOSChannel_blockMeasure]; exact volume_preserving_funUnique (Fin 1) ℝ
  have hside : ∀ (m : ℝ) (S : Set ℝ), MeasurableSet S →
      ∫ y : Fin 1 → ℝ, S.indicator (gaussianPDFReal m v) (e1 y) ∂C.blockMeasure (Fin 1) =
        (gaussianReal m v).real S := fun m S hS ↦ by
    rw [hmp_e1.integral_comp' (f := e1) (S.indicator (gaussianPDFReal m v)), integral_indicator hS,
      measureReal_def, gaussianReal_apply_eq_integral m hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg hS fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  have hwt1 : hammingNorm (fun _ : Fin 1 ↦ (1 : ZMod 2)) = 1 := by decide
  have hcomp_err : ∀ u : Fin 1 → ZMod 2, ∫ y : Fin 1 → ℝ, (hammingNorm (dec y + u) : ℝ) *
        C.blockDensity (Fin.append u (u ᵥ* G)) y ∂C.blockMeasure (Fin 1) = gaussianQ (1 / σ) :=
    fun u ↦ by
      have happ : Fin.append u (u ᵥ* G) = u := funext (Fin.append_left u (u ᵥ* G))
      have hdens : ∀ y : Fin 1 → ℝ,
          C.blockDensity u y = gaussianPDFReal (bpskBit (u 0)) v (y 0) := fun y ↦ by
        simp [C, BIOSChannel.blockDensity_def, v]
      simp_rw [happ, hdens]
      rcases zmod2_cases (u 0) with hu0 | hu0
      · have hu_eq : u = 0 := funext fun i ↦ by rw [Fin.eq_zero i]; exact hu0
        subst hu_eq; simp only [Pi.zero_apply]
        have hfn : (fun y : Fin 1 → ℝ ↦ (hammingNorm (dec y + 0) : ℝ) *
              gaussianPDFReal (bpskBit 0) v (y 0)) =
            fun y ↦ (Set.Iio (0 : ℝ)).indicator (gaussianPDFReal 1 v) (e1 y) := by
          funext y; simp only [e1, MeasurableEquiv.funUnique_apply, add_zero, bpskBit_zero]
          by_cases hy : 0 ≤ y 0
          · simp [show dec y = 0 from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h, hy]
          · simp [show dec y = fun _ ↦ 1 from
              funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy, hwt1, lt_of_not_ge hy]
        rw [hfn, hside 1 (Set.Iio 0) measurableSet_Iio]; dsimp only [v]
        rw [measureReal_gaussianReal_Iio 1 hσ 0, sub_zero]
      · have hu_eq : u = fun _ ↦ 1 := funext fun i ↦ by rw [Fin.eq_zero i]; exact hu0
        subst hu_eq
        have hfn : (fun y : Fin 1 → ℝ ↦ (hammingNorm (dec y + fun _ ↦ 1) : ℝ) *
              gaussianPDFReal (bpskBit 1) v (y 0)) =
            fun y ↦ (Set.Ici (0 : ℝ)).indicator (gaussianPDFReal (-1) v) (e1 y) := by
          funext y; simp only [e1, MeasurableEquiv.funUnique_apply, bpskBit_one]
          by_cases hy : 0 ≤ y 0
          · simp [show dec y + (fun _ : Fin 1 ↦ (1 : ZMod 2)) = fun _ ↦ 1 from by
              ext _; simp [dec, hy], hwt1, hy]
          · have h0 : dec y + (fun _ : Fin 1 ↦ (1 : ZMod 2)) = 0 := by
              ext _; simp only [Pi.add_apply, Pi.zero_apply, dec,
                ite_eq_right_iff.mpr fun h ↦ absurd h hy]; decide
            simp [h0, hy]
        rw [hfn, hside (-1) (Set.Ici 0) measurableSet_Ici]; dsimp only [v]
        rw [measureReal_gaussianReal_Ici (-1) hσ 0, zero_sub, neg_neg]
  have hber : bitErrorRate (C.blockMeasure (Fin 1))
      (fun u y ↦ C.blockDensity (Fin.append u (u ᵥ* G)) y) dec = gaussianQ (1 / σ) := by
    rw [bitErrorRate_eq]; simp_rw [hcomp_err, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; norm_num
  refine ⟨hber, ?_⟩
  rw [hber, Finset.sum_range_succ, Finset.sum_range_one, hω0, Real.sqrt_one, div_one]
  linarith [gaussianQ_pos (Real.sqrt (ω 1) / σ)]

end BERBound

/-! ### 6. Theorem 5: Orthogonal-Subcode FER Bound & Greedy Selector (Section V-C) -/

section FERBound

private lemma condFrameError_eq {M Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (W : M → Z → ℝ) (dec : Z → M) (m : M) :
    condFrameError μ W dec m = ∫ z, ({z : Z | dec z ≠ m}).indicator (W m) z ∂μ := rfl

private lemma frameErrorRate_eq {M Z : Type*} [Fintype M] [MeasurableSpace Z]
    (μ : Measure Z) (W : M → Z → ℝ) (dec : Z → M) :
    frameErrorRate μ W dec = (∑ m : M, condFrameError μ W dec m) / (Fintype.card M : ℝ) := rfl

/-- MLD tie-independence on BPSK-AWGN: for any linear code with injective encoder `u ↦ u ᵥ* H`,
any measurable `IsDensityMLDecoder` has the same conditional error probability at every message
`u`, equal to $1 - P(\bm y \in \Omega \mid \bm 0)$. -/
theorem condFrameError_isDensityMLDecoder_eq_zero {ι : Type*} [Fintype ι] {k : ℕ}
    (H : Matrix (Fin k) ι (ZMod 2)) (hH : Function.Injective fun u : Fin k → ZMod 2 ↦ u ᵥ* H)
    (σ : ℝ) (hσ : 0 < σ) {decML : (ι → ℝ) → (Fin k → ZMod 2)}
    (hML_meas : Measurable decML) (hML : IsDensityMLDecoder
      (fun u y ↦ (bpskAwgnBIOSChannel σ hσ).blockDensity (u ᵥ* H) y) decML)
    (u : Fin k → ZMod 2) :
    condFrameError ((bpskAwgnBIOSChannel σ hσ).blockMeasure ι)
        (fun v y ↦ (bpskAwgnBIOSChannel σ hσ).blockDensity (v ᵥ* H) y) decML u =
      1 - ∫ y, ({y : ι → ℝ | ∀ w : Fin k → ZMod 2,
          (bpskAwgnBIOSChannel σ hσ).blockDensity (w ᵥ* H) y ≤
            (bpskAwgnBIOSChannel σ hσ).blockDensity 0 y}).indicator
          ((bpskAwgnBIOSChannel σ hσ).blockDensity 0) y
          ∂(bpskAwgnBIOSChannel σ hσ).blockMeasure ι := by
  let C := bpskAwgnBIOSChannel σ hσ; let μ := C.blockMeasure ι
  let W : (Fin k → ZMod 2) → (ι → ℝ) → ℝ := fun v y ↦ C.blockDensity (v ᵥ* H) y
  let Ω₀ : Set (ι → ℝ) := {y | ∀ w : Fin k → ZMod 2, W w y ≤ W 0 y}
  let Ωu : Set (ι → ℝ) := {y | ∀ w : Fin k → ZMod 2, W w y ≤ W u y}
  have hsub : {y : ι → ℝ | decML y = u} ⊆ Ωu := fun y hy w ↦ by
    dsimp only [Ωu, Set.mem_ofPred_eq, W]; rw [← hy]; exact hML y w
  have htie_null : μ (Ωu \ {y : ι → ℝ | decML y = u}) = 0 := by
    have hdiff_sub : Ωu \ {y : ι → ℝ | decML y = u} ⊆
        ⋃ w ∈ Finset.univ.erase u, {y : ι → ℝ | W w y = W u y} := fun y ⟨hy1, hy2⟩ ↦ by
      by_contra hnot; apply hy2; by_contra hne
      exact not_lt_of_ge (hML y u) (lt_of_le_of_ne (hy1 (decML y)) fun heq ↦
        hnot (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) heq))
    exact measure_mono_null hdiff_sub (measure_iUnion_null fun w ↦ measure_iUnion_null fun hw ↦
      bpskAwgnBIOSChannel_blockMeasure_blockDensity_eq_zero σ hσ (hH.ne (Finset.mem_erase.mp hw).1))
  have hae_ind : ({y : ι → ℝ | decML y = u}).indicator (W u) =ᵐ[μ] Ωu.indicator (W u) := by
    filter_upwards [compl_mem_ae_iff.mpr (by simpa using htie_null)] with y hy
    by_cases h1 : y ∈ Ωu
    · simp [h1, show y ∈ {y : ι → ℝ | decML y = u} from not_not.mp fun hnot ↦ hy ⟨h1, hnot⟩]
    · simp [h1, show decML y ≠ u from fun h ↦ h1 (hsub h)]
  have hcompl_eq : condFrameError μ W decML u +
      ∫ y, ({y : ι → ℝ | decML y = u}).indicator (W u) y ∂μ = 1 := by
    have hm : MeasurableSet {y : ι → ℝ | decML y = u} := hML_meas (measurableSet_singleton u)
    rw [condFrameError_eq, show {z : ι → ℝ | decML z ≠ u} = {y | decML y = u}ᶜ from rfl,
      ← integral_add ((C.integrable_blockDensity _).indicator hm.compl)
        ((C.integrable_blockDensity _).indicator hm)]
    convert C.integral_blockDensity_eq_one (u ᵥ* H) using 2
    ext y; by_cases h : decML y = u <;> simp [Set.indicator, h]
  have hsym : ∫ y, Ωu.indicator (W u) y ∂μ = ∫ y, Ω₀.indicator (W 0) y ∂μ := by
    have hcomp : Ωu.indicator (W u) =
        fun y ↦ Ω₀.indicator (W 0) (C.blockSymm_MeasurableEquiv (u ᵥ* H) y) := funext fun y ↦ by
      have hWu : W u y = W 0 (C.blockSymm (u ᵥ* H) y) := by
        simpa [W] using C.blockDensity_add 0 (u ᵥ* H) y
      have hWw : ∀ w : Fin k → ZMod 2, W w y = W (w + u) (C.blockSymm (u ᵥ* H) y) := fun w ↦ by
        simpa [W, Matrix.add_vecMul, add_assoc, TauCeti.add_self_eq_zero_of_charTwo (ZMod 2)
          (u ᵥ* H)] using C.blockDensity_add ((w + u) ᵥ* H) (u ᵥ* H) y
      have hiff : y ∈ Ωu ↔ C.blockSymm (u ᵥ* H) y ∈ Ω₀ := ⟨fun hy w ↦ by
        have h := hy (w + u); rwa [hWw (w + u), add_assoc,
          TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) u, add_zero, hWu] at h,
        fun hy w ↦ by have h := hy (w + u); rwa [← hWw w, ← hWu] at h⟩
      by_cases hy : y ∈ Ωu <;> [simp [hy, hiff.mp hy, hWu]; simp [hy, mt hiff.mpr hy]]
    rw [hcomp, (C.measurePreserving_blockSymm (ι := ι) (u ᵥ* H)).integral_comp'
      (f := C.blockSymm_MeasurableEquiv (u ᵥ* H)) (fun y ↦ Ω₀.indicator (W 0) y)]
  have hfinal : condFrameError μ W decML u = 1 - ∫ y, Ω₀.indicator (W 0) y ∂μ := by
    rw [← hcompl_eq, integral_congr_ae hae_ind, hsym]; ring
  simpa only [Ω₀, W, Matrix.zero_vecMul] using hfinal

/-- General orthogonal-subcode FER lower bound for any binary linear generator matrix `H` with
injective encoding over BPSK-AWGN. -/
theorem linearCode_FER_lower_bound {ι : Type*} [Fintype ι] {k L : ℕ}
    (H : Matrix (Fin k) ι (ZMod 2)) (hH : Function.Injective fun u : Fin k → ZMod 2 ↦ u ᵥ* H)
    (σ : ℝ) (hσ : 0 < σ) (c : Fin L → (ι → ZMod 2))
    (hc_mem : ∀ i, c i ∈ H.generatedBy) (hc_ne : ∀ i, c i ≠ 0)
    (hc_orth : ∀ i j : Fin L, i ≠ j →
      ⟪bpskMap (c i) - bpskMap 0, bpskMap (c j) - bpskMap 0⟫ = 0)
    {dec : (ι → ℝ) → (Fin k → ZMod 2)} (hdec : Measurable dec) :
    1 - ∏ i : Fin L,
        (1 - ProbabilityTheory.gaussianQ (Real.sqrt (hammingNorm (c i)) / σ)) ≤
      frameErrorRate ((bpskAwgnBIOSChannel σ hσ).blockMeasure ι)
        (fun u y ↦ (bpskAwgnBIOSChannel σ hσ).blockDensity (u ᵥ* H) y) dec := by
  let C := bpskAwgnBIOSChannel σ hσ; let μ := C.blockMeasure ι
  let W : (Fin k → ZMod 2) → (ι → ℝ) → ℝ := fun u y ↦ C.blockDensity (u ᵥ* H) y
  let decML := densityMLDecoder W
  have hML_m := measurable_densityMLDecoder W fun u ↦ C.measurable_blockDensity (u ᵥ* H)
  have hML := isDensityMLDecoder_densityMLDecoder W
  have hbayes := frameErrorRate_le_of_isDensityMLDecoder μ W
    (fun u ↦ C.integral_blockDensity_eq_one (u ᵥ* H)) hML_m hML hdec
  let Ω₀ : Set (ι → ℝ) := {y | ∀ w : Fin k → ZMod 2, W w y ≤ C.blockDensity 0 y}
  let Ωt : Set (ι → ℝ) := {y | ∀ i : Fin L, C.blockDensity (c i) y ≤ C.blockDensity 0 y}
  have hΩ₀_m : MeasurableSet Ω₀ := by
    rw [show Ω₀ = ⋂ w : Fin k → ZMod 2, {y | W w y ≤ C.blockDensity 0 y} by ext y; simp [Ω₀]]
    exact MeasurableSet.iInter fun w ↦
      measurableSet_le (C.measurable_blockDensity _) (C.measurable_blockDensity 0)
  have hΩt_m : MeasurableSet Ωt := by
    rw [show Ωt = ⋂ i : Fin L, {y | C.blockDensity (c i) y ≤ C.blockDensity 0 y} by
      ext y; simp [Ωt]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (C.measurable_blockDensity (c i)) (C.measurable_blockDensity 0)
  have hsub : Ω₀ ⊆ Ωt := fun y hy i ↦ by
    obtain ⟨u, hu⟩ := Matrix.mem_generatedBy_iff.mp (hc_mem i); simpa [W, hu] using hy u
  have hΩt_prob : ∫ y, Ωt.indicator (C.blockDensity 0) y ∂μ =
      ∏ i : Fin L, (1 - gaussianQ (Real.sqrt (hammingNorm (c i)) / σ)) := by
    rw [integral_indicator_bpskAwgn_blockDensity_zero_shift σ hσ hΩt_m,
      show {z : ι → ℝ | (fun t ↦ 1 + z t) ∈ Ωt} = {z : ι → ℝ | ∀ i : Fin L,
        -(hammingNorm (c i) : ℝ) ≤ ∑ t : ι, if c i t = 0 then 0 else z t} from by
      ext z; dsimp only [Ωt, Set.mem_ofPred_eq]; refine forall_congr' fun i ↦ ?_
      rw [bpskAwgnBIOSChannel_blockDensity_le_zero_iff, sum_ite_one_add]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
    exact measureReal_pi_gaussianReal_support_Ici c hc_ne
      (fun i j hij ↦ (inner_bpskMap_sub_zero_eq_zero_iff (c i) (c j)).mp (hc_orth i j hij)) hσ
  have hΩ₀_le : ∫ y, Ω₀.indicator (C.blockDensity 0) y ∂μ ≤
      ∏ i : Fin L, (1 - gaussianQ (Real.sqrt (hammingNorm (c i)) / σ)) := by
    rw [← hΩt_prob]; exact integral_mono ((C.integrable_blockDensity 0).indicator hΩ₀_m)
      ((C.integrable_blockDensity 0).indicator hΩt_m)
      fun y ↦ Set.indicator_le_indicator_of_subset hsub (fun _ ↦ C.blockDensity_nonneg 0 y) y
  refine le_trans ?_ hbayes
  have hcard : (0 : ℝ) < Fintype.card (Fin k → ZMod 2) := by positivity
  rw [frameErrorRate_eq, le_div_iff₀ hcard, mul_comm, ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun u _ ↦ by
    rw [condFrameError_isDensityMLDecoder_eq_zero H hH σ hσ hML_m hML u]
    exact sub_le_sub_left hΩ₀_le 1

/-- **Theorem 5 (`\label{theorem_FER_bound}`, eq. (3))**: for any list of nonzero codewords
`c : Fin L → (Fin k ⊕ Fin m → ZMod 2)` of the systematic BGM code $[\mathbf{I}_k~\mathbf{G}]$
whose BPSK displacement vectors $\overrightarrow{\bm s_0 \bm s_i}$ are pairwise orthogonal,
every measurable decoder over BPSK-AWGN satisfies
$\mathrm{FER} \ge 1 - \prod_{i=0}^{L-1} [1 - Q(\sqrt{\omega_i}/\sigma)]$. -/
theorem theorem_FER_bound {k m L : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (σ : ℝ) (hσ : 0 < σ) (c : Fin L → (Fin k ⊕ Fin m → ZMod 2))
    (hc_mem : ∀ i, c i ∈ (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).generatedBy)
    (hc_ne : ∀ i, c i ≠ 0)
    (hc_orth : ∀ i j : Fin L, i ≠ j →
      ⟪bpskMap (c i) - bpskMap 0, bpskMap (c j) - bpskMap 0⟫ = 0)
    {dec : (Fin k ⊕ Fin m → ℝ) → (Fin k → ZMod 2)} (hdec : Measurable dec) :
    1 - ∏ i : Fin L,
        (1 - ProbabilityTheory.gaussianQ (Real.sqrt (hammingNorm (c i)) / σ)) ≤
      frameErrorRate ((bpskAwgnBIOSChannel σ hσ).blockMeasure (Fin k ⊕ Fin m))
        (fun u y ↦ (bpskAwgnBIOSChannel σ hσ).blockDensity
          (u ᵥ* Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G) y) dec :=
  linearCode_FER_lower_bound (Matrix.fromCols 1 G) (injective_vecMul_fromCols_one G)
    σ hσ c hc_mem hc_ne hc_orth hdec

/-- `Fin (k + m)` formulation of Theorem 5. -/
theorem theorem_FER_bound_finAdd {k m L : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (σ : ℝ) (hσ : 0 < σ) (c : Fin L → (Fin (k + m) → ZMod 2))
    (hc_mem : ∀ i, c i ∈ (sysGeneratorMatrix G).generatedBy) (hc_ne : ∀ i, c i ≠ 0)
    (hc_orth : ∀ i j : Fin L, i ≠ j →
      ⟪bpskMap (c i) - bpskMap 0, bpskMap (c j) - bpskMap 0⟫ = 0)
    {dec : (Fin (k + m) → ℝ) → (Fin k → ZMod 2)} (hdec : Measurable dec) :
    1 - ∏ i : Fin L,
        (1 - ProbabilityTheory.gaussianQ (Real.sqrt (hammingNorm (c i)) / σ)) ≤
      frameErrorRate ((bpskAwgnBIOSChannel σ hσ).blockMeasure (Fin (k + m)))
        (fun u y ↦ (bpskAwgnBIOSChannel σ hσ).blockDensity (Fin.append u (u ᵥ* G)) y) dec := by
  have h := linearCode_FER_lower_bound (sysGeneratorMatrix G)
    (injective_vecMul_sysGeneratorMatrix G) σ hσ c hc_mem hc_ne hc_orth hdec
  simpa only [vecMul_sysGeneratorMatrix] using h

/-! #### Greedy Orthogonal Row Selection Algorithm (Section III-C, lines 304–305) -/

/-- Hamming weight $\omega_r$ of row `r` of $[\mathbf{I}_k~\mathbf{G}]$. -/
def sysRowWeight {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) (r : Fin k) : ℕ :=
  hammingNorm ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r)

lemma sysRowWeight_def {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) (r : Fin k) :
    sysRowWeight G r =
      hammingNorm ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r) := rfl

/-- Candidate rows of `[I_k | G]` orthogonal to every row already in `acc`. -/
def greedyEligible {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (acc : List (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun r ↦ ∀ s ∈ acc, Disjoint
    (Function.support ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r))
    (Function.support ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row s))

lemma not_mem_of_mem_greedyEligible {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {acc : List (Fin k)} {r : Fin k} (hr : r ∈ greedyEligible G acc) : r ∉ acc := fun hmem ↦ by
  have h1 : (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r (.inl r) ≠ 0 := by
    simp [Matrix.row_apply]
  exact Set.disjoint_left.mp ((Finset.mem_filter.mp hr).2 r hmem) h1 h1

lemma greedyEligible_subset_append {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (acc : List (Fin k)) (r : Fin k) :
    greedyEligible G (acc ++ [r]) ⊆ greedyEligible G acc := fun _ hs ↦ by
  simp only [greedyEligible, Finset.mem_filter, Finset.mem_univ, List.mem_append,
    List.mem_singleton, true_and] at hs ⊢; exact fun t ht ↦ hs t (Or.inl ht)

/-- Select a minimum-Hamming-weight row of `[I_k | G]` from a nonempty finite candidate set. -/
def pickLightestRow {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (elig : Finset (Fin k)) (helig : elig.Nonempty) : Fin k :=
  let minWt : ℕ := (elig.image (sysRowWeight G)).min' (helig.image (sysRowWeight G))
  (elig.filter fun r ↦ sysRowWeight G r = minWt).min' (by
    obtain ⟨r₀, hr₀, h⟩ := Finset.mem_image.mp (Finset.min'_mem _ (helig.image (sysRowWeight G)))
    exact ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, h⟩⟩)

lemma pickLightestRow_mem {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (elig : Finset (Fin k)) (helig : elig.Nonempty) : pickLightestRow G elig helig ∈ elig :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

lemma pickLightestRow_le {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (elig : Finset (Fin k)) (helig : elig.Nonempty) {r : Fin k} (hr : r ∈ elig) :
    sysRowWeight G (pickLightestRow G elig helig) ≤ sysRowWeight G r := by
  dsimp only [pickLightestRow]
  have hm := (Finset.mem_filter.mp (Finset.min'_mem (elig.filter fun r ↦ sysRowWeight G r =
      (elig.image (sysRowWeight G)).min' (helig.image (sysRowWeight G))) (by
    obtain ⟨r₀, hr₀, h⟩ := Finset.mem_image.mp (Finset.min'_mem _ (helig.image (sysRowWeight G)))
    exact ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, h⟩⟩))).2
  exact hm.le.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem (sysRowWeight G) hr))

/-- Recursive loop for `greedyOrthogonalRows`, extending `acc` by the lightest remaining
row orthogonal to all rows in `acc` until none remain. -/
def greedyLoop {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (acc : List (Fin k)) : List (Fin k) :=
  if h : (greedyEligible G acc).Nonempty then
    let r := pickLightestRow G (greedyEligible G acc) h
    have _hcard : (greedyEligible G (acc ++ [r])).card < (greedyEligible G acc).card :=
      Finset.card_lt_card ⟨greedyEligible_subset_append G acc r, fun hsub ↦
        not_mem_of_mem_greedyEligible G (hsub (pickLightestRow_mem G _ h))
          (List.mem_append_right acc (List.mem_singleton_self r))⟩
    greedyLoop G (acc ++ [r])
  else acc
termination_by (greedyEligible G acc).card

/-- Constructive greedy orthogonal row selection algorithm for the systematic generator matrix
$[\mathbf{I}_k~\mathbf{G}]$ (Section III-C, lines 304–305): starting from the empty list,
repeatedly appends a minimum-weight row of $[\mathbf{I}_k~\mathbf{G}]$ whose BPSK displacement
vector $\overrightarrow{\bm s_0 \bm s_r}$ is orthogonal to all previously chosen rows. -/
def greedyOrthogonalRows {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) : List (Fin k) :=
  greedyLoop G []

private def sysRowDisj {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) (r₁ r₂ : Fin k) : Prop :=
  Disjoint (Function.support ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r₁))
    (Function.support ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r₂))

private lemma greedyLoop_spec {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    ∀ (n : ℕ) (acc : List (Fin k)), (greedyEligible G acc).card = n →
      acc.Nodup → acc.Pairwise (sysRowDisj G) →
      (acc.Pairwise fun r₁ r₂ ↦ sysRowWeight G r₁ ≤ sysRowWeight G r₂) →
      (∀ r ∈ acc, ∀ s ∈ greedyEligible G acc, sysRowWeight G r ≤ sysRowWeight G s) →
      (greedyLoop G acc).Nodup ∧ (greedyLoop G acc).Pairwise (sysRowDisj G) ∧
        ((greedyLoop G acc).Pairwise fun r₁ r₂ ↦ sysRowWeight G r₁ ≤ sysRowWeight G r₂) ∧
        (∀ r : Fin k, ∃ s ∈ greedyLoop G acc, ¬ sysRowDisj G r s) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro acc hcard hnd horth hwt hmin_acc
    rw [greedyLoop]; split_ifs with h
    · let r := pickLightestRow G (greedyEligible G acc) h
      have hr_mem := pickLightestRow_mem G (greedyEligible G acc) h
      have hnd' : (acc ++ [r]).Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton r,
        fun a ha b hb heq ↦ by
          rw [List.mem_singleton.mp hb] at heq; subst heq
          exact not_mem_of_mem_greedyEligible G hr_mem ha⟩
      have horth' : (acc ++ [r]).Pairwise (sysRowDisj G) := List.pairwise_append.mpr
        ⟨horth, List.pairwise_singleton _ _, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact ((Finset.mem_filter.mp hr_mem).2 a ha).symm⟩
      have hwt' : (acc ++ [r]).Pairwise fun r₁ r₂ ↦ sysRowWeight G r₁ ≤ sysRowWeight G r₂ :=
        List.pairwise_append.mpr ⟨hwt, List.pairwise_singleton _ _, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact hmin_acc a ha r hr_mem⟩
      have hmin_acc' : ∀ a ∈ acc ++ [r], ∀ s ∈ greedyEligible G (acc ++ [r]),
          sysRowWeight G a ≤ sysRowWeight G s := fun a ha s hs ↦ by
        have hs_acc := greedyEligible_subset_append G acc r hs
        rcases List.mem_append.mp ha with ha_acc | ha_r
        · exact hmin_acc a ha_acc s hs_acc
        · rw [List.mem_singleton.mp ha_r]; exact pickLightestRow_le G _ h hs_acc
      have hlt : (greedyEligible G (acc ++ [r])).card < n := by
        rw [← hcard]; exact Finset.card_lt_card ⟨greedyEligible_subset_append G acc r, fun hsub ↦
          not_mem_of_mem_greedyEligible G (hsub hr_mem)
            (List.mem_append_right acc (List.mem_singleton_self r))⟩
      exact ih _ hlt (acc ++ [r]) rfl hnd' horth' hwt' hmin_acc'
    · refine ⟨hnd, horth, hwt, fun r ↦ ?_⟩
      have hr_not : r ∉ greedyEligible G acc := by
        rw [Finset.not_nonempty_iff_eq_empty.mp h]; exact Finset.notMem_empty r
      simp only [greedyEligible, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hr_not
      obtain ⟨s, hs, hns⟩ := hr_not; exact ⟨s, hs, hns⟩

private lemma greedyOrthogonalRows_spec {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (greedyOrthogonalRows G).Nodup ∧ (greedyOrthogonalRows G).Pairwise (sysRowDisj G) ∧
      ((greedyOrthogonalRows G).Pairwise fun r₁ r₂ ↦ sysRowWeight G r₁ ≤ sysRowWeight G r₂) ∧
      (∀ r : Fin k, ∃ s ∈ greedyOrthogonalRows G, ¬ sysRowDisj G r s) :=
  greedyLoop_spec G _ [] rfl List.nodup_nil List.Pairwise.nil List.Pairwise.nil
    fun _ h ↦ by cases h

/-- No row index appears twice in `greedyOrthogonalRows G`. -/
theorem greedyOrthogonalRows_nodup {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (greedyOrthogonalRows G).Nodup := (greedyOrthogonalRows_spec G).1

/-- The greedy algorithm terminates with at most $k$ rows: `(greedyOrthogonalRows G).length ≤ k`. -/
theorem greedyOrthogonalRows_length_le {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (greedyOrthogonalRows G).length ≤ k := by
  simpa only [Fintype.card_fin] using (greedyOrthogonalRows_nodup G).length_le_card

/-- The rows selected by `greedyOrthogonalRows G` have pairwise orthogonal BPSK displacement
vectors $\overrightarrow{\bm s_0 \bm s_i}$. -/
theorem greedyOrthogonalRows_pairwise_orthogonal {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (greedyOrthogonalRows G).Pairwise fun r₁ r₂ ↦
      ⟪bpskMap ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r₁) - bpskMap 0,
        bpskMap ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r₂) - bpskMap 0⟫ =
        0 :=
  (greedyOrthogonalRows_spec G).2.1.imp fun h ↦ (inner_bpskMap_sub_zero_eq_zero_iff _ _).mpr h

/-- The Hamming weights of the rows selected by `greedyOrthogonalRows G` are nondecreasing. -/
theorem greedyOrthogonalRows_sorted_weight {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (greedyOrthogonalRows G).Pairwise fun r₁ r₂ ↦
      hammingNorm ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r₁) ≤
        hammingNorm ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r₂) :=
  (greedyOrthogonalRows_spec G).2.2.1

/-- `greedyOrthogonalRows G` is maximal: every row of $[\mathbf{I}_k~\mathbf{G}]$ has nonzero
inner product (overlapping support) with at least one selected row. -/
theorem greedyOrthogonalRows_maximal {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) (r : Fin k) :
    ∃ s ∈ greedyOrthogonalRows G,
      ⟪bpskMap ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r) - bpskMap 0,
        bpskMap ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row s) - bpskMap 0⟫ ≠
        0 := by
  obtain ⟨s, hs, hndisj⟩ := (greedyOrthogonalRows_spec G).2.2.2 r
  exact ⟨s, hs, mt (inner_bpskMap_sub_zero_eq_zero_iff _ _).mp hndisj⟩

/-- Every row of $[\mathbf{I}_k~\mathbf{G}]$ is a nonzero codeword in its generated code. -/
theorem fromCols_one_row_mem_and_ne_zero {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (r : Fin k) :
    (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r ∈
        (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).generatedBy ∧
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row r ≠ 0 :=
  ⟨Matrix.row_mem_generatedBy _ r, fun h0 ↦ by
    simpa [Matrix.row_apply] using congrFun h0 (.inl r)⟩

/-- When $k > 0$, `greedyOrthogonalRows G` selects at least one row. -/
theorem greedyOrthogonalRows_nonempty_of_pos {k m : ℕ} (hk : 0 < k)
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) : greedyOrthogonalRows G ≠ [] := by
  intro hnil; obtain ⟨s, hs, _⟩ := greedyOrthogonalRows_maximal G ⟨0, hk⟩; simp [hnil] at hs

/-- **Greedy-list instantiation of Theorem 5**: applying `theorem_FER_bound` to the rows selected
by `greedyOrthogonalRows G`. -/
theorem theorem_FER_bound_greedy {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (σ : ℝ) (hσ : 0 < σ) {dec : (Fin k ⊕ Fin m → ℝ) → (Fin k → ZMod 2)}
    (hdec : Measurable dec) :
    1 - ∏ i : Fin (greedyOrthogonalRows G).length,
        (1 - ProbabilityTheory.gaussianQ (Real.sqrt (hammingNorm
          ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G).row
            ((greedyOrthogonalRows G)[i]))) / σ)) ≤
      frameErrorRate ((bpskAwgnBIOSChannel σ hσ).blockMeasure (Fin k ⊕ Fin m))
        (fun u y ↦ (bpskAwgnBIOSChannel σ hσ).blockDensity
          (u ᵥ* Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G) y) dec := by
  let L := (greedyOrthogonalRows G).length
  let c : Fin L → Fin k ⊕ Fin m → ZMod 2 := fun i ↦
    (Matrix.fromCols 1 G).row ((greedyOrthogonalRows G)[i])
  have hc_orth : ∀ i j : Fin L, i ≠ j →
      ⟪bpskMap (c i) - bpskMap 0, bpskMap (c j) - bpskMap 0⟫ = 0 := fun i j hij ↦ by
    have hp := greedyOrthogonalRows_pairwise_orthogonal G
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hp i.1 j.1 i.2 j.2 hlt
    · rw [real_inner_comm]; exact List.pairwise_iff_getElem.mp hp j.1 i.1 j.2 i.2 hgt
  exact theorem_FER_bound G σ hσ c (fun _ ↦ (fromCols_one_row_mem_and_ne_zero G _).1)
    (fun _ ↦ (fromCols_one_row_mem_and_ne_zero G _).2) hc_orth hdec

end FERBound

end Papers.arxiv_2504_13731
end
