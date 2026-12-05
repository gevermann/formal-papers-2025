module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel de Roux, Zedong Peng, David E.
   Bernal Neira, "Spectral Outer-Approximation Algorithms for Binary Semidefinite Problems",
   arXiv:2506.18265 (v1), https://arxiv.org/abs/2506.18265v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SimultaneousSymmDiag
public import PaperLib.Optimization.Conic.CuttingPlane
public import PaperLib.Optimization.Conic.RotatedConeCuts
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2506_18265.CutDisaggregation
public import Papers.arxiv_2506_18265.Preliminaries

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Outer-Approximation, Second-Order Cones, and Lazy Cut Algorithms

This module formalizes under standard Lean axioms the spectral and second-order cone
outer-approximation theory of Section 4 of Daniel de Roux, Zedong Peng, and David E. Bernal
Neira, "Spectral Outer-Approximation Algorithms for Binary Semidefinite Problems"
(`arXiv:2506.18265v1`):

1. **Standard-form SDP, weak duality, and spectral linear relaxation**: primal/dual feasibility
   (`IsStdSdpPrimalFeasible`, `IsStdSdpDualFeasible`), weak duality (`stdSdp_weak_duality`), and
   linear outer approximations (`IsSpectralLinearFeasible`, relaxation soundness, `Set.univ`
   exactness).
2. **Commuting aggregations and simultaneous orthogonal diagonalization**: the linear subspace
   `commutingAggFeasibleSubmodule` of commuting aggregations `commutingAgg A y` and simultaneous
   diagonalizability (`exists_simultaneous_eigbasis_of_commute`).
3. **Second-order cones and $2 \times 2$ minor cuts**: `memLorentzCone` and `memRotatedSOC`
   via `ProperCone.secondOrderCone` and `ProperCone.rotatedSecondOrderCone`, their invertible
   linear equivalence (`memRotatedSOC_iff_memLorentzCone`), $2 \times 2$ minor RSOC/SOC cuts
   (`minor_rsoc_of_posSemidef`, `minor_soc_cut_of_posSemidef`, `minor_rsoc_iff_soc_cut`), and
   `lorentz_squared_norm_counterexample`.
4. **Continuous `QCQP`, Shor SDP, and Shor-SOC**: `QCQP`, repaired `QCQP.IsShorFeasible` and
   `QCQP.IsShorSOCFeasible`, the relaxation chain, and `shor_missing_two_counterexample`.
5. **The `SOC(𝒮, 𝒯)` BSDP relaxation and Algorithms 2 & 3 invariants**: `BQCQP.IsSOCBSDPFeasible`,
   `soc_cut_iff_rotatedSOC`, relaxation soundness (`isSOCBSDPFeasible_of_isBSDPFeasible`),
   lower bounds (`soc_bsdp_lower_bound`), cut disaggregation (`soc_bsdp_disaggregate_cut_refine`),
   spectral lazy-cut separation (`spectral_lazy_cut_of_not_posSemidef`,
   `soc_bsdp_lazy_cut_of_not_posSemidef`), and concrete `Fin 2` witnesses.

## Main declarations

- `stdSdpPrimalObj`, `stdSdpDualObj`, `IsStdSdpPrimalFeasible`, `IsStdSdpDualFeasible`,
  `stdSdp_weak_duality`, `IsSpectralLinearFeasible`,
  `isSpectralLinearFeasible_of_isStdSdpPrimalFeasible`.
- `commutingAgg`, `IsCommutingAggFeasible`, `commutingAggFeasibleSubmodule`,
  `exists_simultaneous_eigbasis_of_commute`.
- `memLorentzCone`, `memLorentzCone_iff`, `memLorentzCone_iff_sq`, `memRotatedSOC`,
  `memRotatedSOC_iff`, `memRotatedSOC_iff_memLorentzCone`, `IsLiteralSquaredLorentz`,
  `lorentz_squared_norm_counterexample`, `minor_rsoc_of_posSemidef`, `minor_rsoc_iff_soc_cut`,
  `minor_soc_cut_of_posSemidef`.
- `QCQP`, `QCQP.IsFeasible`, `QCQP.obj`, `QCQP.IsShorFeasible`, `QCQP.shorObj`,
  `QCQP.IsShorSOCFeasible`, `QCQP.isShorFeasible_vecMulVec`,
  `QCQP.isShorSOCFeasible_of_isShorFeasible`, `QCQP.IsLiteralShorFeasible`,
  `QCQP.literalShorObj`, `shor_missing_two_counterexample`.
- `BQCQP.IsSOCBSDPFeasible`, `BQCQP.IsSOCBSDPOptimal`, `soc_cut_iff_rotatedSOC`,
  `isSOCBSDPFeasible_of_isBSDPFeasible`, `soc_bsdp_lower_bound`,
  `soc_bsdp_disaggregate_cut_refine`, `spectral_lazy_cut_of_not_posSemidef`,
  `soc_bsdp_lazy_cut_of_not_posSemidef`, `commutingAgg_fin_two_witness`,
  `soc_bsdp_fin_two_witness`, `lazy_cut_fin_two_witness`.

## Source correspondence

- Section 4 intro, `\eqref{prog_commute}`, Section 4.1, `\eqref{eq:soc_cuts}`,
  `\eqref{qcqp_prob}`, `\eqref{qcqp_prob_shor}`, `\eqref{shor_soc}`, `\eqref{soc_bsdp}`,
  Algorithm 2, and Algorithm 3.

## Formalization Notes

- In Section 4.1, `\mathcal{L}^{1+n}` is printed with `r \ge \|t\|_2^2` instead of
  `r \ge \|t\|_2`; this set fails scaling closure and fails the linear equivalence with
  `\mathcal{V}^{2+n}` (`lorentz_squared_norm_counterexample`).
- In `\eqref{qcqp_prob_shor}` and `\eqref{shor_soc}`, the factor of `2` on `2 d_0ᵀ x` and
  `2 d_iᵀ x` is omitted (`shor_missing_two_counterexample`). Similarly `\eqref{soc_bsdp}` omits
  `2` on `d_iᵀ x`; our repaired definitions include the factor `2`.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2506_18265

/-! ### 1. Standard-form SDP, duality, and spectral linear relaxation -/

section StandardSDP

/-- Primal objective `⟨C, X⟩` of a standard-form semidefinite program. -/
def stdSdpPrimalObj {n : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobInner C X
lemma stdSdpPrimalObj_def {n : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ) :
    stdSdpPrimalObj C X = frobInner C X := rfl
@[simp, grind =] lemma stdSdpPrimalObj_apply {n : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ) :
    stdSdpPrimalObj C X = frobInner C X := rfl

/-- Dual objective `b ⬝ᵥ y` of a standard-form semidefinite program. -/
def stdSdpDualObj {r : ℕ} (b y : Fin r → ℝ) : ℝ :=
  b ⬝ᵥ y
lemma stdSdpDualObj_def {r : ℕ} (b y : Fin r → ℝ) :
    stdSdpDualObj b y = b ⬝ᵥ y := rfl
@[simp, grind =] lemma stdSdpDualObj_apply {r : ℕ} (b y : Fin r → ℝ) :
    stdSdpDualObj b y = b ⬝ᵥ y := rfl

/-- Primal feasibility of `X` for a standard-form SDP with equality data `(A, b)`:
`X` is positive semidefinite and satisfies `⟨A_i, X⟩ = b_i` for every `i`. -/
def IsStdSdpPrimalFeasible {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (b : Fin r → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ ∀ i : Fin r, frobInner (A i) X = b i
lemma isStdSdpPrimalFeasible_def {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin r → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsStdSdpPrimalFeasible A b X = (X.PosSemidef ∧ ∀ i : Fin r, frobInner (A i) X = b i) := rfl
@[simp, grind =] lemma isStdSdpPrimalFeasible_iff {n r : ℕ}
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (b : Fin r → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsStdSdpPrimalFeasible A b X ↔ X.PosSemidef ∧ ∀ i : Fin r, frobInner (A i) X = b i := .rfl

/-- Dual feasibility of `y` for a standard-form SDP with objective `C` and constraint matrices `A`:
`C - ∑ i, y i • A i` is positive semidefinite. -/
def IsStdSdpDualFeasible {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) : Prop :=
  (C - ∑ i : Fin r, y i • A i).PosSemidef
lemma isStdSdpDualFeasible_def {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) :
    IsStdSdpDualFeasible C A y = (C - ∑ i : Fin r, y i • A i).PosSemidef := rfl
@[simp, grind =] lemma isStdSdpDualFeasible_iff {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) :
    IsStdSdpDualFeasible C A y ↔ (C - ∑ i : Fin r, y i • A i).PosSemidef := .rfl

/-- The standard-form SDP primal feasible set is convex. -/
theorem convex_isStdSdpPrimalFeasible {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin r → ℝ) :
    Convex ℝ {X | IsStdSdpPrimalFeasible A b X} := by
  intro X₁ hX₁ X₂ hX₂ a b' ha hb hab
  refine ⟨(hX₁.1.smul ha).add (hX₂.1.smul hb), fun i ↦ ?_⟩
  rw [frobInner_add_right, frobInner_smul_right, frobInner_smul_right, hX₁.2 i, hX₂.2 i]
  calc a * b i + b' * b i = (a + b') * b i := by ring
    _ = b i := by rw [hab, one_mul]

/-- The standard-form SDP dual feasible set is convex. -/
theorem convex_isStdSdpDualFeasible {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ {y | IsStdSdpDualFeasible C A y} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isStdSdpDualFeasible_iff]
  have hcomb : C - ∑ i : Fin r, (a • y₁ + b • y₂) i • A i =
      a • (C - ∑ i : Fin r, y₁ i • A i) + b • (C - ∑ i : Fin r, y₂ i • A i) := by
    ext j k
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc C j k - (a * ∑ i, y₁ i * A i j k + b * ∑ i, y₂ i * A i j k)
        = (a + b) * C j k - (a * ∑ i, y₁ i * A i j k + b * ∑ i, y₂ i * A i j k) := by
          rw [hab, one_mul]
      _ = a * (C j k - ∑ i, y₁ i * A i j k) + b * (C j k - ∑ i, y₂ i * A i j k) := by ring
  rw [hcomb]
  exact (hy₁.smul ha).add (hy₂.smul hb)

/-- **Standard SDP duality gap identity**: for primal-feasible `X`,
`stdSdpPrimalObj C X - stdSdpDualObj b y = frobInner (C - ∑ i, y i • A i) X`. -/
theorem stdSdp_duality_gap_eq {n r : ℕ} {A : Fin r → Matrix (Fin n) (Fin n) ℝ} {b : Fin r → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsStdSdpPrimalFeasible A b X)
    (C : Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) :
    stdSdpPrimalObj C X - stdSdpDualObj b y = frobInner (C - ∑ i : Fin r, y i • A i) X := by
  rw [stdSdpPrimalObj_def, stdSdpDualObj_def, frobInner_sub_left, frobInner_sum_left, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobInner_smul_left, hX.2 i, mul_comm]

/-- **Standard SDP weak duality**: every dual-feasible `y` and primal-feasible `X` satisfy
`stdSdpDualObj b y ≤ stdSdpPrimalObj C X`. -/
theorem stdSdp_weak_duality {n r : ℕ} {A : Fin r → Matrix (Fin n) (Fin n) ℝ} {b : Fin r → ℝ}
    {C X : Matrix (Fin n) (Fin n) ℝ} {y : Fin r → ℝ}
    (hX : IsStdSdpPrimalFeasible A b X) (hy : IsStdSdpDualFeasible C A y) :
    stdSdpDualObj b y ≤ stdSdpPrimalObj C X := by
  have hnn : 0 ≤ frobInner (C - ∑ i : Fin r, y i • A i) X := frobInner_nonneg hy hX.1
  linarith [stdSdp_duality_gap_eq hX C y]

/-- Feasibility of a symmetric matrix `X` for the linear outer approximation defined by test
vectors `𝒮`: `X.IsSymm`, `⟨A_i, X⟩ = b_i`, and `0 ≤ v ⬝ᵥ (X *ᵥ v)` for all `v ∈ 𝒮`. -/
def IsSpectralLinearFeasible {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (b : Fin r → ℝ)
    (𝒮 : Set (Fin n → ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.IsSymm ∧ (∀ i : Fin r, frobInner (A i) X = b i) ∧ ∀ v ∈ 𝒮, 0 ≤ v ⬝ᵥ (X *ᵥ v)
lemma isSpectralLinearFeasible_def {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin r → ℝ) (𝒮 : Set (Fin n → ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsSpectralLinearFeasible A b 𝒮 X =
      (X.IsSymm ∧ (∀ i : Fin r, frobInner (A i) X = b i) ∧
        ∀ v ∈ 𝒮, 0 ≤ v ⬝ᵥ (X *ᵥ v)) := rfl
@[simp, grind =] lemma isSpectralLinearFeasible_iff {n r : ℕ}
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (b : Fin r → ℝ) (𝒮 : Set (Fin n → ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsSpectralLinearFeasible A b 𝒮 X ↔
      X.IsSymm ∧ (∀ i : Fin r, frobInner (A i) X = b i) ∧
        ∀ v ∈ 𝒮, 0 ≤ v ⬝ᵥ (X *ᵥ v) := .rfl

/-- Convexity of the linear outer-approximation feasible set. -/
theorem convex_isSpectralLinearFeasible {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin r → ℝ) (𝒮 : Set (Fin n → ℝ)) :
    Convex ℝ {X | IsSpectralLinearFeasible A b 𝒮 X} := by
  intro X₁ hX₁ X₂ hX₂ a b' ha hb hab
  refine ⟨(hX₁.1.smul a).add (hX₂.1.smul b'), fun i ↦ ?_, fun v hv ↦ ?_⟩
  · rw [frobInner_add_right, frobInner_smul_right, frobInner_smul_right, hX₁.2.1 i, hX₂.2.1 i]
    calc a * b i + b' * b i = (a + b') * b i := by ring
      _ = b i := by rw [hab, one_mul]
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hX₁.2.2 v hv)) (mul_nonneg hb (hX₂.2.2 v hv))

/-- **Relaxation soundness**: every primal-feasible SDP matrix is feasible for the linear outer
approximation on any set of test vectors `𝒮`. -/
theorem isSpectralLinearFeasible_of_isStdSdpPrimalFeasible {n r : ℕ}
    {A : Fin r → Matrix (Fin n) (Fin n) ℝ} {b : Fin r → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsStdSdpPrimalFeasible A b X) (𝒮 : Set (Fin n → ℝ)) :
    IsSpectralLinearFeasible A b 𝒮 X :=
  ⟨Matrix.isHermitian_iff_isSymm.mp hX.1.isHermitian, hX.2, fun v _ ↦ by
    simpa only [star_trivial] using hX.1.dotProduct_mulVec_nonneg v⟩

/-- Antitonicity of linear outer-approximation feasible sets in `𝒮`. -/
theorem isSpectralLinearFeasible_anti {n r : ℕ} {A : Fin r → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin r → ℝ} {𝒮₁ 𝒮₂ : Set (Fin n → ℝ)} (h𝒮 : 𝒮₁ ⊆ 𝒮₂)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectralLinearFeasible A b 𝒮₂ X) :
    IsSpectralLinearFeasible A b 𝒮₁ X :=
  ⟨hX.1, hX.2.1, fun v hv ↦ hX.2.2 v (h𝒮 hv)⟩

/-- Exact equivalence of standard SDP primal feasibility and linear outer-approximation
feasibility over `Set.univ`. -/
theorem isStdSdpPrimalFeasible_iff_isSpectralLinearFeasible_univ {n r : ℕ}
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (b : Fin r → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsStdSdpPrimalFeasible A b X ↔ IsSpectralLinearFeasible A b Set.univ X := by
  refine ⟨fun h ↦ isSpectralLinearFeasible_of_isStdSdpPrimalFeasible h Set.univ, fun h ↦ ?_⟩
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr h.1) fun v ↦ ?_, h.2.1⟩
  simpa only [star_trivial] using h.2.2 v trivial

/-- Any minimizer of the linear outer approximation lower-bounds every primal-feasible SDP
objective. -/
theorem stdSdp_lower_bound_of_spectralLinear {n r : ℕ}
    {A : Fin r → Matrix (Fin n) (Fin n) ℝ} {b : Fin r → ℝ}
    {C Xhat X : Matrix (Fin n) (Fin n) ℝ} {𝒮 : Set (Fin n → ℝ)}
    (hmin : ∀ X', IsSpectralLinearFeasible A b 𝒮 X' →
      stdSdpPrimalObj C Xhat ≤ stdSdpPrimalObj C X')
    (hX : IsStdSdpPrimalFeasible A b X) :
    stdSdpPrimalObj C Xhat ≤ stdSdpPrimalObj C X :=
  hmin X (isSpectralLinearFeasible_of_isStdSdpPrimalFeasible hX 𝒮)

end StandardSDP

/-! ### 2. Commuting aggregations and simultaneous diagonalization -/

section CommutingAggregation

/-- Linear aggregation `∑ i, y i • A i` of constraint matrices `A_1, ..., A_r` with weights
`y : Fin r → ℝ`. -/
def commutingAgg {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin r, y i • A i
lemma commutingAgg_def {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) :
    commutingAgg A y = ∑ i : Fin r, y i • A i := rfl
@[simp, grind =] lemma commutingAgg_apply {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (y : Fin r → ℝ) (j k : Fin n) :
    commutingAgg A y j k = ∑ i : Fin r, y i * A i j k := by
  simp [commutingAgg_def, Matrix.sum_apply]

/-- Aggregating with `0` weights produces the zero matrix. -/
@[simp] lemma commutingAgg_zero {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℝ) :
    commutingAgg A 0 = 0 := by simp [commutingAgg_def]

/-- Additivity of `commutingAgg` in the weight vector `y`. -/
lemma commutingAgg_add {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (y₁ y₂ : Fin r → ℝ) :
    commutingAgg A (y₁ + y₂) = commutingAgg A y₁ + commutingAgg A y₂ := by
  ext j k; simp [add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `commutingAgg` in the weight vector `y`. -/
lemma commutingAgg_smul {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (y : Fin r → ℝ) :
    commutingAgg A (c • y) = c • commutingAgg A y := by
  ext j k
  simp only [commutingAgg_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Symmetry of `commutingAgg A y` whenever every `A i` is symmetric. -/
theorem isSymm_commutingAgg {n r : ℕ} {A : Fin r → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (y : Fin r → ℝ) :
    (commutingAgg A y).IsSymm := by
  rw [commutingAgg_def, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (hA i).eq]

/-- Feasibility predicate for the commuting-aggregation linear program:
`C` commutes with `commutingAgg A y`. -/
def IsCommutingAggFeasible {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) : Prop :=
  Commute C (commutingAgg A y)
lemma isCommutingAggFeasible_def {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) :
    IsCommutingAggFeasible C A y = Commute C (commutingAgg A y) := rfl
@[simp, grind =] lemma isCommutingAggFeasible_iff {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) :
    IsCommutingAggFeasible C A y ↔ Commute C (commutingAgg A y) := .rfl

/-- The zero weight vector `0` is always feasible for `IsCommutingAggFeasible C A`. -/
theorem isCommutingAggFeasible_zero {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ) :
    IsCommutingAggFeasible C A 0 := by
  rw [isCommutingAggFeasible_iff, commutingAgg_zero]
  exact Commute.zero_right C

/-- `IsCommutingAggFeasible C A` is closed under addition. -/
theorem isCommutingAggFeasible_add {n r : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {A : Fin r → Matrix (Fin n) (Fin n) ℝ} {y₁ y₂ : Fin r → ℝ}
    (h₁ : IsCommutingAggFeasible C A y₁) (h₂ : IsCommutingAggFeasible C A y₂) :
    IsCommutingAggFeasible C A (y₁ + y₂) := by
  rw [isCommutingAggFeasible_iff, commutingAgg_add]
  exact h₁.add_right h₂

/-- `IsCommutingAggFeasible C A` is closed under scalar multiplication. -/
theorem isCommutingAggFeasible_smul {n r : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {A : Fin r → Matrix (Fin n) (Fin n) ℝ} (c : ℝ) {y : Fin r → ℝ}
    (hy : IsCommutingAggFeasible C A y) :
    IsCommutingAggFeasible C A (c • y) := by
  rw [isCommutingAggFeasible_iff, commutingAgg_smul]
  exact hy.smul_right c

/-- The set of feasible commuting-aggregation multipliers `{y | IsCommutingAggFeasible C A y}` as
a linear subspace of `Fin r → ℝ`. -/
def commutingAggFeasibleSubmodule {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ) : Submodule ℝ (Fin r → ℝ) where
  carrier := {y | IsCommutingAggFeasible C A y}
  zero_mem' := isCommutingAggFeasible_zero C A
  add_mem' h₁ h₂ := isCommutingAggFeasible_add h₁ h₂
  smul_mem' c _ hy := isCommutingAggFeasible_smul c hy

@[simp, grind =] lemma mem_commutingAggFeasibleSubmodule {n r : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (A : Fin r → Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) :
    y ∈ commutingAggFeasibleSubmodule C A ↔ IsCommutingAggFeasible C A y := .rfl

/-- Characterization of commuting aggregation feasibility via existence of a simultaneous
orthogonal diagonalization of `C` and `commutingAgg A y`. -/
theorem isCommutingAggFeasible_iff_exists_simultaneous_diag {n r : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {A : Fin r → Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsSymm) (hA : ∀ i, (A i).IsSymm) (y : Fin r → ℝ) :
    IsCommutingAggFeasible C A y ↔
      ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ dC dA : Fin n → ℝ,
        Qᵀ * C * Q = Matrix.diagonal dC ∧
          Qᵀ * commutingAgg A y * Q = Matrix.diagonal dA :=
  (Matrix.exists_mem_orthogonalGroup_diagonal_pair_iff_commute hC
    (isSymm_commutingAgg hA y)).symm

/-- **Simultaneous orthonormal eigenbasis for commuting aggregations**: if `C` and every `A i` are
symmetric and `IsCommutingAggFeasible C A y` holds, there exists an orthogonal matrix `Q` whose
columns form a common orthonormal eigenbasis simultaneously diagonalizing `C` and
`commutingAgg A y`. -/
theorem exists_simultaneous_eigbasis_of_commute {n r : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {A : Fin r → Matrix (Fin n) (Fin n) ℝ} {y : Fin r → ℝ}
    (hC : C.IsSymm) (hA : ∀ i, (A i).IsSymm) (hy : IsCommutingAggFeasible C A y) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ dC dA : Fin n → ℝ,
      Qᵀ * C * Q = Matrix.diagonal dC ∧
      Qᵀ * commutingAgg A y * Q = Matrix.diagonal dA ∧
      C = Q * Matrix.diagonal dC * Qᵀ ∧
      commutingAgg A y = Q * Matrix.diagonal dA * Qᵀ ∧
      (∀ j : Fin n, C *ᵥ (fun i ↦ Q i j) = dC j • (fun i ↦ Q i j)) ∧
      (∀ j : Fin n, commutingAgg A y *ᵥ (fun i ↦ Q i j) = dA j • (fun i ↦ Q i j)) := by
  have hSymmSet :
      ∀ M ∈ ({C, commutingAgg A y} : Set (Matrix (Fin n) (Fin n) ℝ)), M.IsSymm := by
    rintro M (rfl | rfl)
    · exact hC
    · exact isSymm_commutingAgg hA y
  have hcommSet :
      ({C, commutingAgg A y} : Set (Matrix (Fin n) (Fin n) ℝ)).Pairwise Commute := by
    rintro M hM N hN hne
    rcases hM with rfl | rfl <;> rcases hN with rfl | rfl
    · exact absurd rfl hne
    · exact hy
    · exact hy.symm
    · exact absurd rfl hne
  obtain ⟨Q, hQ, hspec⟩ :=
    Matrix.exists_orthonormal_eigenvectors_of_isSymm_commute hSymmSet hcommSet
  obtain ⟨dC, hCeq, hCeig⟩ := hspec C (by simp)
  obtain ⟨dA, hAeq, hAeig⟩ := hspec (commutingAgg A y) (by simp)
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have hdiag : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      M = Q * Matrix.diagonal d * Qᵀ → Qᵀ * M * Q = Matrix.diagonal d := fun M d hM ↦ by
    calc Qᵀ * M * Q = (Qᵀ * Q) * Matrix.diagonal d * (Qᵀ * Q) := by
          rw [hM]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
  exact ⟨Q, hQ, dC, dA, hdiag C dC hCeq, hdiag (commutingAgg A y) dA hAeq,
    hCeq, hAeq, hCeig, hAeig⟩

/-- Full simultaneous orthogonal diagonalizability of `{C} ∪ Set.range A` if and only if
the family commutes pairwise. -/
theorem exists_simultaneous_diag_full_iff {n r : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {A : Fin r → Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsSymm) (hA : ∀ i, (A i).IsSymm) :
    (∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ M ∈ ({C} ∪ Set.range A : Set (Matrix (Fin n) (Fin n) ℝ)),
        ∃ d : Fin n → ℝ, Qᵀ * M * Q = Matrix.diagonal d) ↔
      ({C} ∪ Set.range A : Set (Matrix (Fin n) (Fin n) ℝ)).Pairwise Commute := by
  refine Matrix.exists_mem_orthogonalGroup_forall_diagonal_iff_pairwise_commute ?_
  rintro M (rfl | ⟨i, rfl⟩) <;> [exact hC; exact hA i]

private lemma frobInner_diag_proj_eq {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) {dM : Fin n → ℝ}
    (hM_diag : Qᵀ * M * Q = Matrix.diagonal dM) (X : Matrix (Fin n) (Fin n) ℝ) :
    let dX : Fin n → ℝ := fun j ↦ (fun k : Fin n ↦ Q k j) ⬝ᵥ (X *ᵥ fun k : Fin n ↦ Q k j)
    frobInner M (Q * Matrix.diagonal dX * Qᵀ) = frobInner M X := by
  intro dX
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hMt_diag : Qᵀ * Mᵀ * Q = Matrix.diagonal dM := by
    have htr := congrArg Matrix.transpose hM_diag
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using htr
  have hlhs : frobInner M (Q * Matrix.diagonal dX * Qᵀ) = ∑ j : Fin n, dM j * dX j := by
    rw [frobInner_comm, frobInner_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hMt_diag]
    simp [Matrix.trace, Matrix.diag_apply]
  have hrhs : frobInner M X = ∑ j : Fin n, dM j * dX j := by
    have h1 : Mᵀ * X = (Mᵀ * (Q * Qᵀ)) * X * (Q * Qᵀ) := by
      rw [hQQt, Matrix.mul_one, Matrix.mul_one]
    rw [frobInner_comm, frobInner_def, Matrix.trace_mul_comm, h1]
    have h2 : (Mᵀ * (Q * Qᵀ)) * X * (Q * Qᵀ) = ((Mᵀ * Q) * (Qᵀ * X * Q)) * Qᵀ := by
      simp only [Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_cycle, ← Matrix.mul_assoc Qᵀ Mᵀ Q, hMt_diag]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [dX, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hlhs, hrhs]

/-- **Exactness of the spectral linear relaxation under simultaneous diagonalizability**
(Section 4): if an orthogonal matrix `Q` simultaneously diagonalizes `C` and all constraint
matrices `A_1, ..., A_r`, then setting `𝒮` to the columns of `Q` makes the spectral linear
relaxation exact — every linear-relaxation feasible `X` projects to a standard-SDP primal feasible
`Xtilde` with identical objective value, so the infimum objective values match. -/
theorem spectralLinear_exact_of_simultaneous_diag {n r : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {A : Fin r → Matrix (Fin n) (Fin n) ℝ} (b : Fin r → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {dC : Fin n → ℝ} {dA : Fin r → Fin n → ℝ}
    (hC_diag : Qᵀ * C * Q = Matrix.diagonal dC)
    (hA_diag : ∀ i : Fin r, Qᵀ * A i * Q = Matrix.diagonal (dA i)) :
    let 𝒮 : Set (Fin n → ℝ) := Set.range (fun j : Fin n ↦ fun k : Fin n ↦ Q k j)
    (∀ X, IsSpectralLinearFeasible A b 𝒮 X →
      ∃ Xtilde, IsStdSdpPrimalFeasible A b Xtilde ∧
        stdSdpPrimalObj C Xtilde = stdSdpPrimalObj C X) ∧
    sInf (stdSdpPrimalObj C '' {X | IsSpectralLinearFeasible A b 𝒮 X}) =
      sInf (stdSdpPrimalObj C '' {X | IsStdSdpPrimalFeasible A b X}) := by
  intro 𝒮
  have hproj : ∀ X, IsSpectralLinearFeasible A b 𝒮 X →
      ∃ Xtilde, IsStdSdpPrimalFeasible A b Xtilde ∧
        stdSdpPrimalObj C Xtilde = stdSdpPrimalObj C X := by
    intro X hX
    let dX : Fin n → ℝ := fun j ↦ (fun k : Fin n ↦ Q k j) ⬝ᵥ (X *ᵥ fun k : Fin n ↦ Q k j)
    let Xtilde : Matrix (Fin n) (Fin n) ℝ := Q * Matrix.diagonal dX * Qᵀ
    have hdX_nonneg : ∀ j : Fin n, 0 ≤ dX j := fun j ↦ hX.2.2 _ ⟨j, rfl⟩
    have hdiag_psd : (Matrix.diagonal dX).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr hdX_nonneg
    have hXtilde_psd : Xtilde.PosSemidef := by
      have hconj : (Qᵀᴴ * Matrix.diagonal dX * Qᵀ).PosSemidef :=
        hdiag_psd.conjTranspose_mul_mul_same Qᵀ
      simpa [Xtilde, Matrix.conjTranspose_eq_transpose_of_trivial] using hconj
    refine ⟨Xtilde, ⟨hXtilde_psd, fun i ↦ ?_⟩, ?_⟩
    · rw [frobInner_diag_proj_eq hQ (hA_diag i) X, hX.2.1 i]
    · simp only [stdSdpPrimalObj_def]
      exact frobInner_diag_proj_eq hQ hC_diag X
  refine ⟨hproj, ?_⟩
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨Xtilde, hXtilde, hobj⟩ := hproj X hX
    exact ⟨Xtilde, hXtilde, hobj⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, isSpectralLinearFeasible_of_isStdSdpPrimalFeasible hX 𝒮, rfl⟩

end CommutingAggregation

/-! ### 3. Second-order cones, rotated cones, and 2x2 minor cuts -/

section SecondOrderCones

/-- Membership of `(r, t)` in the `(1 + n)`-dimensional Lorentz second-order cone
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n))`, recalling
`ProperCone.memLorentzCone`. -/
abbrev memLorentzCone {n : ℕ} (r : ℝ) (t : Fin n → ℝ) : Prop :=
  ProperCone.memLorentzCone r t

lemma memLorentzCone_def {n : ℕ} (r : ℝ) (t : Fin n → ℝ) :
    memLorentzCone r t =
      (WithLp.toLp 2 (r, (WithLp.toLp 2 t : EuclideanSpace ℝ (Fin n))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n))) :=
  ProperCone.memLorentzCone_def r t

/-- Membership in `memLorentzCone r t` is equivalent to `√(∑ i, (t i) ^ 2) ≤ r`. -/
theorem memLorentzCone_iff {n : ℕ} (r : ℝ) (t : Fin n → ℝ) :
    memLorentzCone r t ↔ √(∑ i : Fin n, (t i) ^ 2) ≤ r :=
  ProperCone.memLorentzCone_iff r t

/-- Squared-inequality characterization of `memLorentzCone r t`:
`0 ≤ r ∧ ∑ i, (t i) ^ 2 ≤ r ^ 2`. -/
theorem memLorentzCone_iff_sq {n : ℕ} (r : ℝ) (t : Fin n → ℝ) :
    memLorentzCone r t ↔ 0 ≤ r ∧ ∑ i : Fin n, (t i) ^ 2 ≤ r ^ 2 :=
  ProperCone.memLorentzCone_iff_sq r t

/-- Membership of `(r, s, t)` in the `(2 + n)`-dimensional rotated second-order cone
`ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin n))`, recalling
`ProperCone.memRotatedSOC`. -/
abbrev memRotatedSOC {n : ℕ} (r s : ℝ) (t : Fin n → ℝ) : Prop :=
  ProperCone.memRotatedSOC r s t

lemma memRotatedSOC_def {n : ℕ} (r s : ℝ) (t : Fin n → ℝ) :
    memRotatedSOC r s t =
      (WithLp.toLp 2
          (WithLp.toLp 2 (r, s), (WithLp.toLp 2 t : EuclideanSpace ℝ (Fin n))) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin n))) :=
  ProperCone.memRotatedSOC_def r s t

/-- Characterization of `memRotatedSOC r s t` as `0 ≤ r ∧ 0 ≤ s ∧ ∑ i, (t i) ^ 2 ≤ 2 * r * s`. -/
theorem memRotatedSOC_iff {n : ℕ} (r s : ℝ) (t : Fin n → ℝ) :
    memRotatedSOC r s t ↔ 0 ≤ r ∧ 0 ≤ s ∧ ∑ i : Fin n, (t i) ^ 2 ≤ 2 * r * s :=
  ProperCone.memRotatedSOC_iff r s t

/-- Equivalence between `memRotatedSOC r s ![t]` and `memRotatedSOC3 r s t`. -/
theorem memRotatedSOC_fin_one_iff_memRotatedSOC3 (r s t : ℝ) :
    memRotatedSOC r s ![t] ↔ memRotatedSOC3 r s t :=
  Iff.rfl

/-- **Invertible linear equivalence between rotated and standard second-order cones**:
`(r, s, t) ∈ V^{2+n}` if and only if `(r + s, Fin.cons (r - s) (√2 • t)) ∈ L^{2+n}`, recalling
`ProperCone.memRotatedSOC_iff_memLorentzCone`. -/
theorem memRotatedSOC_iff_memLorentzCone {n : ℕ} (r s : ℝ) (t : Fin n → ℝ) :
    memRotatedSOC r s t ↔ memLorentzCone (r + s) (Fin.cons (r - s) (√2 • t)) :=
  ProperCone.memRotatedSOC_iff_memLorentzCone r s t

/-- Literal squared-norm predicate `∑ i, (t i) ^ 2 ≤ r` (`r ≥ ‖t‖₂²`). -/
def IsLiteralSquaredLorentz {n : ℕ} (r : ℝ) (t : Fin n → ℝ) : Prop :=
  ∑ i : Fin n, (t i) ^ 2 ≤ r
lemma isLiteralSquaredLorentz_def {n : ℕ} (r : ℝ) (t : Fin n → ℝ) :
    IsLiteralSquaredLorentz r t = (∑ i : Fin n, (t i) ^ 2 ≤ r) := rfl
@[simp, grind =] lemma isLiteralSquaredLorentz_iff {n : ℕ} (r : ℝ) (t : Fin n → ℝ) :
    IsLiteralSquaredLorentz r t ↔ ∑ i : Fin n, (t i) ^ 2 ≤ r := .rfl

/-- **Formalization note counterexample for the squared-norm Lorentz cone typo**:
`(1, 1 / 2, ![1])` belongs to `memRotatedSOC`, while its linear image under
`(r, s, t) ↦ (r + s, Fin.cons (r - s) (√2 • t))` fails `IsLiteralSquaredLorentz`; moreover,
`IsLiteralSquaredLorentz` is not closed under positive scalar multiplication (`2 • (1, ![1])`). -/
theorem lorentz_squared_norm_counterexample :
    memRotatedSOC (1 : ℝ) (1 / 2) ![1] ∧
      ¬ IsLiteralSquaredLorentz (1 + 1 / 2) (Fin.cons (1 - 1 / 2) (√2 • ![1])) ∧
      IsLiteralSquaredLorentz (1 : ℝ) ![1] ∧
      ¬ IsLiteralSquaredLorentz (2 * (1 : ℝ)) ((2 : ℝ) • ![1]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [memRotatedSOC_iff]; norm_num [Fin.sum_univ_one]
  · have h1 : (Fin.cons (1 - 1 / 2) (√2 • ![1]) : Fin 2 → ℝ) 1 = √2 := by simp
    rw [isLiteralSquaredLorentz_iff, Fin.sum_univ_two, Fin.cons_zero, h1, Real.sq_sqrt zero_le_two]
    norm_num
  · rw [isLiteralSquaredLorentz_iff]; norm_num [Fin.sum_univ_one]
  · rw [isLiteralSquaredLorentz_iff]; norm_num [Fin.sum_univ_one]

/-- **`2 × 2` principal minor rotated second-order cone cut**: every `X.PosSemidef` satisfies
`memRotatedSOC (X i i) (X j j) ![√2 * X i j]`, recalling `Matrix.minor_rsoc_of_posSemidef`. -/
theorem minor_rsoc_of_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef)
    (i j : Fin n) :
    memRotatedSOC (X i i) (X j j) ![√2 * X i j] :=
  Matrix.minor_rsoc_of_posSemidef hX i j

/-- Equivalence between a `2 × 2` minor rotated SOC cut and the standard SOC cut, recalling
`Matrix.minor_rsoc_iff_soc_cut`. -/
theorem minor_rsoc_iff_soc_cut {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    memRotatedSOC (X i i) (X j j) ![√2 * X i j] ↔
      memLorentzCone (X i i + X j j) ![2 * X i j, X i i - X j j] :=
  Matrix.minor_rsoc_iff_soc_cut X i j

/-- **`2 × 2` principal minor second-order cone cut**: every `X.PosSemidef` satisfies both
`memLorentzCone (X i i + X j j) ![2 * X i j, X i i - X j j]` and
`√((2 * X i j) ^ 2 + (X i i - X j j) ^ 2) ≤ X i i + X j j`, recalling
`Matrix.minor_soc_cut_of_posSemidef`. -/
theorem minor_soc_cut_of_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef)
    (i j : Fin n) :
    memLorentzCone (X i i + X j j) ![2 * X i j, X i i - X j j] ∧
      √((2 * X i j) ^ 2 + (X i i - X j j) ^ 2) ≤ X i i + X j j :=
  Matrix.minor_soc_cut_of_posSemidef hX i j

end SecondOrderCones

/-! ### 4. Continuous QCQP, Shor SDP, and Shor-SOC relaxations -/

section ShorRelaxation

/-- Continuous quadratically constrained quadratic program (`QCQP`) in `n` real variables with `r`
quadratic inequality constraints. -/
structure QCQP (n r : ℕ) where
  /-- Symmetric objective quadratic matrix `C`. -/
  C : Matrix (Fin n) (Fin n) ℝ
  /-- Proof that `C` is symmetric. -/
  hC : C.IsSymm
  /-- Linear objective vector `d_0` (entering as `2 d_0ᵀ x`). -/
  d0 : Fin n → ℝ
  /-- Symmetric quadratic constraint matrices `A_1, ..., A_r`. -/
  A : Fin r → Matrix (Fin n) (Fin n) ℝ
  /-- Proof that every `A_i` is symmetric. -/
  hA : ∀ i, (A i).IsSymm
  /-- Linear constraint vectors `d_1, ..., d_r` (entering as `2 d_iᵀ x`). -/
  d : Fin r → Fin n → ℝ
  /-- Right-hand side bounds `b_1, ..., b_r`. -/
  b : Fin r → ℝ

/-- Feasibility of `x : Fin n → ℝ` for `P : QCQP n r`. -/
def QCQP.IsFeasible {n r : ℕ} (P : QCQP n r) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin r, x ⬝ᵥ (P.A i *ᵥ x) + 2 * (P.d i ⬝ᵥ x) ≤ P.b i
lemma QCQP.isFeasible_def {n r : ℕ} (P : QCQP n r) (x : Fin n → ℝ) :
    P.IsFeasible x = ∀ i : Fin r, x ⬝ᵥ (P.A i *ᵥ x) + 2 * (P.d i ⬝ᵥ x) ≤ P.b i := rfl
@[simp, grind =] lemma QCQP.isFeasible_iff {n r : ℕ} (P : QCQP n r) (x : Fin n → ℝ) :
    P.IsFeasible x ↔ ∀ i : Fin r, x ⬝ᵥ (P.A i *ᵥ x) + 2 * (P.d i ⬝ᵥ x) ≤ P.b i := .rfl

/-- Objective value `xᵀ C x + 2 d_0ᵀ x` of `P : QCQP n r`. -/
def QCQP.obj {n r : ℕ} (P : QCQP n r) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (P.C *ᵥ x) + 2 * (P.d0 ⬝ᵥ x)
lemma QCQP.obj_def {n r : ℕ} (P : QCQP n r) (x : Fin n → ℝ) :
    P.obj x = x ⬝ᵥ (P.C *ᵥ x) + 2 * (P.d0 ⬝ᵥ x) := rfl
@[simp, grind =] lemma QCQP.obj_apply {n r : ℕ} (P : QCQP n r) (x : Fin n → ℝ) :
    P.obj x = x ⬝ᵥ (P.C *ᵥ x) + 2 * (P.d0 ⬝ᵥ x) := rfl

/-- Optimality of `x` for `P : QCQP n r`. -/
def QCQP.IsOptimal {n r : ℕ} (P : QCQP n r) (x : Fin n → ℝ) : Prop :=
  P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x'
lemma QCQP.isOptimal_def {n r : ℕ} (P : QCQP n r) (x : Fin n → ℝ) :
    P.IsOptimal x = (P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x') := rfl
@[simp, grind =] lemma QCQP.isOptimal_iff {n r : ℕ} (P : QCQP n r) (x : Fin n → ℝ) :
    P.IsOptimal x ↔ P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x' := .rfl

/-- Feasibility of `(X, x)` for the repaired Shor SDP relaxation of `P : QCQP n r`. -/
def QCQP.IsShorFeasible {n r : ℕ} (P : QCQP n r) (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin r, frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧
    (X - Matrix.vecMulVec x x).PosSemidef
lemma QCQP.isShorFeasible_def {n r : ℕ} (P : QCQP n r) (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    P.IsShorFeasible X x =
      ((∀ i : Fin r, frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧
        (X - Matrix.vecMulVec x x).PosSemidef) := rfl
@[simp, grind =] lemma QCQP.isShorFeasible_iff {n r : ℕ} (P : QCQP n r)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsShorFeasible X x ↔
      (∀ i : Fin r, frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧
        (X - Matrix.vecMulVec x x).PosSemidef := .rfl

/-- Repaired Shor SDP objective `⟨C, X⟩ + 2 d_0ᵀ x` of `P : QCQP n r`. -/
def QCQP.shorObj {n r : ℕ} (P : QCQP n r) (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  frobInner P.C X + 2 * (P.d0 ⬝ᵥ x)
lemma QCQP.shorObj_def {n r : ℕ} (P : QCQP n r) (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.shorObj X x = frobInner P.C X + 2 * (P.d0 ⬝ᵥ x) := rfl
@[simp, grind =] lemma QCQP.shorObj_apply {n r : ℕ} (P : QCQP n r)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.shorObj X x = frobInner P.C X + 2 * (P.d0 ⬝ᵥ x) := rfl

/-- Feasibility of `(X, x)` for the repaired Shor-SOC relaxation of `P : QCQP n r` over test
vectors `𝒮`. -/
def QCQP.IsShorSOCFeasible {n r : ℕ} (P : QCQP n r) (𝒮 : Set (Fin n → ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  X.IsSymm ∧
    (∀ i : Fin r, frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧
    ∀ v ∈ 𝒮, 0 ≤ v ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ v)
lemma QCQP.isShorSOCFeasible_def {n r : ℕ} (P : QCQP n r) (𝒮 : Set (Fin n → ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsShorSOCFeasible 𝒮 X x =
      (X.IsSymm ∧
        (∀ i : Fin r, frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧
        ∀ v ∈ 𝒮, 0 ≤ v ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ v)) := rfl
@[simp, grind =] lemma QCQP.isShorSOCFeasible_iff {n r : ℕ} (P : QCQP n r)
    (𝒮 : Set (Fin n → ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsShorSOCFeasible 𝒮 X x ↔
      X.IsSymm ∧
        (∀ i : Fin r, frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧
        ∀ v ∈ 𝒮, 0 ≤ v ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ v) := .rfl

/-- Objective equality `P.shorObj (vecMulVec x x) x = P.obj x`. -/
theorem QCQP.shorObj_vecMulVec {n r : ℕ} (P : QCQP n r) (x : Fin n → ℝ) :
    P.shorObj (Matrix.vecMulVec x x) x = P.obj x := by
  rw [QCQP.shorObj_def, QCQP.obj_def, frobInner_vecMulVec P.hC]

/-- Every `QCQP`-feasible point lifts to `(x xᵀ, x)` in the Shor SDP relaxation. -/
theorem QCQP.isShorFeasible_vecMulVec {n r : ℕ} {P : QCQP n r} {x : Fin n → ℝ}
    (hx : P.IsFeasible x) :
    P.IsShorFeasible (Matrix.vecMulVec x x) x := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [frobInner_vecMulVec (P.hA i)]; exact hx i
  · rw [sub_self]; exact Matrix.PosSemidef.zero

/-- Every Shor-SDP feasible pair `(X, x)` is Shor-SOC feasible for every `𝒮`. -/
theorem QCQP.isShorSOCFeasible_of_isShorFeasible {n r : ℕ} {P : QCQP n r}
    {X : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (hX : P.IsShorFeasible X x)
    (𝒮 : Set (Fin n → ℝ)) :
    P.IsShorSOCFeasible 𝒮 X x :=
  ⟨isSymm_of_posSemidef_sub_vecMulVec hX.2, hX.1, fun v _ ↦ by
    simpa only [star_trivial] using hX.2.dotProduct_mulVec_nonneg v⟩

/-- Every `QCQP`-feasible point lifts to `(x xᵀ, x)` in the Shor-SOC relaxation. -/
theorem QCQP.isShorSOCFeasible_vecMulVec {n r : ℕ} {P : QCQP n r} {x : Fin n → ℝ}
    (hx : P.IsFeasible x) (𝒮 : Set (Fin n → ℝ)) :
    P.IsShorSOCFeasible 𝒮 (Matrix.vecMulVec x x) x :=
  QCQP.isShorSOCFeasible_of_isShorFeasible (QCQP.isShorFeasible_vecMulVec hx) 𝒮

/-- Exact equivalence of `QCQP.IsShorFeasible` and `QCQP.IsShorSOCFeasible Set.univ`. -/
theorem QCQP.isShorFeasible_iff_isShorSOCFeasible_univ {n r : ℕ} (P : QCQP n r)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsShorFeasible X x ↔ P.IsShorSOCFeasible Set.univ X x := by
  refine ⟨fun h ↦ QCQP.isShorSOCFeasible_of_isShorFeasible h Set.univ, fun h ↦ ⟨h.2.1, ?_⟩⟩
  have hsymm : (X - Matrix.vecMulVec x x).IsSymm :=
    h.1.sub (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm])
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  simpa only [star_trivial] using h.2.2 v trivial

/-- Any Shor-SDP minimizer lower-bounds every `QCQP`-feasible objective value. -/
theorem QCQP.shor_lower_bound {n r : ℕ} {P : QCQP n r} {Xbar : Matrix (Fin n) (Fin n) ℝ}
    {xbar x : Fin n → ℝ}
    (hmin : ∀ X' x', P.IsShorFeasible X' x' → P.shorObj Xbar xbar ≤ P.shorObj X' x')
    (hx : P.IsFeasible x) :
    P.shorObj Xbar xbar ≤ P.obj x := by
  simpa only [QCQP.shorObj_vecMulVec] using
    hmin (Matrix.vecMulVec x x) x (QCQP.isShorFeasible_vecMulVec hx)

/-- Any Shor-SOC minimizer lower-bounds every `QCQP`-feasible objective value. -/
theorem QCQP.shorSOC_lower_bound {n r : ℕ} {P : QCQP n r} {𝒮 : Set (Fin n → ℝ)}
    {Xbar : Matrix (Fin n) (Fin n) ℝ} {xbar x : Fin n → ℝ}
    (hmin : ∀ X' x', P.IsShorSOCFeasible 𝒮 X' x' → P.shorObj Xbar xbar ≤ P.shorObj X' x')
    (hx : P.IsFeasible x) :
    P.shorObj Xbar xbar ≤ P.obj x := by
  simpa only [QCQP.shorObj_vecMulVec] using
    hmin (Matrix.vecMulVec x x) x (QCQP.isShorSOCFeasible_vecMulVec hx 𝒮)

/-- Literal printed Shor SDP feasibility missing the factor of `2` on `P.d i ⬝ᵥ x`. -/
def QCQP.IsLiteralShorFeasible {n r : ℕ} (P : QCQP n r) (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin r, frobInner (P.A i) X + P.d i ⬝ᵥ x ≤ P.b i) ∧
    (X - Matrix.vecMulVec x x).PosSemidef

/-- Literal printed Shor SDP objective missing the factor of `2` on `P.d0 ⬝ᵥ x`. -/
def QCQP.literalShorObj {n r : ℕ} (P : QCQP n r) (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  frobInner P.C X + P.d0 ⬝ᵥ x

/-- **Erratum counterexample for the literal printed Shor SDP**:
omitting the factor of `2` from the linear objective and constraint terms breaks relaxation
soundness in both directions:
1. For `n = 1, r = 0, C = !![1], d0 = ![1]`, `![-1]` is `QCQP`-feasible with objective `-1`,
   while every literally Shor-feasible `(X, x)` has `literalShorObj X x ≥ -1 / 4 > -1`.
2. For `n = 1, r = 1, C = !![1], d0 = ![1], A_0 = 0, d_0 = ![-1], b_0 = -2`, `![1]` is
   `QCQP`-feasible with objective `3`, yet `(!![1], ![1])` is rejected by `IsLiteralShorFeasible`
   and every literally Shor-feasible `(X, x)` satisfies `6 ≤ literalShorObj X x`. -/
theorem shor_missing_two_counterexample :
    (∃ P : QCQP 1 0,
      P.IsFeasible ![-1] ∧ P.obj ![-1] = -1 ∧
        P.IsLiteralShorFeasible !![1 / 4] ![-1 / 2] ∧
        ∀ X x, P.IsLiteralShorFeasible X x → (-1 / 4 : ℝ) ≤ P.literalShorObj X x) ∧
    (∃ Q : QCQP 1 1,
      Q.IsFeasible ![1] ∧ ¬ Q.IsLiteralShorFeasible !![1] ![1] ∧ Q.obj ![1] = 3 ∧
        Q.IsLiteralShorFeasible !![4] ![2] ∧
        ∀ X x, Q.IsLiteralShorFeasible X x → (6 : ℝ) ≤ Q.literalShorObj X x) := by
  let P : QCQP 1 0 :=
    { C := !![1], hC := by ext i j; fin_cases i; fin_cases j; rfl
      d0 := ![1], A := Fin.elim0, hA := fun i ↦ Fin.elim0 i, d := Fin.elim0, b := Fin.elim0 }
  let Q : QCQP 1 1 :=
    { C := !![1], hC := by ext i j; fin_cases i; fin_cases j; rfl
      d0 := ![1], A := fun _ ↦ 0, hA := fun _ ↦ Matrix.isSymm_zero
      d := fun _ ↦ ![-1], b := fun _ ↦ -2 }
  refine ⟨⟨P, fun i ↦ Fin.elim0 i, ?_, ⟨fun i ↦ Fin.elim0 i, ?_⟩, fun X x hX ↦ ?_⟩,
      ⟨Q, fun i ↦ ?_, fun hlit ↦ ?_, ?_, ⟨fun i ↦ ?_, ?_⟩, fun X x hX ↦ ?_⟩⟩
  · norm_num [P, QCQP.obj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
  · have hsub : (!![(1 : ℝ) / 4] - Matrix.vecMulVec ![-1 / 2] ![-1 / 2]) = 0 := by
      ext i j; fin_cases i; fin_cases j; norm_num [Matrix.vecMulVec_apply]
    rw [hsub]
    exact Matrix.PosSemidef.zero
  · have hdiag : (0 : ℝ) ≤ (X - Matrix.vecMulVec x x) 0 0 := hX.2.diag_nonneg
    change 0 ≤ X 0 0 - x 0 * x 0 at hdiag
    have hobj : P.literalShorObj X x = X 0 0 + x 0 := by
      rw [QCQP.literalShorObj, frobInner_eq_sum]; norm_num [P, dotProduct, Fin.sum_univ_one]
    nlinarith [sq_nonneg (x 0 + 1 / 2)]
  · fin_cases i; norm_num [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
  · have hineq := hlit.1 0
    rw [frobInner_eq_sum] at hineq; norm_num [Q, dotProduct, Fin.sum_univ_one] at hineq
  · norm_num [Q, QCQP.obj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
  · fin_cases i; rw [frobInner_eq_sum]; norm_num [Q, dotProduct, Fin.sum_univ_one]
  · have hsub : (!![(4 : ℝ)] - Matrix.vecMulVec ![2] ![2]) = 0 := by
      ext i j; fin_cases i; fin_cases j; norm_num [Matrix.vecMulVec_apply]
    rw [hsub]
    exact Matrix.PosSemidef.zero
  · have hineq := hX.1 0
    rw [frobInner_eq_sum] at hineq; norm_num [Q, dotProduct, Fin.sum_univ_one] at hineq
    have hdiag : (0 : ℝ) ≤ (X - Matrix.vecMulVec x x) 0 0 := hX.2.diag_nonneg
    change 0 ≤ X 0 0 - x 0 * x 0 at hdiag
    have hobj : Q.literalShorObj X x = X 0 0 + x 0 := by
      rw [QCQP.literalShorObj, frobInner_eq_sum]; norm_num [Q, dotProduct, Fin.sum_univ_one]
    nlinarith

end ShorRelaxation

/-! ### 5. SOC(S, T) relaxation of BSDPs and cut-refinement / lazy-cut invariants -/

section SOCBSDPRelaxation

/-- Feasibility of `(X, x)` for the second-order cone outer approximation `SOC(𝒮, 𝒯)` of
`P : BQCQP n r q` (using the repaired linear term `2 * (P.d i ⬝ᵥ x)`). -/
def BQCQP.IsSOCBSDPFeasible {n r q : ℕ} (P : BQCQP n r q) (𝒮 : Set (Fin n → ℝ))
    (𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  X.IsSymm ∧
    (∀ i : Fin r, frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧
    P.D *ᵥ x = P.t ∧
    X.diag = x ∧
    UnitCommitment.IsBinaryVec x ∧
    (∀ v ∈ 𝒮, 0 ≤ v ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ v)) ∧
    (∀ T ∈ 𝒯, 0 ≤ ((Matrix.blockBorder X x 1)ᵀ * T).trace)
lemma BQCQP.isSOCBSDPFeasible_def {n r q : ℕ} (P : BQCQP n r q) (𝒮 : Set (Fin n → ℝ))
    (𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsSOCBSDPFeasible 𝒮 𝒯 X x =
      (X.IsSymm ∧
        (∀ i : Fin r, frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧
        P.D *ᵥ x = P.t ∧
        X.diag = x ∧
        UnitCommitment.IsBinaryVec x ∧
        (∀ v ∈ 𝒮, 0 ≤ v ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ v)) ∧
        (∀ T ∈ 𝒯, 0 ≤ ((Matrix.blockBorder X x 1)ᵀ * T).trace)) := rfl
@[simp, grind =] lemma BQCQP.isSOCBSDPFeasible_iff {n r q : ℕ} (P : BQCQP n r q)
    (𝒮 : Set (Fin n → ℝ)) (𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsSOCBSDPFeasible 𝒮 𝒯 X x ↔
      X.IsSymm ∧
        (∀ i : Fin r, frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧
        P.D *ᵥ x = P.t ∧
        X.diag = x ∧
        UnitCommitment.IsBinaryVec x ∧
        (∀ v ∈ 𝒮, 0 ≤ v ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ v)) ∧
        (∀ T ∈ 𝒯, 0 ≤ ((Matrix.blockBorder X x 1)ᵀ * T).trace) := .rfl

/-- Optimality of `(X, x)` for the `SOC(𝒮, 𝒯)` relaxation of `P : BQCQP n r q`. -/
def BQCQP.IsSOCBSDPOptimal {n r q : ℕ} (P : BQCQP n r q) (𝒮 : Set (Fin n → ℝ))
    (𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  P.IsSOCBSDPFeasible 𝒮 𝒯 X x ∧
    ∀ X' x', P.IsSOCBSDPFeasible 𝒮 𝒯 X' x' → P.bsdpObj X x ≤ P.bsdpObj X' x'
lemma BQCQP.isSOCBSDPOptimal_def {n r q : ℕ} (P : BQCQP n r q) (𝒮 : Set (Fin n → ℝ))
    (𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsSOCBSDPOptimal 𝒮 𝒯 X x =
      (P.IsSOCBSDPFeasible 𝒮 𝒯 X x ∧
        ∀ X' x', P.IsSOCBSDPFeasible 𝒮 𝒯 X' x' → P.bsdpObj X x ≤ P.bsdpObj X' x') := rfl
@[simp, grind =] lemma BQCQP.isSOCBSDPOptimal_iff {n r q : ℕ} (P : BQCQP n r q)
    (𝒮 : Set (Fin n → ℝ)) (𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsSOCBSDPOptimal 𝒮 𝒯 X x ↔
      P.IsSOCBSDPFeasible 𝒮 𝒯 X x ∧
        ∀ X' x', P.IsSOCBSDPFeasible 𝒮 𝒯 X' x' → P.bsdpObj X x ≤ P.bsdpObj X' x' := .rfl

private lemma dotProduct_vecMulVec_mulVec {n : ℕ} (v x : Fin n → ℝ) :
    v ⬝ᵥ (Matrix.vecMulVec x x *ᵥ v) = (v ⬝ᵥ x) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Rotated SOC characterization of quadratic Schur cuts**:
`0 ≤ v ⬝ᵥ ((X - x xᵀ) *ᵥ v)` holds if and only if `(1 / 2, vᵀ X v, vᵀ x)` belongs to the
rotated second-order cone. -/
theorem soc_cut_iff_rotatedSOC {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (x v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ v) ↔
      memRotatedSOC (1 / 2) (v ⬝ᵥ (X *ᵥ v)) ![v ⬝ᵥ x] := by
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_mulVec, memRotatedSOC_iff,
    Fin.sum_univ_one, Matrix.cons_val_fin_one]
  exact ⟨fun h ↦ ⟨by norm_num, by linarith [sq_nonneg (v ⬝ᵥ x)], by linarith⟩,
    fun ⟨_, _, h⟩ ↦ by linarith⟩

/-- **Relaxation soundness**: whenever every `T ∈ 𝒯` is positive semidefinite, every
BSDP-feasible `(X, x)` is feasible for `SOC(𝒮, 𝒯)`. -/
theorem isSOCBSDPFeasible_of_isBSDPFeasible {n r q : ℕ} {P : BQCQP n r q}
    {𝒮 : Set (Fin n → ℝ)} {𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef) {X : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hX : P.IsBSDPFeasible X x) :
    P.IsSOCBSDPFeasible 𝒮 𝒯 X x := by
  have hSymm : X.IsSymm := isSymm_of_posSemidef_sub_vecMulVec hX.2.2.1
  have hblk_psd : (Matrix.blockBorder X x 1).PosSemidef :=
    (posSemidef_blockBorder_one_iff X x).mpr hX.2.2.1
  have hblk_symm : (Matrix.blockBorder X x 1).IsSymm :=
    (Matrix.isSymm_blockBorder_iff X x 1).mpr hSymm
  refine ⟨hSymm, hX.1, hX.2.1, hX.2.2.2.1, hX.2.2.2.2, fun v _ ↦ ?_, fun T hT ↦ ?_⟩
  · simpa only [star_trivial] using hX.2.2.1.dotProduct_mulVec_nonneg v
  · rw [hblk_symm.eq]
    exact hblk_psd.trace_mul_nonneg (h𝒯 T hT)

/-- Antitonicity of `BQCQP.IsSOCBSDPFeasible` under enlarging `𝒮` and `𝒯`. -/
theorem isSOCBSDPFeasible_anti {n r q : ℕ} {P : BQCQP n r q}
    {𝒮₁ 𝒮₂ : Set (Fin n → ℝ)} {𝒯₁ 𝒯₂ : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)}
    (h𝒮 : 𝒮₁ ⊆ 𝒮₂) (h𝒯 : 𝒯₁ ⊆ 𝒯₂) {X : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hX : P.IsSOCBSDPFeasible 𝒮₂ 𝒯₂ X x) :
    P.IsSOCBSDPFeasible 𝒮₁ 𝒯₁ X x :=
  ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1,
    fun v hv ↦ hX.2.2.2.2.2.1 v (h𝒮 hv), fun T hT ↦ hX.2.2.2.2.2.2 T (h𝒯 hT)⟩

/-- Exactness of `SOC(Set.univ, 𝒯)` relative to `BSDP`. -/
theorem isBSDPFeasible_of_isSOCBSDPFeasible_univ {n r q : ℕ} {P : BQCQP n r q}
    {𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)}
    {X : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hX : P.IsSOCBSDPFeasible Set.univ 𝒯 X x) :
    P.IsBSDPFeasible X x := by
  have hsymm : (X - Matrix.vecMulVec x x).IsSymm :=
    hX.1.sub (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm])
  refine ⟨hX.2.1, hX.2.2.1, ?_, hX.2.2.2.1, hX.2.2.2.2.1⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  simpa only [star_trivial] using hX.2.2.2.2.2.1 v trivial

/-- **Relaxation lower bound**: any optimal solution `(Xbar, xbar)` of `SOC(𝒮, 𝒯)` (with PSD
matrices in `𝒯`) lower-bounds every `BQCQP`-feasible objective value. -/
theorem soc_bsdp_lower_bound {n r q : ℕ} {P : BQCQP n r q}
    {𝒮 : Set (Fin n → ℝ)} {𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef) {Xbar : Matrix (Fin n) (Fin n) ℝ} {xbar x : Fin n → ℝ}
    (hopt : P.IsSOCBSDPOptimal 𝒮 𝒯 Xbar xbar) (hx : P.IsFeasible x) :
    P.bsdpObj Xbar xbar ≤ P.obj x := by
  have hfeas : P.IsSOCBSDPFeasible 𝒮 𝒯 (Matrix.vecMulVec x x) x :=
    isSOCBSDPFeasible_of_isBSDPFeasible h𝒯 ((P.isBSDPFeasible_vecMulVec_iff x).mpr hx)
  simpa only [BQCQP.bsdpObj_vecMulVec] using hopt.2 (Matrix.vecMulVec x x) x hfeas

/-- Relaxation lower bound against any BSDP-feasible pair `(X, x)`. -/
theorem soc_bsdp_lower_bound_bsdp {n r q : ℕ} {P : BQCQP n r q}
    {𝒮 : Set (Fin n → ℝ)} {𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef) {Xbar X : Matrix (Fin n) (Fin n) ℝ} {xbar x : Fin n → ℝ}
    (hopt : P.IsSOCBSDPOptimal 𝒮 𝒯 Xbar xbar) (hX : P.IsBSDPFeasible X x) :
    P.bsdpObj Xbar xbar ≤ P.bsdpObj X x :=
  hopt.2 X x (isSOCBSDPFeasible_of_isBSDPFeasible h𝒯 hX)

/-- If an optimal solution `(Xbar, xbar)` of `SOC(𝒮, 𝒯)` also satisfies
`(Xbar - xbar xbarᵀ).PosSemidef`, then it is globally optimal for the `BSDP` reformulation. -/
theorem isBSDPOptimal_of_isSOCBSDPOptimal_and_posSemidef {n r q : ℕ} {P : BQCQP n r q}
    {𝒮 : Set (Fin n → ℝ)} {𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef) {Xbar : Matrix (Fin n) (Fin n) ℝ} {xbar : Fin n → ℝ}
    (hopt : P.IsSOCBSDPOptimal 𝒮 𝒯 Xbar xbar)
    (hpsd : (Xbar - Matrix.vecMulVec xbar xbar).PosSemidef) :
    P.IsBSDPOptimal Xbar xbar :=
  ⟨⟨hopt.1.2.1, hopt.1.2.2.1, hpsd, hopt.1.2.2.2.1, hopt.1.2.2.2.2.1⟩, fun _ _ hX' ↦
    soc_bsdp_lower_bound_bsdp h𝒯 hopt hX'⟩

/-- **Outer-approximation cut-refinement invariant**: adding a positive semidefinite matrix `S'`
on `Fin n ⊕ Unit` to `𝒯` preserves every `BSDP`-feasible pair `(X, x)`. -/
theorem soc_bsdp_add_psd_cut_preserves_bsdp {n r q : ℕ} {P : BQCQP n r q}
    {𝒮 : Set (Fin n → ℝ)} {𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef) {S' : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ}
    (hS' : S'.PosSemidef) {X : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hX : P.IsBSDPFeasible X x) :
    P.IsSOCBSDPFeasible 𝒮 (insert S' 𝒯) X x := by
  refine isSOCBSDPFeasible_of_isBSDPFeasible ?_ hX
  rintro T (rfl | hT) <;> [exact hS'; exact h𝒯 T hT]

/-- Spectral rank-one outer-product decomposition of a positive semidefinite matrix `S'` on
`Fin n ⊕ Unit` via `TauCeti.finSumUnitEquiv n`. -/
theorem exists_spectral_sum_vecMulVec_blockBorder {n : ℕ}
    {S' : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hS' : S'.PosSemidef) :
    ∃ (lam : Fin (n + 1) → ℝ) (v : Fin (n + 1) → Fin n ⊕ Unit → ℝ),
      (∀ j, 0 ≤ lam j) ∧ S' = ∑ j : Fin (n + 1), lam j • Matrix.vecMulVec (v j) (v j) := by
  let e := TauCeti.finSumUnitEquiv n
  let Sfin : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := S'.submatrix e.symm e.symm
  have hSfin_psd : Sfin.PosSemidef := hS'.submatrix e.symm
  have hSfin_symm : Sfin.IsSymm := Matrix.isHermitian_iff_isSymm.mp hSfin_psd.isHermitian
  obtain ⟨lam, u, hlam, _, hSeq⟩ := exists_spectral_sum_vecMulVec ⟨hSfin_symm, hSfin_psd⟩
  refine ⟨lam, fun j ↦ u j ∘ e, hlam, ?_⟩
  ext a b
  have hab := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦ M (e a) (e b)) hSeq
  simpa only [Sfin, Matrix.submatrix_apply, e.symm_apply_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Function.comp_apply] using hab

/-- **Disaggregated cut-refinement invariant**: given `S'.PosSemidef` on `Fin n ⊕ Unit`, there
exist `lam j ≥ 0` and vectors `v j : Fin n ⊕ Unit → ℝ` with `S' = ∑ j, lam j • v j (v j)ᵀ`
such that adding the disaggregated SOC cuts `w j := v j ∘ Sum.inl` to `𝒮` yields a valid
relaxation of `BSDP` that is at least as tight as inserting `S'` into `𝒯`. -/
theorem soc_bsdp_disaggregate_cut_refine {n r q : ℕ} (P : BQCQP n r q)
    (𝒮 : Set (Fin n → ℝ)) (𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef)
    {S' : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hS' : S'.PosSemidef) :
    ∃ (lam : Fin (n + 1) → ℝ) (v : Fin (n + 1) → Fin n ⊕ Unit → ℝ),
      (∀ j, 0 ≤ lam j) ∧
      S' = ∑ j : Fin (n + 1), lam j • Matrix.vecMulVec (v j) (v j) ∧
      (∀ X x, P.IsBSDPFeasible X x →
        P.IsSOCBSDPFeasible (𝒮 ∪ Set.range (fun j ↦ v j ∘ Sum.inl)) 𝒯 X x) ∧
      (∀ X x, P.IsSOCBSDPFeasible (𝒮 ∪ Set.range (fun j ↦ v j ∘ Sum.inl)) 𝒯 X x →
        P.IsSOCBSDPFeasible 𝒮 (insert S' 𝒯) X x) := by
  obtain ⟨lam, v, hlam, hSeq⟩ := exists_spectral_sum_vecMulVec_blockBorder hS'
  refine ⟨lam, v, hlam, hSeq, fun X x hX ↦ isSOCBSDPFeasible_of_isBSDPFeasible h𝒯 hX,
    fun X x hsoc ↦ ⟨hsoc.1, hsoc.2.1, hsoc.2.2.1, hsoc.2.2.2.1, hsoc.2.2.2.2.1,
      fun u hu ↦ hsoc.2.2.2.2.2.1 u (.inl hu), ?_⟩⟩
  rintro T (rfl | hT)
  · refine lemma_2_soc_valid_of_cuts hsoc.1 hSeq hlam fun j ↦ ?_
    have hcut := hsoc.2.2.2.2.2.1 (v j ∘ Sum.inl) (.inr ⟨j, rfl⟩)
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_mulVec] at hcut
    linarith
  · exact hsoc.2.2.2.2.2.2 T hT

/-- Spectral characterization of positive semidefiniteness for real symmetric matrices:
if all eigenvalues are `≥ 0`, then `M` is positive semidefinite. -/
theorem posSemidef_iff_forall_eigenvalues_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) :
    M.PosSemidef ↔ ∀ i : Fin m, 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i :=
  (Matrix.isHermitian_iff_isSymm.mpr hM).posSemidef_iff_eigenvalues_nonneg

/-- **Spectral lazy-cut separation**: if a symmetric matrix `M` is not positive semidefinite, its
minimum unit eigenvector `w` has eigenvalue `lam < 0`, strictly cuts off `M`
(`w ⬝ᵥ (M *ᵥ w) = lam < 0`), minimizes the Rayleigh quotient, and satisfies `0 ≤ w ⬝ᵥ (X *ᵥ w)` for
every positive semidefinite matrix `X`. -/
theorem spectral_lazy_cut_of_not_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) (hnot : ¬ M.PosSemidef) :
    ∃ (lam : ℝ) (w : Fin m → ℝ),
      lam < 0 ∧ w ⬝ᵥ w = 1 ∧ M *ᵥ w = lam • w ∧ w ⬝ᵥ (M *ᵥ w) = lam ∧
        (∀ u : Fin m → ℝ, lam * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u)) ∧
        (∀ X : Matrix (Fin m) (Fin m) ℝ, X.PosSemidef → 0 ≤ w ⬝ᵥ (X *ᵥ w)) := by
  obtain ⟨lam, w, hlam, hw1, heig, hquad, hmin⟩ :=
    Matrix.exists_min_unit_eigenvector_neg_of_not_posSemidef hM hnot
  exact ⟨lam, w, hlam, hw1, heig, hquad, hmin, fun X hX ↦ by
    simpa only [star_trivial] using hX.dotProduct_mulVec_nonneg w⟩

/-- **Tolerance-aware spectral lazy-cut separation**: if `ε ≥ 0` and symmetric `M` has an
eigenvalue strictly below `-ε`, then its minimum unit eigenvector `w` achieves
`w ⬝ᵥ (M *ᵥ w) = lam < -ε ≤ 0` while holding for every PSD matrix `X`. -/
theorem spectral_lazy_cut_of_eigenvalue_lt_neg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ∃ i : Fin m, (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i < -ε) :
    ∃ (lam : ℝ) (w : Fin m → ℝ),
      lam < -ε ∧ lam < 0 ∧ w ⬝ᵥ w = 1 ∧ M *ᵥ w = lam • w ∧ w ⬝ᵥ (M *ᵥ w) = lam ∧
        (∀ X : Matrix (Fin m) (Fin m) ℝ, X.PosSemidef → 0 ≤ w ⬝ᵥ (X *ᵥ w)) := by
  obtain ⟨i, hi⟩ := hlt
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have hnot : ¬ M.PosSemidef := fun hpsd ↦ by
    have hnn : 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hpsd i
    linarith
  obtain ⟨lam, w, _, hw1, heig, hquad, hmin, hvalid⟩ :=
    spectral_lazy_cut_of_not_posSemidef hM hnot
  let ui : Fin m → ℝ := (hH.eigenvectorBasis i).ofLp
  have hui_norm : ui ⬝ᵥ ui = 1 := by
    have hinner : inner ℝ (hH.eigenvectorBasis i) (hH.eigenvectorBasis i) = ui ⬝ᵥ ui := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [ui, sq]
    rw [← hinner, real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hlam_le : lam ≤ hH.eigenvalues i := by
    have h := hmin ui
    rwa [hui_norm, mul_one, hH.mulVec_eigenvectorBasis i, dotProduct_smul, hui_norm,
      smul_eq_mul, mul_one] at h
  have hlt_eps : lam < -ε := lt_of_le_of_lt hlam_le hi
  exact ⟨lam, w, hlt_eps, lt_of_lt_of_le hlt_eps (neg_nonpos.mpr hε), hw1, heig, hquad, hvalid⟩

/-- **Lazy-cut separation invariant in `SOC(𝒮, 𝒯)`**: if `(X, x)` is `SOC(𝒮, 𝒯)`-feasible and
either `X` itself is not PSD or `X - x xᵀ` is not PSD, then the minimum unit eigenvector `w` of
the violated matrix strictly separates `(X, x)` from `SOC(insert w 𝒮, 𝒯)` while keeping every
`BSDP`-feasible solution feasible (when `∀ T ∈ 𝒯, T.PosSemidef`). -/
theorem soc_bsdp_lazy_cut_of_not_posSemidef {n r q : ℕ} {P : BQCQP n r q}
    {𝒮 : Set (Fin n → ℝ)} {𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef) {X : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hX : P.IsSOCBSDPFeasible 𝒮 𝒯 X x)
    (hnot : ¬ X.PosSemidef ∨ ¬ (X - Matrix.vecMulVec x x).PosSemidef) :
    ∃ w : Fin n → ℝ,
      w ⬝ᵥ w = 1 ∧
      ¬ P.IsSOCBSDPFeasible (insert w 𝒮) 𝒯 X x ∧
      (∀ X' x', P.IsBSDPFeasible X' x' → P.IsSOCBSDPFeasible (insert w 𝒮) 𝒯 X' x') := by
  rcases hnot with hnotX | hnotSchur
  · obtain ⟨lam, w, hlam, hw1, _, hquad, _, _⟩ := spectral_lazy_cut_of_not_posSemidef hX.1 hnotX
    refine ⟨w, hw1, fun hins ↦ ?_, fun X' x' hX' ↦ isSOCBSDPFeasible_of_isBSDPFeasible h𝒯 hX'⟩
    have hcut := hins.2.2.2.2.2.1 w (Set.mem_insert w 𝒮)
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_mulVec, hquad] at hcut
    linarith [sq_nonneg (w ⬝ᵥ x)]
  · have hsymm : (X - Matrix.vecMulVec x x).IsSymm :=
      hX.1.sub (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm])
    obtain ⟨lam, w, hlam, hw1, _, hquad, _, _⟩ :=
      spectral_lazy_cut_of_not_posSemidef hsymm hnotSchur
    refine ⟨w, hw1, fun hins ↦ ?_, fun X' x' hX' ↦ isSOCBSDPFeasible_of_isBSDPFeasible h𝒯 hX'⟩
    have hcut := hins.2.2.2.2.2.1 w (Set.mem_insert w 𝒮)
    linarith

end SOCBSDPRelaxation

/-! ### 6. Concrete `Fin 2` non-vacuity witnesses -/

section Witnesses

/-- **Commuting aggregation `Fin 2` witness**: for `C = !![0, 1; 1, 0]`, `A₀ = !![2, 1; 1, 2]`,
and `A₁ = !![1, 0; 0, -1]`, the weight `y = ![1, 0]` is commuting-feasible and admits a
simultaneous orthogonal eigenbasis, whereas `y' = ![0, 1]` fails commutativity. -/
theorem commutingAgg_fin_two_witness :
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(!![2, 1; 1, 2]), !![1, 0; 0, -1]]
    let y : Fin 2 → ℝ := ![1, 0]
    let y' : Fin 2 → ℝ := ![0, 1]
    IsCommutingAggFeasible C A y ∧
      ¬ IsCommutingAggFeasible C A y' ∧
      ∃ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∃ dC dA : Fin 2 → ℝ,
        Qᵀ * C * Q = Matrix.diagonal dC ∧
        Qᵀ * commutingAgg A y * Q = Matrix.diagonal dA := by
  intro C A y y'
  have hC : C.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA : ∀ i : Fin 2, (A i).IsSymm := fun i ↦ by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl
  have hcomm : IsCommutingAggFeasible C A y := by
    rw [isCommutingAggFeasible_iff, commute_iff_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [C, A, y, commutingAgg_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hnot : ¬ IsCommutingAggFeasible C A y' := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    norm_num [C, A, y', commutingAgg_def, Matrix.mul_apply, Fin.sum_univ_two] at h01
  obtain ⟨Q, hQ, dC, dA, hdiagC, hdiagA, -⟩ := exists_simultaneous_eigbasis_of_commute hC hA hcomm
  exact ⟨hcomm, hnot, Q, hQ, dC, dA, hdiagC, hdiagA⟩

/-- Concrete non-degenerate `BQCQP 2 1 1` instance for `SOC(𝒮, 𝒯)` and lazy-cut witnesses. -/
def socBqcqpWitness : BQCQP 2 1 1 where
  C := !![1, 1; 1, 1]
  hC := by ext i j; fin_cases i <;> fin_cases j <;> simp
  d0 := ![-2, -2]
  A := fun _ ↦ !![1, 1; 1, 1]
  hA := fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
  d := fun _ ↦ ![1, 0]
  b := fun _ ↦ 6
  D := !![1, -1]
  t := ![0]

/-- **`SOC(𝒮, 𝒯)` relaxation `Fin 2` witness**: on `socBqcqpWitness`, `X₀ = I₂, x₀ = ![1, 1]` is
feasible for `SOC({![1, -1]}, ∅)` with objective `-6 < -4`, whereas adding `![1, 1]` cuts off
`(X₀, x₀)` and makes `(!![1, 1; 1, 1], ![1, 1])` optimal for `SOC({![1, -1], ![1, 1]}, ∅)`. -/
theorem soc_bsdp_fin_two_witness :
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x₀ : Fin 2 → ℝ := ![1, 1]
    let Xopt : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    socBqcqpWitness.IsSOCBSDPFeasible {![1, -1]} ∅ X₀ x₀ ∧
      socBqcqpWitness.bsdpObj X₀ x₀ = -6 ∧
      socBqcqpWitness.bsdpObj X₀ x₀ < socBqcqpWitness.obj x₀ ∧
      ¬ socBqcqpWitness.IsSOCBSDPFeasible {![1, -1], ![1, 1]} ∅ X₀ x₀ ∧
      socBqcqpWitness.IsSOCBSDPOptimal {![1, -1], ![1, 1]} ∅ Xopt x₀ ∧
      socBqcqpWitness.bsdpObj Xopt x₀ = -4 := by
  intro X₀ x₀ Xopt
  have hbin₀ : UnitCommitment.IsBinaryVec x₀ :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ Or.inr (by fin_cases i <;> rfl)
  have hDx₀ : socBqcqpWitness.D *ᵥ x₀ = socBqcqpWitness.t := by
    ext i; fin_cases i; norm_num [socBqcqpWitness, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hX₀_feas : socBqcqpWitness.IsSOCBSDPFeasible {![1, -1]} ∅ X₀ x₀ := by
    refine ⟨Matrix.isSymm_one, fun i ↦ ?_, hDx₀, ?_, hbin₀, ?_, fun _ hT ↦ False.elim hT⟩
    · fin_cases i; rw [frobInner_eq_sum]
      norm_num [socBqcqpWitness, X₀, x₀, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;> simp [X₀, x₀]
    · intro v hv; rcases hv with rfl
      norm_num [X₀, x₀, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  have hobj₀ : socBqcqpWitness.bsdpObj X₀ x₀ = -6 := by
    rw [BQCQP.bsdpObj_def, frobInner_eq_sum]
    norm_num [socBqcqpWitness, X₀, x₀, dotProduct, Fin.sum_univ_two]
  have hx₀_feas : socBqcqpWitness.IsFeasible x₀ :=
    ⟨hbin₀, fun i ↦ by
      fin_cases i; norm_num [socBqcqpWitness, x₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two],
      hDx₀⟩
  have hobj_x₀ : socBqcqpWitness.obj x₀ = -4 := by
    norm_num [socBqcqpWitness, x₀, BQCQP.obj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hcut₀ : ¬ socBqcqpWitness.IsSOCBSDPFeasible {![1, -1], ![1, 1]} ∅ X₀ x₀ := fun h ↦ by
    have h11 := h.2.2.2.2.2.1 ![1, 1] (by simp)
    norm_num [X₀, x₀, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two] at h11
  have hXopt_eq : Xopt = Matrix.vecMulVec x₀ x₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Xopt, x₀, Matrix.vecMulVec_apply]
  have hXopt_feas : socBqcqpWitness.IsSOCBSDPFeasible {![1, -1], ![1, 1]} ∅ Xopt x₀ := by
    rw [hXopt_eq]
    exact isSOCBSDPFeasible_of_isBSDPFeasible (fun _ hT ↦ False.elim hT)
      ((socBqcqpWitness.isBSDPFeasible_vecMulVec_iff x₀).mpr hx₀_feas)
  have hXopt_obj : socBqcqpWitness.bsdpObj Xopt x₀ = -4 := by
    rw [hXopt_eq, BQCQP.bsdpObj_vecMulVec, hobj_x₀]
  have hXopt_opt : socBqcqpWitness.IsSOCBSDPOptimal {![1, -1], ![1, 1]} ∅ Xopt x₀ := by
    refine ⟨hXopt_feas, fun X' x' hX' ↦ ?_⟩
    rw [hXopt_obj]
    have h01 : x' 0 = x' 1 := by
      have h0 := congrFun hX'.2.2.1 0
      norm_num [socBqcqpWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0; linarith
    have hcut11 := hX'.2.2.2.2.2.1 ![1, 1] (by simp)
    have hC_eq : frobInner socBqcqpWitness.C X' = ![1, 1] ⬝ᵥ (X' *ᵥ ![1, 1]) := by
      rw [frobInner_eq_sum]; norm_num [socBqcqpWitness, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_mulVec] at hcut11
    rw [BQCQP.bsdpObj_def, hC_eq]
    norm_num [socBqcqpWitness, dotProduct, Fin.sum_univ_two, h01] at hcut11 ⊢
    nlinarith [sq_nonneg (2 * x' 1 - 2)]
  exact ⟨hX₀_feas, hobj₀, by linarith, hcut₀, hXopt_opt, hXopt_obj⟩

/-- **Lazy-cut separation `Fin 2` witness**:
1. `M = !![1, 2; 2, 1]` passes standard-basis cuts (`M i i = 1`) yet has eigenvalue
   `-1 < -(1 / 2)`, yielding a minimum unit eigenvector `w` separating `M` below `-(1 / 2)`.
2. For `socBqcqpWitness` at `(1, ![1, 1])`, `soc_bsdp_lazy_cut_of_not_posSemidef` yields a unit
   vector `w` cutting off `(1, ![1, 1])` while preserving every `BSDP`-feasible pair. -/
theorem lazy_cut_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]
    (∀ i : Fin 2, 0 ≤ (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single i 1)) ∧
      (∃ lam : ℝ, ∃ w : Fin 2 → ℝ,
        lam < -(1 / 2 : ℝ) ∧ lam < 0 ∧ w ⬝ᵥ w = 1 ∧ M *ᵥ w = lam • w ∧
          w ⬝ᵥ (M *ᵥ w) = lam ∧
          ∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.PosSemidef → 0 ≤ w ⬝ᵥ (X *ᵥ w)) ∧
      (∃ w : Fin 2 → ℝ,
        w ⬝ᵥ w = 1 ∧
          ¬ socBqcqpWitness.IsSOCBSDPFeasible (insert w {![1, -1]}) ∅ 1 ![1, 1] ∧
          ∀ X' x', socBqcqpWitness.IsBSDPFeasible X' x' →
            socBqcqpWitness.IsSOCBSDPFeasible (insert w {![1, -1]}) ∅ X' x') := by
  intro M
  have hdiag : ∀ i : Fin 2, 0 ≤ (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single i 1) := fun i ↦ by
    fin_cases i <;>
      norm_num [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.single_apply]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hMnot : ¬ M.PosSemidef := fun hpsd ↦ by
    have hneg := hpsd.dotProduct_mulVec_nonneg ![1, -1]
    norm_num [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hneg
  obtain ⟨lam, w, hlam, hw1, heig, hquad, hmin, hvalid⟩ :=
    spectral_lazy_cut_of_not_posSemidef hM hMnot
  have hlam_eps : lam < -(1 / 2 : ℝ) := by
    have h11 : (![1, -1] : Fin 2 → ℝ) ⬝ᵥ ![1, -1] = 2 := by norm_num [dotProduct, Fin.sum_univ_two]
    have hq11 : (![1, -1] : Fin 2 → ℝ) ⬝ᵥ (M *ᵥ ![1, -1]) = -2 := by
      norm_num [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have h := hmin ![1, -1]; rw [h11, hq11] at h; linarith
  have hnotSchur :
      ¬ ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.vecMulVec ![1, 1] ![1, 1]).PosSemidef :=
    fun hpsd ↦ by
      have hneg := hpsd.dotProduct_mulVec_nonneg ![1, 1]
      norm_num [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two] at hneg
  exact ⟨hdiag, ⟨lam, w, hlam_eps, hlam, hw1, heig, hquad, hvalid⟩,
    soc_bsdp_lazy_cut_of_not_posSemidef (fun _ hT ↦ False.elim hT)
      soc_bsdp_fin_two_witness.1 (.inr hnotSchur)⟩

end Witnesses

end Papers.arxiv_2506_18265
