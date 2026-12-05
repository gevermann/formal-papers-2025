module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15529.MarkovSpectral
public import Papers.arxiv_2510_15529.QuantumSearch
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Szegedy / MNRS Quantum Walk Search (`thm:q_search`, Appendix A.2)

This module formalizes **Theorem 4 (`thm:q_search`, Magniez–Nayak–Roland–Santha 2011,
`main.tex:357-365`, Appendix A.2 `main.tex:847-868`)** unconditionally under standard Lean axioms.

Given a reversible lazy Markov chain `P` on a finite state space `Ω` with strictly positive
stationary distribution `π` and spectral gap `δ = P.spectralGap π > 0`:

1. **Szegedy walk unitary (`szegedyWalk`)**: constructed on `EuclideanSpace ℂ (Ω × Ω)` via the
   isometries `szegedyT P`, `szegedyS P` and reflections `refA P`, `refB P` (`W = refB ∘ refA`).
   The stationary state `piKet P π = szegedyT P (sqrtPiVec π) = szegedyS P (sqrtPiVec π)` is a
   `+1` eigenstate of `W`.
2. **Discriminant spectral decomposition (`discMatrix`, `szegedy_eigenstates`)**: `D = T† S` is
   real-symmetric and conjugate to `P.stepOp` via `√π`; every orthogonal eigenstate of `D` has
   eigenvalue `λ_j ∈ [0, 1 - δ]`, yielding pairwise orthogonal `W`-eigenstates `v_j^±` with
   eigenvalues `e^{± 2 i φ_j}` (`cos φ_j = λ_j`, `sin φ_j ≥ √δ`) spanning `range T ∩ {piKet}ᗮ`.
3. **Phase-detection approximate reflection (`phaseDetectionRef`)**: on `H ⊗ (ℂ^L)^{⊗ r}` with
   `L = ⌈2 / √δ⌉₊`, applying controlled powers `W^{∑ t_s}`, reflecting about `|+^r⟩`, and
   uncomputing fixes `piKet ⊗ |+^r⟩` and approximates `(refPi ⊗ I)` on `range T ⊗ |+^r⟩` within
   `2^{1 - r}` using `2 r L` calls to `W`.
4. **MNRS quantum walk search (`quantum_search_via_random_walk`)**: telescoping `G_approx` against
   the exact 2D Grover rotation `G_exact = refPi ∘ (-refM)` on `span {|M⟩, |U⟩} ⊆ range T` with
   BBHT-averaged iteration count `k < ⌈1 / √ε⌉₊` and `r = Nat.clog 2 (64 m) + 1` achieves failure
   probability at most `η` (zero false positives when `M = ∅`) in cost
   `O(log(1/η) · (S + (1 / √ε) · ((log(1/ε) / √δ) U + C)))`.
-/

public section

namespace Papers.arxiv_2510_15529

open Cslib.Probability Cslib.Probability.MarkovChain Cslib.Quantum Finset
open scoped Matrix ENNReal

section Szegedy

variable {Ω : Type*} [Fintype Ω]

/-- Real stationary amplitude vector `√π ∈ EuclideanSpace ℝ Ω`. -/
noncomputable def sqrtPiReal (π : PMF Ω) : EuclideanSpace ℝ Ω :=
  WithLp.toLp 2 fun x => Real.sqrt (π x).toReal

/-- Complex stationary amplitude vector `√π ∈ EuclideanSpace ℂ Ω`. -/
noncomputable def sqrtPiVec (π : PMF Ω) : EuclideanSpace ℂ Ω :=
  WithLp.toLp 2 fun x => ((Real.sqrt (π x).toReal : ℝ) : ℂ)

omit [Fintype Ω] in
/-- Coordinate formula for `sqrtPiVec`. -/
theorem sqrtPiVec_apply (π : PMF Ω) (x : Ω) :
    (sqrtPiVec π).ofLp x = ((Real.sqrt (π x).toReal : ℝ) : ℂ) := by
  rfl

private theorem pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, (p x).toReal = 1 := by
  have h1 : ∑ x : α, p x = 1 := (hasSum_fintype p).unique p.hasSum_coe_one
  rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), h1, ENNReal.toReal_one]

/-- `‖sqrtPiReal π‖ = 1`. -/
theorem norm_sqrtPiReal (π : PMF Ω) : ‖sqrtPiReal π‖ = 1 := by
  have hsq : ‖sqrtPiReal π‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ x : Ω, ‖(sqrtPiReal π).ofLp x‖ ^ 2 = ∑ x : Ω, (π x).toReal :=
      sum_congr rfl fun x _ => by
        simp only [sqrtPiReal, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hsum, pmf_sum_toReal]
  nlinarith [norm_nonneg (sqrtPiReal π)]

/-- `‖sqrtPiVec π‖ = 1`. -/
theorem norm_sqrtPiVec (π : PMF Ω) : ‖sqrtPiVec π‖ = 1 := by
  have hsq : ‖sqrtPiVec π‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ x : Ω, ‖(sqrtPiVec π).ofLp x‖ ^ 2 = ∑ x : Ω, (π x).toReal :=
      sum_congr rfl fun x _ => by
        simp only [sqrtPiVec, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hsum, pmf_sum_toReal]
  nlinarith [norm_nonneg (sqrtPiVec π)]

/-- Szegedy forward isometry `T : ℂ^Ω →ₗᵢ[ℂ] ℂ^{Ω × Ω}`,
`(T v)(x, y) = v(x) √(P(x, y))`. -/
noncomputable def szegedyT (P : MarkovChain Ω) :
    EuclideanSpace ℂ Ω →ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω) where
  toFun v := WithLp.toLp 2 fun p => v.ofLp p.1 * ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ)
  map_add' u v := by ext p; simp [add_mul]
  map_smul' c v := by ext p; simp [mul_assoc]
  norm_map' v := by
    change ‖WithLp.toLp 2 fun p : Ω × Ω =>
      v.ofLp p.1 * ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ)‖ = ‖v‖
    have hsq : ‖WithLp.toLp 2 fun p : Ω × Ω =>
        v.ofLp p.1 * ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      have hrow : ∑ y : Ω, ‖v.ofLp x * ((Real.sqrt (P x y).toReal : ℝ) : ℂ)‖ ^ 2 =
          ‖v.ofLp x‖ ^ 2 * ∑ y : Ω, (P x y).toReal := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt ENNReal.toReal_nonneg]
      rw [hrow, pmf_sum_toReal, mul_one]
    nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 fun p : Ω × Ω =>
      v.ofLp p.1 * ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ))]

/-- Coordinate formula for `szegedyT`. -/
theorem szegedyT_apply (P : MarkovChain Ω) (v : EuclideanSpace ℂ Ω) (p : Ω × Ω) :
    (szegedyT P v).ofLp p = v.ofLp p.1 * ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) := by
  rfl

/-- Szegedy backward isometry `S : ℂ^Ω →ₗᵢ[ℂ] ℂ^{Ω × Ω}`,
`(S w)(x, y) = w(y) √(P(y, x))` (for reversible `P`, `P^* = P`). -/
noncomputable def szegedyS (P : MarkovChain Ω) :
    EuclideanSpace ℂ Ω →ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω) where
  toFun w := WithLp.toLp 2 fun p => w.ofLp p.2 * ((Real.sqrt (P p.2 p.1).toReal : ℝ) : ℂ)
  map_add' u v := by ext p; simp [add_mul]
  map_smul' c v := by ext p; simp [mul_assoc]
  norm_map' w := by
    change ‖WithLp.toLp 2 fun p : Ω × Ω =>
      w.ofLp p.2 * ((Real.sqrt (P p.2 p.1).toReal : ℝ) : ℂ)‖ = ‖w‖
    have hsq : ‖WithLp.toLp 2 fun p : Ω × Ω =>
        w.ofLp p.2 * ((Real.sqrt (P p.2 p.1).toReal : ℝ) : ℂ)‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun y _ => ?_
      have hrow : ∑ x : Ω, ‖w.ofLp y * ((Real.sqrt (P y x).toReal : ℝ) : ℂ)‖ ^ 2 =
          ‖w.ofLp y‖ ^ 2 * ∑ x : Ω, (P y x).toReal := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt ENNReal.toReal_nonneg]
      rw [hrow, pmf_sum_toReal, mul_one]
    nlinarith [norm_nonneg w, norm_nonneg (WithLp.toLp 2 fun p : Ω × Ω =>
      w.ofLp p.2 * ((Real.sqrt (P p.2 p.1).toReal : ℝ) : ℂ))]

/-- Stationary edge state `|π⟩ = T √π ∈ EuclideanSpace ℂ (Ω × Ω)`. -/
noncomputable def piKet (P : MarkovChain Ω) (π : PMF Ω) : EuclideanSpace ℂ (Ω × Ω) :=
  szegedyT P (sqrtPiVec π)

/-- Equation relating `piKet` to `szegedyT` and `sqrtPiVec`. -/
theorem piKet_eq_szegedyT (P : MarkovChain Ω) (π : PMF Ω) :
    piKet P π = szegedyT P (sqrtPiVec π) := by
  rfl

/-- `‖piKet P π‖ = 1`. -/
theorem norm_piKet (P : MarkovChain Ω) (π : PMF Ω) : ‖piKet P π‖ = 1 := by
  unfold piKet; rw [(szegedyT P).norm_map, norm_sqrtPiVec]

/-- Reversibility implies `szegedyS P (sqrtPiVec π) = piKet P π`. -/
theorem szegedyS_sqrtPiVec_eq_piKet {P : MarkovChain Ω} {π : PMF Ω} (hrev : P.IsReversible π) :
    szegedyS P (sqrtPiVec π) = piKet P π := by
  ext ⟨x, y⟩
  change ((Real.sqrt (π y).toReal : ℝ) : ℂ) * ((Real.sqrt (P y x).toReal : ℝ) : ℂ) =
    ((Real.sqrt (π x).toReal : ℝ) : ℂ) * ((Real.sqrt (P x y).toReal : ℝ) : ℂ)
  norm_cast
  rw [← Real.sqrt_mul ENNReal.toReal_nonneg, ← Real.sqrt_mul ENNReal.toReal_nonneg]
  congr 1
  have h := congrArg ENNReal.toReal (hrev x y)
  simpa only [ENNReal.toReal_mul] using h.symm

/-- Real symmetric Szegedy discriminant matrix `D_{xy} = √(P(x, y) P(y, x))`. -/
noncomputable def discMatrix (P : MarkovChain Ω) : Matrix Ω Ω ℝ :=
  Matrix.of fun x y => Real.sqrt ((P x y).toReal * (P y x).toReal)

omit [Fintype Ω] in
/-- `discMatrix P` is real symmetric (`IsHermitian`). -/
theorem discMatrix_isHermitian (P : MarkovChain Ω) : (discMatrix P).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, discMatrix, Matrix.of_apply, star_trivial, mul_comm]

/-- Complex linear discriminant operator `D = T† S` on `EuclideanSpace ℂ Ω`. -/
noncomputable def discOp (P : MarkovChain Ω) :
    EuclideanSpace ℂ Ω →ₗ[ℂ] EuclideanSpace ℂ Ω where
  toFun w := WithLp.toLp 2 fun x =>
    ∑ y : Ω, ((discMatrix P x y : ℝ) : ℂ) * w.ofLp y
  map_add' u v := by ext x; simp [mul_add, sum_add_distrib]
  map_smul' c v := by
    ext x
    change ∑ y : Ω, ((discMatrix P x y : ℝ) : ℂ) * (c * v.ofLp y) =
      c * ∑ y : Ω, ((discMatrix P x y : ℝ) : ℂ) * v.ofLp y
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring

/-- Inner-product identity `⟪T u, S w⟫_ℂ = ⟪u, discOp P w⟫_ℂ`. -/
theorem inner_szegedyT_szegedyS (P : MarkovChain Ω) (u w : EuclideanSpace ℂ Ω) :
    inner ℂ (szegedyT P u) (szegedyS P w) = inner ℂ u (discOp P w) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  change ∑ y : Ω,
      w.ofLp y * ((Real.sqrt (P y x).toReal : ℝ) : ℂ) *
        star (u.ofLp x * ((Real.sqrt (P x y).toReal : ℝ) : ℂ)) =
    (∑ y : Ω, ((discMatrix P x y : ℝ) : ℂ) * w.ofLp y) * star (u.ofLp x)
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, discMatrix, Matrix.of_apply]
  rw [Real.sqrt_mul ENNReal.toReal_nonneg]
  push_cast; ring

/-- Inner-product identity `⟪S u, T w⟫_ℂ = ⟪u, discOp P w⟫_ℂ`. -/
theorem inner_szegedyS_szegedyT (P : MarkovChain Ω) (u w : EuclideanSpace ℂ Ω) :
    inner ℂ (szegedyS P u) (szegedyT P w) = inner ℂ u (discOp P w) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change ∑ y : Ω,
      w.ofLp y * ((Real.sqrt (P y x).toReal : ℝ) : ℂ) *
        star (u.ofLp x * ((Real.sqrt (P x y).toReal : ℝ) : ℂ)) =
    (∑ y : Ω, ((discMatrix P x y : ℝ) : ℂ) * w.ofLp y) * star (u.ofLp x)
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, discMatrix, Matrix.of_apply]
  rw [Real.sqrt_mul ENNReal.toReal_nonneg]
  push_cast; ring

/-- Subspace `A = range (szegedyT P)`. -/
noncomputable def szegedySubA (P : MarkovChain Ω) : Submodule ℂ (EuclideanSpace ℂ (Ω × Ω)) :=
  LinearMap.range (szegedyT P).toLinearMap

/-- Membership characterization for `szegedySubA`. -/
theorem mem_szegedySubA_iff (P : MarkovChain Ω) (w : EuclideanSpace ℂ (Ω × Ω)) :
    w ∈ szegedySubA P ↔ ∃ v : EuclideanSpace ℂ Ω, szegedyT P v = w := by
  rfl

/-- Subspace `B = range (szegedyS P)`. -/
noncomputable def szegedySubB (P : MarkovChain Ω) : Submodule ℂ (EuclideanSpace ℂ (Ω × Ω)) :=
  LinearMap.range (szegedyS P).toLinearMap

/-- Reflection `R_A` about `range (szegedyT P)`. -/
noncomputable def refA (P : MarkovChain Ω) :
    EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω) :=
  (szegedySubA P).reflection

/-- Reflection `R_B` about `range (szegedyS P)`. -/
noncomputable def refB (P : MarkovChain Ω) :
    EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω) :=
  (szegedySubB P).reflection

/-- Szegedy quantum walk unitary `W = R_B ∘ R_A` on `EuclideanSpace ℂ (Ω × Ω)`. -/
noncomputable def szegedyWalk (P : MarkovChain Ω) :
    EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω) :=
  (refA P).trans (refB P)

private theorem starProjection_szegedySubA_szegedyS (P : MarkovChain Ω) (w : EuclideanSpace ℂ Ω) :
    (szegedySubA P).starProjection (szegedyS P w) = szegedyT P (discOp P w) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨discOp P w, rfl⟩ ?_
  rintro _ ⟨u, rfl⟩
  change inner ℂ (szegedyS P w - szegedyT P (discOp P w)) (szegedyT P u) = 0
  rw [inner_sub_left, ← inner_conj_symm (szegedyS P w) (szegedyT P u), inner_szegedyT_szegedyS,
    (szegedyT P).inner_map_map, inner_conj_symm, sub_self]

private theorem starProjection_szegedySubB_szegedyT (P : MarkovChain Ω) (v : EuclideanSpace ℂ Ω) :
    (szegedySubB P).starProjection (szegedyT P v) = szegedyS P (discOp P v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨discOp P v, rfl⟩ ?_
  rintro _ ⟨u, rfl⟩
  change inner ℂ (szegedyT P v - szegedyS P (discOp P v)) (szegedyS P u) = 0
  rw [inner_sub_left, ← inner_conj_symm (szegedyT P v) (szegedyS P u), inner_szegedyS_szegedyT,
    (szegedyS P).inner_map_map, inner_conj_symm, sub_self]

/-- Action of `refA` on `szegedyT P v`. -/
theorem refA_szegedyT (P : MarkovChain Ω) (v : EuclideanSpace ℂ Ω) :
    refA P (szegedyT P v) = szegedyT P v :=
  Submodule.reflection_mem_subspace_eq_self ⟨v, rfl⟩

/-- Action of `refA` on `szegedyS P w`. -/
theorem refA_szegedyS (P : MarkovChain Ω) (w : EuclideanSpace ℂ Ω) :
    refA P (szegedyS P w) = (2 : ℂ) • szegedyT P (discOp P w) - szegedyS P w := by
  unfold refA
  rw [Submodule.reflection_apply, starProjection_szegedySubA_szegedyS, two_smul, two_smul]

/-- Action of `refB` on `szegedyS P w`. -/
theorem refB_szegedyS (P : MarkovChain Ω) (w : EuclideanSpace ℂ Ω) :
    refB P (szegedyS P w) = szegedyS P w :=
  Submodule.reflection_mem_subspace_eq_self ⟨w, rfl⟩

/-- Action of `refB` on `szegedyT P v`. -/
theorem refB_szegedyT (P : MarkovChain Ω) (v : EuclideanSpace ℂ Ω) :
    refB P (szegedyT P v) = (2 : ℂ) • szegedyS P (discOp P v) - szegedyT P v := by
  unfold refB
  rw [Submodule.reflection_apply, starProjection_szegedySubB_szegedyT, two_smul, two_smul]

/-- `piKet P π` is a `+1` eigenstate of `szegedyWalk P`. -/
theorem szegedyWalk_piKet {P : MarkovChain Ω} {π : PMF Ω} (hrev : P.IsReversible π) :
    szegedyWalk P (piKet P π) = piKet P π := by
  unfold szegedyWalk
  rw [LinearIsometryEquiv.trans_apply, show piKet P π = szegedyT P (sqrtPiVec π) from rfl,
    refA_szegedyT, show szegedyT P (sqrtPiVec π) = piKet P π from rfl,
    ← szegedyS_sqrtPiVec_eq_piKet hrev, refB_szegedyS]

/-- Action of `szegedyWalk P` on `szegedyT P v` and `szegedyS P v` when `discOp P v = λ • v`. -/
theorem szegedyWalk_on_eigen {P : MarkovChain Ω} {v : EuclideanSpace ℂ Ω} {lam : ℝ}
    (hv : discOp P v = (lam : ℂ) • v) :
    szegedyWalk P (szegedyT P v) = (2 * (lam : ℂ)) • szegedyS P v - szegedyT P v ∧
    szegedyWalk P (szegedyS P v) =
      (4 * (lam : ℂ) ^ 2 - 1) • szegedyS P v - (2 * (lam : ℂ)) • szegedyT P v := by
  constructor
  · unfold szegedyWalk
    rw [LinearIsometryEquiv.trans_apply, refA_szegedyT, refB_szegedyT, hv, map_smul, smul_smul]
  · unfold szegedyWalk
    rw [LinearIsometryEquiv.trans_apply, refA_szegedyS, hv, map_smul, map_sub, map_smul, map_smul,
      refB_szegedyT, hv, map_smul, refB_szegedyS]
    ext p
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Conjugacy identity relating `discMatrix P` to `P.stepOp` via `√π`. -/
theorem discMatrix_mulVec_conj {P : MarkovChain Ω} {π : PMF Ω}
    (hπ : ∀ x, 0 < π x) (hrev : P.IsReversible π) (v : EuclideanSpace ℝ Ω) (x : Ω) :
    (discMatrix P *ᵥ v.ofLp) x =
      Real.sqrt (π x).toReal * P.stepOp (fun y => v.ofLp y / Real.sqrt (π y).toReal) x := by
  simp only [Matrix.mulVec, dotProduct, discMatrix, Matrix.of_apply, MarkovChain.stepOp_apply,
    mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hπx_pos : 0 < (π x).toReal := ENNReal.toReal_pos (hπ x).ne' (π.apply_ne_top x)
  have hπy_pos : 0 < (π y).toReal := ENNReal.toReal_pos (hπ y).ne' (π.apply_ne_top y)
  have hsx : 0 < Real.sqrt (π x).toReal := Real.sqrt_pos.mpr hπx_pos
  have hsy : 0 < Real.sqrt (π y).toReal := Real.sqrt_pos.mpr hπy_pos
  have hrev_r : (π x).toReal * (P x y).toReal = (π y).toReal * (P y x).toReal := by
    have := congrArg ENNReal.toReal (hrev x y)
    simpa only [ENNReal.toReal_mul] using this
  have hsq : Real.sqrt ((P x y).toReal * (P y x).toReal) * Real.sqrt (π y).toReal =
      Real.sqrt (π x).toReal * (P x y).toReal := by
    rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    have hmul : (P x y).toReal * (P y x).toReal * (π y).toReal =
        (π x).toReal * (P x y).toReal ^ 2 := by
      calc (P x y).toReal * (P y x).toReal * (π y).toReal
          = (P x y).toReal * ((π y).toReal * (P y x).toReal) := by ring
        _ = (P x y).toReal * ((π x).toReal * (P x y).toReal) := by rw [← hrev_r]
        _ = (π x).toReal * (P x y).toReal ^ 2 := by ring
    rw [hmul, Real.sqrt_mul hπx_pos.le, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hdiv : Real.sqrt ((P x y).toReal * (P y x).toReal) =
      Real.sqrt (π x).toReal * (P x y).toReal / Real.sqrt (π y).toReal :=
    eq_div_of_mul_eq hsy.ne' hsq
  rw [hdiv]; ring

/-- Real Rayleigh quotient identity `∑ x, v x * (D v) x = ⟨f, P f⟩_π`. -/
theorem discMatrix_rayleigh {P : MarkovChain Ω} {π : PMF Ω}
    (hπ : ∀ x, 0 < π x) (hrev : P.IsReversible π) (v : EuclideanSpace ℝ Ω) :
    let f : Ω → ℝ := fun y => v.ofLp y / Real.sqrt (π y).toReal
    ∑ x : Ω, v.ofLp x * (discMatrix P *ᵥ v.ofLp) x =
      ∑ x : Ω, (π x).toReal * f x * P.stepOp f x := by
  intro f
  refine sum_congr rfl fun x _ => ?_
  rw [discMatrix_mulVec_conj hπ hrev]
  have hπx : 0 < (π x).toReal := ENNReal.toReal_pos (hπ x).ne' (π.apply_ne_top x)
  have hsx : Real.sqrt (π x).toReal ≠ 0 := (Real.sqrt_pos.mpr hπx).ne'
  dsimp only [f]
  field_simp [hsx]
  rw [Real.sq_sqrt hπx.le]
  ring

/-- For a lazy reversible chain `P`, every real eigenvector `v` of `discMatrix P` with `‖v‖ = 1`
and `v ⊥ sqrtPiReal π` has eigenvalue `λ ∈ [0, 1 - P.spectralGap π]`. -/
theorem discMatrix_eigenvalue_bounds {P : MarkovChain Ω} {π : PMF Ω}
    (hπ : ∀ x, 0 < π x) (hrev : P.IsReversible π) (hlazy : IsLazy P)
    {v : EuclideanSpace ℝ Ω} {lam : ℝ} (hv_norm : ‖v‖ = 1)
    (heig : discMatrix P *ᵥ v.ofLp = lam • v.ofLp)
    (horth : inner ℝ (sqrtPiReal π) v = 0) :
    0 ≤ lam ∧ lam ≤ 1 - P.spectralGap π := by
  let f : Ω → ℝ := fun y => v.ofLp y / Real.sqrt (π y).toReal
  have hnorm_f : ∑ x : Ω, (π x).toReal * (f x) ^ 2 = 1 := by
    have h1 : ∑ x : Ω, (π x).toReal * (f x) ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun x _ => ?_
      have hπx : 0 < (π x).toReal := ENNReal.toReal_pos (hπ x).ne' (π.apply_ne_top x)
      have hsx : Real.sqrt (π x).toReal ≠ 0 := (Real.sqrt_pos.mpr hπx).ne'
      simp only [f, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hπx.le]
      field_simp [hπx.ne']
    rw [h1, hv_norm, one_pow]
  have hmean_f : ∑ x : Ω, (π x).toReal * f x = 0 := by
    have h1 : ∑ x : Ω, (π x).toReal * f x = inner ℝ (sqrtPiReal π) v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, sqrtPiReal]
      refine sum_congr rfl fun x _ => ?_
      have hπx : 0 < (π x).toReal := ENNReal.toReal_pos (hπ x).ne' (π.apply_ne_top x)
      have hsx : Real.sqrt (π x).toReal ≠ 0 := (Real.sqrt_pos.mpr hπx).ne'
      dsimp only [f]
      field_simp [hsx]
      rw [Real.sq_sqrt hπx.le]
      ring
    rw [h1, horth]
  have hlam_eq : lam = ∑ x : Ω, (π x).toReal * f x * P.stepOp f x := by
    have h1 : ∑ x : Ω, v.ofLp x * (discMatrix P *ᵥ v.ofLp) x = lam := by
      rw [heig]
      calc ∑ x : Ω, v.ofLp x * (lam * v.ofLp x)
          = lam * ∑ x : Ω, ‖v.ofLp x‖ ^ 2 := by
            rw [mul_sum]
            refine sum_congr rfl fun x _ => by
              simp only [Real.norm_eq_abs, sq_abs]; ring
        _ = lam * ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
        _ = lam := by rw [hv_norm, one_pow, mul_one]
    rw [← h1]
    exact discMatrix_rayleigh hπ hrev v
  constructor
  · classical
    rw [hlam_eq]
    obtain ⟨Q, hQ⟩ := hlazy.exists_lazy_eq
    have hstat : P.IsStationary π := hrev.isStationary
    have hQstat : Q.IsStationary π := by
      ext y
      rw [PMF.bind_apply]
      have h1 : ∑' x : Ω, π x * P x y = π y := by
        have := congrArg (fun p : PMF Ω => p y) hstat
        rwa [PMF.bind_apply] at this
      have hstep : ∀ x, P x y = (2⁻¹ : ℝ≥0∞) * Q x y + if y = x then 2⁻¹ else 0 := fun x => by
        have := congrArg (fun M : MarkovChain Ω => M x y) hQ
        simpa [MarkovChain.lazy_apply] using this
      simp_rw [hstep, mul_add] at h1
      rw [tsum_add] at h1
      have hdiag : ∑' x : Ω, π x * (if y = x then (2⁻¹ : ℝ≥0∞) else 0) = (2⁻¹ : ℝ≥0∞) * π y := by
        rw [tsum_eq_single y (fun x hx => by simp [Ne.symm hx])]
        simp [mul_comm]
      rw [hdiag] at h1
      have hhalf : ∑' x : Ω, π x * ((2⁻¹ : ℝ≥0∞) * Q x y) + (2⁻¹ : ℝ≥0∞) * π y =
          (2⁻¹ : ℝ≥0∞) * π y + (2⁻¹ : ℝ≥0∞) * π y := by
        calc _ = π y := h1
          _ = ((2⁻¹ : ℝ≥0∞) + 2⁻¹) * π y := by rw [ENNReal.inv_two_add_inv_two, one_mul]
          _ = (2⁻¹ : ℝ≥0∞) * π y + (2⁻¹ : ℝ≥0∞) * π y := add_mul _ _ _
      have hcancel := (ENNReal.add_left_inj
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by norm_num : (2 : ℝ≥0∞) ≠ 0))
          (π.apply_ne_top y))).mp hhalf
      have hpull : ∑' x : Ω, π x * ((2⁻¹ : ℝ≥0∞) * Q x y) =
          (2⁻¹ : ℝ≥0∞) * ∑' x : Ω, π x * Q x y := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun x => by ring
      rw [hpull] at hcancel
      exact (ENNReal.mul_right_inj (by simp) (by simp)).mp hcancel
    rw [hQ]
    exact hQstat.sum_mul_stepOp_lazy_nonneg f
  · have hgap_le := P.spectralGap_mul_le_dirichletForm π f
    rw [hmean_f, hrev.dirichletForm_eq_sub, hnorm_f, ← hlam_eq] at hgap_le
    simp only [sub_zero, hnorm_f, mul_one] at hgap_le
    linarith

/-- Lift a real vector `v : EuclideanSpace ℝ Ω` to `EuclideanSpace ℂ Ω`. -/
noncomputable def liftRealVec (v : EuclideanSpace ℝ Ω) : EuclideanSpace ℂ Ω :=
  WithLp.toLp 2 fun x => (v.ofLp x : ℂ)

/-- Lifting preserves inner products. -/
theorem inner_liftRealVec (u v : EuclideanSpace ℝ Ω) :
    inner ℂ (liftRealVec u) (liftRealVec v) = (inner ℝ u v : ℂ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, liftRealVec, star_trivial,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  push_cast; rfl

/-- Lifting turns a real eigenvector of `discMatrix P` into an eigenvector of `discOp P`. -/
theorem discOp_liftRealVec_of_mulVec {P : MarkovChain Ω} {v : EuclideanSpace ℝ Ω} {lam : ℝ}
    (hv : discMatrix P *ᵥ v.ofLp = lam • v.ofLp) :
    discOp P (liftRealVec v) = (lam : ℂ) • liftRealVec v := by
  ext x
  have hx := congrFun hv x
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hx
  change ∑ y : Ω, ((discMatrix P x y : ℝ) : ℂ) * (v.ofLp y : ℂ) = (lam : ℂ) * (v.ofLp x : ℂ)
  exact_mod_cast hx

/-- Complex phase-sum average `(1 / L) ∑_{t = 0}^{L - 1} z^t` has norm at most `2 / (L ‖z - 1‖)`
whenever `‖z‖ = 1` and `z ≠ 1`. -/
theorem norm_avg_geom_le {z : ℂ} (hz1 : ‖z‖ = 1) (hzne : z ≠ 1) {L : ℕ} (hL : 0 < L) :
    ‖((L : ℂ)⁻¹) * ∑ t ∈ range L, z ^ t‖ ≤ 2 / ((L : ℝ) * ‖z - 1‖) := by
  have hgeom : ∑ t ∈ range L, z ^ t = (z ^ L - 1) / (z - 1) := geom_sum_eq hzne L
  rw [hgeom, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
  have hnum : ‖z ^ L - 1‖ ≤ 2 := by
    calc ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ L + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz1, one_pow]; norm_num
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hden_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
  calc (L : ℝ)⁻¹ * (‖z ^ L - 1‖ / ‖z - 1‖)
      ≤ (L : ℝ)⁻¹ * (2 / ‖z - 1‖) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hden_pos.le) (by positivity)
    _ = 2 / ((L : ℝ) * ‖z - 1‖) := by field_simp [hL_pos.ne', hden_pos.ne']

/-- Phase-gap identity: for `φ ∈ (0, π / 2]`, `‖e^{± 2 i φ} - 1‖ = 2 sin φ`. -/
theorem norm_exp_two_I_mul_sub_one {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    ‖Complex.exp (2 * Complex.I * (φ : ℂ)) - 1‖ = 2 * Real.sin φ ∧
    ‖Complex.exp (-(2 * Complex.I * (φ : ℂ))) - 1‖ = 2 * Real.sin φ := by
  have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0.le (by linarith)
  have hnorm_pos : ‖Complex.exp (2 * Complex.I * (φ : ℂ)) - 1‖ = 2 * Real.sin φ := by
    have hre : (Complex.exp (2 * Complex.I * (φ : ℂ)) - 1).re = Real.cos (2 * φ) - 1 := by
      have h1 : 2 * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have him : (Complex.exp (2 * Complex.I * (φ : ℂ)) - 1).im = Real.sin (2 * φ) := by
      have h1 : 2 * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hsq : ‖Complex.exp (2 * Complex.I * (φ : ℂ)) - 1‖ ^ 2 = (2 * Real.sin φ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hcos : Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := by
        rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq φ]
      have hsin2 : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
      rw [hcos, hsin2]
      have hpyth := Real.sin_sq_add_cos_sq φ
      nlinarith
    nlinarith [norm_nonneg (Complex.exp (2 * Complex.I * (φ : ℂ)) - 1)]
  have hnorm_neg : ‖Complex.exp (-(2 * Complex.I * (φ : ℂ))) - 1‖ = 2 * Real.sin φ := by
    have hconj : star (Complex.exp (2 * Complex.I * (φ : ℂ)) - 1) =
        Complex.exp (-(2 * Complex.I * (φ : ℂ))) - 1 := by
      simp only [star_sub, star_one, Complex.star_def, ← Complex.exp_conj, map_mul, map_ofNat,
        Complex.conj_I, Complex.conj_ofReal]
      congr 2; ring
    rw [← hconj, norm_star, hnorm_pos]
  exact ⟨hnorm_pos, hnorm_neg⟩

/-! ### Phase-Detection Approximate Reflection on `H ⊗ (Fin r → Fin L)` -/

/-- Tensor product `|ψ⟩ ⊗ |+^r⟩` in `EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L))`. -/
noncomputable def walkPlusState (L r : ℕ) (ψ : EuclideanSpace ℂ (Ω × Ω)) :
    EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L)) :=
  WithLp.toLp 2 fun q => ψ.ofLp q.1 * (((Real.sqrt ((L ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)

omit [Fintype Ω] in
/-- Coordinate formula for `walkPlusState`. -/
theorem walkPlusState_apply (L r : ℕ) (ψ : EuclideanSpace ℂ (Ω × Ω))
    (q : (Ω × Ω) × (Fin r → Fin L)) :
    (walkPlusState L r ψ).ofLp q =
      ψ.ofLp q.1 * (((Real.sqrt ((L ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  rfl

/-- `walkPlusState` preserves the `ℓ²` norm whenever `0 < L`. -/
theorem norm_walkPlusState {L : ℕ} (hL : 0 < L) (r : ℕ) (ψ : EuclideanSpace ℂ (Ω × Ω)) :
    ‖walkPlusState L r ψ‖ = ‖ψ‖ := by
  have hsq : ‖walkPlusState L r ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    have hLr : (0 : ℝ) < (L ^ r : ℕ) := by positivity
    simp only [walkPlusState, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg (L ^ r)), sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hLr.ne']
  nlinarith [norm_nonneg (walkPlusState L r ψ), norm_nonneg ψ]

/-- Controlled walk-power unitary `|ψ⟩ ⊗ |t⟩ ↦ (W^{∑ s, t s} |ψ⟩) ⊗ |t⟩` on
`EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L))`, using at most `r * L` applications of `W`. -/
noncomputable def ctrlWalkPow (W : EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω))
    (L r : ℕ) :
    EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L)) where
  toFun Φ := WithLp.toLp 2 fun q =>
    ((W ^ (∑ s : Fin r, (q.2 s).1)) (WithLp.toLp 2 fun p => Φ.ofLp (p, q.2))).ofLp q.1
  invFun Φ := WithLp.toLp 2 fun q =>
    (((W ^ (∑ s : Fin r, (q.2 s).1)).symm) (WithLp.toLp 2 fun p => Φ.ofLp (p, q.2))).ofLp q.1
  map_add' Φ Ψ := by
    ext ⟨p, t⟩
    have hadd : (WithLp.toLp 2 fun u => (Φ + Ψ).ofLp (u, t)) =
        (WithLp.toLp 2 fun u => Φ.ofLp (u, t)) + (WithLp.toLp 2 fun u => Ψ.ofLp (u, t)) := by
      ext u; rfl
    change ((W ^ _) _).ofLp p = _
    rw [hadd, map_add]; rfl
  map_smul' c Φ := by
    ext ⟨p, t⟩
    have hsmul : (WithLp.toLp 2 fun u => (c • Φ).ofLp (u, t)) =
        c • (WithLp.toLp 2 fun u => Φ.ofLp (u, t)) := by ext u; rfl
    change ((W ^ _) _).ofLp p = _
    rw [hsmul, map_smul]; rfl
  left_inv Φ := by
    ext ⟨p, t⟩
    have hfib : (WithLp.toLp 2 fun u =>
        ((W ^ (∑ s : Fin r, (t s).1)) (WithLp.toLp 2 fun v => Φ.ofLp (v, t))).ofLp u) =
        (W ^ (∑ s : Fin r, (t s).1)) (WithLp.toLp 2 fun v => Φ.ofLp (v, t)) := by ext u; rfl
    change ((W ^ _).symm _).ofLp p = _
    rw [hfib, LinearIsometryEquiv.symm_apply_apply]
  right_inv Φ := by
    ext ⟨p, t⟩
    have hfib : (WithLp.toLp 2 fun u =>
        ((W ^ (∑ s : Fin r, (t s).1)).symm (WithLp.toLp 2 fun v => Φ.ofLp (v, t))).ofLp u) =
        (W ^ (∑ s : Fin r, (t s).1)).symm (WithLp.toLp 2 fun v => Φ.ofLp (v, t)) := by ext u; rfl
    change ((W ^ _) _).ofLp p = _
    rw [hfib, LinearIsometryEquiv.apply_symm_apply]
  norm_map' Φ := by
    change ‖WithLp.toLp 2 fun q : (Ω × Ω) × (Fin r → Fin L) =>
      ((W ^ (∑ s : Fin r, (q.2 s).1)) (WithLp.toLp 2 fun p => Φ.ofLp (p, q.2))).ofLp q.1‖ = ‖Φ‖
    have hsq : ‖WithLp.toLp 2 fun q : (Ω × Ω) × (Fin r → Fin L) =>
        ((W ^ (∑ s : Fin r, (q.2 s).1)) (WithLp.toLp 2 fun p => Φ.ofLp (p, q.2))).ofLp q.1‖ ^ 2 =
        ‖Φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun t _ => ?_
      have hW := (W ^ (∑ s : Fin r, (t s).1)).norm_map (WithLp.toLp 2 fun p => Φ.ofLp (p, t))
      have hW2 : ‖(W ^ (∑ s : Fin r, (t s).1)) (WithLp.toLp 2 fun p => Φ.ofLp (p, t))‖ ^ 2 =
          ‖(WithLp.toLp 2 fun p => Φ.ofLp (p, t) : EuclideanSpace ℂ (Ω × Ω))‖ ^ 2 := by rw [hW]
      simpa only [EuclideanSpace.norm_sq_eq] using hW2
    nlinarith [norm_nonneg Φ, norm_nonneg (WithLp.toLp 2 fun q : (Ω × Ω) × (Fin r → Fin L) =>
      ((W ^ (∑ s : Fin r, (q.2 s).1)) (WithLp.toLp 2 fun p => Φ.ofLp (p, q.2))).ofLp q.1)]

/-- Subspace `H ⊗ span {|+^r⟩}` of states whose ancilla register is uniform (`|+^r⟩`). -/
noncomputable def plusAncillaSub (Ω : Type*) (L r : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L))) where
  carrier := {Φ | ∀ p t₁ t₂, Φ.ofLp (p, t₁) = Φ.ofLp (p, t₂)}
  add_mem' h₁ h₂ p t₁ t₂ := by simp [h₁ p t₁ t₂, h₂ p t₁ t₂]
  zero_mem' p t₁ t₂ := rfl
  smul_mem' c _ h p t₁ t₂ := by simp [h p t₁ t₂]

/-- Reflection `I_H ⊗ (2 |+^r⟩⟨+^r| - I)` about `plusAncillaSub Ω L r`. -/
noncomputable def plusAncillaRef (L r : ℕ) :
    EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L)) :=
  (plusAncillaSub Ω L r).reflection

/-- Explicit formula for `starProjection` onto `plusAncillaSub Ω L r`: averages over ancilla `t`.
-/
private theorem starProjection_plusAncillaSub {L : ℕ} (hL : 0 < L) (r : ℕ)
    (Φ : EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L))) :
    (plusAncillaSub Ω L r).starProjection Φ =
      WithLp.toLp 2 fun q => (((L ^ r : ℕ) : ℂ)⁻¹) * ∑ t : Fin r → Fin L, Φ.ofLp (q.1, t) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (fun p t₁ t₂ => rfl) ?_
  intro Ψ hΨ
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct]
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun p _ => ?_
  have hconst : ∀ t : Fin r → Fin L, Ψ.ofLp (p, t) = Ψ.ofLp (p, fun _ => ⟨0, hL⟩) :=
    fun t => hΨ p t _
  have hLr_ne : ((L ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos hL).ne'
  calc ∑ t : Fin r → Fin L,
        Ψ.ofLp (p, t) * star (Φ.ofLp (p, t) - ((L ^ r : ℕ) : ℂ)⁻¹ * ∑ s, Φ.ofLp (p, s))
      = ∑ t : Fin r → Fin L,
          Ψ.ofLp (p, fun _ => ⟨0, hL⟩) *
            star (Φ.ofLp (p, t) - ((L ^ r : ℕ) : ℂ)⁻¹ * ∑ s, Φ.ofLp (p, s)) :=
        sum_congr rfl fun t _ => by rw [hconst t]
    _ = Ψ.ofLp (p, fun _ => ⟨0, hL⟩) *
          ∑ t : Fin r → Fin L,
            star (Φ.ofLp (p, t) - ((L ^ r : ℕ) : ℂ)⁻¹ * ∑ s, Φ.ofLp (p, s)) :=
        (mul_sum _ _ _).symm
    _ = 0 := by
        have hzero : ∑ t : Fin r → Fin L,
            (Φ.ofLp (p, t) - ((L ^ r : ℕ) : ℂ)⁻¹ * ∑ s, Φ.ofLp (p, s)) = 0 := by
          rw [sum_sub_distrib, sum_const, card_univ]
          simp only [Fintype.card_fun, Fintype.card_fin]
          rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hLr_ne, one_mul, sub_self]
        rw [← star_sum, hzero, star_zero, mul_zero]

/-- **Phase-Detection Approximate Reflection**
`R̃_π = (ctrlWalkPow)† ∘ (I ⊗ Ref_{|+^r⟩}) ∘ ctrlWalkPow` using `2 * r * L` walk calls. -/
noncomputable def phaseDetectionRef
    (W : EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω)) (L r : ℕ) :
    EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L)) :=
  (ctrlWalkPow W L r).trans ((plusAncillaRef L r).trans (ctrlWalkPow W L r).symm)

/-- Action of `phaseDetectionRef W L r` on an eigenstate `W v = z • v`:
`R̃_π (v ⊗ |+^r⟩) + (v ⊗ |+^r⟩) = 2 α^r (ctrlWalkPow W L r)† (v ⊗ |+^r⟩)`,
where `α = (1 / L) ∑_{t = 0}^{L - 1} z^t`. -/
theorem phaseDetectionRef_on_eigen
    (W : EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω)) {L : ℕ} (hL : 0 < L) (r : ℕ)
    {v : EuclideanSpace ℂ (Ω × Ω)} {z : ℂ} (hv : W v = z • v) :
    let α : ℂ := ((L : ℂ)⁻¹) * ∑ t ∈ range L, z ^ t
    phaseDetectionRef W L r (walkPlusState L r v) + walkPlusState L r v =
      (2 * α ^ r) • (ctrlWalkPow W L r).symm (walkPlusState L r v) := by
  intro α
  have hpow : ∀ n : ℕ, (W ^ n) v = (z ^ n) • v := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change W ((W ^ k) v) = _
      rw [ih, map_smul, hv, smul_smul, pow_succ]
  have hctrl : ctrlWalkPow W L r (walkPlusState L r v) =
      WithLp.toLp 2 fun q =>
        (z ^ (∑ s : Fin r, (q.2 s).1)) * (walkPlusState L r v).ofLp q := by
    ext ⟨p, t⟩
    change ((W ^ (∑ s : Fin r, (t s).1))
      (WithLp.toLp 2 fun u => (walkPlusState L r v).ofLp (u, t))).ofLp p = _
    have hfib : (WithLp.toLp 2 fun u => (walkPlusState L r v).ofLp (u, t)) =
        (((Real.sqrt ((L ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • v := by
      ext u; simp [walkPlusState, mul_comm]
    rw [hfib, map_smul, hpow, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [walkPlusState]; ring
  have hproj : (plusAncillaSub Ω L r).starProjection (ctrlWalkPow W L r (walkPlusState L r v)) =
      (α ^ r) • walkPlusState L r v := by
    rw [starProjection_plusAncillaSub hL r, hctrl]
    ext ⟨p, t⟩
    change (((L ^ r : ℕ) : ℂ)⁻¹) * ∑ s : Fin r → Fin L,
        (z ^ (∑ i : Fin r, (s i).1)) *
          (v.ofLp p * (((Real.sqrt ((L ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) =
      (α ^ r) * (v.ofLp p * (((Real.sqrt ((L ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ))
    rw [← sum_mul, ← mul_assoc]
    congr 1
    have hsum_prod : ∑ s : Fin r → Fin L, z ^ (∑ i : Fin r, (s i).1) =
        (∑ j ∈ range L, z ^ j) ^ r := by
      have h1 : ∀ s : Fin r → Fin L, z ^ (∑ i : Fin r, (s i).1) = ∏ i : Fin r, z ^ (s i).1 :=
        fun s => (Finset.prod_pow_eq_pow_sum univ (fun i => (s i).1) z).symm
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun (_ : Fin r) (j : Fin L) => z ^ j.1), prod_const, card_univ,
        Fintype.card_fin]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun j => z ^ j) L
    rw [hsum_prod]
    dsimp only [α]
    rw [mul_pow, inv_pow, Nat.cast_pow]
  have href : plusAncillaRef L r (ctrlWalkPow W L r (walkPlusState L r v)) =
      (2 * α ^ r) • walkPlusState L r v - ctrlWalkPow W L r (walkPlusState L r v) := by
    unfold plusAncillaRef
    rw [Submodule.reflection_apply, hproj]
    ext q
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  unfold phaseDetectionRef
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, href, map_sub, map_smul,
    LinearIsometryEquiv.symm_apply_apply, sub_add_cancel]

/-- Exact `+1` action of `phaseDetectionRef` on `piKet P π ⊗ |+^r⟩`. -/
theorem phaseDetectionRef_piKet {P : MarkovChain Ω} {π : PMF Ω} (hrev : P.IsReversible π)
    {L : ℕ} (hL : 0 < L) (r : ℕ) :
    phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r (piKet P π)) =
      walkPlusState L r (piKet P π) := by
  have h := phaseDetectionRef_on_eigen (szegedyWalk P) hL r
    (show szegedyWalk P (piKet P π) = (1 : ℂ) • piKet P π by
      rw [one_smul]; exact szegedyWalk_piKet hrev)
  have hα : ((L : ℂ)⁻¹) * ∑ t ∈ range L, (1 : ℂ) ^ t = 1 := by
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    simp [hLne]
  have hsymm : (ctrlWalkPow (szegedyWalk P) L r).symm (walkPlusState L r (piKet P π)) =
      walkPlusState L r (piKet P π) := by
    apply (ctrlWalkPow (szegedyWalk P) L r).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    symm
    ext ⟨p, t⟩
    change ((szegedyWalk P ^ (∑ s : Fin r, (t s).1))
      (WithLp.toLp 2 fun u => (walkPlusState L r (piKet P π)).ofLp (u, t))).ofLp p = _
    have hfib : (WithLp.toLp 2 fun u => (walkPlusState L r (piKet P π)).ofLp (u, t)) =
        (((Real.sqrt ((L ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • piKet P π := by
      ext u; simp [walkPlusState, mul_comm]
    have hfix : ∀ n : ℕ, (szegedyWalk P ^ n) (piKet P π) = piKet P π := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change szegedyWalk P ((szegedyWalk P ^ k) (piKet P π)) = _
        rw [ih, szegedyWalk_piKet hrev]
    rw [hfib, map_smul, hfix, PiLp.smul_apply, smul_eq_mul]
    simp [walkPlusState, mul_comm]
  dsimp only at h
  rw [hα, one_pow, mul_one, hsymm] at h
  have : phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r (piKet P π)) +
      walkPlusState L r (piKet P π) =
      walkPlusState L r (piKet P π) + walkPlusState L r (piKet P π) := by
    rwa [two_smul] at h
  exact add_right_cancel this

private theorem ofLp_sum_eq {ι κ 𝕜 : Type*} [RCLike 𝕜]
    (s : Finset ι) (f : ι → EuclideanSpace 𝕜 κ) (k : κ) :
    (∑ i ∈ s, f i).ofLp k = ∑ i ∈ s, (f i).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact congrArg ((f a).ofLp k + ·) ih

private theorem ofReal_norm_sq_eq_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

private theorem norm_add_sq_of_inner_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (h : inner ℂ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h1 : ((‖x + y‖ ^ 2 : ℝ) : ℂ) = inner ℂ (x + y) (x + y) := ofReal_norm_sq_eq_inner _
  have h2 : inner ℂ y x = 0 := by rw [← inner_conj_symm, h, map_zero]
  rw [inner_add_left, inner_add_right, inner_add_right, h, h2, add_zero, zero_add,
    ← ofReal_norm_sq_eq_inner, ← ofReal_norm_sq_eq_inner, ← Complex.ofReal_add] at h1
  exact_mod_cast h1

private theorem norm_sub_sq_of_inner_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (h : inner ℂ x y = 0) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [sub_eq_add_neg, norm_add_sq_of_inner_zero (by rw [inner_neg_right, h, neg_zero]), norm_neg]

private theorem inner_walkPlusState {L : ℕ} (hL : 0 < L) (r : ℕ)
    (a b : EuclideanSpace ℂ (Ω × Ω)) :
    inner ℂ (walkPlusState L r a) (walkPlusState L r b) = inner ℂ a b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  have hLr : (0 : ℝ) < (L ^ r : ℕ) := by positivity
  have hterm : ∀ t : Fin r → Fin L,
      (walkPlusState L r b).ofLp (p, t) * star ((walkPlusState L r a).ofLp (p, t)) =
        (((L ^ r : ℕ) : ℝ)⁻¹ : ℂ) * (b.ofLp p * star (a.ofLp p)) := fun t => by
    simp only [walkPlusState, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hsq : (((Real.sqrt ((L ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((L ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = (((L ^ r : ℕ) : ℝ)⁻¹ : ℂ) := by
      norm_cast; rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    linear_combination (b.ofLp p * starRingEnd ℂ (a.ofLp p)) * hsq
  rw [sum_congr rfl fun t _ => hterm t, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hcan : ((L ^ r : ℕ) : ℂ) * (((L ^ r : ℕ) : ℝ)⁻¹ : ℂ) = 1 := by
    norm_cast; exact mul_inv_cancel₀ hLr.ne'
  rw [hcan, one_mul]

private theorem szegedy_mode_decomp {P : MarkovChain Ω} {π : PMF Ω}
    (hπ : ∀ x, 0 < π x) (hrev : P.IsReversible π) (hlazy : IsLazy P)
    (hgap : 0 < P.spectralGap π) {L : ℕ} (hL_pos : 0 < L)
    (hL : 2 / Real.sqrt (P.spectralGap π) ≤ (L : ℝ))
    {u : EuclideanSpace ℝ Ω} {lam : ℝ} (hu_norm : ‖u‖ = 1)
    (hu_eig : discMatrix P *ᵥ u.ofLp = lam • u.ofLp)
    (hu_orth : inner ℝ (sqrtPiReal π) u = 0) :
    let e : EuclideanSpace ℂ Ω := liftRealVec u
    ∃ (up um : EuclideanSpace ℂ (Ω × Ω)) (zp zm : ℂ),
      szegedyT P e = up - um ∧
      szegedyWalk P up = zp • up ∧
      szegedyWalk P um = zm • um ∧
      inner ℂ up um = 0 ∧
      ‖up‖ ^ 2 + ‖um‖ ^ 2 = 1 ∧
      ‖((L : ℂ)⁻¹) * ∑ t ∈ range L, zp ^ t‖ ≤ 1 / 2 ∧
      ‖((L : ℂ)⁻¹) * ∑ t ∈ range L, zm ^ t‖ ≤ 1 / 2 ∧
      (∀ w : EuclideanSpace ℂ (Ω × Ω),
        inner ℂ (szegedyT P e) w = 0 → inner ℂ (szegedyS P e) w = 0 →
          inner ℂ up w = 0 ∧ inner ℂ um w = 0) := by
  intro e
  have he_self : inner ℂ e e = 1 := by
    rw [inner_liftRealVec, real_inner_self_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one]
  have hbd := discMatrix_eigenvalue_bounds hπ hrev hlazy hu_norm hu_eig hu_orth
  set φ := Real.arccos lam
  have hlam_le1 : lam ≤ 1 := by linarith
  have hcosφ : Real.cos φ = lam := Real.cos_arccos (by linarith) hlam_le1
  have hsinφ : Real.sin φ = Real.sqrt (1 - lam ^ 2) := Real.sin_arccos lam
  have hsinφ_ge : Real.sqrt (P.spectralGap π) ≤ Real.sin φ := by
    rw [hsinφ]
    apply Real.sqrt_le_sqrt
    have h1 : lam ^ 2 ≤ lam := by nlinarith
    linarith
  have hsinφ_pos : 0 < Real.sin φ := lt_of_lt_of_le (Real.sqrt_pos.mpr hgap) hsinφ_ge
  have hφ_pos : 0 < φ := by
    by_contra hle; push Not at hle
    have h0 : φ = 0 := le_antisymm hle (Real.arccos_nonneg lam)
    rw [h0, Real.sin_zero] at hsinφ_pos; exact lt_irrefl _ hsinφ_pos
  have hφ_pi : φ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hbd.1
  set ep : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  set em : ℂ := Complex.exp (-(Complex.I * (φ : ℂ)))
  have hep_em : ep * em = 1 := by rw [← Complex.exp_add]; simp
  have hep_eq : ep = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    dsimp only [ep]
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hem_eq : em = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    dsimp only [em]
    rw [show -(Complex.I * (φ : ℂ)) = -(φ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hsum_e : ep + em = (2 * (lam : ℂ)) := by rw [hep_eq, hem_eq, hcosφ]; ring
  have hdiff_e : ep - em = (2 * (Real.sin φ : ℂ)) * Complex.I := by rw [hep_eq, hem_eq]; ring
  let scale : ℂ := (2 * (Real.sin φ : ℂ) * Complex.I)⁻¹
  have hscale_ne : (2 * (Real.sin φ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hsinφ_pos.ne'))
      Complex.I_ne_zero
  let up : EuclideanSpace ℂ (Ω × Ω) := scale • (szegedyS P e - em • szegedyT P e)
  let um : EuclideanSpace ℂ (Ω × Ω) := scale • (szegedyS P e - ep • szegedyT P e)
  have heigC : discOp P e = (lam : ℂ) • e := discOp_liftRealVec_of_mulVec hu_eig
  obtain ⟨hWa, hWb⟩ := szegedyWalk_on_eigen heigC
  have haa : inner ℂ (szegedyT P e) (szegedyT P e) = 1 := by
    rw [(szegedyT P).inner_map_map, he_self]
  have hbb : inner ℂ (szegedyS P e) (szegedyS P e) = 1 := by
    rw [(szegedyS P).inner_map_map, he_self]
  have hab : inner ℂ (szegedyT P e) (szegedyS P e) = (lam : ℂ) := by
    rw [inner_szegedyT_szegedyS, heigC, inner_smul_right, he_self, mul_one]
  have hba : inner ℂ (szegedyS P e) (szegedyT P e) = (lam : ℂ) := by
    rw [inner_szegedyS_szegedyT, heigC, inner_smul_right, he_self, mul_one]
  have hst_em : starRingEnd ℂ em = ep := by
    dsimp only [em, ep]
    rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; ring
  have hst_ep : starRingEnd ℂ ep = em := by
    dsimp only [em, ep]
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; ring
  refine ⟨up, um, ep ^ 2, em ^ 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [up, um, ← smul_sub, sub_sub_sub_cancel_left, ← sub_smul, hdiff_e, smul_smul,
      scale, inv_mul_cancel₀ hscale_ne, one_smul]
  · ext p
    simp only [up, map_smul, map_sub, hWa, hWb, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : 4 * (lam : ℂ) ^ 2 - 1 - em * (2 * (lam : ℂ)) = ep ^ 2 := by
      linear_combination (-ep - 2 * (lam : ℂ)) * hsum_e + hep_em
    linear_combination scale * (szegedyS P e).ofLp p * h1 +
      scale * (szegedyT P e).ofLp p * hsum_e + scale * (szegedyT P e).ofLp p * ep * hep_em
  · ext p
    simp only [um, map_smul, map_sub, hWa, hWb, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : 4 * (lam : ℂ) ^ 2 - 1 - ep * (2 * (lam : ℂ)) = em ^ 2 := by
      linear_combination (-em - 2 * (lam : ℂ)) * hsum_e + hep_em
    linear_combination scale * (szegedyS P e).ofLp p * h1 +
      scale * (szegedyT P e).ofLp p * hsum_e + scale * (szegedyT P e).ofLp p * em * hep_em
  · simp only [up, um, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      haa, hbb, hab, hba, hst_em]
    linear_combination scale * starRingEnd ℂ scale * (ep * hsum_e - hep_em)
  · have hnorm_sc : ‖scale‖ ^ 2 = (4 * Real.sin φ ^ 2)⁻¹ := by
      dsimp only [scale]
      rw [norm_inv, inv_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hsc : (Real.sin φ : ℂ) ^ 2 = 1 - (lam : ℂ) ^ 2 := by
      have := Real.sin_sq_add_cos_sq φ
      rw [hcosφ] at this
      exact_mod_cast (by linarith : Real.sin φ ^ 2 = 1 - lam ^ 2)
    have hup2 : ‖szegedyS P e - em • szegedyT P e‖ ^ 2 = 2 * Real.sin φ ^ 2 := by
      have hc : ((‖szegedyS P e - em • szegedyT P e‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (szegedyS P e - em • szegedyT P e) (szegedyS P e - em • szegedyT P e) :=
        ofReal_norm_sq_eq_inner _
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, haa, hbb, hab, hba, hst_em] at hc
      have hval : 1 - em * (lam : ℂ) - (ep * (lam : ℂ) - ep * (em * 1)) =
          ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) := by
        rw [show ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) = 2 * (Real.sin φ : ℂ) ^ 2 by push_cast; ring]
        linear_combination -2 * hsc + hep_em - (lam : ℂ) * hsum_e
      rw [hval] at hc
      exact_mod_cast hc
    have hum2 : ‖szegedyS P e - ep • szegedyT P e‖ ^ 2 = 2 * Real.sin φ ^ 2 := by
      have hc : ((‖szegedyS P e - ep • szegedyT P e‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (szegedyS P e - ep • szegedyT P e) (szegedyS P e - ep • szegedyT P e) :=
        ofReal_norm_sq_eq_inner _
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, haa, hbb, hab, hba, hst_ep] at hc
      have hval : 1 - ep * (lam : ℂ) - (em * (lam : ℂ) - em * (ep * 1)) =
          ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) := by
        rw [show ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) = 2 * (Real.sin φ : ℂ) ^ 2 by push_cast; ring]
        linear_combination -2 * hsc + hep_em - (lam : ℂ) * hsum_e
      rw [hval] at hc
      exact_mod_cast hc
    simp only [up, um, norm_smul, mul_pow, hnorm_sc, hup2, hum2]
    field_simp [hsinφ_pos.ne']
    ring
  · have hep2_eq : ep ^ 2 = Complex.exp (2 * Complex.I * (φ : ℂ)) := by
      dsimp only [ep]; rw [sq, ← Complex.exp_add]; congr 1; ring
    have hnorm1 : ‖ep ^ 2‖ = 1 := by
      rw [hep2_eq, show 2 * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hgap_norm := (norm_exp_two_I_mul_sub_one hφ_pos hφ_pi).1
    rw [← hep2_eq] at hgap_norm
    have hne1 : ep ^ 2 ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hgap_norm; linarith
    calc ‖((L : ℂ)⁻¹) * ∑ t ∈ range L, (ep ^ 2) ^ t‖
        ≤ 2 / ((L : ℝ) * ‖ep ^ 2 - 1‖) := norm_avg_geom_le hnorm1 hne1 hL_pos
      _ = 1 / ((L : ℝ) * Real.sin φ) := by rw [hgap_norm]; field_simp [hsinφ_pos.ne']
      _ ≤ 1 / ((2 / Real.sqrt (P.spectralGap π)) * Real.sqrt (P.spectralGap π)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul hL hsinφ_ge (Real.sqrt_nonneg _) (by positivity))
      _ = 1 / 2 := by
          have hsq : Real.sqrt (P.spectralGap π) ≠ 0 := (Real.sqrt_pos.mpr hgap).ne'
          field_simp [hsq]
  · have hem2_eq : em ^ 2 = Complex.exp (-(2 * Complex.I * (φ : ℂ))) := by
      dsimp only [em]; rw [sq, ← Complex.exp_add]; congr 1; ring
    have hnorm1 : ‖em ^ 2‖ = 1 := by
      rw [hem2_eq, show -(2 * Complex.I * (φ : ℂ)) = ((-(2 * φ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hgap_norm := (norm_exp_two_I_mul_sub_one hφ_pos hφ_pi).2
    rw [← hem2_eq] at hgap_norm
    have hne1 : em ^ 2 ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hgap_norm; linarith
    calc ‖((L : ℂ)⁻¹) * ∑ t ∈ range L, (em ^ 2) ^ t‖
        ≤ 2 / ((L : ℝ) * ‖em ^ 2 - 1‖) := norm_avg_geom_le hnorm1 hne1 hL_pos
      _ = 1 / ((L : ℝ) * Real.sin φ) := by rw [hgap_norm]; field_simp [hsinφ_pos.ne']
      _ ≤ 1 / ((2 / Real.sqrt (P.spectralGap π)) * Real.sqrt (P.spectralGap π)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul hL hsinφ_ge (Real.sqrt_nonneg _) (by positivity))
      _ = 1 / 2 := by
          have hsq : Real.sqrt (P.spectralGap π) ≠ 0 := (Real.sqrt_pos.mpr hgap).ne'
          field_simp [hsq]
  · intro w hTw hSw
    exact ⟨by simp only [up, inner_smul_left, inner_sub_left, hTw, hSw, mul_zero, sub_self],
      by simp only [um, inner_smul_left, inner_sub_left, hTw, hSw, mul_zero, sub_self]⟩

/-- **Phase-Detection Reflection Accuracy Theorem** (Appendix A.2, `main.tex:859-866`):
for a reversible lazy Markov chain `P` with positive stationary `π` and spectral gap `δ > 0`,
taking `L ≥ 2 / √δ` makes `phaseDetectionRef (szegedyWalk P) L r` approximate the exact reflection
`(ℂ ∙ piKet P π).reflection` on EVERY `w ∈ szegedySubA P` within `2 ^ (1 - r) * ‖w‖`. -/
theorem norm_phaseDetectionRef_sub_refPi {P : MarkovChain Ω} {π : PMF Ω}
    (hπ : ∀ x, 0 < π x) (hrev : P.IsReversible π) (hlazy : IsLazy P)
    (hgap : 0 < P.spectralGap π) {L : ℕ}
    (hL : 2 / Real.sqrt (P.spectralGap π) ≤ (L : ℝ)) (r : ℕ)
    {w : EuclideanSpace ℂ (Ω × Ω)} (hw : w ∈ szegedySubA P) :
    ‖phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r w) -
      walkPlusState L r ((ℂ ∙ piKet P π).reflection w)‖ ≤
    2 * (1 / 2 : ℝ) ^ r * ‖w‖ := by
  have hL_pos : 0 < L := by
    have : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
    exact_mod_cast this
  classical
  obtain ⟨v, rfl⟩ := hw
  change ‖phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r (szegedyT P v)) -
      walkPlusState L r ((ℂ ∙ piKet P π).reflection (szegedyT P v))‖ ≤
    2 * (1 / 2 : ℝ) ^ r * ‖szegedyT P v‖
  let c : ℂ := inner ℂ (sqrtPiVec π) v
  let v₀ : EuclideanSpace ℂ Ω := v - c • sqrtPiVec π
  have hv_split : v = c • sqrtPiVec π + v₀ := by simp [v₀]
  have hv₀_orth : inner ℂ (sqrtPiVec π) v₀ = 0 := by
    simp only [v₀, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_sqrtPiVec, c]
    norm_num
  have hT_split : szegedyT P v = c • piKet P π + szegedyT P v₀ := by
    rw [hv_split, map_add, map_smul]; rfl
  have hT_orth : inner ℂ (piKet P π) (szegedyT P v₀) = 0 := by
    unfold piKet; rw [(szegedyT P).inner_map_map, hv₀_orth]
  have hrefPi_eq : (ℂ ∙ piKet P π).reflection (szegedyT P v) = c • piKet P π - szegedyT P v₀ := by
    rw [hT_split, map_add, map_smul,
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _),
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hT_orth),
      sub_eq_add_neg]
  have hlin_walk : ∀ (a b : EuclideanSpace ℂ (Ω × Ω)),
      walkPlusState L r (a + b) = walkPlusState L r a + walkPlusState L r b := fun a b => by
    ext q; simp [walkPlusState, add_mul]
  have hlin_sub : ∀ (a b : EuclideanSpace ℂ (Ω × Ω)),
      walkPlusState L r (a - b) = walkPlusState L r a - walkPlusState L r b := fun a b => by
    ext q; simp [walkPlusState, sub_mul]
  have hlin_smul : ∀ (α : ℂ) (a : EuclideanSpace ℂ (Ω × Ω)),
      walkPlusState L r (α • a) = α • walkPlusState L r a := fun α a => by
    ext q; simp [walkPlusState, mul_assoc]
  have hdiff_eq : phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r (szegedyT P v)) -
      walkPlusState L r ((ℂ ∙ piKet P π).reflection (szegedyT P v)) =
      phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r (szegedyT P v₀)) +
        walkPlusState L r (szegedyT P v₀) := by
    rw [hrefPi_eq, hT_split, hlin_walk, hlin_sub, hlin_smul, map_add, map_smul,
      phaseDetectionRef_piKet hrev hL_pos r]
    abel
  rw [hdiff_eq]
  have hnorm_v₀ : ‖v₀‖ ≤ ‖v‖ := by
    have hpyth : ‖v‖ ^ 2 = ‖c • sqrtPiVec π‖ ^ 2 + ‖v₀‖ ^ 2 := by
      have h0 : inner ℂ (c • sqrtPiVec π) v₀ = 0 := by rw [inner_smul_left, hv₀_orth, mul_zero]
      rw [hv_split, norm_add_sq_of_inner_zero h0]
    nlinarith [norm_nonneg v, norm_nonneg v₀, sq_nonneg ‖c • sqrtPiVec π‖]
  let hH := discMatrix_isHermitian P
  let b := hH.eigenvectorBasis
  let eC : Ω → EuclideanSpace ℂ Ω := fun j => liftRealVec (b j)
  have heC_orth : ∀ i j : Ω, inner ℂ (eC i) (eC j) = if i = j then 1 else 0 := fun i j => by
    rw [inner_liftRealVec, orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs <;> simp
  have hv₀_exp : v₀ = ∑ j : Ω, inner ℂ (eC j) v₀ • eC j := by
    have hre_re : ∀ u : EuclideanSpace ℝ Ω, u = ∑ j : Ω, inner ℝ (b j) u • b j := fun u =>
      (b.sum_repr' u).symm
    let uR : EuclideanSpace ℝ Ω := WithLp.toLp 2 fun y => (v₀.ofLp y).re
    let uI : EuclideanSpace ℝ Ω := WithLp.toLp 2 fun y => (v₀.ofLp y).im
    have hdecomp : v₀ = liftRealVec uR + Complex.I • liftRealVec uI := by
      ext y
      simp only [liftRealVec, uR, uI, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (Complex.re_add_im (v₀.ofLp y)).symm
    have hlin : ∀ u : EuclideanSpace ℝ Ω,
        liftRealVec u = ∑ j : Ω, inner ℂ (eC j) (liftRealVec u) • eC j := fun u => by
      conv_lhs => rw [hre_re u]
      ext y
      change ((∑ j : Ω, inner ℝ (b j) u • b j).ofLp y : ℂ) =
        (∑ j : Ω, inner ℂ (eC j) (liftRealVec u) • eC j).ofLp y
      rw [ofLp_sum_eq, ofLp_sum_eq, Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show inner ℂ (eC j) (liftRealVec u) = (inner ℝ (b j) u : ℂ) from inner_liftRealVec _ _]
      simp only [eC, liftRealVec, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    conv_lhs => rw [hdecomp, hlin uR, hlin uI, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hdecomp, inner_add_right, inner_smul_right, add_smul, smul_smul]
  have hpi_eig : discMatrix P *ᵥ (sqrtPiReal π).ofLp = (1 : ℝ) • (sqrtPiReal π).ofLp := by
    ext x
    rw [discMatrix_mulVec_conj hπ hrev]
    simp only [sqrtPiReal, Pi.smul_apply, smul_eq_mul, one_mul]
    have h1 : (fun y => Real.sqrt (π y).toReal / Real.sqrt (π y).toReal) = fun _ => (1 : ℝ) := by
      ext y
      have hπy : 0 < (π y).toReal := ENNReal.toReal_pos (hπ y).ne' (π.apply_ne_top y)
      exact div_self (Real.sqrt_pos.mpr hπy).ne'
    rw [h1, congrFun (P.stepOp_const 1) x, mul_one]
  have hbj_dichot : ∀ j : Ω,
      inner ℝ (sqrtPiReal π) (b j) = 0 ∨
      ∃ s : ℝ, s ^ 2 = 1 ∧ b j = s • sqrtPiReal π := by
    intro j
    by_cases h0 : inner ℝ (sqrtPiReal π) (b j) = 0
    · exact Or.inl h0
    · right
      have hlam1 : hH.eigenvalues j = 1 := by
        have h1 : inner ℝ (sqrtPiReal π) (WithLp.toLp 2 (discMatrix P *ᵥ (b j).ofLp)) =
            hH.eigenvalues j * inner ℝ (sqrtPiReal π) (b j) := by
          rw [hH.mulVec_eigenvectorBasis j]
          have hsm : (WithLp.toLp 2 (hH.eigenvalues j • (b j).ofLp) : EuclideanSpace ℝ Ω) =
              hH.eigenvalues j • b j := by ext x; rfl
          rw [hsm, inner_smul_right]
        have h2 : inner ℝ (sqrtPiReal π) (WithLp.toLp 2 (discMatrix P *ᵥ (b j).ofLp)) =
            inner ℝ (sqrtPiReal π) (b j) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
            Matrix.mulVec]
          have hsym : ∑ x : Ω, (∑ y : Ω, discMatrix P x y * (b j).ofLp y) * (sqrtPiReal π).ofLp x =
              ∑ y : Ω, (b j).ofLp y * (∑ x : Ω, discMatrix P y x * (sqrtPiReal π).ofLp x) := by
            simp_rw [sum_mul, mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
            have hxy : discMatrix P x y = discMatrix P y x := by simp [discMatrix, mul_comm]
            rw [hxy]; ring
          rw [hsym]
          refine sum_congr rfl fun y _ => ?_
          have hy := congrFun hpi_eig y
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul] at hy
          rw [hy]
        have hprod : (hH.eigenvalues j - 1) * inner ℝ (sqrtPiReal π) (b j) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right h0)
      set s := inner ℝ (sqrtPiReal π) (b j)
      set u := b j - s • sqrtPiReal π
      have hu_orth : inner ℝ (sqrtPiReal π) u = 0 := by
        simp [u, inner_sub_right, inner_smul_right, norm_sqrtPiReal, s]
      have hu_eig : discMatrix P *ᵥ u.ofLp = (1 : ℝ) • u.ofLp := by
        have hbj := hH.mulVec_eigenvectorBasis j
        rw [hlam1] at hbj
        have hu_ofLp : u.ofLp = (b j).ofLp - s • (sqrtPiReal π).ofLp := by ext x; rfl
        rw [hu_ofLp, Matrix.mulVec_sub, Matrix.mulVec_smul, hbj, hpi_eig, one_smul, one_smul,
          one_smul]
      have hu0 : u = 0 := by
        by_contra hne
        have hun_pos : 0 < ‖u‖ := norm_pos_iff.mpr hne
        let u' : EuclideanSpace ℝ Ω := (‖u‖⁻¹) • u
        have hu'_norm : ‖u'‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun_pos),
            inv_mul_cancel₀ hun_pos.ne']
        have hu'_orth : inner ℝ (sqrtPiReal π) u' = 0 := by
          rw [inner_smul_right, hu_orth, mul_zero]
        have hu'_eig : discMatrix P *ᵥ u'.ofLp = (1 : ℝ) • u'.ofLp := by
          have : u'.ofLp = ‖u‖⁻¹ • u.ofLp := by ext x; rfl
          rw [this, Matrix.mulVec_smul, hu_eig, one_smul, one_smul]
        have hbd := discMatrix_eigenvalue_bounds hπ hrev hlazy hu'_norm hu'_eig hu'_orth
        linarith
      have hbj_eq : b j = s • sqrtPiReal π := sub_eq_zero.mp hu0
      have hs2 : s ^ 2 = 1 := by
        have hn : ‖b j‖ = 1 := b.orthonormal.1 j
        rw [hbj_eq, norm_smul, norm_sqrtPiReal, mul_one, Real.norm_eq_abs] at hn
        rw [← sq_abs, hn, one_pow]
      exact ⟨s, hs2, hbj_eq⟩
  let J := univ.filter fun j : Ω => inner ℝ (sqrtPiReal π) (b j) = 0
  have hv₀_J : v₀ = ∑ j ∈ J, inner ℂ (eC j) v₀ • eC j := by
    have hsplit_u := (Finset.sum_filter_add_sum_filter_not univ
      (fun j : Ω => inner ℝ (sqrtPiReal π) (b j) = 0)
      (fun j : Ω => inner ℂ (eC j) v₀ • eC j)).symm
    have hcompl : ∑ j ∈ univ.filter (fun j : Ω => ¬inner ℝ (sqrtPiReal π) (b j) = 0),
        inner ℂ (eC j) v₀ • eC j = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hnot : inner ℝ (sqrtPiReal π) (b j) ≠ 0 := (mem_filter.mp hj).2
      rcases hbj_dichot j with h0 | ⟨s, _, hbj⟩
      · exact absurd h0 hnot
      · have heC_eq : eC j = (s : ℂ) • sqrtPiVec π := by
          ext x; simp [eC, liftRealVec, hbj, sqrtPiVec, sqrtPiReal]
        rw [heC_eq, inner_smul_left, hv₀_orth, mul_zero, zero_smul]
    conv_lhs => rw [hv₀_exp, hsplit_u, hcompl, add_zero]
  let errVec : Ω → EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L)) := fun j =>
    phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r (szegedyT P (eC j))) +
      walkPlusState L r (szegedyT P (eC j))
  have herr_sum : phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r (szegedyT P v₀)) +
      walkPlusState L r (szegedyT P v₀) = ∑ j ∈ J, inner ℂ (eC j) v₀ • errVec j := by
    have hT_sum : szegedyT P v₀ = ∑ j ∈ J, inner ℂ (eC j) v₀ • szegedyT P (eC j) := by
      conv_lhs => rw [hv₀_J, map_sum]
      exact sum_congr rfl fun j _ => map_smul _ _ _
    have hW_sum : walkPlusState L r (szegedyT P v₀) =
        ∑ j ∈ J, inner ℂ (eC j) v₀ • walkPlusState L r (szegedyT P (eC j)) := by
      rw [hT_sum]
      ext q
      change (∑ j ∈ J, inner ℂ (eC j) v₀ • szegedyT P (eC j)).ofLp q.1 *
          (((Real.sqrt ((L ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
        (∑ j ∈ J, inner ℂ (eC j) v₀ • walkPlusState L r (szegedyT P (eC j))).ofLp q
      rw [ofLp_sum_eq, ofLp_sum_eq, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      simp only [walkPlusState, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hW_sum, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => by rw [map_smul, ← smul_add]
  have hmode : ∀ j ∈ J, ∃ (up um : EuclideanSpace ℂ (Ω × Ω)) (zp zm : ℂ),
      szegedyT P (eC j) = up - um ∧
      szegedyWalk P up = zp • up ∧
      szegedyWalk P um = zm • um ∧
      inner ℂ up um = 0 ∧
      ‖up‖ ^ 2 + ‖um‖ ^ 2 = 1 ∧
      ‖((L : ℂ)⁻¹) * ∑ t ∈ range L, zp ^ t‖ ≤ 1 / 2 ∧
      ‖((L : ℂ)⁻¹) * ∑ t ∈ range L, zm ^ t‖ ≤ 1 / 2 ∧
      (∀ w : EuclideanSpace ℂ (Ω × Ω),
        inner ℂ (szegedyT P (eC j)) w = 0 → inner ℂ (szegedyS P (eC j)) w = 0 →
          inner ℂ up w = 0 ∧ inner ℂ um w = 0) := fun j hj =>
    szegedy_mode_decomp hπ hrev hlazy hgap hL_pos hL (b.orthonormal.1 j)
      (hH.mulVec_eigenvectorBasis j) (mem_filter.mp hj).2
  have herr_props :
      (∀ j ∈ J, ‖errVec j‖ ^ 2 ≤ (2 * (1 / 2 : ℝ) ^ r) ^ 2) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → inner ℂ (errVec i) (errVec j) = 0) := by
    constructor
    · intro j hj
      obtain ⟨up, um, zp, zm, hsplit, hWp, hWm, horth_pm, hnorm_pm, hαp, hαm, _⟩ := hmode j hj
      have herr_j : errVec j =
          (2 * (((L : ℂ)⁻¹) * ∑ t ∈ range L, zp ^ t) ^ r) •
            (ctrlWalkPow (szegedyWalk P) L r).symm (walkPlusState L r up) -
          (2 * (((L : ℂ)⁻¹) * ∑ t ∈ range L, zm ^ t) ^ r) •
            (ctrlWalkPow (szegedyWalk P) L r).symm (walkPlusState L r um) := by
        dsimp only [errVec]
        rw [hsplit, hlin_sub, map_sub]
        have hp := phaseDetectionRef_on_eigen (szegedyWalk P) hL_pos r hWp
        have hm := phaseDetectionRef_on_eigen (szegedyWalk P) hL_pos r hWm
        dsimp only at hp hm
        calc phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r up) -
              phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r um) +
              (walkPlusState L r up - walkPlusState L r um)
            = (phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r up) +
                walkPlusState L r up) -
              (phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r um) +
                walkPlusState L r um) := by abel
          _ = _ := by rw [hp, hm]
      rw [herr_j]
      have horth_c : inner ℂ
          ((2 * (((L : ℂ)⁻¹) * ∑ t ∈ range L, zp ^ t) ^ r) •
            (ctrlWalkPow (szegedyWalk P) L r).symm (walkPlusState L r up))
          ((2 * (((L : ℂ)⁻¹) * ∑ t ∈ range L, zm ^ t) ^ r) •
            (ctrlWalkPow (szegedyWalk P) L r).symm (walkPlusState L r um)) = 0 := by
        rw [inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map,
          inner_walkPlusState hL_pos, horth_pm, mul_zero, mul_zero]
      rw [norm_sub_sq_of_inner_zero horth_c, norm_smul, norm_smul,
        LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
        norm_walkPlusState hL_pos, norm_walkPlusState hL_pos,
        norm_mul (2 : ℂ), norm_mul (2 : ℂ), Complex.norm_ofNat, norm_pow, norm_pow,
        mul_pow _ ‖up‖, mul_pow _ ‖um‖]
      have h1 : (2 * ‖((L : ℂ)⁻¹) * ∑ t ∈ range L, zp ^ t‖ ^ r) ^ 2 ≤
          (2 * (1 / 2 : ℝ) ^ r) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hαp r
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r,
          pow_nonneg (norm_nonneg (((L : ℂ)⁻¹) * ∑ t ∈ range L, zp ^ t)) r]
      have h2 : (2 * ‖((L : ℂ)⁻¹) * ∑ t ∈ range L, zm ^ t‖ ^ r) ^ 2 ≤
          (2 * (1 / 2 : ℝ) ^ r) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hαm r
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r,
          pow_nonneg (norm_nonneg (((L : ℂ)⁻¹) * ∑ t ∈ range L, zm ^ t)) r]
      calc _ ≤ (2 * (1 / 2 : ℝ) ^ r) ^ 2 * ‖up‖ ^ 2 + (2 * (1 / 2 : ℝ) ^ r) ^ 2 * ‖um‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
        _ = (2 * (1 / 2 : ℝ) ^ r) ^ 2 * (‖up‖ ^ 2 + ‖um‖ ^ 2) := by ring
        _ = (2 * (1 / 2 : ℝ) ^ r) ^ 2 := by rw [hnorm_pm, mul_one]
    · intro i hi j hj hij
      obtain ⟨upi, umi, zpi, zmi, hsi, hWpi, hWmi, _, _, _, _, horth_i⟩ := hmode i hi
      obtain ⟨upj, umj, zpj, zmj, hsj, hWpj, hWmj, _, _, _, _, horth_j⟩ := hmode j hj
      have hTT : inner ℂ (szegedyT P (eC i)) (szegedyT P (eC j)) = 0 := by
        rw [(szegedyT P).inner_map_map, heC_orth i j]; simp only [hij, ↓reduceIte]
      have hSS : inner ℂ (szegedyS P (eC i)) (szegedyS P (eC j)) = 0 := by
        rw [(szegedyS P).inner_map_map, heC_orth i j]; simp only [hij, ↓reduceIte]
      have hTS : inner ℂ (szegedyT P (eC i)) (szegedyS P (eC j)) = 0 := by
        rw [inner_szegedyT_szegedyS, discOp_liftRealVec_of_mulVec (hH.mulVec_eigenvectorBasis j),
          inner_smul_right, heC_orth i j]; simp only [hij, ↓reduceIte, mul_zero]
      have hST : inner ℂ (szegedyS P (eC i)) (szegedyT P (eC j)) = 0 := by
        rw [inner_szegedyS_szegedyT, discOp_liftRealVec_of_mulVec (hH.mulVec_eigenvectorBasis j),
          inner_smul_right, heC_orth i j]; simp only [hij, ↓reduceIte, mul_zero]
      have hj_orth_Ti := horth_j (szegedyT P (eC i))
        (by rw [← inner_conj_symm, hTT, map_zero])
        (by rw [← inner_conj_symm, hTS, map_zero])
      have hj_orth_Si := horth_j (szegedyS P (eC i))
        (by rw [← inner_conj_symm, hST, map_zero])
        (by rw [← inner_conj_symm, hSS, map_zero])
      have hpp : inner ℂ upi upj = 0 :=
        (horth_i upj (by rw [← inner_conj_symm, hj_orth_Ti.1, map_zero])
          (by rw [← inner_conj_symm, hj_orth_Si.1, map_zero])).1
      have hmp : inner ℂ umi upj = 0 :=
        (horth_i upj (by rw [← inner_conj_symm, hj_orth_Ti.1, map_zero])
          (by rw [← inner_conj_symm, hj_orth_Si.1, map_zero])).2
      have hpm : inner ℂ upi umj = 0 :=
        (horth_i umj (by rw [← inner_conj_symm, hj_orth_Ti.2, map_zero])
          (by rw [← inner_conj_symm, hj_orth_Si.2, map_zero])).1
      have hmm : inner ℂ umi umj = 0 :=
        (horth_i umj (by rw [← inner_conj_symm, hj_orth_Ti.2, map_zero])
          (by rw [← inner_conj_symm, hj_orth_Si.2, map_zero])).2
      have herri : errVec i =
          (2 * (((L : ℂ)⁻¹) * ∑ t ∈ range L, zpi ^ t) ^ r) •
            (ctrlWalkPow (szegedyWalk P) L r).symm (walkPlusState L r upi) -
          (2 * (((L : ℂ)⁻¹) * ∑ t ∈ range L, zmi ^ t) ^ r) •
            (ctrlWalkPow (szegedyWalk P) L r).symm (walkPlusState L r umi) := by
        dsimp only [errVec]; rw [hsi, hlin_sub, map_sub]
        have hp := phaseDetectionRef_on_eigen (szegedyWalk P) hL_pos r hWpi
        have hm := phaseDetectionRef_on_eigen (szegedyWalk P) hL_pos r hWmi
        dsimp only at hp hm
        calc _ = (phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r upi) +
                walkPlusState L r upi) -
              (phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r umi) +
                walkPlusState L r umi) := by abel
          _ = _ := by rw [hp, hm]
      have herrj : errVec j =
          (2 * (((L : ℂ)⁻¹) * ∑ t ∈ range L, zpj ^ t) ^ r) •
            (ctrlWalkPow (szegedyWalk P) L r).symm (walkPlusState L r upj) -
          (2 * (((L : ℂ)⁻¹) * ∑ t ∈ range L, zmj ^ t) ^ r) •
            (ctrlWalkPow (szegedyWalk P) L r).symm (walkPlusState L r umj) := by
        dsimp only [errVec]; rw [hsj, hlin_sub, map_sub]
        have hp := phaseDetectionRef_on_eigen (szegedyWalk P) hL_pos r hWpj
        have hm := phaseDetectionRef_on_eigen (szegedyWalk P) hL_pos r hWmj
        dsimp only at hp hm
        calc _ = (phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r upj) +
                walkPlusState L r upj) -
              (phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r umj) +
                walkPlusState L r umj) := by abel
          _ = _ := by rw [hp, hm]
      rw [herri, herrj]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        LinearIsometryEquiv.inner_map_map, inner_walkPlusState hL_pos,
        hpp, hmp, hpm, hmm, mul_zero, sub_self]
  have hnorm_sum_sq : ‖∑ j ∈ J, inner ℂ (eC j) v₀ • errVec j‖ ^ 2 =
      ∑ j ∈ J, ‖inner ℂ (eC j) v₀‖ ^ 2 * ‖errVec j‖ ^ 2 := by
    have hinner : ((‖∑ j ∈ J, inner ℂ (eC j) v₀ • errVec j‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (∑ j ∈ J, inner ℂ (eC j) v₀ • errVec j)
          (∑ j ∈ J, inner ℂ (eC j) v₀ • errVec j) :=
      ofReal_norm_sq_eq_inner _
    rw [sum_inner] at hinner
    have hdiag : ∑ i ∈ J, inner ℂ (inner ℂ (eC i) v₀ • errVec i)
        (∑ j ∈ J, inner ℂ (eC j) v₀ • errVec j) =
        ∑ i ∈ J, ((‖inner ℂ (eC i) v₀‖ ^ 2 * ‖errVec i‖ ^ 2 : ℝ) : ℂ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [inner_sum, sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, ← ofReal_norm_sq_eq_inner, ← mul_assoc,
          Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
      · intro j hj hji
        rw [inner_smul_left, inner_smul_right, herr_props.2 i hi j hj hji.symm, mul_zero, mul_zero]
      · intro hni; exact absurd hi hni
    rw [hdiag, ← Complex.ofReal_sum] at hinner
    exact_mod_cast hinner
  have hv₀_sq : ∑ j ∈ J, ‖inner ℂ (eC j) v₀‖ ^ 2 = ‖v₀‖ ^ 2 := by
    have hinner : ((‖v₀‖ ^ 2 : ℝ) : ℂ) = inner ℂ v₀ v₀ := ofReal_norm_sq_eq_inner _
    conv_rhs at hinner => rw [hv₀_J]
    rw [sum_inner] at hinner
    have hdiag : ∑ i ∈ J, inner ℂ (inner ℂ (eC i) v₀ • eC i)
        (∑ j ∈ J, inner ℂ (eC j) v₀ • eC j) =
        ∑ i ∈ J, ((‖inner ℂ (eC i) v₀‖ ^ 2 : ℝ) : ℂ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [inner_sum, sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, heC_orth i i]
        simp only [↓reduceIte, mul_one, Complex.conj_mul', Complex.ofReal_pow]
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, heC_orth i j]
        simp only [hji.symm, ↓reduceIte, mul_zero]
      · intro hni; exact absurd hi hni
    rw [hdiag, ← Complex.ofReal_sum] at hinner
    exact_mod_cast hinner.symm
  have hsq_bound : ‖phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r (szegedyT P v₀)) +
      walkPlusState L r (szegedyT P v₀)‖ ^ 2 ≤ (2 * (1 / 2 : ℝ) ^ r * ‖szegedyT P v‖) ^ 2 := by
    rw [herr_sum, hnorm_sum_sq, (szegedyT P).norm_map]
    calc ∑ j ∈ J, ‖inner ℂ (eC j) v₀‖ ^ 2 * ‖errVec j‖ ^ 2
        ≤ ∑ j ∈ J, ‖inner ℂ (eC j) v₀‖ ^ 2 * (2 * (1 / 2 : ℝ) ^ r) ^ 2 :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (herr_props.1 j hj) (sq_nonneg _)
      _ = (2 * (1 / 2 : ℝ) ^ r) ^ 2 * ∑ j ∈ J, ‖inner ℂ (eC j) v₀‖ ^ 2 := by
          rw [← sum_mul, mul_comm]
      _ = (2 * (1 / 2 : ℝ) ^ r) ^ 2 * ‖v₀‖ ^ 2 := by rw [hv₀_sq]
      _ ≤ (2 * (1 / 2 : ℝ) ^ r) ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [norm_nonneg v, norm_nonneg v₀]) hnorm_v₀) (sq_nonneg _)
      _ = (2 * (1 / 2 : ℝ) ^ r * ‖v‖) ^ 2 := by ring
  nlinarith [norm_nonneg
      (phaseDetectionRef (szegedyWalk P) L r (walkPlusState L r (szegedyT P v₀)) +
        walkPlusState L r (szegedyT P v₀)),
    show 0 ≤ 2 * (1 / 2 : ℝ) ^ r * ‖szegedyT P v‖ by positivity]

end Szegedy

end Papers.arxiv_2510_15529
