module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "On the Maximization of Real
   Sequences", arXiv:2506.18409 (v2), https://arxiv.org/abs/2506.18409v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2506_18409.UpperBoundProperties

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Application to Linear Discrete-Time Dynamical Systems: General Theory

This module formalizes Subsection 4.5.1 and Subsection 4.5.3 ("Linear discrete-time dynamical
systems": general discrete-time Lyapunov bounds and non-constant decreasing Lyapunov sequences) of
Assalé Adjé, *On the Maximization of Real Sequences* (`arXiv:2506.18409v2`).

## Main declarations

* `Papers.arxiv_2506_18409.IsDiscreteLyapunovSol` — discrete Lyapunov cone `L_A` of positive
  definite matrices `P` with `P - Aᵀ * P * A` positive definite.
* `Papers.arxiv_2506_18409.posDefVecNorm`, `posDefOpNorm` — weighted vector norm
  `‖x‖_P = √(xᵀ P x)` and induced operator norm built on `Matrix.toNormedAddCommGroup`, with
  submultiplicativity, power bounds, positivity for `A ≠ 0`, and `< 1` contraction for
  `P ∈ L_A`.
* `Papers.arxiv_2506_18409.lamMinPosDef`, `lamMaxPosDef`, `rayleigh_sandwich_posDef`,
  `l2_opNorm_sq_pow_le_lyapunov`, `rStrictSet_nonempty_of_isDiscreteLyapunovSol`,
  `lyapunov_gammaZeroCst` — Rayleigh quotient sandwiches, exponential norm-power bounds, automatic
  nonemptiness of `rStrictSet ν`, constant useful upper-bound sequences in `gammaZeroCst ν`, and
  the closed-form `fuFunReal` bound on `ksNat ν`.
* `Papers.arxiv_2506_18409.lyapunov_gammaZeroDec` — monotone decreasing Lyapunov sequences in
  `gammaZeroDec ν`.

## Source correspondence

* Subsection 4.5.1 (General case) — `IsDiscreteLyapunovSol`, `posDefVecNorm`, `posDefOpNorm`,
  `posDefOpNorm_submultiplicative`, `posDefOpNorm_pow_le`, `posDefOpNorm_pos_of_ne_zero`,
  `posDefOpNorm_lt_one_of_isDiscreteLyapunovSol`, `lamMinPosDef`, `lamMaxPosDef`,
  `rayleigh_sandwich_posDef`, `l2_opNorm_sq_pow_le_lyapunov`,
  `rStrictSet_nonempty_of_isDiscreteLyapunovSol`, `lyapunov_gammaZeroCst`.
* Subsection 4.5.3 (Going beyond) — `lyapunov_gammaZeroDec`.

## Formalization notes

* Subsection 4.5.1 writes `S(ν, h_P) = ℕ` assuming all `ν_k > 0`; `lyapunov_gammaZeroCst` makes
  the non-vanishing condition `A ^ k ≠ 0` explicit (while noting `0` and `ksNat ν` always belong
  to `resSet`; nilpotent witness in `ErrataWitnesses.erratum_lyapunov_resSet_nilpotent`).
-/

@[expose] public section

namespace Papers.arxiv_2506_18409

noncomputable section

open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### 4.5.1 Discrete-time Lyapunov solutions, eigenvalues, and weighted norms -/

/-- The discrete-time Lyapunov solution predicate `P ∈ L_A`: both `P` and `P - Aᵀ * P * A`
are positive definite. -/
def IsDiscreteLyapunovSol {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  P.PosDef ∧ (P - Aᵀ * P * A).PosDef

/-- Definition lemma for `IsDiscreteLyapunovSol`. -/
theorem isDiscreteLyapunovSol_def {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ) :
    IsDiscreteLyapunovSol A P ↔ P.PosDef ∧ (P - Aᵀ * P * A).PosDef :=
  Iff.rfl

/-- Membership characterization for `IsDiscreteLyapunovSol`. -/
@[simp, grind =]
theorem isDiscreteLyapunovSol_iff {d : ℕ} {A P : Matrix (Fin d) (Fin d) ℝ} :
    IsDiscreteLyapunovSol A P ↔ P.PosDef ∧ (P - Aᵀ * P * A).PosDef :=
  Iff.rfl

/-- Weighted Euclidean vector norm `‖x‖_P = √(x ⬝ᵥ (P *ᵥ x))` induced by a positive definite
matrix `P`. -/
def posDefVecNorm {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (_hP : P.PosDef)
    (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (x ⬝ᵥ (P *ᵥ x))

/-- Definition lemma for `posDefVecNorm`. -/
theorem posDefVecNorm_def {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (x : Fin d → ℝ) : posDefVecNorm hP x = Real.sqrt (x ⬝ᵥ (P *ᵥ x)) :=
  rfl

/-- Compatibility between `Matrix.toNormedAddCommGroup` and `posDefVecNorm`: the norm on
`Fin d → ℝ` induced by `P.toNormedAddCommGroup hP` equals `posDefVecNorm hP x`. -/
theorem norm_toNormedAddCommGroup_eq_posDefVecNorm {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (x : Fin d → ℝ) :
    @norm (Fin d → ℝ) (P.toNormedAddCommGroup hP).toNorm x = posDefVecNorm hP x := by
  change Real.sqrt ((P *ᵥ x) ⬝ᵥ star x) = Real.sqrt (x ⬝ᵥ (P *ᵥ x))
  rw [star_trivial, dotProduct_comm]

/-- Nonnegativity of `posDefVecNorm`. -/
theorem posDefVecNorm_nonneg {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (x : Fin d → ℝ) : 0 ≤ posDefVecNorm hP x :=
  Real.sqrt_nonneg _

/-- Square of `posDefVecNorm`. -/
theorem posDefVecNorm_sq {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (x : Fin d → ℝ) : posDefVecNorm hP x ^ 2 = x ⬝ᵥ (P *ᵥ x) := by
  rw [posDefVecNorm_def, Real.sq_sqrt]
  simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg x

/-- Value of `posDefVecNorm` at `0`. -/
@[simp, grind =]
theorem posDefVecNorm_zero {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    posDefVecNorm hP 0 = 0 := by
  simp [posDefVecNorm_def]

/-- Positivity of `posDefVecNorm` on nonzero vectors. -/
theorem posDefVecNorm_pos_of_ne_zero {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < posDefVecNorm hP x := by
  rw [posDefVecNorm_def]
  exact Real.sqrt_pos.mpr (by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx)

/-- Definiteness of `posDefVecNorm`. -/
@[simp, grind =]
theorem posDefVecNorm_eq_zero_iff {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    {x : Fin d → ℝ} : posDefVecNorm hP x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ posDefVecNorm_zero hP⟩
  by_contra hne
  exact (posDefVecNorm_pos_of_ne_zero hP hne).ne' h

/-- Absolute homogeneity of `posDefVecNorm`. -/
@[simp, grind =]
theorem posDefVecNorm_smul {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (r : ℝ) (x : Fin d → ℝ) : posDefVecNorm hP (r • x) = |r| * posDefVecNorm hP x := by
  rw [posDefVecNorm_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs,
    posDefVecNorm_def]

/-- Triangle inequality for `posDefVecNorm`. -/
theorem posDefVecNorm_add_le {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (x y : Fin d → ℝ) :
    posDefVecNorm hP (x + y) ≤ posDefVecNorm hP x + posDefVecNorm hP y := by
  rw [← norm_toNormedAddCommGroup_eq_posDefVecNorm hP,
    ← norm_toNormedAddCommGroup_eq_posDefVecNorm hP,
    ← norm_toNormedAddCommGroup_eq_posDefVecNorm hP]
  exact @norm_add_le _
    (P.toNormedAddCommGroup hP).toSeminormedAddCommGroup.toSeminormedAddGroup x y

/-- Largest eigenvalue `λ_max(P)` of a positive definite matrix `P` in positive dimension. -/
def lamMaxPosDef {d : ℕ} [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) : ℝ :=
  hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definition lemma for `lamMaxPosDef`. -/
theorem lamMaxPosDef_def {d : ℕ} [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    lamMaxPosDef hP = hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  rfl

/-- Smallest eigenvalue `λ_min(P)` of a positive definite matrix `P` in positive dimension. -/
def lamMinPosDef {d : ℕ} [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) : ℝ :=
  hP.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definition lemma for `lamMinPosDef`. -/
theorem lamMinPosDef_def {d : ℕ} [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    lamMinPosDef hP =
      hP.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  rfl

/-- Positivity of the smallest eigenvalue `lamMinPosDef hP`. -/
theorem lamMinPosDef_pos {d : ℕ} [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    0 < lamMinPosDef hP := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let idx : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hpos := hP.eigenvalues_pos (e idx)
  simpa only [lamMinPosDef_def, Matrix.IsHermitian.eigenvalues, e, idx,
    Equiv.symm_apply_apply] using hpos

/-- Ordering `lamMinPosDef hP ≤ lamMaxPosDef hP`. -/
theorem lamMinPosDef_le_lamMaxPosDef {d : ℕ} [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) : lamMinPosDef hP ≤ lamMaxPosDef hP :=
  hP.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)

/-- Positivity of the largest eigenvalue `lamMaxPosDef hP`. -/
theorem lamMaxPosDef_pos {d : ℕ} [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    0 < lamMaxPosDef hP :=
  (lamMinPosDef_pos hP).trans_le (lamMinPosDef_le_lamMaxPosDef hP)

/-- Two-sided Rayleigh quotient sandwich for a positive definite matrix `P` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem rayleigh_sandwich_posDef {d : ℕ} [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    lamMinPosDef hP * ‖x‖ ^ 2 ≤ (WithLp.ofLp x) ⬝ᵥ (P *ᵥ WithLp.ofLp x) ∧
      (WithLp.ofLp x) ⬝ᵥ (P *ᵥ WithLp.ofLp x) ≤ lamMaxPosDef hP * ‖x‖ ^ 2 := by
  have hsand := hP.isHermitian.rayleigh_sandwich_toEuclideanLin x
  have hinner : ⟪x, P.toEuclideanLin x⟫_ℝ = (WithLp.ofLp x) ⬝ᵥ (P *ᵥ WithLp.ofLp x) := by
    change ⟪x, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) P x⟫_ℝ = _
    exact Matrix.inner_toEuclideanCLM P x x
  rw [hinner] at hsand
  exact hsand

/-- Helper: in any dimension `d`, `posDefVecNorm hP (A *ᵥ x)` is bounded by a nonnegative
constant times `posDefVecNorm hP x`. -/
private theorem exists_posDefVecNorm_bound {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, posDefVecNorm hP (A *ᵥ x) ≤ C * posDefVecNorm hP x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hAx : A *ᵥ x = 0 := by ext i; exact i.elim0
    rw [hAx, posDefVecNorm_zero, zero_mul]
  · have : NeZero d := ⟨hd.ne'⟩
    let Csq : ℝ :=
      (lamMaxPosDef hP / lamMinPosDef hP) * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ^ 2
    have hCsq_nonneg : 0 ≤ Csq :=
      mul_nonneg (div_pos (lamMaxPosDef_pos hP) (lamMinPosDef_pos hP)).le (sq_nonneg _)
    refine ⟨Real.sqrt Csq, Real.sqrt_nonneg _, fun x ↦ ?_⟩
    have hsq : posDefVecNorm hP (A *ᵥ x) ^ 2 ≤
        (Real.sqrt Csq * posDefVecNorm hP x) ^ 2 := by
      let vx : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      let vy : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A vx
      have hvy_ofLp : WithLp.ofLp vy = A *ᵥ x := rfl
      have h1 : posDefVecNorm hP (A *ᵥ x) ^ 2 ≤ lamMaxPosDef hP * ‖vy‖ ^ 2 := by
        rw [posDefVecNorm_sq, ← hvy_ofLp]
        exact (rayleigh_sandwich_posDef hP vy).2
      have h2 : ‖vy‖ ^ 2 ≤
          ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ^ 2 * ‖vx‖ ^ 2 := by
        have hle := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).le_opNorm vx
        have hsq' := (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hle
        simpa [vy, mul_pow] using hsq'
      have h3 : lamMinPosDef hP * ‖vx‖ ^ 2 ≤ posDefVecNorm hP x ^ 2 := by
        rw [posDefVecNorm_sq]
        exact (rayleigh_sandwich_posDef hP vx).1
      have h3' : ‖vx‖ ^ 2 ≤ posDefVecNorm hP x ^ 2 / lamMinPosDef hP :=
        (le_div_iff₀ (lamMinPosDef_pos hP)).mpr (by linarith)
      have hmax_nonneg : 0 ≤ lamMaxPosDef hP := (lamMaxPosDef_pos hP).le
      have hnorm_sq : 0 ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ^ 2 := sq_nonneg _
      rw [mul_pow, Real.sq_sqrt hCsq_nonneg]
      calc posDefVecNorm hP (A *ᵥ x) ^ 2
          ≤ lamMaxPosDef hP * ‖vy‖ ^ 2 := h1
        _ ≤ lamMaxPosDef hP *
              (‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ^ 2 * ‖vx‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 hmax_nonneg
        _ ≤ lamMaxPosDef hP *
              (‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ^ 2 *
                (posDefVecNorm hP x ^ 2 / lamMinPosDef hP)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3' hnorm_sq) hmax_nonneg
        _ = Csq * posDefVecNorm hP x ^ 2 := by
            dsimp [Csq]
            ring
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (posDefVecNorm_nonneg hP x)) hsq

/-- Linear map `A.mulVecLin` is continuous with respect to `P.toNormedAddCommGroup hP`. -/
theorem posDef_continuous_mulVecLin {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : P.PosDef) (A : Matrix (Fin d) (Fin d) ℝ) :
    @Continuous (Fin d → ℝ) (Fin d → ℝ)
      (P.toNormedAddCommGroup hP).toMetricSpace.toUniformSpace.toTopologicalSpace
      (P.toNormedAddCommGroup hP).toMetricSpace.toUniformSpace.toTopologicalSpace
      A.mulVecLin := by
  let mSpace : MetricSpace (Fin d → ℝ) := (P.toNormedAddCommGroup hP).toMetricSpace
  rw [@Metric.continuous_iff (Fin d → ℝ) (Fin d → ℝ)
    mSpace.toPseudoMetricSpace mSpace.toPseudoMetricSpace]
  obtain ⟨C, hC_nonneg, hC⟩ := exists_posDefVecNorm_bound hP A
  intro x ε hε
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨ε / (C + 1), div_pos hε hC1, fun y hy ↦ ?_⟩
  have hdist_yx : @dist (Fin d → ℝ) mSpace.toDist y x = posDefVecNorm hP (y - x) := by
    have hd : @dist (Fin d → ℝ) mSpace.toDist y x =
        @norm (Fin d → ℝ) (P.toNormedAddCommGroup hP).toNorm (y - x) :=
      @dist_eq_norm (Fin d → ℝ) (P.toNormedAddCommGroup hP).toSeminormedAddCommGroup y x
    rw [hd]
    exact norm_toNormedAddCommGroup_eq_posDefVecNorm hP (y - x)
  have hdist_Ayx :
      @dist (Fin d → ℝ) mSpace.toDist (A.mulVecLin y) (A.mulVecLin x) =
        posDefVecNorm hP (A *ᵥ (y - x)) := by
    have hd : @dist (Fin d → ℝ) mSpace.toDist (A.mulVecLin y) (A.mulVecLin x) =
        @norm (Fin d → ℝ) (P.toNormedAddCommGroup hP).toNorm (A *ᵥ y - A *ᵥ x) :=
      @dist_eq_norm (Fin d → ℝ) (P.toNormedAddCommGroup hP).toSeminormedAddCommGroup
        (A *ᵥ y) (A *ᵥ x)
    rw [hd, ← Matrix.mulVec_sub]
    exact norm_toNormedAddCommGroup_eq_posDefVecNorm hP (A *ᵥ (y - x))
  rw [hdist_yx] at hy
  rw [hdist_Ayx]
  calc posDefVecNorm hP (A *ᵥ (y - x))
      ≤ C * posDefVecNorm hP (y - x) := hC (y - x)
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hy.le hC_nonneg
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hC1)
    _ = ε := mul_div_cancel₀ ε hC1.ne'

/-- `NormedSpace ℝ (Fin d → ℝ)` compatible with `P.toNormedAddCommGroup hP`. -/
@[instance_reducible]
def posDefNormedSpace {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : P.PosDef) :
    @NormedSpace ℝ (Fin d → ℝ) _ (P.toNormedAddCommGroup hP).toSeminormedAddCommGroup :=
  @NormedSpace.mk ℝ (Fin d → ℝ) _ (P.toNormedAddCommGroup hP).toSeminormedAddCommGroup _
    fun r x ↦ by
      change @norm (Fin d → ℝ) (P.toNormedAddCommGroup hP).toNorm (r • x) ≤
        ‖r‖ * @norm (Fin d → ℝ) (P.toNormedAddCommGroup hP).toNorm x
      rw [norm_toNormedAddCommGroup_eq_posDefVecNorm hP,
        norm_toNormedAddCommGroup_eq_posDefVecNorm hP, posDefVecNorm_smul, Real.norm_eq_abs]

/-- Continuous linear operator `A.mulVecLin` on `(Fin d → ℝ)` equipped with
`P.toNormedAddCommGroup hP`. -/
def posDefCLM {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ)
      (Fin d → ℝ) (P.toNormedAddCommGroup hP).toMetricSpace.toUniformSpace.toTopologicalSpace _
      (Fin d → ℝ) (P.toNormedAddCommGroup hP).toMetricSpace.toUniformSpace.toTopologicalSpace _
      _ _ :=
  @ContinuousLinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ)
    (Fin d → ℝ) (P.toNormedAddCommGroup hP).toMetricSpace.toUniformSpace.toTopologicalSpace _
    (Fin d → ℝ) (P.toNormedAddCommGroup hP).toMetricSpace.toUniformSpace.toTopologicalSpace _
    _ _ A.mulVecLin (posDef_continuous_mulVecLin P hP A)

/-- Operator norm `‖A‖_P` of a `d × d` real matrix `A` with respect to the weighted norm
`P.toNormedAddCommGroup hP` on `Fin d → ℝ`. -/
def posDefOpNorm {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  @ContinuousLinearMap.opNorm ℝ ℝ (Fin d → ℝ) (Fin d → ℝ)
    (P.toNormedAddCommGroup hP).toSeminormedAddCommGroup
    (P.toNormedAddCommGroup hP).toSeminormedAddCommGroup
    _ _ (posDefNormedSpace P hP) (posDefNormedSpace P hP) (RingHom.id ℝ) (posDefCLM P hP A)

/-- Nonnegativity of `posDefOpNorm`. -/
theorem posDefOpNorm_nonneg {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ posDefOpNorm P hP A :=
  @ContinuousLinearMap.opNorm_nonneg ℝ ℝ (Fin d → ℝ) (Fin d → ℝ)
    (P.toNormedAddCommGroup hP).toSeminormedAddCommGroup
    (P.toNormedAddCommGroup hP).toSeminormedAddCommGroup
    _ _ (posDefNormedSpace P hP) (posDefNormedSpace P hP) (RingHom.id ℝ) (posDefCLM P hP A)

/-- Fundamental operator norm inequality `‖A x‖_P ≤ ‖A‖_P * ‖x‖_P`. -/
theorem posDefVecNorm_mulVec_le {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    posDefVecNorm hP (A *ᵥ x) ≤ posDefOpNorm P hP A * posDefVecNorm hP x := by
  let _instS := (P.toNormedAddCommGroup hP).toSeminormedAddCommGroup
  let _instN := posDefNormedSpace P hP
  have h := ContinuousLinearMap.le_opNorm (posDefCLM P hP A) x
  have happ : (posDefCLM P hP A) x = A *ᵥ x := rfl
  have hop : ‖posDefCLM P hP A‖ = posDefOpNorm P hP A := rfl
  have hnorm : ∀ y : Fin d → ℝ,
      @norm (Fin d → ℝ) (P.toNormedAddCommGroup hP).toNorm y = posDefVecNorm hP y :=
    fun y ↦ norm_toNormedAddCommGroup_eq_posDefVecNorm hP y
  rw [happ, hop, hnorm, hnorm] at h
  exact h

/-- Characterization of upper bounds on `posDefOpNorm`: for `M ≥ 0`, `‖A‖_P ≤ M` iff
`‖A x‖_P ≤ M * ‖x‖_P` for all `x`. -/
theorem posDefOpNorm_le_iff {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    {A : Matrix (Fin d) (Fin d) ℝ} {M : ℝ} (hM : 0 ≤ M) :
    posDefOpNorm P hP A ≤ M ↔
      ∀ x : Fin d → ℝ, posDefVecNorm hP (A *ᵥ x) ≤ M * posDefVecNorm hP x := by
  constructor
  · intro hA x
    exact (posDefVecNorm_mulVec_le P hP A x).trans
      (mul_le_mul_of_nonneg_right hA (posDefVecNorm_nonneg hP x))
  · intro hx
    refine @ContinuousLinearMap.opNorm_le_bound ℝ ℝ (Fin d → ℝ) (Fin d → ℝ)
      (P.toNormedAddCommGroup hP).toSeminormedAddCommGroup
      (P.toNormedAddCommGroup hP).toSeminormedAddCommGroup
      _ _ (posDefNormedSpace P hP) (posDefNormedSpace P hP) (RingHom.id ℝ)
      (posDefCLM P hP A) M hM fun x ↦ ?_
    have happ : (posDefCLM P hP A) x = A *ᵥ x := rfl
    rw [happ]
    have hnorm : ∀ y : Fin d → ℝ,
        @norm (Fin d → ℝ) (P.toNormedAddCommGroup hP).toNorm y = posDefVecNorm hP y :=
      fun y ↦ norm_toNormedAddCommGroup_eq_posDefVecNorm hP y
    simpa only [hnorm] using hx x

/-- Upper bound `‖1‖_P ≤ 1` for the identity matrix. -/
theorem posDefOpNorm_one_le {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosDef) :
    posDefOpNorm P hP 1 ≤ 1 :=
  (posDefOpNorm_le_iff hP zero_le_one).mpr fun x ↦ by simp

/-- Submultiplicativity `‖B * C‖_P ≤ ‖B‖_P * ‖C‖_P` of `posDefOpNorm`. -/
theorem posDefOpNorm_submultiplicative {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosDef)
    (B C : Matrix (Fin d) (Fin d) ℝ) :
    posDefOpNorm P hP (B * C) ≤ posDefOpNorm P hP B * posDefOpNorm P hP C := by
  refine (posDefOpNorm_le_iff hP
    (mul_nonneg (posDefOpNorm_nonneg P hP B) (posDefOpNorm_nonneg P hP C))).mpr fun x ↦ ?_
  calc posDefVecNorm hP ((B * C) *ᵥ x)
      = posDefVecNorm hP (B *ᵥ (C *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
    _ ≤ posDefOpNorm P hP B * posDefVecNorm hP (C *ᵥ x) :=
        posDefVecNorm_mulVec_le P hP B (C *ᵥ x)
    _ ≤ posDefOpNorm P hP B * (posDefOpNorm P hP C * posDefVecNorm hP x) :=
        mul_le_mul_of_nonneg_left (posDefVecNorm_mulVec_le P hP C x) (posDefOpNorm_nonneg P hP B)
    _ = (posDefOpNorm P hP B * posDefOpNorm P hP C) * posDefVecNorm hP x := by ring

/-- Power inequality `‖A ^ k‖_P ≤ ‖A‖_P ^ k`. -/
theorem posDefOpNorm_pow_le {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    posDefOpNorm P hP (A ^ k) ≤ posDefOpNorm P hP A ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact posDefOpNorm_one_le P hP
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (posDefOpNorm_submultiplicative P hP (A ^ k) A).trans
      (mul_le_mul_of_nonneg_right ih (posDefOpNorm_nonneg P hP A))

/-- Positivity `0 < posDefOpNorm P hP A` whenever `A ≠ 0`. -/
theorem posDefOpNorm_pos_of_ne_zero {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosDef)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ≠ 0) : 0 < posDefOpNorm P hP A := by
  have hex : ∃ i j : Fin d, A i j ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hA (Matrix.ext fun i j ↦ hnot i j)
  obtain ⟨i, j, hij⟩ := hex
  let x : Fin d → ℝ := Pi.single j 1
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have hxj : x j = 0 := congrFun hx0 j
    simp [x] at hxj
  have hAx_ne : A *ᵥ x ≠ 0 := fun hAx0 ↦ by
    have hAxi : (A *ᵥ x) i = 0 := congrFun hAx0 i
    rw [Matrix.mulVec, dotProduct] at hAxi
    have hsum : (∑ m : Fin d, A i m * x m) = A i j := by
      refine (Finset.sum_eq_single j (fun m _ hm ↦ ?_)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans ?_
      · simp [x, hm]
      · simp [x]
    rw [hsum] at hAxi
    exact hij hAxi
  have h1 : 0 < posDefVecNorm hP (A *ᵥ x) := posDefVecNorm_pos_of_ne_zero hP hAx_ne
  have h2 : 0 < posDefVecNorm hP x := posDefVecNorm_pos_of_ne_zero hP hx_ne
  have hle := posDefVecNorm_mulVec_le P hP A x
  exact pos_of_mul_pos_left (h1.trans_le hle) h2.le

/-- Any solution `P` of the discrete Lyapunov equation `IsDiscreteLyapunovSol A P` in positive
dimension induces a contraction `posDefOpNorm P hL.1 A < 1`. -/
theorem posDefOpNorm_lt_one_of_isDiscreteLyapunovSol {d : ℕ} [NeZero d]
    {A P : Matrix (Fin d) (Fin d) ℝ} (hL : IsDiscreteLyapunovSol A P) :
    posDefOpNorm P hL.1 A < 1 := by
  have hP : P.PosDef := hL.1
  have hQ : (P - Aᵀ * P * A).PosDef := hL.2
  let c : ℝ := lamMinPosDef hQ / lamMaxPosDef hP
  have hc_pos : 0 < c := div_pos (lamMinPosDef_pos hQ) (lamMaxPosDef_pos hP)
  have hstep : ∀ x : Fin d → ℝ,
      posDefVecNorm hP (A *ᵥ x) ^ 2 ≤ (1 - c) * posDefVecNorm hP x ^ 2 := by
    intro x
    let vx : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hquad_diff :
        x ⬝ᵥ (P *ᵥ x) - (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) =
          x ⬝ᵥ ((P - Aᵀ * P * A) *ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc, Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (A *ᵥ x) (P * A) x,
        Matrix.dotProduct_mulVec x (Aᵀ * (P * A)) x]
      simp only [Matrix.vecMul_mulVec]
    have hQ_lb : lamMinPosDef hQ * ‖vx‖ ^ 2 ≤ x ⬝ᵥ ((P - Aᵀ * P * A) *ᵥ x) :=
      (rayleigh_sandwich_posDef hQ vx).1
    have hP_ub : x ⬝ᵥ (P *ᵥ x) ≤ lamMaxPosDef hP * ‖vx‖ ^ 2 :=
      (rayleigh_sandwich_posDef hP vx).2
    have hc_le : c * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ ((P - Aᵀ * P * A) *ᵥ x) := by
      have h1 : c * (x ⬝ᵥ (P *ᵥ x)) ≤ c * (lamMaxPosDef hP * ‖vx‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hP_ub hc_pos.le
      have h2 : c * (lamMaxPosDef hP * ‖vx‖ ^ 2) = lamMinPosDef hQ * ‖vx‖ ^ 2 := by
        dsimp [c]
        rw [← mul_assoc, div_mul_cancel₀ _ (lamMaxPosDef_pos hP).ne']
      linarith
    rw [posDefVecNorm_sq, posDefVecNorm_sq]
    linarith
  have hc_le_one : c ≤ 1 := by
    let e0 : Fin d → ℝ := Pi.single ⟨0, NeZero.pos d⟩ 1
    have he0_ne : e0 ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 ⟨0, NeZero.pos d⟩
      simp [e0] at h
    have he0_pos : 0 < posDefVecNorm hP e0 ^ 2 :=
      sq_pos_of_pos (posDefVecNorm_pos_of_ne_zero hP he0_ne)
    have h0 := hstep e0
    have hmul : 0 ≤ (1 - c) * posDefVecNorm hP e0 ^ 2 := (sq_nonneg _).trans h0
    linarith [nonneg_of_mul_nonneg_left hmul he0_pos]
  have h1c_nonneg : 0 ≤ 1 - c := sub_nonneg.mpr hc_le_one
  have hM_lt : Real.sqrt (1 - c) < 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h1c_nonneg (by linarith)
  have hbound : posDefOpNorm P hL.1 A ≤ Real.sqrt (1 - c) := by
    refine (posDefOpNorm_le_iff hL.1 (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
    have hsq : posDefVecNorm hP (A *ᵥ x) ^ 2 ≤
        (Real.sqrt (1 - c) * posDefVecNorm hP x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1c_nonneg]
      exact hstep x
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (posDefVecNorm_nonneg hP x)) hsq
  exact hbound.trans_lt hM_lt

/-- Exponential Lyapunov upper bound on the Euclidean operator norm squared of matrix powers:
`‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ k)‖ ^ 2 ≤ (λ_max(P) / λ_min(P)) * (‖A‖_P ^ 2) ^ k`. -/
theorem l2_opNorm_sq_pow_le_lyapunov {d : ℕ} [NeZero d] {A P : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsDiscreteLyapunovSol A P) (k : ℕ) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ^ 2 ≤
      (lamMaxPosDef hL.1 / lamMinPosDef hL.1) * (posDefOpNorm P hL.1 A ^ 2) ^ k := by
  have hP : P.PosDef := hL.1
  let M : ℝ := (lamMaxPosDef hL.1 / lamMinPosDef hL.1) * (posDefOpNorm P hL.1 A ^ 2) ^ k
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (div_pos (lamMaxPosDef_pos hL.1) (lamMinPosDef_pos hL.1)).le
      (pow_nonneg (sq_nonneg _) k)
  have hop : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ≤ Real.sqrt M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k) x‖ ^ 2 ≤
        (Real.sqrt M * ‖x‖) ^ 2 := by
      let y : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k) x
      have hy_ofLp : WithLp.ofLp y = (A ^ k) *ᵥ WithLp.ofLp x := rfl
      have h1 : lamMinPosDef hL.1 * ‖y‖ ^ 2 ≤ posDefVecNorm hP (WithLp.ofLp y) ^ 2 := by
        rw [posDefVecNorm_sq]
        exact (rayleigh_sandwich_posDef hL.1 y).1
      have h2 : posDefVecNorm hP ((A ^ k) *ᵥ WithLp.ofLp x) ≤
          posDefOpNorm P hL.1 A ^ k * posDefVecNorm hP (WithLp.ofLp x) :=
        (posDefVecNorm_mulVec_le P hL.1 (A ^ k) (WithLp.ofLp x)).trans
          (mul_le_mul_of_nonneg_right (posDefOpNorm_pow_le P hL.1 A k)
            (posDefVecNorm_nonneg hP (WithLp.ofLp x)))
      have h2sq : posDefVecNorm hP (WithLp.ofLp y) ^ 2 ≤
          (posDefOpNorm P hL.1 A ^ k) ^ 2 * posDefVecNorm hP (WithLp.ofLp x) ^ 2 := by
        rw [hy_ofLp, ← mul_pow]
        exact (sq_le_sq₀ (posDefVecNorm_nonneg hP _)
          (mul_nonneg (pow_nonneg (posDefOpNorm_nonneg P hL.1 A) k)
            (posDefVecNorm_nonneg hP _))).mpr h2
      have h3 : posDefVecNorm hP (WithLp.ofLp x) ^ 2 ≤ lamMaxPosDef hL.1 * ‖x‖ ^ 2 := by
        rw [posDefVecNorm_sq]
        exact (rayleigh_sandwich_posDef hL.1 x).2
      have hpow_sq : (posDefOpNorm P hL.1 A ^ k) ^ 2 = (posDefOpNorm P hL.1 A ^ 2) ^ k := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      have hlam_min : 0 < lamMinPosDef hL.1 := lamMinPosDef_pos hL.1
      have hmain : lamMinPosDef hL.1 * ‖y‖ ^ 2 ≤
          (posDefOpNorm P hL.1 A ^ 2) ^ k * (lamMaxPosDef hL.1 * ‖x‖ ^ 2) := by
        calc lamMinPosDef hL.1 * ‖y‖ ^ 2
            ≤ posDefVecNorm hP (WithLp.ofLp y) ^ 2 := h1
          _ ≤ (posDefOpNorm P hL.1 A ^ k) ^ 2 * posDefVecNorm hP (WithLp.ofLp x) ^ 2 := h2sq
          _ ≤ (posDefOpNorm P hL.1 A ^ k) ^ 2 * (lamMaxPosDef hL.1 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
          _ = (posDefOpNorm P hL.1 A ^ 2) ^ k * (lamMaxPosDef hL.1 * ‖x‖ ^ 2) := by
              rw [hpow_sq]
      rw [mul_pow, Real.sq_sqrt hM_nonneg]
      have hdiv : ‖y‖ ^ 2 ≤
          (posDefOpNorm P hL.1 A ^ 2) ^ k * (lamMaxPosDef hL.1 * ‖x‖ ^ 2) / lamMinPosDef hL.1 :=
        (le_div_iff₀ hlam_min).mpr (by rw [mul_comm]; exact hmain)
      calc ‖y‖ ^ 2
          ≤ (posDefOpNorm P hL.1 A ^ 2) ^ k * (lamMaxPosDef hL.1 * ‖x‖ ^ 2) /
              lamMinPosDef hL.1 := hdiv
        _ = M * ‖x‖ ^ 2 := by
            dsimp [M]
            ring
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq
  have hsq_op := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hop
  rwa [Real.sq_sqrt hM_nonneg] at hsq_op

/-- Convergence to `0` and membership in `LambdaSet` for `z k = ‖toEuclideanCLM (A ^ k)‖ ^ 2`
whenever `A` admits a discrete Lyapunov solution `P`. -/
theorem tendsto_zero_and_mem_lambdaSet_of_isDiscreteLyapunovSol {d : ℕ} [NeZero d]
    {A P : Matrix (Fin d) (Fin d) ℝ} (hL : IsDiscreteLyapunovSol A P) :
    let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ^ 2
    Filter.Tendsto z Filter.atTop (nhds 0) ∧
      seqLimsup z = 0 ∧
      z ∈ LambdaSet := by
  intro z
  have hlt1 : posDefOpNorm P hL.1 A < 1 := posDefOpNorm_lt_one_of_isDiscreteLyapunovSol hL
  have hnn : 0 ≤ posDefOpNorm P hL.1 A := posDefOpNorm_nonneg P hL.1 A
  have hsq_nonneg : 0 ≤ posDefOpNorm P hL.1 A ^ 2 := sq_nonneg _
  have hsq_lt1 : posDefOpNorm P hL.1 A ^ 2 < 1 := by nlinarith
  have htend_pow : Filter.Tendsto (fun k : ℕ ↦ (posDefOpNorm P hL.1 A ^ 2) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hsq_nonneg hsq_lt1
  let c : ℝ := lamMaxPosDef hL.1 / lamMinPosDef hL.1
  have htend_ub : Filter.Tendsto (fun k : ℕ ↦ c * (posDefOpNorm P hL.1 A ^ 2) ^ k)
      Filter.atTop (nhds (c * 0)) :=
    htend_pow.const_mul c
  rw [mul_zero] at htend_ub
  have htend_z : Filter.Tendsto z Filter.atTop (nhds 0) :=
    squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ l2_opNorm_sq_pow_le_lyapunov hL k) htend_ub
  have hlim_ge0 : (0 : EReal) ≤ seqLimsup z := by
    rw [seqLimsup_def]
    exact Filter.le_limsup_of_frequently_le
      (Filter.Frequently.of_forall fun k ↦ EReal.coe_nonneg.mpr (sq_nonneg _))
      (by isBoundedDefault)
  have hlim_le_eps : ∀ ε > (0 : ℝ), seqLimsup z ≤ (ε : EReal) := by
    intro ε hε
    rw [seqLimsup_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    have hev : ∀ᶠ k : ℕ in Filter.atTop, z k < ε := htend_z.eventually (Iio_mem_nhds hε)
    exact hev.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk.le
  have hlim_ntop : seqLimsup z ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (hlim_le_eps 1 one_pos) (EReal.coe_lt_top 1))
  have hlim_nbot : seqLimsup z ≠ ⊥ := by
    intro hbot
    rw [hbot] at hlim_ge0
    exact (EReal.bot_lt_coe 0).not_ge hlim_ge0
  have hlim_coe : seqLimsup z = ((seqLimsup z).toReal : EReal) :=
    (EReal.coe_toReal hlim_ntop hlim_nbot).symm
  have hlim_le0_real : (seqLimsup z).toReal ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' := hlim_le_eps ε hε
    rw [hlim_coe, EReal.coe_le_coe_iff] at hε'
    linarith
  have hlim_le0 : seqLimsup z ≤ (0 : EReal) := by
    rw [hlim_coe]
    exact EReal.coe_le_coe_iff.mpr hlim_le0_real
  have hlimsup : seqLimsup z = 0 := le_antisymm hlim_le0 hlim_ge0
  have hz_mem : z ∈ LambdaSet := by
    rw [mem_lambdaSet_iff_seqLimsup_lt_top, hlimsup]
    exact EReal.coe_lt_top 0
  exact ⟨htend_z, hlimsup, hz_mem⟩

/-- Automatic nonemptiness of `rStrictSet z` (since `seqLimsup z = 0 < 1 = z 0`) for every
matrix `A` admitting a discrete Lyapunov solution `P` in positive dimension. -/
theorem rStrictSet_nonempty_of_isDiscreteLyapunovSol {d : ℕ} [NeZero d]
    {A P : Matrix (Fin d) (Fin d) ℝ} (hL : IsDiscreteLyapunovSol A P) :
    (rStrictSet
      (fun k : ℕ ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ^ 2)).Nonempty := by
  let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ^ 2
  have hlim : seqLimsup z = 0 := (tendsto_zero_and_mem_lambdaSet_of_isDiscreteLyapunovSol hL).2.1
  have hz0 : z 0 = 1 := by
    dsimp [z]
    rw [pow_zero, map_one, norm_one, one_pow]
  refine ⟨0, ?_⟩
  rw [mem_rStrictSet_iff, hlim]
  change (0 : EReal) < (z 0 : EReal)
  rw [hz0]
  exact EReal.coe_lt_coe_iff.mpr one_pos

/-- Positivity `0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ^ 2` whenever `B ≠ 0`. -/
theorem l2_opNorm_sq_pos_of_ne_zero {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B ≠ 0) :
    0 < ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B‖ ^ 2 := by
  have hne : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B ≠ 0 := by
    intro h0
    apply hB
    exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective (by simpa using h0)
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Constant useful Lyapunov upper bound pair in `gammaZeroCst z` and exact formula for
`fuFunReal`, together with the finite truncation bound on `ksNat z`. -/
theorem lyapunov_gammaZeroCst {d : ℕ} [NeZero d] {A P : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ≠ 0) (hL : IsDiscreteLyapunovSol A P) :
    let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ^ 2
    let hc : 0 < lamMaxPosDef hL.1 / lamMinPosDef hL.1 :=
      div_pos (lamMaxPosDef_pos hL.1) (lamMinPosDef_pos hL.1)
    let hP : OmegaUnit := OmegaUnit.affine hc 0
    let hβ : posDefOpNorm P hL.1 A ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨sq_pos_of_pos (posDefOpNorm_pos_of_ne_zero P hL.1 hA),
        by nlinarith [posDefOpNorm_nonneg P hL.1 A,
          posDefOpNorm_lt_one_of_isDiscreteLyapunovSol hL]⟩
    let βP : UnitOpen := ⟨posDefOpNorm P hL.1 A ^ 2, hβ⟩
    (fun _ ↦ hP, fun _ ↦ βP) ∈ gammaZeroCst z ∧
      0 ∈ resSet z (fun _ ↦ hP) ∧
      (∀ k, A ^ k ≠ 0 → k ∈ resSet z (fun _ ↦ hP)) ∧
      IsUseful z (fun _ ↦ hP) (fun _ ↦ βP) ∧
      z ∈ LambdaSet ∧
      (rStrictSet z).Nonempty ∧
      ksNat z ∈ resSet z (fun _ ↦ hP) ∧
      (∀ k, A ^ k ≠ 0 →
        fuFunReal z k (fun _ ↦ hP) (fun _ ↦ βP) =
          Real.log ((lamMinPosDef hL.1 / lamMaxPosDef hL.1) * z k) /
            (2 * Real.log (posDefOpNorm P hL.1 A))) ∧
      (∀ k, A ^ k ≠ 0 → (ksNat z : ℝ) ≤ fuFunReal z k (fun _ ↦ hP) (fun _ ↦ βP)) ∧
      (ksNat z ≤ Nat.floor (fuFunReal z (ksNat z) (fun _ ↦ hP) (fun _ ↦ βP)) ∧
        seqSupReal z =
          (Finset.range
            (Nat.floor (fuFunReal z (ksNat z) (fun _ ↦ hP) (fun _ ↦ βP)) + 1)).sup'
            Finset.nonempty_range_add_one z) := by
  intro z hc hP hβ βP
  have hmem : (fun _ ↦ hP, fun _ ↦ βP) ∈ gammaSet z := by
    intro k
    simp only [hP, βP, OmegaUnit.affine_apply, add_zero]
    exact l2_opNorm_sq_pow_le_lyapunov hL k
  have hzcst : (fun _ ↦ hP, fun _ ↦ βP) ∈ gammaZeroCst z :=
    ⟨hmem, hP, βP, fun _ ↦ ⟨rfl, rfl⟩⟩
  have hres0 : 0 ∈ resSet z (fun _ ↦ hP) := by
    rw [mem_resSet_iff, OmegaUnit.affine_atZero]
    dsimp [z]
    rw [pow_zero, map_one, norm_one, one_pow]
    exact one_pos
  have hres_ne : ∀ k, A ^ k ≠ 0 → k ∈ resSet z (fun _ ↦ hP) := by
    intro k hk
    rw [mem_resSet_iff, OmegaUnit.affine_atZero]
    exact l2_opNorm_sq_pos_of_ne_zero hk
  have huse : IsUseful z (fun _ ↦ hP) (fun _ ↦ βP) := ⟨hmem, 0, hres0⟩
  have hz_lam : z ∈ LambdaSet := (tendsto_zero_and_mem_lambdaSet_of_isDiscreteLyapunovSol hL).2.2
  have hz_r : (rStrictSet z).Nonempty := rStrictSet_nonempty_of_isDiscreteLyapunovSol hL
  have hdelta : (deltaStrictSet z).Nonempty :=
    (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hz_lam).mpr hz_r
  have hks_arg : ksNat z ∈ argmaxSet z := (ksInf_eq_greatest_argmaxSet hz_lam hdelta).1
  have hz0_one : z 0 = 1 := by
    dsimp [z]
    rw [pow_zero, map_one, norm_one, one_pow]
  have hks_res : ksNat z ∈ resSet z (fun _ ↦ hP) := by
    rw [mem_resSet_iff, OmegaUnit.affine_atZero]
    have h0_le : z 0 ≤ z (ksNat z) := mem_argmaxSet_iff_forall_le.mp hks_arg 0
    linarith
  have hfu_eq : ∀ k, A ^ k ≠ 0 →
      fuFunReal z k (fun _ ↦ hP) (fun _ ↦ βP) =
        Real.log ((lamMinPosDef hL.1 / lamMaxPosDef hL.1) * z k) /
          (2 * Real.log (posDefOpNorm P hL.1 A)) := by
    intro k hk
    have hk_res : k ∈ resSet z (fun _ ↦ hP) := hres_ne k hk
    rw [fuFunReal_of_mem hmem hk_res]
    have hk_le_one : z k ≤ hP.atOne := le_atOne_of_mem_gammaFSet ⟨fun _ ↦ βP, hmem⟩ k
    rw [OmegaUnit.affine_atOne, add_zero] at hk_le_one
    have hz_nonneg : 0 ≤ z k := sq_nonneg _
    have hratio_mem : z k / (lamMaxPosDef hL.1 / lamMinPosDef hL.1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hz_nonneg hc.le, (div_le_one hc).mpr hk_le_one⟩
    have hinv_eq : hP.invFun (z k) = (lamMinPosDef hL.1 / lamMaxPosDef hL.1) * z k := by
      have happ : hP ⟨z k / (lamMaxPosDef hL.1 / lamMinPosDef hL.1), hratio_mem⟩ = z k := by
        simp only [hP, OmegaUnit.affine_apply, add_zero]
        exact mul_div_cancel₀ _ hc.ne'
      calc hP.invFun (z k)
          = hP.invFun (hP ⟨z k / (lamMaxPosDef hL.1 / lamMinPosDef hL.1), hratio_mem⟩) := by
              rw [happ]
        _ = z k / (lamMaxPosDef hL.1 / lamMinPosDef hL.1) := hP.invFun_apply _
        _ = (lamMinPosDef hL.1 / lamMaxPosDef hL.1) * z k := by
            rw [div_eq_mul_inv, inv_div, div_eq_mul_inv]
            ring
    have hlog_den : Real.log (βP.1) = 2 * Real.log (posDefOpNorm P hL.1 A) := by
      dsimp [βP]
      rw [Real.log_pow]
      norm_num
    rw [hinv_eq, hlog_den]
  have hks_le : ∀ k, A ^ k ≠ 0 →
      (ksNat z : ℝ) ≤ fuFunReal z k (fun _ ↦ hP) (fun _ ↦ βP) := by
    intro k hk
    have h0 := gammaZeroCst_subset_gammaZeroDec z hzcst
    have hle := ksNat_le_fuFun_zeroDec hz_lam hz_r h0 huse k
    rw [← coe_fuFunReal hmem (hres_ne k hk), EReal.coe_le_coe_iff] at hle
    exact hle
  have htrunc := seqSupReal_eq_finset_sup_of_zeroCst hz_lam hz_r hzcst huse
  change ksNat z ≤ Nat.floor (fuFunReal z (ksNat z) (fun _ ↦ hP) (fun _ ↦ βP)) ∧
    seqSupReal z =
      (Finset.range (Nat.floor (fuFunReal z (ksNat z) (fun _ ↦ hP) (fun _ ↦ βP)) + 1)).sup'
        Finset.nonempty_range_add_one z at htrunc
  exact ⟨hzcst, hres0, hres_ne, huse, hz_lam, hz_r, hks_res, hfu_eq, hks_le, htrunc⟩

/-! ### 4.5.3 Non-constant decreasing Lyapunov sequences -/

/-- Non-constant decreasing discrete Lyapunov sequences `(P_k)` yield useful elements of
`gammaZeroDec z`, bounding `ksNat z` by `fuFunReal z k hSeq βSeq` and truncating `seqSupReal z`
at every index `k` with `A ^ k ≠ 0`. -/
theorem lyapunov_gammaZeroDec {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ≠ 0)
    {P : ℕ → Matrix (Fin d) (Fin d) ℝ} (hL : ∀ k, IsDiscreteLyapunovSol A (P k))
    (hCond : ∀ k, lamMaxPosDef (hL (k + 1)).1 / lamMinPosDef (hL (k + 1)).1 ≤
      lamMaxPosDef (hL k).1 / lamMinPosDef (hL k).1)
    (hNorm : ∀ k, posDefOpNorm (P (k + 1)) (hL (k + 1)).1 A ≤
      posDefOpNorm (P k) (hL k).1 A) :
    let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ^ 2
    let hSeq : ℕ → OmegaUnit := fun k ↦
      OmegaUnit.affine (div_pos (lamMaxPosDef_pos (hL k).1) (lamMinPosDef_pos (hL k).1)) 0
    let hβ : ∀ k, posDefOpNorm (P k) (hL k).1 A ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
      ⟨sq_pos_of_pos (posDefOpNorm_pos_of_ne_zero (P k) (hL k).1 hA),
        by nlinarith [posDefOpNorm_nonneg (P k) (hL k).1 A,
          posDefOpNorm_lt_one_of_isDiscreteLyapunovSol (hL k)]⟩
    let βSeq : ℕ → UnitOpen := fun k ↦ ⟨posDefOpNorm (P k) (hL k).1 A ^ 2, hβ k⟩
    (hSeq, βSeq) ∈ gammaZeroDec z ∧
      0 ∈ resSet z hSeq ∧
      (∀ k, A ^ k ≠ 0 → k ∈ resSet z hSeq) ∧
      IsUseful z hSeq βSeq ∧
      z ∈ LambdaSet ∧
      (rStrictSet z).Nonempty ∧
      (∀ k, A ^ k ≠ 0 →
        fuFunReal z k hSeq βSeq =
          Real.log ((lamMinPosDef (hL k).1 / lamMaxPosDef (hL k).1) * z k) /
            (2 * Real.log (posDefOpNorm (P k) (hL k).1 A))) ∧
      (∀ k, A ^ k ≠ 0 →
        (ksNat z : ℝ) ≤ fuFunReal z k hSeq βSeq ∧
          ksNat z ≤ Nat.floor (fuFunReal z k hSeq βSeq) ∧
          seqSupReal z =
            (Finset.range (Nat.floor (fuFunReal z k hSeq βSeq) + 1)).sup'
              Finset.nonempty_range_add_one z) := by
  intro z hSeq hβ βSeq
  have hmem : (hSeq, βSeq) ∈ gammaSet z := by
    intro k
    simp only [hSeq, βSeq, OmegaUnit.affine_apply, add_zero]
    exact l2_opNorm_sq_pow_le_lyapunov (hL k) k
  have hdec : ∀ k : ℕ, hSeq (k + 1) ≤ hSeq k ∧ βSeq (k + 1) ≤ βSeq k := by
    intro k
    refine ⟨fun x ↦ ?_, ?_⟩
    · simp only [hSeq, OmegaUnit.affine_apply, add_zero]
      exact mul_le_mul_of_nonneg_right (hCond k) x.2.1
    · change posDefOpNorm (P (k + 1)) (hL (k + 1)).1 A ^ 2 ≤
        posDefOpNorm (P k) (hL k).1 A ^ 2
      exact pow_le_pow_left₀ (posDefOpNorm_nonneg _ _ _) (hNorm k) 2
  have hzeroDec : (hSeq, βSeq) ∈ gammaZeroDec z := ⟨hmem, hdec⟩
  have hres0 : 0 ∈ resSet z hSeq := by
    rw [mem_resSet_iff]
    simp only [hSeq, OmegaUnit.affine_atZero]
    dsimp [z]
    rw [pow_zero, map_one, norm_one, one_pow]
    exact one_pos
  have hres_ne : ∀ k, A ^ k ≠ 0 → k ∈ resSet z hSeq := by
    intro k hk
    rw [mem_resSet_iff]
    simp only [hSeq, OmegaUnit.affine_atZero]
    exact l2_opNorm_sq_pos_of_ne_zero hk
  have huse : IsUseful z hSeq βSeq := ⟨hmem, 0, hres0⟩
  have hz_lam : z ∈ LambdaSet :=
    (tendsto_zero_and_mem_lambdaSet_of_isDiscreteLyapunovSol (hL 0)).2.2
  have hz_r : (rStrictSet z).Nonempty := rStrictSet_nonempty_of_isDiscreteLyapunovSol (hL 0)
  have hfu_eq : ∀ k, A ^ k ≠ 0 →
      fuFunReal z k hSeq βSeq =
        Real.log ((lamMinPosDef (hL k).1 / lamMaxPosDef (hL k).1) * z k) /
          (2 * Real.log (posDefOpNorm (P k) (hL k).1 A)) := by
    intro k hk
    have hk_res : k ∈ resSet z hSeq := hres_ne k hk
    rw [fuFunReal_of_mem hmem hk_res]
    have hck_pos : 0 < lamMaxPosDef (hL k).1 / lamMinPosDef (hL k).1 :=
      div_pos (lamMaxPosDef_pos (hL k).1) (lamMinPosDef_pos (hL k).1)
    have hk_le_one : z k ≤ (hSeq k).atOne := le_atOne_of_mem_gammaFSet ⟨βSeq, hmem⟩ k
    simp only [hSeq, OmegaUnit.affine_atOne, add_zero] at hk_le_one
    have hratio_mem : z k / (lamMaxPosDef (hL k).1 / lamMinPosDef (hL k).1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sq_nonneg _) hck_pos.le, (div_le_one hck_pos).mpr hk_le_one⟩
    have hinv_eq : (hSeq k).invFun (z k) =
        (lamMinPosDef (hL k).1 / lamMaxPosDef (hL k).1) * z k := by
      have happ : (hSeq k) ⟨z k / (lamMaxPosDef (hL k).1 / lamMinPosDef (hL k).1),
          hratio_mem⟩ = z k := by
        simp only [hSeq, OmegaUnit.affine_apply, add_zero]
        exact mul_div_cancel₀ _ hck_pos.ne'
      calc (hSeq k).invFun (z k)
          = (hSeq k).invFun ((hSeq k) ⟨z k / (lamMaxPosDef (hL k).1 / lamMinPosDef (hL k).1),
              hratio_mem⟩) := by rw [happ]
        _ = z k / (lamMaxPosDef (hL k).1 / lamMinPosDef (hL k).1) := (hSeq k).invFun_apply _
        _ = (lamMinPosDef (hL k).1 / lamMaxPosDef (hL k).1) * z k := by
            rw [div_eq_mul_inv, inv_div, div_eq_mul_inv]
            ring
    have hlog_den : Real.log (βSeq k).1 = 2 * Real.log (posDefOpNorm (P k) (hL k).1 A) := by
      dsimp [βSeq]
      rw [Real.log_pow]
      norm_num
    rw [hinv_eq, hlog_den]
  have hks_bounds : ∀ k, A ^ k ≠ 0 →
      (ksNat z : ℝ) ≤ fuFunReal z k hSeq βSeq ∧
        ksNat z ≤ Nat.floor (fuFunReal z k hSeq βSeq) ∧
        seqSupReal z =
          (Finset.range (Nat.floor (fuFunReal z k hSeq βSeq) + 1)).sup'
            Finset.nonempty_range_add_one z := by
    intro k hk
    have hk_res : k ∈ resSet z hSeq := hres_ne k hk
    have hle := ksNat_le_fuFun_zeroDec hz_lam hz_r hzeroDec huse k
    rw [← coe_fuFunReal hmem hk_res, EReal.coe_le_coe_iff] at hle
    have htrunc := seqSupReal_eq_finset_sup_of_zeroDec_at hz_lam hz_r hzeroDec huse hk_res
    change ksNat z ≤ Nat.floor (fuFunReal z k hSeq βSeq) ∧
      seqSupReal z =
        (Finset.range (Nat.floor (fuFunReal z k hSeq βSeq) + 1)).sup'
          Finset.nonempty_range_add_one z at htrunc
    exact ⟨hle, htrunc.1, htrunc.2⟩
  exact ⟨hzeroDec, hres0, hres_ne, huse, hz_lam, hz_r, hfu_eq, hks_bounds⟩

end

end Papers.arxiv_2506_18409
