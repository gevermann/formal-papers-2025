module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianfeng Feng, Tianqi Xiao, Yu Wang,
   Shengshi Pang, Farhan Hanif, Xiaoqi Zhou, Qi Zhao, M. S. Kim, Jinzhao Sun, "Two measurement
   bases are asymptotically informationally complete for any pure state tomography",
   arXiv:2501.17061 (v1), https://arxiv.org/abs/2501.17061v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17061.InfoCompletenessDefs
public import Papers.arxiv_2501_17061.AlgebraicStates
public import Papers.arxiv_2501_17061.LinearIndependence
public import Mathlib.Data.Nat.Nth

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Nat.Prime.Nth

/-!
# Quantum Fourier Transform, Two-Basis Qudit Tomography, and Sparse Phase Operators

This module formalizes the general $d$-dimensional qudit two-measurement-basis tomography scheme,
exact Born-rule interference formulas, asymptotic informational completeness on algebraic pure
states, explicit non-degenerate angle families, and sparse-state diagonal phase factorization from
Feng et al. (`arXiv:2501.17061v1`):

1. **Diagonal phase unitary equivalence** (`diagPhaseEquiv`): bundles `diagPhaseLinearMap θ` as a
   $\mathbb{C}$-linear isometric equivalence on `EuclideanSpace ℂ ι` with explicit inverse
   `diagPhaseEquiv (fun k ↦ -θ k)`.
2. **$d$-dimensional quantum Fourier transform** (`qftEntry`, `qftLinearMap`, `qftAdjLinearMap`,
   `qftEquiv`): defines $F = \sum_{j,k=0}^{d-1} \frac{1}{\sqrt{d}} \omega^{jk} |j\rangle\langle k|$
   with $\omega = e^{2\pi i / d}$, proves column/row orthogonality via geometric series of roots
   of unity, and constructs the unitary equivalence `qftEquiv d` for `[NeZero d]`.
3. **Two-basis qudit measurement scheme** (`quditSecondUnitary`, `quditSecondBasis`,
   `quditTwoBases`): constructs $\mathcal{B}_1 = \{|i\rangle\}_{i=0}^{d-1}$ and
   $\mathcal{B}_2 = \{D F |i\rangle\}_{i=0}^{d-1}$.
4. **Exact Born-rule probability and difference expansions** (`basisProb_qftBasis_polar`,
   `basisProb_quditSecondBasis_polar`, `quditDiffCosCoeff`, `quditDiffSinCoeff`,
   `qudit_prob_diff_polar`, `qudit_prob_diff_expansion`): derives the polar interference expansions
   of $Q_j(F^\dagger|\psi\rangle)$, $Q_j(F^\dagger D^\dagger|\psi\rangle)$, and
   $\Delta Q_j = Q_j - Q_j'$ for states with identical computational-basis moduli, together with
   algebraicity of the trigonometric coefficients $C^{(j)}_{sl}, S^{(j)}_{sl}$ on $\mathbb{P}_A$.
5. **Qudit asymptotic informational completeness**
   (`quditTwoBases_isInfoCompleteWrt_algebraicPureStates`,
   `quditTwoBases_isInfoCompleteWrt_of_pairwise`,
   `quditTwoBases_isPhaseFixedInfoCompleteOn_algebraicPureStates`) and concrete angle families
   (`quditTwoBases_geomAngleTwo_isInfoCompleteWrt`,
   `quditTwoBases_geomAngleTwoShift_isInfoCompleteWrt`,
   `quditTwoBases_primeSqrt_isInfoCompleteWrt`): proves informational completeness of
   `quditTwoBases d θ` on $\mathbb{P}_A$ under non-degenerate algebraic angles and instantiates it
   for $\theta_k = 2^k z_0$, $\theta_k = 2^{k-1} z_0$, and $\theta_k = \sqrt{p_k}$.
6. **Sparse qudit phase operator and uniqueness** (`sparseAngles`, `sparseDiagPhaseEquiv`,
   `basisPhaseGate`, `sparseDiagPhaseEquiv_toLinearMap_eq_noncommProd`,
   `quditSparseTwoBases`, `quditSparseTwoBases_isInfoCompleteOn_support`): restricts the diagonal
   phase operator to a support set $V$ of size $|V|$, factors it as a commuting product of $|V|$
   single-basis-state controlled-phase gates, and establishes informational completeness on
   algebraic pure states supported on $V$.

## Main declarations

- `Papers.arxiv_2501_17061.diagPhaseEquiv`,
  `Papers.arxiv_2501_17061.diagPhaseEquiv_def`,
  `Papers.arxiv_2501_17061.diagPhaseEquiv_apply`,
  `Papers.arxiv_2501_17061.diagPhaseEquiv_symm`,
  `Papers.arxiv_2501_17061.diagPhaseEquiv_symm_apply`: diagonal phase linear isometric
  equivalence.
- `Papers.arxiv_2501_17061.qftEntry`,
  `Papers.arxiv_2501_17061.qftLinearMap`,
  `Papers.arxiv_2501_17061.qftAdjLinearMap`,
  `Papers.arxiv_2501_17061.qftEquiv`,
  `Papers.arxiv_2501_17061.inner_stdBasis_qftEquiv_symm`: $d$-dimensional quantum Fourier
  transform and unitarity.
- `Papers.arxiv_2501_17061.quditSecondUnitary`,
  `Papers.arxiv_2501_17061.quditSecondBasis`,
  `Papers.arxiv_2501_17061.quditTwoBases`: two-basis qudit measurement scheme.
- `Papers.arxiv_2501_17061.basisProb_qftBasis_polar`,
  `Papers.arxiv_2501_17061.basisProb_quditSecondBasis_polar`,
  `Papers.arxiv_2501_17061.qudit_prob_diff_expansion`: exact Born-rule polar formulas and
  trigonometric difference expansion.
- `Papers.arxiv_2501_17061.quditTwoBases_isInfoCompleteWrt_algebraicPureStates`,
  `Papers.arxiv_2501_17061.quditTwoBases_isInfoCompleteWrt_of_pairwise`,
  `Papers.arxiv_2501_17061.quditTwoBases_isInfoCompleteWrt_of_three_le`,
  `Papers.arxiv_2501_17061.quditTwoBases_isPhaseFixedInfoCompleteOn_algebraicPureStates`,
  `Papers.arxiv_2501_17061.quditTwoBases_geomAngleTwo_isInfoCompleteWrt`,
  `Papers.arxiv_2501_17061.quditTwoBases_geomAngleTwoShift_isInfoCompleteWrt`,
  `Papers.arxiv_2501_17061.quditTwoBases_primeSqrt_isInfoCompleteWrt`: main qudit informational
  completeness theorems and concrete non-degenerate angle families.
- `Papers.arxiv_2501_17061.sparseAngles`,
  `Papers.arxiv_2501_17061.sparseDiagPhaseEquiv`,
  `Papers.arxiv_2501_17061.basisPhaseGate`,
  `Papers.arxiv_2501_17061.sparseDiagPhaseEquiv_toLinearMap_eq_noncommProd`,
  `Papers.arxiv_2501_17061.quditSparseTwoBases`,
  `Papers.arxiv_2501_17061.quditSparseTwoBases_isStrictlyInfoCompleteWrt_support`,
  `Papers.arxiv_2501_17061.quditSparseTwoBases_isInfoCompleteOn_support`: sparse qudit
  diagonal phase gate factorization and informational completeness on support $V$.

## Source correspondence

- `main_arxiv_r1.tex` (`arXiv:2501.17061v1`):
  - Section II (`\label{sec:scheme_qudits}`, Eqs. `\label{B0}`, lines 274–460):
    `qftEntry`, `qftEquiv`, `diagPhaseEquiv`, `quditSecondUnitary`, `quditSecondBasis`,
    `quditTwoBases`, `quditTwoBases_isInfoCompleteWrt_algebraicPureStates`,
    `quditTwoBases_isInfoCompleteWrt_of_pairwise`,
    `quditTwoBases_isInfoCompleteWrt_of_three_le`,
    `quditTwoBases_isPhaseFixedInfoCompleteOn_algebraicPureStates`,
    `quditTwoBases_geomAngleTwo_isInfoCompleteWrt`,
    `quditTwoBases_geomAngleTwoShift_isInfoCompleteWrt`,
    `quditTwoBases_primeSqrt_isInfoCompleteWrt`.
  - Section II & Supplementary Information §1.3 (lines 476–494, 2154–2167):
    `sparseAngles`, `sparseDiagPhaseEquiv`, `basisPhaseGate`,
    `sparseDiagPhaseEquiv_toLinearMap_eq_noncommProd`,
    `sparseDiagPhaseEquiv_symm_toLinearMap_eq_noncommProd`,
    `sparseDiagPhaseEquiv_toLinearMap_eq_list_prod`, `quditSparseTwoBases`,
    `quditSparseTwoBases_isStrictlyInfoCompleteWrt_support`,
    `quditSparseTwoBases_isInfoCompleteOn_support`.
  - Supplementary Information §1.1 (Eqs. `\label{eq:ProbF}`, lines
    1747–1800): `basisProb_qftBasis_polar`, `basisProb_quditSecondBasis_polar`.
  - Supplementary Information §1.2 (Eqs. `\label{eq:paradoxF}`, lines 1802–1928):
    `quditDiffCosCoeff`, `quditDiffSinCoeff`,
    `qudit_prob_diff_polar`, `qudit_prob_diff_expansion`, `isAlgebraic_quditDiffCosCoeff`,
    `isAlgebraic_quditDiffSinCoeff`.

## Formalization Notes

- Conditions A.1–A.2 (`\label{A1A2}`, `arXiv:2501.17061v1`, `main_arxiv_r1.tex:1894–1899`) hold
  vacuously at $d = 2$ for $\theta_0 = \theta_1 = 0$, for which `quditTwoBases 2 (fun _ ↦ 0)` is
  not informationally complete on $\mathbb{P}_A$ (counterexample:
  `not_isInfoCompleteWrt_quditTwoBases_two_const` in `NonStrictQuditMultiplicity.lean`); for
  $d \ge 3$, $\theta_l \ne \theta_k$ follows automatically
  (`quditTwoBases_isInfoCompleteWrt_of_three_le`). See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2501_17061

section DiagonalPhaseEquiv

/-- Diagonal phase-shift operator $D(\theta)$ bundled as a $\mathbb{C}$-linear isometric
equivalence on `EuclideanSpace ℂ ι`, with inverse `diagPhaseEquiv (fun k ↦ -θ k)`. -/
noncomputable def diagPhaseEquiv {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (diagPhaseLinearMap θ) (diagPhaseLinearMap (fun k ↦ -θ k))
      (diagPhaseLinearMap_self_comp_neg θ) (diagPhaseLinearMap_neg_comp_self θ)
  norm_map' ψ := norm_diagPhaseLinearMap θ ψ

/-- Definitional action of `diagPhaseEquiv θ` on a state vector. -/
lemma diagPhaseEquiv_def {ι : Type*} [Fintype ι] (θ : ι → ℝ) (ψ : EuclideanSpace ℂ ι) :
    diagPhaseEquiv θ ψ = diagPhaseLinearMap θ ψ :=
  rfl

/-- Coordinate evaluation of `diagPhaseEquiv θ`. -/
@[simp, grind =]
lemma diagPhaseEquiv_apply {ι : Type*} [Fintype ι] (θ : ι → ℝ)
    (ψ : EuclideanSpace ℂ ι) (k : ι) :
    (diagPhaseEquiv θ ψ).ofLp k = Complex.exp (Complex.I * (θ k : ℂ)) * ψ.ofLp k :=
  rfl

/-- The inverse of `diagPhaseEquiv θ` is `diagPhaseEquiv (fun k ↦ -θ k)`. -/
@[simp]
lemma diagPhaseEquiv_symm {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    (diagPhaseEquiv θ).symm = diagPhaseEquiv (fun k ↦ -θ k) := by
  ext ψ
  rfl

/-- Coordinate evaluation of `(diagPhaseEquiv θ).symm`. -/
@[simp, grind =]
lemma diagPhaseEquiv_symm_apply {ι : Type*} [Fintype ι] (θ : ι → ℝ)
    (ψ : EuclideanSpace ℂ ι) (k : ι) :
    ((diagPhaseEquiv θ).symm ψ).ofLp k = Complex.exp (Complex.I * ((-θ k : ℝ) : ℂ)) * ψ.ofLp k :=
  rfl

end DiagonalPhaseEquiv

section QuantumFourierTransform

/-- Matrix entry $F_{j,k} = \frac{1}{\sqrt{d}} e^{2\pi i j k / d}$ of the $d$-dimensional
quantum Fourier transform. -/
noncomputable def qftEntry (d : ℕ) (j k : Fin d) : ℂ :=
  ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ))

/-- Definitional expansion of `qftEntry`. -/
lemma qftEntry_def (d : ℕ) (j k : Fin d) :
    qftEntry d j k =
      ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ)) :=
  rfl

/-- Symmetry of the quantum Fourier transform matrix entries: $F_{j,k} = F_{k,j}$. -/
lemma qftEntry_comm (d : ℕ) (j k : Fin d) : qftEntry d j k = qftEntry d k j := by
  simp only [qftEntry_def, Nat.mul_comm j.val k.val]

/-- Complex conjugate of a quantum Fourier transform entry:
$\overline{F_{j,k}} = \frac{1}{\sqrt{d}} e^{-2\pi i j k / d}$. -/
lemma star_qftEntry (d : ℕ) (j k : Fin d) :
    star (qftEntry d j k) =
      ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ))) := by
  rw [qftEntry_def, star_mul, mul_comm, Complex.star_def, map_inv₀,
    Complex.conj_ofReal, ← Complex.exp_conj]
  refine congrArg (fun z : ℂ ↦ ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) * Complex.exp z) ?_
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

/-- The $d$-dimensional quantum Fourier transform linear operator
$F = \sum_{j,k=0}^{d-1} F_{j,k} |j\rangle\langle k|$ on `EuclideanSpace ℂ (Fin d)`. -/
noncomputable def qftLinearMap (d : ℕ) :
    EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun ψ := WithLp.toLp 2 (fun j ↦ ∑ k : Fin d, qftEntry d j k * ψ.ofLp k)
  map_add' ψ φ := by
    ext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext j
    simp [Finset.mul_sum, mul_left_comm]

/-- Definitional action of `qftLinearMap d`. -/
lemma qftLinearMap_def (d : ℕ) (ψ : EuclideanSpace ℂ (Fin d)) :
    qftLinearMap d ψ = WithLp.toLp 2 (fun j ↦ ∑ k : Fin d, qftEntry d j k * ψ.ofLp k) :=
  rfl

/-- Coordinate evaluation of `qftLinearMap d`. -/
@[simp, grind =]
lemma qftLinearMap_apply (d : ℕ) (ψ : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    (qftLinearMap d ψ).ofLp j = ∑ k : Fin d, qftEntry d j k * ψ.ofLp k :=
  rfl

/-- The adjoint quantum Fourier transform linear operator
$F^\dagger = \sum_{j,k=0}^{d-1} \overline{F_{k,j}} |j\rangle\langle k|$ on
`EuclideanSpace ℂ (Fin d)`. -/
noncomputable def qftAdjLinearMap (d : ℕ) :
    EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun ψ := WithLp.toLp 2 (fun j ↦ ∑ k : Fin d, star (qftEntry d k j) * ψ.ofLp k)
  map_add' ψ φ := by
    ext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext j
    simp [Finset.mul_sum, mul_left_comm]

/-- Definitional action of `qftAdjLinearMap d`. -/
lemma qftAdjLinearMap_def (d : ℕ) (ψ : EuclideanSpace ℂ (Fin d)) :
    qftAdjLinearMap d ψ =
      WithLp.toLp 2 (fun j ↦ ∑ k : Fin d, star (qftEntry d k j) * ψ.ofLp k) :=
  rfl

/-- Coordinate evaluation of `qftAdjLinearMap d`. -/
@[simp, grind =]
lemma qftAdjLinearMap_apply (d : ℕ) (ψ : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    (qftAdjLinearMap d ψ).ofLp j = ∑ k : Fin d, star (qftEntry d k j) * ψ.ofLp k :=
  rfl

/-- Adjoint relation $\langle F\varphi, \psi \rangle = \langle \varphi, F^\dagger \psi \rangle$. -/
lemma inner_qftLinearMap_left (d : ℕ) (φ ψ : EuclideanSpace ℂ (Fin d)) :
    ⟪qftLinearMap d φ, ψ⟫_ℂ = ⟪φ, qftAdjLinearMap d ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, qftLinearMap_apply, qftAdjLinearMap_apply,
    map_sum, map_mul, Complex.star_def]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma qft_root_pow_d (d : ℕ) [NeZero d] (m : ℤ) :
    (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (d : ℂ))) ^ d = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [← Complex.exp_nat_mul]
  have harg : (d : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (d : ℂ)) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hd]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private lemma qft_root_ne_one (d : ℕ) [NeZero d] {a b : Fin d} (hab : a ≠ b) :
    Complex.exp
      (2 * Real.pi * Complex.I * (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) / (d : ℂ)) ≠ 1 := by
  intro heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmC : (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) = ((n * (d : ℤ) : ℤ) : ℂ) := by
    have hmul : 2 * Real.pi * Complex.I * (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) =
        2 * Real.pi * Complex.I * ((n * (d : ℤ) : ℤ) : ℂ) := by
      calc 2 * Real.pi * Complex.I * (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ)
        _ = (2 * Real.pi * Complex.I * (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) / (d : ℂ)) *
              (d : ℂ) := by rw [div_mul_cancel₀ _ hdC]
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) * (d : ℂ) := by rw [hn]
        _ = 2 * Real.pi * Complex.I * ((n * (d : ℤ) : ℤ) : ℂ) := by push_cast; ring
    exact mul_left_cancel₀ h2piI hmul
  have hmZ : (b.val : ℤ) - (a.val : ℤ) = n * (d : ℤ) := Int.cast_injective hmC
  have ha_lt : a.val < d := a.isLt
  have hb_lt : b.val < d := b.isLt
  have hab_val : a.val = b.val := by
    have hcases : n ≤ -1 ∨ n = 0 ∨ 1 ≤ n := by omega
    rcases hcases with hn_neg | rfl | hn_pos
    · have : n * (d : ℤ) ≤ -1 * (d : ℤ) :=
        Int.mul_le_mul_of_nonneg_right hn_neg (Int.natCast_nonneg d)
      omega
    · omega
    · have : 1 * (d : ℤ) ≤ n * (d : ℤ) :=
        Int.mul_le_mul_of_nonneg_right hn_pos (Int.natCast_nonneg d)
      omega
  exact hab (Fin.ext hab_val)

private lemma qftEntry_orthog (d : ℕ) [NeZero d] (a b : Fin d) :
    ∑ j : Fin d, star (qftEntry d j a) * qftEntry d j b = if a = b then 1 else 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hscale : ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) * ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) =
      (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
  have hterm : ∀ j : Fin d,
      star (qftEntry d j a) * qftEntry d j b =
        (d : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I *
            (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) / (d : ℂ)) ^ j.val := by
    intro j
    rw [star_qftEntry, qftEntry_def, ← Complex.exp_nat_mul]
    have hmul :
        (((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((j.val * a.val : ℕ) : ℂ) / (d : ℂ)))) *
          (((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.val * b.val : ℕ) : ℂ) / (d : ℂ))) =
        (((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) * ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * ((j.val * a.val : ℕ) : ℂ) / (d : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.val * b.val : ℕ) : ℂ) / (d : ℂ))) := by
      ring
    rw [hmul, hscale, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hdC]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  split_ifs with hab
  · subst hab
    simp [inv_mul_cancel₀ hdC]
  · rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (qft_root_ne_one d hab), qft_root_pow_d]
    simp

/-- Left-inverse unitarity identity $F^\dagger \circ F = \mathrm{id}$ for `[NeZero d]`. -/
@[simp]
lemma qftAdjLinearMap_comp_qftLinearMap (d : ℕ) [NeZero d] :
    qftAdjLinearMap d ∘ₗ qftLinearMap d = LinearMap.id := by
  ext ψ a
  simp only [LinearMap.comp_apply, qftAdjLinearMap_apply, qftLinearMap_apply,
    LinearMap.id_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol : ∀ b : Fin d,
      (∑ j : Fin d, star (qftEntry d j a) * (qftEntry d j b * ψ.ofLp b)) =
        if b = a then ψ.ofLp a else 0 := by
    intro b
    have hfac : (∑ j : Fin d, star (qftEntry d j a) * (qftEntry d j b * ψ.ofLp b)) =
        (∑ j : Fin d, star (qftEntry d j a) * qftEntry d j b) * ψ.ofLp b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfac, qftEntry_orthog]
    by_cases hba : b = a
    · subst hba; simp
    · have hab : a ≠ b := Ne.symm hba
      simp [hab, hba]
  simp_rw [hcol]
  simp

/-- Right-inverse unitarity identity $F \circ F^\dagger = \mathrm{id}$ for `[NeZero d]`. -/
@[simp]
lemma qftLinearMap_comp_qftAdjLinearMap (d : ℕ) [NeZero d] :
    qftLinearMap d ∘ₗ qftAdjLinearMap d = LinearMap.id := by
  ext ψ a
  simp only [LinearMap.comp_apply, qftLinearMap_apply, qftAdjLinearMap_apply,
    LinearMap.id_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrow : ∀ b : Fin d,
      (∑ j : Fin d, qftEntry d a j * (star (qftEntry d b j) * ψ.ofLp b)) =
        if b = a then ψ.ofLp a else 0 := by
    intro b
    have hfac : (∑ j : Fin d, qftEntry d a j * (star (qftEntry d b j) * ψ.ofLp b)) =
        (∑ j : Fin d, star (qftEntry d j b) * qftEntry d j a) * ψ.ofLp b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [qftEntry_comm d a j, qftEntry_comm d b j]
      ring
    rw [hfac, qftEntry_orthog]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  simp_rw [hrow]
  simp

/-- The quantum Fourier transform preserves inner products on `EuclideanSpace ℂ (Fin d)`. -/
lemma inner_qftLinearMap (d : ℕ) [NeZero d] (φ ψ : EuclideanSpace ℂ (Fin d)) :
    ⟪qftLinearMap d φ, qftLinearMap d ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [inner_qftLinearMap_left, ← LinearMap.comp_apply, qftAdjLinearMap_comp_qftLinearMap,
    LinearMap.id_apply]

/-- The quantum Fourier transform preserves the Euclidean norm on `EuclideanSpace ℂ (Fin d)`. -/
@[simp]
lemma norm_qftLinearMap (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (Fin d)) :
    ‖qftLinearMap d ψ‖ = ‖ψ‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_qftLinearMap]

/-- The $d$-dimensional quantum Fourier transform bundled as a unitary ($\mathbb{C}$-linear
isometric) equivalence `qftEquiv d : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)`
for `[NeZero d]`. -/
noncomputable def qftEquiv (d : ℕ) [NeZero d] :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (qftLinearMap d) (qftAdjLinearMap d)
      (qftLinearMap_comp_qftAdjLinearMap d) (qftAdjLinearMap_comp_qftLinearMap d)
  norm_map' ψ := norm_qftLinearMap d ψ

/-- Definitional action of `qftEquiv d`. -/
lemma qftEquiv_def (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (Fin d)) :
    qftEquiv d ψ = qftLinearMap d ψ :=
  rfl

/-- Coordinate evaluation of `qftEquiv d`. -/
@[simp, grind =]
lemma qftEquiv_apply (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    (qftEquiv d ψ).ofLp j = ∑ k : Fin d, qftEntry d j k * ψ.ofLp k :=
  rfl

/-- Coordinate evaluation of `(qftEquiv d).symm` ($F^\dagger$). -/
@[simp, grind =]
lemma qftEquiv_symm_apply (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    ((qftEquiv d).symm ψ).ofLp j = ∑ k : Fin d, star (qftEntry d k j) * ψ.ofLp k :=
  rfl

/-- Exact inner product $\langle j | F^\dagger | \psi \rangle = \frac{1}{\sqrt{d}} \sum_{k=0}^{d-1}
e^{-2\pi i j k / d} \psi_k$ with the computational basis. -/
lemma inner_stdBasis_qftEquiv_symm (d : ℕ) [NeZero d] (j : Fin d)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    ⟪stdBasis (Fin d) j, (qftEquiv d).symm ψ⟫_ℂ =
      ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) *
        ∑ k : Fin d,
          Complex.exp (-(2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ))) *
            ψ.ofLp k := by
  rw [stdBasis_def, EuclideanSpace.basisFun_inner, qftEquiv_symm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_qftEntry, Nat.mul_comm k.val j.val]
  ring

/-- Matrix element $\langle j | F^\dagger | k \rangle = \overline{F_{k,j}}$ of the inverse quantum
Fourier transform in the computational basis. -/
lemma inner_stdBasis_qftEquiv_symm_stdBasis (d : ℕ) [NeZero d] (j k : Fin d) :
    ⟪stdBasis (Fin d) j, (qftEquiv d).symm (stdBasis (Fin d) k)⟫_ℂ = star (qftEntry d k j) := by
  rw [stdBasis_def, EuclideanSpace.basisFun_inner, qftEquiv_symm_apply]
  refine (Finset.sum_eq_single k (fun m _ hm ↦ ?_)
    (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).trans ?_
  · simp [EuclideanSpace.basisFun_apply, hm]
  · simp [EuclideanSpace.basisFun_apply]

/-- Constant first row of $F^\dagger$: $\langle 0 | F^\dagger | k \rangle = 1/\sqrt{d}$ for all
$k \in \mathrm{Fin}\,d$. -/
lemma inner_stdBasis_zero_qftEquiv_symm (d : ℕ) [NeZero d] (k : Fin d) :
    ⟪stdBasis (Fin d) 0, (qftEquiv d).symm (stdBasis (Fin d) k)⟫_ℂ =
      ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) := by
  rw [inner_stdBasis_qftEquiv_symm_stdBasis, star_qftEntry]
  simp

end QuantumFourierTransform

section QuditTwoBasisScheme

/-- The unitary operator $S' = D(\theta) F$ rotating the computational basis into the second
qudit measurement basis $\mathcal{B}_2$. -/
noncomputable def quditSecondUnitary (d : ℕ) [NeZero d] (θ : Fin d → ℝ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
  (qftEquiv d).trans (diagPhaseEquiv θ)

/-- Definitional expansion of `quditSecondUnitary`. -/
lemma quditSecondUnitary_def (d : ℕ) [NeZero d] (θ : Fin d → ℝ) :
    quditSecondUnitary d θ = (qftEquiv d).trans (diagPhaseEquiv θ) :=
  rfl

/-- Forward action of `quditSecondUnitary d θ`. -/
lemma quditSecondUnitary_apply (d : ℕ) [NeZero d] (θ : Fin d → ℝ)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    quditSecondUnitary d θ ψ = diagPhaseEquiv θ (qftEquiv d ψ) :=
  rfl

/-- Inverse action $(S')^\dagger \psi = F^\dagger D(-\theta)\psi$ of `quditSecondUnitary d θ`. -/
lemma quditSecondUnitary_symm_apply (d : ℕ) [NeZero d] (θ : Fin d → ℝ)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    (quditSecondUnitary d θ).symm ψ =
      (qftEquiv d).symm (diagPhaseLinearMap (fun k ↦ -θ k) ψ) :=
  rfl

/-- The second qudit orthonormal measurement basis
$\mathcal{B}_2 = \{D(\theta) F |j\rangle\}_{j=0}^{d-1}$. -/
noncomputable def quditSecondBasis (d : ℕ) [NeZero d] (θ : Fin d → ℝ) :
    OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  unitaryBasis (stdBasis (Fin d)) (quditSecondUnitary d θ)

/-- Definitional expansion of `quditSecondBasis`. -/
lemma quditSecondBasis_def (d : ℕ) [NeZero d] (θ : Fin d → ℝ) :
    quditSecondBasis d θ = unitaryBasis (stdBasis (Fin d)) (quditSecondUnitary d θ) :=
  rfl

/-- Evaluating the $j$-th basis vector of `quditSecondBasis d θ`. -/
@[simp, grind =]
lemma quditSecondBasis_apply (d : ℕ) [NeZero d] (θ : Fin d → ℝ) (j : Fin d) :
    quditSecondBasis d θ j = quditSecondUnitary d θ (stdBasis (Fin d) j) :=
  rfl

/-- Born-rule probability $Q_j(\psi) = |\langle j | F^\dagger D(-\theta) | \psi \rangle|^2$ in
the second qudit measurement basis. -/
lemma basisProb_quditSecondBasis (d : ℕ) [NeZero d] (θ : Fin d → ℝ)
    (ψ : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    basisProb (quditSecondBasis d θ) ψ j =
      ‖⟪stdBasis (Fin d) j, (qftEquiv d).symm (diagPhaseLinearMap (fun k ↦ -θ k) ψ)⟫_ℂ‖ ^ 2 := by
  rw [quditSecondBasis_def, basisProb_unitaryBasis, quditSecondUnitary_symm_apply]

/-- The two-basis qudit projective measurement family $(\mathcal{B}_1, \mathcal{B}_2)$ where
$\mathcal{B}_1 = \{|i\rangle\}_{i=0}^{d-1}$ and
$\mathcal{B}_2 = \{D(\theta)F|i\rangle\}_{i=0}^{d-1}$. -/
noncomputable def quditTwoBases (d : ℕ) [NeZero d] (θ : Fin d → ℝ) :
    Fin 2 → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  ![stdBasis (Fin d), quditSecondBasis d θ]

/-- Definitional expansion of `quditTwoBases`. -/
lemma quditTwoBases_def (d : ℕ) [NeZero d] (θ : Fin d → ℝ) :
    quditTwoBases d θ = ![stdBasis (Fin d), quditSecondBasis d θ] :=
  rfl

/-- The first measurement basis of `quditTwoBases d θ` is the computational basis. -/
@[simp, grind =]
lemma quditTwoBases_zero (d : ℕ) [NeZero d] (θ : Fin d → ℝ) :
    quditTwoBases d θ 0 = stdBasis (Fin d) :=
  rfl

/-- The second measurement basis of `quditTwoBases d θ` is `quditSecondBasis d θ`. -/
@[simp, grind =]
lemma quditTwoBases_one (d : ℕ) [NeZero d] (θ : Fin d → ℝ) :
    quditTwoBases d θ 1 = quditSecondBasis d θ :=
  rfl

/-- Characterization of `SameMeasurementOutcomes (quditTwoBases d θ) ψ₁ ψ₂` in terms of
computational-basis and second-basis outcome probabilities. -/
lemma sameMeasurementOutcomes_quditTwoBases_iff (d : ℕ) [NeZero d] (θ : Fin d → ℝ)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin d)) :
    SameMeasurementOutcomes (quditTwoBases d θ) ψ₁ ψ₂ ↔
      (∀ j, basisProb (stdBasis (Fin d)) ψ₁ j = basisProb (stdBasis (Fin d)) ψ₂ j) ∧
        (∀ j, basisProb (quditSecondBasis d θ) ψ₁ j = basisProb (quditSecondBasis d θ) ψ₂ j) := by
  rw [sameMeasurementOutcomes_iff, Fin.forall_fin_two]
  rfl

end QuditTwoBasisScheme

section QuditBornProbabilities

private lemma re_ofReal_mul_exp_I (r α : ℝ) :
    ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))).re = r * Real.cos α := by
  rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    mul_add, ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma norm_sq_sum_polar {ι : Type*} [Fintype ι] [LinearOrder ι] (r α : ι → ℝ) :
    ‖∑ k : ι, (r k : ℂ) * Complex.exp (Complex.I * (α k : ℂ))‖ ^ 2 =
      (∑ k : ι, r k ^ 2) +
        2 * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ p.1 < p.2),
          r p.1 * r p.2 * Real.cos (α p.1 - α p.2) := by
  let S : ℂ := ∑ k : ι, (r k : ℂ) * Complex.exp (Complex.I * (α k : ℂ))
  have hnorm_re : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
  have hconj : ∀ l : ι,
      starRingEnd ℂ ((r l : ℂ) * Complex.exp (Complex.I * (α l : ℂ))) =
        (r l : ℂ) * Complex.exp (-(Complex.I * (α l : ℂ))) := fun l ↦ by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  let F : ι × ι → ℝ := fun p ↦ r p.1 * r p.2 * Real.cos (α p.1 - α p.2)
  have hprod : (S * starRingEnd ℂ S).re = ∑ p ∈ Finset.univ ×ˢ Finset.univ, F p := by
    have hsum_eq :
        S * starRingEnd ℂ S =
          ∑ s : ι, ∑ l : ι,
            (r s : ℂ) * Complex.exp (Complex.I * (α s : ℂ)) *
              ((r l : ℂ) * Complex.exp (-(Complex.I * (α l : ℂ)))) := by
      simp only [S, map_sum, hconj]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hsum_eq, Finset.sum_product, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul :
        (r s : ℂ) * Complex.exp (Complex.I * (α s : ℂ)) *
          ((r l : ℂ) * Complex.exp (-(Complex.I * (α l : ℂ)))) =
        ((r s * r l : ℝ) : ℂ) * Complex.exp (Complex.I * ((α s - α l : ℝ) : ℂ)) := by
      have hexp : Complex.exp (Complex.I * (α s : ℂ)) *
          Complex.exp (-(Complex.I * (α l : ℂ))) =
          Complex.exp (Complex.I * ((α s - α l : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (r s : ℂ) * Complex.exp (Complex.I * (α s : ℂ)) *
            ((r l : ℂ) * Complex.exp (-(Complex.I * (α l : ℂ))))
        _ = ((r s : ℂ) * (r l : ℂ)) *
              (Complex.exp (Complex.I * (α s : ℂ)) *
                Complex.exp (-(Complex.I * (α l : ℂ)))) := by ring
        _ = ((r s * r l : ℝ) : ℂ) * Complex.exp (Complex.I * ((α s - α l : ℝ) : ℂ)) := by
              rw [Complex.ofReal_mul, hexp]
    rw [hmul, re_ofReal_mul_exp_I]
  let U_all : Finset (ι × ι) := Finset.univ ×ˢ Finset.univ
  let D := U_all.filter (fun p ↦ p.1 = p.2)
  let L := U_all.filter (fun p ↦ p.1 < p.2)
  let U_gt := U_all.filter (fun p ↦ p.2 < p.1)
  have hpart : ∑ p ∈ U_all, F p = (∑ p ∈ D, F p) + (∑ p ∈ L, F p) + (∑ p ∈ U_gt, F p) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not U_all (fun p ↦ p.1 = p.2) F).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (U_all.filter (fun p ↦ ¬ p.1 = p.2)) (fun p ↦ p.1 < p.2) F).symm
    have hL_eq : (U_all.filter (fun p ↦ ¬ p.1 = p.2)).filter (fun p ↦ p.1 < p.2) = L := by
      ext p; simp only [L, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.ne⟩, h.2⟩⟩
    have hU_eq : (U_all.filter (fun p ↦ ¬ p.1 = p.2)).filter (fun p ↦ ¬ p.1 < p.2) = U_gt := by
      ext p; simp only [U_gt, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, lt_of_le_of_ne (not_lt.mp h.2) (Ne.symm h.1.2)⟩,
        fun h ↦ ⟨⟨h.1, h.2.ne'⟩, not_lt.mpr h.2.le⟩⟩
    rw [h1, h2, hL_eq, hU_eq, ← add_assoc]
  have hdiag : ∑ p ∈ D, F p = ∑ k : ι, r k ^ 2 := by
    have hbij : ∑ p ∈ D, F p = ∑ k ∈ Finset.univ, F (k, k) :=
      Finset.sum_bij (fun p _ ↦ p.1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq
          ((Finset.mem_filter.mp hp₁).2.symm.trans (heq.trans (Finset.mem_filter.mp hp₂).2)))
        (fun k _ ↦ ⟨(k, k), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ k, Finset.mem_univ k⟩, rfl⟩, rfl⟩)
        (fun p hp ↦ congr_arg F (Prod.ext rfl (Finset.mem_filter.mp hp).2.symm))
    rw [hbij]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [F, sq]
  have hupper : ∑ p ∈ U_gt, F p = ∑ p ∈ L, F p := by
    have hbij : ∑ p ∈ U_gt, F p = ∑ p ∈ L, F p.swap :=
      Finset.sum_bij (fun p _ ↦ p.swap)
        (fun p hp ↦ by
          obtain ⟨_, hgt⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hgt⟩)
        (fun _ _ _ _ heq ↦ Prod.swap_injective heq)
        (fun p hp ↦ by
          obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hp
          exact ⟨p.swap, Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩,
            Prod.swap_swap p⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [F, Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub (α p.1) (α p.2), Real.cos_neg, mul_comm (r p.2) (r p.1)]
  rw [hnorm_re, hprod]
  change ∑ p ∈ U_all, F p = _
  rw [hpart, hdiag, hupper, add_assoc, two_mul]

private lemma basisProb_qftBasis_polar_aux (d : ℕ) [NeZero d]
    (ψ : EuclideanSpace ℂ (Fin d)) (r φ : Fin d → ℝ)
    (hψ : ∀ k : Fin d, ψ.ofLp k = (r k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)))
    (j : Fin d) :
    basisProb (unitaryBasis (stdBasis (Fin d)) (qftEquiv d)) ψ j =
      (1 / (d : ℝ)) *
        ((∑ k : Fin d, r k ^ 2) +
          2 * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ p.1 < p.2),
            r p.1 * r p.2 *
              Real.cos (φ p.1 - φ p.2 - 2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  let α : Fin d → ℝ := fun k ↦ φ k - 2 * Real.pi * j.val * k.val / d
  have hinner : ⟪stdBasis (Fin d) j, (qftEquiv d).symm ψ⟫_ℂ =
      ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) *
        ∑ k : Fin d, (r k : ℂ) * Complex.exp (Complex.I * (α k : ℂ)) := by
    rw [inner_stdBasis_qftEquiv_symm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hψ k]
    have hexp :
        Complex.exp (-(2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ))) *
          Complex.exp (Complex.I * (φ k : ℂ)) =
        Complex.exp (Complex.I * (α k : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [α]
      push_cast
      ring
    calc Complex.exp (-(2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ))) *
          ((r k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)))
      _ = (r k : ℂ) *
            (Complex.exp (-(2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ))) *
              Complex.exp (Complex.I * (φ k : ℂ))) := by ring
      _ = (r k : ℂ) * Complex.exp (Complex.I * (α k : ℂ)) := by rw [hexp]
  have hpref : ‖((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ)‖ ^ 2 = 1 / (d : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hd_pos.le, one_div]
  rw [basisProb_unitaryBasis, hinner, norm_mul, mul_pow, hpref, norm_sq_sum_polar]
  refine congrArg (fun x : ℝ ↦ (1 / (d : ℝ)) * ((∑ k : Fin d, r k ^ 2) + 2 * x))
    (Finset.sum_congr rfl fun p _ ↦ ?_)
  congr 2
  dsimp [α]
  ring

/-- Exact Born-rule probability distribution $Q_j(F^\dagger |\psi\rangle)$ in the quantum Fourier
basis for a normalized state $|\psi\rangle = \sum_{k=0}^{d-1} r_k e^{i\varphi_k} |k\rangle$. -/
theorem basisProb_qftBasis_polar (d : ℕ) [NeZero d]
    (ψ : EuclideanSpace ℂ (Fin d)) (r φ : Fin d → ℝ)
    (hsum : ∑ k : Fin d, r k ^ 2 = 1)
    (hψ : ∀ k : Fin d, ψ.ofLp k = (r k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)))
    (j : Fin d) :
    basisProb (unitaryBasis (stdBasis (Fin d)) (qftEquiv d)) ψ j =
      1 / (d : ℝ) + (2 / (d : ℝ)) *
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ p.1 < p.2),
          r p.1 * r p.2 *
            Real.cos (φ p.1 - φ p.2 - 2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d) := by
  rw [basisProb_qftBasis_polar_aux d ψ r φ hψ j, hsum]
  ring

/-- Exact Born-rule probability distribution $Q_j(F^\dagger D^\dagger |\psi\rangle)$ in the second
qudit measurement basis $\mathcal{B}_2 = \{D(\theta) F |j\rangle\}$ for a normalized state
$|\psi\rangle = \sum_{k=0}^{d-1} r_k e^{i\varphi_k} |k\rangle$. -/
theorem basisProb_quditSecondBasis_polar (d : ℕ) [NeZero d] (θ : Fin d → ℝ)
    (ψ : EuclideanSpace ℂ (Fin d)) (r φ : Fin d → ℝ)
    (hsum : ∑ k : Fin d, r k ^ 2 = 1)
    (hψ : ∀ k : Fin d, ψ.ofLp k = (r k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)))
    (j : Fin d) :
    basisProb (quditSecondBasis d θ) ψ j =
      1 / (d : ℝ) + (2 / (d : ℝ)) *
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ p.1 < p.2),
          r p.1 * r p.2 *
            Real.cos ((φ p.1 - φ p.2) - (θ p.1 - θ p.2) -
              2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d) := by
  have hrot : basisProb (quditSecondBasis d θ) ψ j =
      basisProb (unitaryBasis (stdBasis (Fin d)) (qftEquiv d)) ((diagPhaseEquiv θ).symm ψ) j := by
    rw [quditSecondBasis_def, basisProb_unitaryBasis, basisProb_unitaryBasis,
      quditSecondUnitary_symm_apply]
    rfl
  have hcoord : ∀ k : Fin d,
      ((diagPhaseEquiv θ).symm ψ).ofLp k =
        (r k : ℂ) * Complex.exp (Complex.I * ((φ k - θ k : ℝ) : ℂ)) := by
    intro k
    rw [diagPhaseEquiv_symm_apply, hψ k]
    have hexp :
        Complex.exp (Complex.I * ((-θ k : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ k : ℂ)) =
          Complex.exp (Complex.I * ((φ k - θ k : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (Complex.I * ((-θ k : ℝ) : ℂ)) *
          ((r k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)))
      _ = (r k : ℂ) *
            (Complex.exp (Complex.I * ((-θ k : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (φ k : ℂ))) := by ring
      _ = (r k : ℂ) * Complex.exp (Complex.I * ((φ k - θ k : ℝ) : ℂ)) := by rw [hexp]
  rw [hrot, basisProb_qftBasis_polar d ((diagPhaseEquiv θ).symm ψ) r (fun k ↦ φ k - θ k)
    hsum hcoord j]
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 2
  ring

/-- Cosine interference coefficient $C^{(j)}_{sl}$ in the expansion of $\Delta Q_j = Q_j - Q_j'$. -/
noncomputable def quditDiffCosCoeff (d : ℕ) (r φ₁ φ₂ : Fin d → ℝ) (j s l : Fin d) : ℝ :=
  (2 / (d : ℝ)) * (r s * r l *
    (Real.cos (φ₁ s - φ₁ l - 2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d) -
     Real.cos (φ₂ s - φ₂ l - 2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d)))

/-- Definitional expansion of `quditDiffCosCoeff`. -/
lemma quditDiffCosCoeff_def (d : ℕ) (r φ₁ φ₂ : Fin d → ℝ) (j s l : Fin d) :
    quditDiffCosCoeff d r φ₁ φ₂ j s l =
      (2 / (d : ℝ)) * (r s * r l *
        (Real.cos (φ₁ s - φ₁ l - 2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d) -
         Real.cos (φ₂ s - φ₂ l - 2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d))) :=
  rfl

/-- Sine interference coefficient $S^{(j)}_{sl}$ in the expansion of $\Delta Q_j = Q_j - Q_j'$. -/
noncomputable def quditDiffSinCoeff (d : ℕ) (r φ₁ φ₂ : Fin d → ℝ) (j s l : Fin d) : ℝ :=
  (2 / (d : ℝ)) * (r s * r l *
    (Real.sin (φ₁ s - φ₁ l - 2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d) -
     Real.sin (φ₂ s - φ₂ l - 2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d)))

/-- Definitional expansion of `quditDiffSinCoeff`. -/
lemma quditDiffSinCoeff_def (d : ℕ) (r φ₁ φ₂ : Fin d → ℝ) (j s l : Fin d) :
    quditDiffSinCoeff d r φ₁ φ₂ j s l =
      (2 / (d : ℝ)) * (r s * r l *
        (Real.sin (φ₁ s - φ₁ l - 2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d) -
         Real.sin (φ₂ s - φ₂ l - 2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d))) :=
  rfl

private lemma basisProb_quditSecondBasis_polar_aux (d : ℕ) [NeZero d] (θ : Fin d → ℝ)
    (ψ : EuclideanSpace ℂ (Fin d)) (r φ : Fin d → ℝ)
    (hψ : ∀ k : Fin d, ψ.ofLp k = (r k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)))
    (j : Fin d) :
    basisProb (quditSecondBasis d θ) ψ j =
      (1 / (d : ℝ)) *
        ((∑ k : Fin d, r k ^ 2) +
          2 * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ p.1 < p.2),
            r p.1 * r p.2 *
              Real.cos ((φ p.1 - φ p.2) - (θ p.1 - θ p.2) -
                2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d)) := by
  have hrot : basisProb (quditSecondBasis d θ) ψ j =
      basisProb (unitaryBasis (stdBasis (Fin d)) (qftEquiv d)) ((diagPhaseEquiv θ).symm ψ) j := by
    rw [quditSecondBasis_def, basisProb_unitaryBasis, basisProb_unitaryBasis,
      quditSecondUnitary_symm_apply]
    rfl
  have hcoord : ∀ k : Fin d,
      ((diagPhaseEquiv θ).symm ψ).ofLp k =
        (r k : ℂ) * Complex.exp (Complex.I * ((φ k - θ k : ℝ) : ℂ)) := by
    intro k
    rw [diagPhaseEquiv_symm_apply, hψ k]
    have hexp :
        Complex.exp (Complex.I * ((-θ k : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ k : ℂ)) =
          Complex.exp (Complex.I * ((φ k - θ k : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (Complex.I * ((-θ k : ℝ) : ℂ)) *
          ((r k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)))
      _ = (r k : ℂ) *
            (Complex.exp (Complex.I * ((-θ k : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (φ k : ℂ))) := by ring
      _ = (r k : ℂ) * Complex.exp (Complex.I * ((φ k - θ k : ℝ) : ℂ)) := by rw [hexp]
  rw [hrot, basisProb_qftBasis_polar_aux d ((diagPhaseEquiv θ).symm ψ) r (fun k ↦ φ k - θ k)
    hcoord j]
  refine congrArg (fun x : ℝ ↦ (1 / (d : ℝ)) * ((∑ k : Fin d, r k ^ 2) + 2 * x))
    (Finset.sum_congr rfl fun p _ ↦ ?_)
  congr 2
  ring

/-- Difference formula $\Delta Q_j = Q_j - Q_j'$ over ordered pairs $s < l$ in $V$ for two states
with identical computational-basis moduli $r_k$ and polar phases $\varphi_k, \varphi_k'$. -/
theorem qudit_prob_diff_polar (d : ℕ) [NeZero d] (θ : Fin d → ℝ)
    (V : Finset (Fin d)) (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin d)) (r φ₁ φ₂ : Fin d → ℝ)
    (hsupp : ∀ k, r k ≠ 0 → k ∈ V)
    (hψ₁ : ∀ k, ψ₁.ofLp k = (r k : ℂ) * Complex.exp (Complex.I * (φ₁ k : ℂ)))
    (hψ₂ : ∀ k, ψ₂.ofLp k = (r k : ℂ) * Complex.exp (Complex.I * (φ₂ k : ℂ)))
    (j : Fin d) :
    basisProb (quditSecondBasis d θ) ψ₁ j - basisProb (quditSecondBasis d θ) ψ₂ j =
      (2 / (d : ℝ)) * ∑ p ∈ (V ×ˢ V).filter (fun p ↦ p.1 < p.2),
        r p.1 * r p.2 *
          (Real.cos ((φ₁ p.1 - φ₁ p.2) - (θ p.1 - θ p.2) -
            2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d) -
           Real.cos ((φ₂ p.1 - φ₂ p.2) - (θ p.1 - θ p.2) -
            2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d)) := by
  rw [basisProb_quditSecondBasis_polar_aux d θ ψ₁ r φ₁ hψ₁ j,
    basisProb_quditSecondBasis_polar_aux d θ ψ₂ r φ₂ hψ₂ j]
  let L_all := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d ↦ p.1 < p.2)
  let L_V := (V ×ˢ V).filter (fun p : Fin d × Fin d ↦ p.1 < p.2)
  have hsub_set : L_V ⊆ L_all := by
    intro p hp
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩
  let g : Fin d × Fin d → ℝ := fun p ↦
    r p.1 * r p.2 *
      (Real.cos ((φ₁ p.1 - φ₁ p.2) - (θ p.1 - θ p.2) -
        2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d) -
       Real.cos ((φ₂ p.1 - φ₂ p.2) - (θ p.1 - θ p.2) -
        2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d))
  have hsum_eq : ∑ p ∈ L_all, g p = ∑ p ∈ L_V, g p := by
    symm
    refine Finset.sum_subset hsub_set fun p hp_all hp_notV ↦ ?_
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hp_all
    have hnot : ¬ (p.1 ∈ V ∧ p.2 ∈ V) := fun ⟨h1, h2⟩ ↦
      hp_notV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hlt⟩)
    have hzero : r p.1 * r p.2 = 0 := by
      by_cases h1 : p.1 ∈ V
      · have h2 : p.2 ∉ V := fun h2 ↦ hnot ⟨h1, h2⟩
        have hr2 : r p.2 = 0 := by_contra fun hne ↦ h2 (hsupp p.2 hne)
        simp [hr2]
      · have hr1 : r p.1 = 0 := by_contra fun hne ↦ h1 (hsupp p.1 hne)
        simp [hr1]
    simp [g, hzero]
  have halg :
      (1 / (d : ℝ)) *
          ((∑ k : Fin d, r k ^ 2) +
            2 * ∑ p ∈ L_all,
              r p.1 * r p.2 *
                Real.cos ((φ₁ p.1 - φ₁ p.2) - (θ p.1 - θ p.2) -
                  2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d)) -
        (1 / (d : ℝ)) *
          ((∑ k : Fin d, r k ^ 2) +
            2 * ∑ p ∈ L_all,
              r p.1 * r p.2 *
                Real.cos ((φ₂ p.1 - φ₂ p.2) - (θ p.1 - θ p.2) -
                  2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d)) =
      (2 / (d : ℝ)) * ∑ p ∈ L_all, g p := by
    rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    have hdiff :
        (∑ p ∈ L_all,
          (r p.1 * r p.2 *
            Real.cos ((φ₁ p.1 - φ₁ p.2) - (θ p.1 - θ p.2) -
              2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d) -
           r p.1 * r p.2 *
            Real.cos ((φ₂ p.1 - φ₂ p.2) - (θ p.1 - θ p.2) -
              2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d))) =
        ∑ p ∈ L_all, g p :=
      Finset.sum_congr rfl fun p _ ↦ by dsimp [g]; ring
    rw [hdiff]
    ring
  rw [halg, hsum_eq]

/-- Trigonometric expansion
$\Delta Q_j = \sum_{s < l \in V} (C^{(j)}_{sl} \cos(\theta_s - \theta_l) +
S^{(j)}_{sl} \sin(\theta_s - \theta_l))$ for two states $\psi_1, \psi_2$ with equal
computational-basis moduli $\|\psi_1(k)\| = \|\psi_2(k)\|$. -/
theorem qudit_prob_diff_expansion (d : ℕ) [NeZero d] (θ : Fin d → ℝ)
    (V : Finset (Fin d)) (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin d))
    (hsupp : ∀ k, ψ₁.ofLp k ≠ 0 → k ∈ V)
    (hmod : ∀ k, ‖ψ₁.ofLp k‖ = ‖ψ₂.ofLp k‖) (j : Fin d) :
    basisProb (quditSecondBasis d θ) ψ₁ j - basisProb (quditSecondBasis d θ) ψ₂ j =
      ∑ p ∈ (V ×ˢ V).filter (fun p ↦ p.1 < p.2),
        (quditDiffCosCoeff d (fun k ↦ ‖ψ₁.ofLp k‖)
            (fun k ↦ Complex.arg (ψ₁.ofLp k)) (fun k ↦ Complex.arg (ψ₂.ofLp k)) j p.1 p.2 *
          Real.cos (θ p.1 - θ p.2) +
         quditDiffSinCoeff d (fun k ↦ ‖ψ₁.ofLp k‖)
            (fun k ↦ Complex.arg (ψ₁.ofLp k)) (fun k ↦ Complex.arg (ψ₂.ofLp k)) j p.1 p.2 *
          Real.sin (θ p.1 - θ p.2)) := by
  let r : Fin d → ℝ := fun k ↦ ‖ψ₁.ofLp k‖
  let φ₁ : Fin d → ℝ := fun k ↦ Complex.arg (ψ₁.ofLp k)
  let φ₂ : Fin d → ℝ := fun k ↦ Complex.arg (ψ₂.ofLp k)
  have hsupp_r : ∀ k, r k ≠ 0 → k ∈ V := fun k hk ↦
    hsupp k (fun hk0 ↦ hk (by simp [r, hk0]))
  have hpolar : ∀ z : ℂ,
      z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := fun z ↦ by
    have h := Complex.norm_mul_cos_add_sin_mul_I z
    rw [← Complex.exp_mul_I, mul_comm (Complex.arg z : ℂ) Complex.I] at h
    exact h.symm
  have hψ₁ : ∀ k, ψ₁.ofLp k = (r k : ℂ) * Complex.exp (Complex.I * (φ₁ k : ℂ)) := fun k ↦
    hpolar (ψ₁.ofLp k)
  have hψ₂ : ∀ k, ψ₂.ofLp k = (r k : ℂ) * Complex.exp (Complex.I * (φ₂ k : ℂ)) := fun k ↦ by
    dsimp [r, φ₂]
    rw [hmod k]
    exact hpolar (ψ₂.ofLp k)
  rw [qudit_prob_diff_polar d θ V ψ₁ ψ₂ r φ₁ φ₂ hsupp_r hψ₁ hψ₂ j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let A₁ := φ₁ p.1 - φ₁ p.2 - 2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d
  let A₂ := φ₂ p.1 - φ₂ p.2 - 2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d
  let B := θ p.1 - θ p.2
  have harg₁ : (φ₁ p.1 - φ₁ p.2) - (θ p.1 - θ p.2) -
      2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d = A₁ - B := by
    dsimp [A₁, B]; ring
  have harg₂ : (φ₂ p.1 - φ₂ p.2) - (θ p.1 - θ p.2) -
      2 * Real.pi * j.val * ((p.1.val : ℝ) - p.2.val) / d = A₂ - B := by
    dsimp [A₂, B]; ring
  rw [harg₁, harg₂, Real.cos_sub A₁ B, Real.cos_sub A₂ B]
  dsimp [quditDiffCosCoeff, quditDiffSinCoeff, A₁, A₂, B]
  ring

/-- Full-space specialization of `qudit_prob_diff_expansion` over all ordered pairs $s < l$. -/
theorem qudit_prob_diff_expansion_univ (d : ℕ) [NeZero d] (θ : Fin d → ℝ)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin d))
    (hmod : ∀ k, ‖ψ₁.ofLp k‖ = ‖ψ₂.ofLp k‖) (j : Fin d) :
    basisProb (quditSecondBasis d θ) ψ₁ j - basisProb (quditSecondBasis d θ) ψ₂ j =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ p.1 < p.2),
        (quditDiffCosCoeff d (fun k ↦ ‖ψ₁.ofLp k‖)
            (fun k ↦ Complex.arg (ψ₁.ofLp k)) (fun k ↦ Complex.arg (ψ₂.ofLp k)) j p.1 p.2 *
          Real.cos (θ p.1 - θ p.2) +
         quditDiffSinCoeff d (fun k ↦ ‖ψ₁.ofLp k‖)
            (fun k ↦ Complex.arg (ψ₁.ofLp k)) (fun k ↦ Complex.arg (ψ₂.ofLp k)) j p.1 p.2 *
          Real.sin (θ p.1 - θ p.2)) :=
  qudit_prob_diff_expansion d θ Finset.univ ψ₁ ψ₂ (fun k _ ↦ Finset.mem_univ k) hmod j

private lemma isAlgebraic_cos_sin_arg {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (Real.cos (Complex.arg z)) ∧ IsAlgebraic ℚ (Real.sin (Complex.arg z)) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [isAlgebraic_one, isAlgebraic_zero]
  · have hpolar :
        IsAlgebraic ℚ ((‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ))) := by
      have h := Complex.norm_mul_cos_add_sin_mul_I z
      rw [← Complex.exp_mul_I, mul_comm (Complex.arg z : ℂ) Complex.I] at h
      simpa [h] using hz
    exact ((isAlgebraic_polar_iff (norm_nonneg z)).mp hpolar).2 (norm_ne_zero_iff.mpr hz0)

private lemma isAlgebraic_cos_sin_fourier_angle (d : ℕ) (j s l : Fin d) :
    IsAlgebraic ℚ (Real.cos (2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d)) ∧
      IsAlgebraic ℚ (Real.sin (2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d)) := by
  let q : ℚ := 2 * (j.val : ℚ) * ((s.val : ℚ) - (l.val : ℚ)) / (d : ℚ)
  have hangle :
      2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d = (q : ℝ) * Real.pi := by
    dsimp [q]
    push_cast
    ring
  rw [hangle]
  exact ⟨isAlgebraic_cos_rat_mul_pi q, isAlgebraic_sin_rat_mul_pi q⟩

private lemma isAlgebraic_cos_sin_diff_angle (d : ℕ)
    {ψ : EuclideanSpace ℂ (Fin d)} (hψ : IsAlgebraicState ψ) (j s l : Fin d) :
    IsAlgebraic ℚ (Real.cos (Complex.arg (ψ.ofLp s) - Complex.arg (ψ.ofLp l) -
        2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d)) ∧
      IsAlgebraic ℚ (Real.sin (Complex.arg (ψ.ofLp s) - Complex.arg (ψ.ofLp l) -
        2 * Real.pi * j.val * ((s.val : ℝ) - l.val) / d)) := by
  obtain ⟨hcs, hss⟩ := isAlgebraic_cos_sin_arg (hψ s)
  obtain ⟨hcl, hsl⟩ := isAlgebraic_cos_sin_arg (hψ l)
  obtain ⟨hcf, hsf⟩ := isAlgebraic_cos_sin_fourier_angle d j s l
  have hcos1 : IsAlgebraic ℚ (Real.cos (Complex.arg (ψ.ofLp s) - Complex.arg (ψ.ofLp l))) := by
    rw [Real.cos_sub]
    exact (hcs.mul hcl).add (hss.mul hsl)
  have hsin1 : IsAlgebraic ℚ (Real.sin (Complex.arg (ψ.ofLp s) - Complex.arg (ψ.ofLp l))) := by
    rw [Real.sin_sub]
    exact (hss.mul hcl).sub (hcs.mul hsl)
  refine ⟨?_, ?_⟩
  · rw [Real.cos_sub]
    exact (hcos1.mul hcf).add (hsin1.mul hsf)
  · rw [Real.sin_sub]
    exact (hsin1.mul hcf).sub (hcos1.mul hsf)

/-- For algebraic states $\psi_1, \psi_2 \in \mathbb{P}_A$, every cosine difference coefficient
$C^{(j)}_{sl}$ is algebraic over $\mathbb{Q}$. -/
theorem isAlgebraic_quditDiffCosCoeff (d : ℕ)
    {ψ₁ ψ₂ : EuclideanSpace ℂ (Fin d)} (hψ₁ : IsAlgebraicState ψ₁) (hψ₂ : IsAlgebraicState ψ₂)
    (j s l : Fin d) :
    IsAlgebraic ℚ (quditDiffCosCoeff d (fun k ↦ ‖ψ₁.ofLp k‖)
      (fun k ↦ Complex.arg (ψ₁.ofLp k)) (fun k ↦ Complex.arg (ψ₂.ofLp k)) j s l) := by
  rw [quditDiffCosCoeff_def]
  have hpref : IsAlgebraic ℚ ((2 : ℝ) / (d : ℝ)) := by
    simpa using (isAlgebraic_ratCast (A := ℝ) ℚ ((2 : ℚ) / (d : ℚ)))
  have hr : IsAlgebraic ℚ (‖ψ₁.ofLp s‖ * ‖ψ₁.ofLp l‖) :=
    (hψ₁.norm_ofLp s).mul (hψ₁.norm_ofLp l)
  exact hpref.mul (hr.mul ((isAlgebraic_cos_sin_diff_angle d hψ₁ j s l).1.sub
    (isAlgebraic_cos_sin_diff_angle d hψ₂ j s l).1))

/-- For algebraic states $\psi_1, \psi_2 \in \mathbb{P}_A$, every sine difference coefficient
$S^{(j)}_{sl}$ is algebraic over $\mathbb{Q}$. -/
theorem isAlgebraic_quditDiffSinCoeff (d : ℕ)
    {ψ₁ ψ₂ : EuclideanSpace ℂ (Fin d)} (hψ₁ : IsAlgebraicState ψ₁) (hψ₂ : IsAlgebraicState ψ₂)
    (j s l : Fin d) :
    IsAlgebraic ℚ (quditDiffSinCoeff d (fun k ↦ ‖ψ₁.ofLp k‖)
      (fun k ↦ Complex.arg (ψ₁.ofLp k)) (fun k ↦ Complex.arg (ψ₂.ofLp k)) j s l) := by
  rw [quditDiffSinCoeff_def]
  have hpref : IsAlgebraic ℚ ((2 : ℝ) / (d : ℝ)) := by
    simpa using (isAlgebraic_ratCast (A := ℝ) ℚ ((2 : ℚ) / (d : ℚ)))
  have hr : IsAlgebraic ℚ (‖ψ₁.ofLp s‖ * ‖ψ₁.ofLp l‖) :=
    (hψ₁.norm_ofLp s).mul (hψ₁.norm_ofLp l)
  exact hpref.mul (hr.mul ((isAlgebraic_cos_sin_diff_angle d hψ₁ j s l).2.sub
    (isAlgebraic_cos_sin_diff_angle d hψ₂ j s l).2))

end QuditBornProbabilities

section QuditInformationalCompleteness

/-- Any two algebraic states on `EuclideanSpace ℂ (Fin d)` producing identical measurement
distributions under `quditTwoBases d θ` (with `NonDegenerateAngles θ`) agree up to a global
phase. -/
theorem quditTwoBases_globalPhaseEquiv_of_isAlgebraicState (d : ℕ) [NeZero d]
    (θ : Fin d → ℝ) (hθ : NonDegenerateAngles θ)
    {ψ₁ ψ₂ : EuclideanSpace ℂ (Fin d)} (hψ₁ : IsAlgebraicState ψ₁) (hψ₂ : IsAlgebraicState ψ₂)
    (hsame : SameMeasurementOutcomes (quditTwoBases d θ) ψ₁ ψ₂) :
    GlobalPhaseEquiv ψ₁ ψ₂ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hc_ne : (((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ)) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd_pos).ne')
  have hnorm : ∀ k : Fin d, ‖ψ₁.ofLp k‖ = ‖ψ₂.ofLp k‖ := fun k ↦ by
    have hk := hsame 0 k
    simp only [quditTwoBases_zero, basisProb_apply, stdBasis_def,
      EuclideanSpace.basisFun_inner] at hk
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hk
  have hprob :
      ‖⟪EuclideanSpace.basisFun (Fin d) ℂ 0,
        (qftEquiv d).symm (diagPhaseLinearMap (fun k ↦ -θ k) ψ₁)⟫_ℂ‖ ^ 2 =
      ‖⟪EuclideanSpace.basisFun (Fin d) ℂ 0,
        (qftEquiv d).symm (diagPhaseLinearMap (fun k ↦ -θ k) ψ₂)⟫_ℂ‖ ^ 2 := by
    have h0 := hsame 1 0
    simpa only [quditTwoBases_one, basisProb_quditSecondBasis, stdBasis_def] using h0
  exact phase_recovery_of_constant_row_unitary_univ (qftEquiv d).symm 0
    ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) hc_ne (inner_stdBasis_zero_qftEquiv_symm d)
    θ hθ ψ₁ ψ₂ hψ₁ hψ₂ hnorm hprob

/-- **Main Qudit Asymptotic Informational Completeness Theorem**: for any dimension $d \ge 1$ and
any phase assignment $\theta : \mathrm{Fin}\,d \to \mathbb{R}$ satisfying `NonDegenerateAngles θ`,
the two measurement bases `quditTwoBases d θ` are informationally complete with respect to the set
`algebraicPureStates (Fin d)` of all $d$-dimensional algebraic pure states. -/
theorem quditTwoBases_isInfoCompleteWrt_algebraicPureStates (d : ℕ) [NeZero d]
    (θ : Fin d → ℝ) (hθ : NonDegenerateAngles θ) :
    IsInfoCompleteWrt (quditTwoBases d θ) (algebraicPureStates (Fin d)) :=
  fun _ hψ₁ _ hψ₂ hsame ↦
    quditTwoBases_globalPhaseEquiv_of_isAlgebraicState d θ hθ hψ₁.2 hψ₂.2 hsame

/-- Unordered-pair formulation of `quditTwoBases_isInfoCompleteWrt_algebraicPureStates` assuming
`NonDegeneratePairwiseAngles θ`. -/
theorem quditTwoBases_isInfoCompleteWrt_of_pairwise (d : ℕ) [NeZero d]
    (θ : Fin d → ℝ) (hθ : NonDegeneratePairwiseAngles θ) :
    IsInfoCompleteWrt (quditTwoBases d θ) (algebraicPureStates (Fin d)) :=
  quditTwoBases_isInfoCompleteWrt_algebraicPureStates d θ
    ((nonDegenerateAngles_iff_pairwise θ).mpr hθ)

/-- For dimension $d \ge 3$, algebraic angles with pairwise distinct ordered difference magnitudes
(conditions A.1–A.2) automatically satisfy `NonDegenerateAngles θ`, yielding informational
completeness of `quditTwoBases d θ` on $\mathbb{P}_A$. -/
theorem quditTwoBases_isInfoCompleteWrt_of_three_le (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (θ : Fin d → ℝ) (hθ_alg : ∀ i, IsAlgebraic ℚ (θ i))
    (hθ_abs : ∀ s l s' l' : Fin d,
      s < l → s' < l' → (s, l) ≠ (s', l') → |θ s - θ l| ≠ |θ s' - θ l'|) :
    IsInfoCompleteWrt (quditTwoBases d θ) (algebraicPureStates (Fin d)) :=
  quditTwoBases_isInfoCompleteWrt_algebraicPureStates d θ
    (nonDegenerateAngles_of_three_le hd θ hθ_alg hθ_abs)

/-- Phase-fixed vector uniqueness for `quditTwoBases d θ` on `algebraicPureStates (Fin d)`: any
two canonically phase-fixed algebraic pure states with identical measurement outcomes are equal
as vectors. -/
theorem quditTwoBases_isPhaseFixedInfoCompleteOn_algebraicPureStates (d : ℕ) [NeZero d]
    (θ : Fin d → ℝ) (hθ : NonDegenerateAngles θ) :
    IsPhaseFixedInfoCompleteOn (quditTwoBases d θ)
      (algebraicPureStates (Fin d)) (algebraicPureStates (Fin d)) :=
  isPhaseFixedInfoCompleteOn_of_isInfoCompleteOn
    (quditTwoBases_isInfoCompleteWrt_algebraicPureStates d θ hθ)

/-- Informational completeness of `quditTwoBases` for the geometric power-of-two angle family
$\theta_k = 2^k z_0$ ($z_0 \ne 0$ algebraic over $\mathbb{Q}$). -/
theorem quditTwoBases_geomAngleTwo_isInfoCompleteWrt (d : ℕ) [NeZero d]
    (z₀ : ℝ) (hz₀_alg : IsAlgebraic ℚ z₀) (hz₀_ne : z₀ ≠ 0) :
    IsInfoCompleteWrt (quditTwoBases d (fun k : Fin d ↦ geomAngleTwo z₀ k))
      (algebraicPureStates (Fin d)) :=
  quditTwoBases_isInfoCompleteWrt_algebraicPureStates d _
    (nonDegenerateAngles_geomAngleTwo d z₀ hz₀_alg hz₀_ne)

/-- Informational completeness of `quditTwoBases` for the shifted geometric power-of-two angle
family $\theta_k = 2^{k-1} z_0$ ($z_0 \ne 0$ algebraic over $\mathbb{Q}$). -/
theorem quditTwoBases_geomAngleTwoShift_isInfoCompleteWrt (d : ℕ) [NeZero d]
    (z₀ : ℝ) (hz₀_alg : IsAlgebraic ℚ z₀) (hz₀_ne : z₀ ≠ 0) :
    IsInfoCompleteWrt (quditTwoBases d (fun k : Fin d ↦ geomAngleTwoShift z₀ k))
      (algebraicPureStates (Fin d)) :=
  quditTwoBases_isInfoCompleteWrt_algebraicPureStates d _
    (nonDegenerateAngles_geomAngleTwoShift d z₀ hz₀_alg hz₀_ne)

/-- Informational completeness of `quditTwoBases` for the prime square-root angle family
$\theta_k = \sqrt{p_k}$ where $p_k = \mathrm{Nat.nth}\,\mathrm{Nat.Prime}\,k$. -/
theorem quditTwoBases_primeSqrt_isInfoCompleteWrt (d : ℕ) [NeZero d] :
    IsInfoCompleteWrt
      (quditTwoBases d (fun k : Fin d ↦ Real.sqrt (Nat.nth Nat.Prime k.val : ℝ)))
      (algebraicPureStates (Fin d)) :=
  quditTwoBases_isInfoCompleteWrt_algebraicPureStates d _
    (nonDegenerateAngles_primeSqrt (fun k : Fin d ↦ Nat.nth Nat.Prime k.val)
      (fun k ↦ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k.val)
      (fun _ _ h ↦ Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h)))

end QuditInformationalCompleteness

section SparseQuditTomography

/-- Support-restricted phase assignment $\theta_V(m) = \theta_m$ for $m \in V$ and $0$ otherwise. -/
def sparseAngles {ι : Type*} [DecidableEq ι] (V : Finset ι) (θ : ι → ℝ) (m : ι) : ℝ :=
  if m ∈ V then θ m else 0

/-- Definitional expansion of `sparseAngles`. -/
lemma sparseAngles_def {ι : Type*} [DecidableEq ι] (V : Finset ι) (θ : ι → ℝ) (m : ι) :
    sparseAngles V θ m = if m ∈ V then θ m else 0 :=
  rfl

/-- Evaluation of `sparseAngles V θ` on $m \in V$. -/
@[simp, grind =]
lemma sparseAngles_of_mem {ι : Type*} [DecidableEq ι] {V : Finset ι} (θ : ι → ℝ)
    {m : ι} (hm : m ∈ V) :
    sparseAngles V θ m = θ m := by
  simp [sparseAngles_def, hm]

/-- Evaluation of `sparseAngles V θ` on $m \notin V$. -/
@[simp, grind =]
lemma sparseAngles_of_notMem {ι : Type*} [DecidableEq ι] {V : Finset ι} (θ : ι → ℝ)
    {m : ι} (hm : m ∉ V) :
    sparseAngles V θ m = 0 := by
  simp [sparseAngles_def, hm]

/-- Restricting $\theta$ to `sparseAngles V θ` preserves and reflects `NonDegenerateAnglesOn V`. -/
lemma nonDegenerateAnglesOn_sparseAngles {ι : Type*} [LinearOrder ι]
    (V : Finset ι) (θ : ι → ℝ) :
    NonDegenerateAnglesOn V (sparseAngles V θ) ↔ NonDegenerateAnglesOn V θ := by
  simp only [nonDegenerateAnglesOn_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall₂_congr fun i hi ↦ ?_
    rw [sparseAngles_of_mem θ hi]
  · refine forall₂_congr fun s hs ↦ forall₂_congr fun l hl ↦ forall_congr' fun _ ↦ ?_
    rw [sparseAngles_of_mem θ hs, sparseAngles_of_mem θ hl]
  · refine forall₂_congr fun s hs ↦ forall₂_congr fun l hl ↦
      forall₂_congr fun s' hs' ↦ forall₂_congr fun l' hl' ↦
        forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
    rw [sparseAngles_of_mem θ hs, sparseAngles_of_mem θ hl,
      sparseAngles_of_mem θ hs', sparseAngles_of_mem θ hl']

/-- Simplified diagonal phase unitary $D_V(\theta)$ acting with phase $e^{i\theta_m}$ on
$m \in V$ and trivially ($1$) outside $V$. -/
noncomputable def sparseDiagPhaseEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ι) (θ : ι → ℝ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  diagPhaseEquiv (sparseAngles V θ)

/-- Definitional expansion of `sparseDiagPhaseEquiv`. -/
lemma sparseDiagPhaseEquiv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ι) (θ : ι → ℝ) :
    sparseDiagPhaseEquiv V θ = diagPhaseEquiv (sparseAngles V θ) :=
  rfl

/-- Coordinate evaluation of `sparseDiagPhaseEquiv V θ`. -/
@[simp, grind =]
lemma sparseDiagPhaseEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ι) (θ : ι → ℝ) (ψ : EuclideanSpace ℂ ι) (m : ι) :
    (sparseDiagPhaseEquiv V θ ψ).ofLp m =
      Complex.exp (Complex.I * (sparseAngles V θ m : ℂ)) * ψ.ofLp m :=
  rfl

/-- The inverse of `sparseDiagPhaseEquiv V θ` is `sparseDiagPhaseEquiv V (fun k ↦ -θ k)`. -/
lemma sparseDiagPhaseEquiv_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ι) (θ : ι → ℝ) :
    (sparseDiagPhaseEquiv V θ).symm = sparseDiagPhaseEquiv V (fun k ↦ -θ k) := by
  ext ψ m
  by_cases hm : m ∈ V <;> simp [sparseDiagPhaseEquiv_def, hm]

/-- Elementary single-basis-state controlled-phase gate applying $e^{i\alpha}$ on $|k\rangle$
and acting as the identity on all other computational-basis states $|m\rangle$ ($m \ne k$). -/
noncomputable def basisPhaseGate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (α : ℝ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  diagPhaseEquiv (fun m ↦ if m = k then α else 0)

/-- Definitional expansion of `basisPhaseGate`. -/
lemma basisPhaseGate_def {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) (α : ℝ) :
    basisPhaseGate k α = diagPhaseEquiv (fun m ↦ if m = k then α else 0) :=
  rfl

/-- Evaluation of `basisPhaseGate k α` at the target basis coordinate $k$. -/
@[simp, grind =]
lemma basisPhaseGate_apply_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (α : ℝ) (ψ : EuclideanSpace ℂ ι) :
    (basisPhaseGate k α ψ).ofLp k = Complex.exp (Complex.I * (α : ℂ)) * ψ.ofLp k := by
  simp [basisPhaseGate_def]

/-- Evaluation of `basisPhaseGate k α` at any basis coordinate $m \ne k$. -/
@[simp, grind =]
lemma basisPhaseGate_apply_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (α : ℝ) (ψ : EuclideanSpace ℂ ι) {m : ι} (hm : m ≠ k) :
    (basisPhaseGate k α ψ).ofLp m = ψ.ofLp m := by
  simp [basisPhaseGate_def, hm]

/-- The inverse of `basisPhaseGate k α` is `basisPhaseGate k (-α)`. -/
lemma basisPhaseGate_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) (α : ℝ) :
    (basisPhaseGate k α).symm = basisPhaseGate k (-α) := by
  ext ψ m
  by_cases hm : m = k
  · subst hm; simp [basisPhaseGate_def]
  · simp [basisPhaseGate_def, hm]

/-- Any two elementary basis-state phase gates commute as linear operators. -/
lemma commute_basisPhaseGate_toLinearMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k₁ k₂ : ι) (α₁ α₂ : ℝ) :
    Commute (basisPhaseGate k₁ α₁).toLinearMap (basisPhaseGate k₂ α₂).toLinearMap := by
  rw [Commute, SemiconjBy]
  ext ψ m
  change (basisPhaseGate k₁ α₁ (basisPhaseGate k₂ α₂ ψ)).ofLp m =
    (basisPhaseGate k₂ α₂ (basisPhaseGate k₁ α₁ ψ)).ofLp m
  simp only [basisPhaseGate_def, diagPhaseEquiv_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private lemma pairwise_commute_basisPhaseGate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ι) (θ : ι → ℝ) :
    (V : Set ι).Pairwise
      (Function.onFun Commute (fun k ↦ ((basisPhaseGate k (θ k)).toLinearMap :
        Module.End ℂ (EuclideanSpace ℂ ι)))) :=
  fun k₁ _ k₂ _ _ ↦ commute_basisPhaseGate_toLinearMap k₁ k₂ (θ k₁) (θ k₂)

private lemma sparseDiagPhaseEquiv_noncommProd_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ι) (θ : ι → ℝ) :
    ((sparseDiagPhaseEquiv V θ).toLinearMap : Module.End ℂ (EuclideanSpace ℂ ι)) =
      V.noncommProd (fun k ↦ ((basisPhaseGate k (θ k)).toLinearMap :
          Module.End ℂ (EuclideanSpace ℂ ι)))
        (pairwise_commute_basisPhaseGate V θ) := by
  induction V using Finset.induction_on with
  | empty =>
    simp only [Finset.noncommProd_empty]
    ext ψ m
    simp [sparseDiagPhaseEquiv_def]
  | @insert k V hk ih =>
    simp only [Finset.noncommProd_insert_of_notMem _ _ _ _ hk]
    rw [← ih]
    ext ψ m
    change (sparseDiagPhaseEquiv (insert k V) θ ψ).ofLp m =
      (basisPhaseGate k (θ k) (sparseDiagPhaseEquiv V θ ψ)).ofLp m
    by_cases hmk : m = k
    · subst hmk
      simp [sparseDiagPhaseEquiv_def, hk]
    · simp [sparseDiagPhaseEquiv_def, basisPhaseGate_def, sparseAngles_def, hmk]

/-- **Sparse Diagonal Phase Factorization**: the support-restricted diagonal phase operator
`sparseDiagPhaseEquiv V θ` equals the commuting product over $k \in V$ of the $|V|$ elementary
single-basis-state controlled-phase gates `basisPhaseGate k (θ k)`. -/
theorem sparseDiagPhaseEquiv_toLinearMap_eq_noncommProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ι) (θ : ι → ℝ) :
    (sparseDiagPhaseEquiv V θ).toLinearMap =
      V.noncommProd (fun k ↦ (basisPhaseGate k (θ k)).toLinearMap)
        (fun k₁ _ k₂ _ _ ↦ commute_basisPhaseGate_toLinearMap k₁ k₂ (θ k₁) (θ k₂)) :=
  sparseDiagPhaseEquiv_noncommProd_aux V θ

/-- Inverse sparse diagonal phase factorization for $D_V^\dagger$: `(sparseDiagPhaseEquiv V θ).symm`
factors into the $|V|$ elementary gates `basisPhaseGate k (-θ k)`. -/
theorem sparseDiagPhaseEquiv_symm_toLinearMap_eq_noncommProd {ι : Type*} [Fintype ι]
    [DecidableEq ι] (V : Finset ι) (θ : ι → ℝ) :
    (sparseDiagPhaseEquiv V θ).symm.toLinearMap =
      V.noncommProd (fun k ↦ (basisPhaseGate k (-θ k)).toLinearMap)
        (fun k₁ _ k₂ _ _ ↦ commute_basisPhaseGate_toLinearMap k₁ k₂ (-θ k₁) (-θ k₂)) := by
  rw [sparseDiagPhaseEquiv_symm]
  exact sparseDiagPhaseEquiv_toLinearMap_eq_noncommProd V (fun k ↦ -θ k)

/-- Ordered gate-sequence factorization: for any duplicate-free list `l : List ι` enumerating $V$
(so `l.length = V.card`), `(sparseDiagPhaseEquiv V θ).toLinearMap` equals the sequential product
of the `l.length` elementary basis-phase gates along `l`. -/
theorem sparseDiagPhaseEquiv_toLinearMap_eq_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ι) (θ : ι → ℝ) (l : List ι) (hl_nodup : l.Nodup) (hl_set : l.toFinset = V) :
    (sparseDiagPhaseEquiv V θ).toLinearMap =
      (l.map (fun k ↦ (basisPhaseGate k (θ k)).toLinearMap)).prod := by
  subst hl_set
  exact (sparseDiagPhaseEquiv_noncommProd_aux l.toFinset θ).trans
    (Finset.noncommProd_toFinset l _ (pairwise_commute_basisPhaseGate l.toFinset θ) hl_nodup)

/-- The set of normalized algebraic pure states whose computational-basis support lies in `V`. -/
def algebraicPureStatesSupportedOn {ι : Type*} [Fintype ι] (V : Finset ι) :
    Set (EuclideanSpace ℂ ι) :=
  {ψ ∈ algebraicPureStates ι | ∀ k, ψ.ofLp k ≠ 0 → k ∈ V}

/-- Definitional expansion of `algebraicPureStatesSupportedOn`. -/
lemma algebraicPureStatesSupportedOn_def {ι : Type*} [Fintype ι] (V : Finset ι) :
    algebraicPureStatesSupportedOn V =
      {ψ ∈ algebraicPureStates ι | ∀ k, ψ.ofLp k ≠ 0 → k ∈ V} :=
  rfl

/-- Membership characterization for `algebraicPureStatesSupportedOn V`. -/
@[simp, grind =]
lemma mem_algebraicPureStatesSupportedOn_iff {ι : Type*} [Fintype ι]
    (V : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ algebraicPureStatesSupportedOn V ↔
      ψ ∈ algebraicPureStates ι ∧ ∀ k, ψ.ofLp k ≠ 0 → k ∈ V :=
  Iff.rfl

/-- Support-set subset characterization for `algebraicPureStatesSupportedOn V`. -/
lemma mem_algebraicPureStatesSupportedOn_iff_supportIndices {ι : Type*} [Fintype ι]
    (V : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ algebraicPureStatesSupportedOn V ↔
      ψ ∈ algebraicPureStates ι ∧ supportIndices ψ ⊆ V := by
  simp only [mem_algebraicPureStatesSupportedOn_iff, Finset.subset_iff, mem_supportIndices_iff]

/-- The sparse-state second unitary $S'_V = D_V(\theta) F$ using only phase shifts on $V$. -/
noncomputable def quditSparseSecondUnitary (d : ℕ) [NeZero d] (V : Finset (Fin d))
    (θ : Fin d → ℝ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
  (qftEquiv d).trans (sparseDiagPhaseEquiv V θ)

/-- Definitional expansion of `quditSparseSecondUnitary`. -/
lemma quditSparseSecondUnitary_def (d : ℕ) [NeZero d] (V : Finset (Fin d)) (θ : Fin d → ℝ) :
    quditSparseSecondUnitary d V θ = (qftEquiv d).trans (sparseDiagPhaseEquiv V θ) :=
  rfl

/-- The sparse-state second measurement basis $\mathcal{B}_{2,V} = \{D_V(\theta) F |j\rangle\}$. -/
noncomputable def quditSparseSecondBasis (d : ℕ) [NeZero d] (V : Finset (Fin d))
    (θ : Fin d → ℝ) :
    OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  unitaryBasis (stdBasis (Fin d)) (quditSparseSecondUnitary d V θ)

/-- Definitional expansion of `quditSparseSecondBasis`. -/
lemma quditSparseSecondBasis_def (d : ℕ) [NeZero d] (V : Finset (Fin d)) (θ : Fin d → ℝ) :
    quditSparseSecondBasis d V θ =
      unitaryBasis (stdBasis (Fin d)) (quditSparseSecondUnitary d V θ) :=
  rfl

/-- The sparse-state two-basis qudit measurement family $(\mathcal{B}_1, \mathcal{B}_{2,V})$. -/
noncomputable def quditSparseTwoBases (d : ℕ) [NeZero d] (V : Finset (Fin d))
    (θ : Fin d → ℝ) :
    Fin 2 → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  ![stdBasis (Fin d), quditSparseSecondBasis d V θ]

/-- Definitional expansion of `quditSparseTwoBases`. -/
lemma quditSparseTwoBases_def (d : ℕ) [NeZero d] (V : Finset (Fin d)) (θ : Fin d → ℝ) :
    quditSparseTwoBases d V θ = ![stdBasis (Fin d), quditSparseSecondBasis d V θ] :=
  rfl

/-- The first measurement basis of `quditSparseTwoBases d V θ` is the computational basis. -/
@[simp, grind =]
lemma quditSparseTwoBases_zero (d : ℕ) [NeZero d] (V : Finset (Fin d)) (θ : Fin d → ℝ) :
    quditSparseTwoBases d V θ 0 = stdBasis (Fin d) :=
  rfl

/-- The second measurement basis of `quditSparseTwoBases d V θ` is
`quditSparseSecondBasis d V θ`. -/
@[simp, grind =]
lemma quditSparseTwoBases_one (d : ℕ) [NeZero d] (V : Finset (Fin d)) (θ : Fin d → ℝ) :
    quditSparseTwoBases d V θ 1 = quditSparseSecondBasis d V θ :=
  rfl

/-- **Strict Sparse Qudit Informational Completeness**: when $\theta$ satisfies
`NonDegenerateAnglesOn V θ`, `quditSparseTwoBases d V θ` is strictly informationally complete
on all algebraic pure states supported on $V$ relative to `algebraicPureStates (Fin d)`. -/
theorem quditSparseTwoBases_isStrictlyInfoCompleteWrt_support (d : ℕ) [NeZero d]
    (V : Finset (Fin d)) (θ : Fin d → ℝ) (hθ : NonDegenerateAnglesOn V θ) :
    IsStrictlyInfoCompleteWrt (quditSparseTwoBases d V θ)
      (algebraicPureStatesSupportedOn V) (algebraicPureStates (Fin d)) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hsame
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hc_ne : (((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ)) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd_pos).ne')
  have hnorm : ∀ k : Fin d, ‖ψ₁.ofLp k‖ = ‖ψ₂.ofLp k‖ := fun k ↦ by
    have hk := hsame 0 k
    simp only [quditSparseTwoBases_zero, basisProb_apply, stdBasis_def,
      EuclideanSpace.basisFun_inner] at hk
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hk
  have hprob :
      ‖⟪EuclideanSpace.basisFun (Fin d) ℂ 0,
        (qftEquiv d).symm (diagPhaseLinearMap (fun k ↦ -sparseAngles V θ k) ψ₁)⟫_ℂ‖ ^ 2 =
      ‖⟪EuclideanSpace.basisFun (Fin d) ℂ 0,
        (qftEquiv d).symm (diagPhaseLinearMap (fun k ↦ -sparseAngles V θ k) ψ₂)⟫_ℂ‖ ^ 2 := by
    have h0 := hsame 1 0
    simp only [quditSparseTwoBases_one, quditSparseSecondBasis_def, basisProb_unitaryBasis,
      quditSparseSecondUnitary_def, stdBasis_def] at h0
    exact h0
  exact phase_recovery_of_constant_row_unitary (qftEquiv d).symm 0
    ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) hc_ne (inner_stdBasis_zero_qftEquiv_symm d)
    V (sparseAngles V θ) ((nonDegenerateAnglesOn_sparseAngles V θ).mpr hθ)
    ψ₁ ψ₂ hψ₁.1.2 hψ₂.2 hψ₁.2 hnorm hprob

/-- **Sparse Qudit Asymptotic Informational Completeness**: when $\theta$ satisfies
`NonDegenerateAnglesOn V θ`, the simplified two-basis measurement scheme `quditSparseTwoBases d V θ`
is informationally complete with respect to all algebraic pure states supported on $V$. -/
theorem quditSparseTwoBases_isInfoCompleteOn_support (d : ℕ) [NeZero d]
    (V : Finset (Fin d)) (θ : Fin d → ℝ) (hθ : NonDegenerateAnglesOn V θ) :
    IsInfoCompleteWrt (quditSparseTwoBases d V θ) (algebraicPureStatesSupportedOn V) :=
  (quditSparseTwoBases_isStrictlyInfoCompleteWrt_support d V θ hθ).isInfoCompleteWrt
    (fun _ hψ ↦ hψ.1)

end SparseQuditTomography

end Papers.arxiv_2501_17061
