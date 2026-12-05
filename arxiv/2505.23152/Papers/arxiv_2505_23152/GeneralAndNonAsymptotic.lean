module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwa Kim, Jaewook Lee, Chulhee Yun,
   "Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate
   Descent", arXiv:2505.23152, https://arxiv.org/abs/2505.23152. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23152.Diagonalizability
public import Papers.arxiv_2505_23152.RpcdReduction
public import Papers.arxiv_2505_23152.RcdStrongLowerBound
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# General Quadratic Discussions, Russo–Dye Bound, and Non-Asymptotic Comparison

Formalizes Section 4 (`sec4.tex`), Appendix E (`sece.tex`), and Appendix G (`secg.tex`) of
`arXiv:2505.23152` under standard Lean axioms:

- **General quadratic conjecture (`conj:general`, `sec4.tex:15-22`)**: `rpcdGeneralConjecture`.
- **Partially invariant Hessians (`lem:almostpi`, `sec4.tex:105-133`, `sece.tex:49-126`)**:
  `almostPiMatrix`, `almostPiV1`–`almostPiV4`, `almostPiSubspace`, `mem_almostPiSubspace_iff`,
  and closure `rpcdOp_almostPi_closed`.
- **Russo–Dye operator-norm bound (`sece.tex:181-210`, `eq:normupperbound2`, `sec4.tex:166`)**:
  `krausMap_l2_opNorm_le`, `rpcdOp_eigenvalue_le_l2_opNorm`, `rpcdKronMat`,
  `rpcdKronMat_spectralRadius_le_l2_opNorm`, `rpcdKronMat_perronRoot_le_l2_opNorm`,
  `invSqrt_rpcdOp_self_invSqrt_eq`, and `invSqrt_rpcdOp_self_invSqrt_eq_proj`.
- **Perron–Frobenius theorem and eigenvector ratio (`lem:perronfrob`, `secg.tex:30-46`)**:
  `perron_frobenius_positive`, `rcdMat2x2_charpoly_eval_scaled`, `rcdMat2x2_pos`, and
  `rcdMat2x2_perron_vec_ratio`.
- **Non-asymptotic comparison (`secg.tex:1-115`) and erratum repair**:
  `nonasymptotic_rcd_uniform_half_counterexample`, `nonasymptotic_rcd_lower_bound_full`,
  `nonasymptotic_rcd_lower_bound_block`, `nonasymptotic_rcd_block_prefactor_pos_ae`,
  `nonasymptotic_rpcd_upper_bound_rowSums`, `exists_epoch_threshold_of_lt`, and
  `nonasymptotic_rpcd_beats_rcd_of_rowSum_le`.
- **Joint intended-domain non-vacuity witness**: `intended_domain_nonvacuity`.

## Formalization Notes

- Appendix G (`secg.tex:16, 84`) decomposes $e_1$ in eigenvectors of the non-symmetric
  $2 \times 2$ matrices $M_A^{\mathrm{RCD}}$ and $M_A^{\mathrm{RPCD}}$ as if they were
  orthonormal, and `secg.tex:66` states a uniform prefactor $1/2$ across $A \in \mathcal{A}_\sigma$
  and $x_0 \neq 0$. For proper block matrices ($2 \le k < n$) with $x_0$ supported on the identity
  block, the uniform prefactor $1/2$ fails (`nonasymptotic_rcd_uniform_half_counterexample`). The
  repaired bounds (`nonasymptotic_rcd_lower_bound_full`, `nonasymptotic_rcd_lower_bound_block`,
  `nonasymptotic_rpcd_upper_bound_rowSums`) bypass orthonormality and yield finite-epoch separation
  for every $x_0$ with non-vanishing first block (hence Lebesgue-almost every $x_0$).
-/

open scoped Matrix MatrixOrder InnerProductSpace BigOperators Matrix.Norms.L2Operator Kronecker

namespace Papers.arxiv_2505_23152

public section

/-! ### 1. Conjecture on general positive-definite quadratics (`conj:general`) -/

/-- General RPCD upper-bound conjecture (`conj:general`, `sec4.tex:15-22`): for every
positive-definite unit-diagonal Hessian $A \in \mathbb{S}_+^n$ with
$\lambda_{\min}(A) = \sigma \in (0, 1]$ and every nonzero $x_0 \in \mathbb{R}^n$, the asymptotic
epoch-wise RPCD rate exists and is bounded above by $\max\{(1 - 1/n)^n, (1 - \sigma/n)^{2n}\}$. -/
def rpcdGeneralConjecture : Prop :=
  ∀ (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ),
    A.PosDef → IsUnitDiag A → 0 < σ → σ ≤ 1 → sigmaParam A = σ →
    ∀ x₀ : EuclideanSpace ℝ (Fin n), x₀ ≠ 0 →
      ∃ L : ℝ,
        Filter.Tendsto
          (fun K : ℕ ↦ (rpcdExpNormSq A x₀ K / ‖x₀‖ ^ 2) ^ ((K : ℝ)⁻¹))
          Filter.atTop (nhds L) ∧
        L ≤ max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n))

@[simp]
theorem rpcdGeneralConjecture_def :
    rpcdGeneralConjecture ↔
      ∀ (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ),
        A.PosDef → IsUnitDiag A → 0 < σ → σ ≤ 1 → sigmaParam A = σ →
        ∀ x₀ : EuclideanSpace ℝ (Fin n), x₀ ≠ 0 →
          ∃ L : ℝ,
            Filter.Tendsto
              (fun K : ℕ ↦ (rpcdExpNormSq A x₀ K / ‖x₀‖ ^ 2) ^ ((K : ℝ)⁻¹))
              Filter.atTop (nhds L) ∧
            L ≤ max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n)) := by
  rfl

/-! ### 2. Partially invariant Hessians (`lem:almostpi`, `sece.tex:49-126`, `eq:api`) -/

/-- Partially invariant $n \times n$ unit-diagonal matrix (`eq:api`, `sece.tex:50-56`): diagonal
entries $1$, off-diagonal entries in row/column $0$ equal to $a$, remaining entries $b$. -/
def almostPiMatrix (n : ℕ) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦
    if i = j then 1 else if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then a else b

theorem almostPiMatrix_def (n : ℕ) (a b : ℝ) :
    almostPiMatrix n a b = Matrix.of fun (i j : Fin n) ↦
      if i = j then 1 else if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then a else b := by rfl

@[simp]
theorem almostPiMatrix_apply (n : ℕ) (a b : ℝ) (i j : Fin n) :
    almostPiMatrix n a b i j =
      if i = j then 1 else if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then a else b := by rfl

theorem almostPiMatrix_isUnitDiag (n : ℕ) (a b : ℝ) : IsUnitDiag (almostPiMatrix n a b) :=
  (isUnitDiag_def _).mpr fun i ↦ by simp

theorem almostPiMatrix_isHermitian (n : ℕ) (a b : ℝ) : (almostPiMatrix n a b).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, almostPiMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, or_comm]

/-- First basis matrix $V_1 = \mathrm{diag}(1, 0_{n-1})$ of $\mathcal{S}'$ (`sece.tex:61-63`). -/
def almostPiV1 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0

/-- Second basis matrix $V_2 = \begin{bmatrix} 0 & \mathbf{1}^\top \\ \mathbf{1} & 0 \end{bmatrix}$
of $\mathcal{S}'$ (`sece.tex:64-66`). -/
def almostPiV2 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦
    if ((i : ℕ) = 0 ∧ (j : ℕ) ≠ 0) ∨ ((i : ℕ) ≠ 0 ∧ (j : ℕ) = 0) then 1 else 0

/-- Third basis matrix $V_3 = \mathrm{diag}(0, I_{n-1})$ of $\mathcal{S}'$ (`sece.tex:67-69`). -/
def almostPiV3 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) ≠ 0 ∧ i = j then 1 else 0

/-- Fourth basis matrix $V_4 = \mathrm{diag}(0, \mathbf{1}_{n-1}\mathbf{1}_{n-1}^\top)$
of $\mathcal{S}'$ (`sece.tex:70-72`). -/
def almostPiV4 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 0 then 1 else 0

@[simp] theorem almostPiV1_apply (n : ℕ) (i j : Fin n) :
    almostPiV1 n i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0 := by rfl

@[simp] theorem almostPiV2_apply (n : ℕ) (i j : Fin n) :
    almostPiV2 n i j =
      if ((i : ℕ) = 0 ∧ (j : ℕ) ≠ 0) ∨ ((i : ℕ) ≠ 0 ∧ (j : ℕ) = 0) then 1 else 0 := by rfl

@[simp] theorem almostPiV3_apply (n : ℕ) (i j : Fin n) :
    almostPiV3 n i j = if (i : ℕ) ≠ 0 ∧ i = j then 1 else 0 := by rfl

@[simp] theorem almostPiV4_apply (n : ℕ) (i j : Fin n) :
    almostPiV4 n i j = if (i : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 0 then 1 else 0 := by rfl

/-- The four-dimensional invariant subspace
$\mathcal{S}' = \mathrm{span}\{V_1, V_2, V_3, V_4\}$ (`sece.tex:77`). -/
def almostPiSubspace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Submodule.span ℝ {almostPiV1 n, almostPiV2 n, almostPiV3 n, almostPiV4 n}

theorem almostPiSubspace_def (n : ℕ) :
    almostPiSubspace n =
      Submodule.span ℝ {almostPiV1 n, almostPiV2 n, almostPiV3 n, almostPiV4 n} := by rfl

/-- Linear-combination characterization of membership in `almostPiSubspace n`. -/
theorem mem_almostPiSubspace_iff_exists {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ almostPiSubspace n ↔
      ∃ c₁ c₂ c₃ c₄ : ℝ,
        X = c₁ • almostPiV1 n + c₂ • almostPiV2 n + c₃ • almostPiV3 n + c₄ • almostPiV4 n := by
  simp only [almostPiSubspace_def, Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c₁, _, ⟨c₂, _, ⟨c₃, _, ⟨c₄, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨c₁, c₂, c₃, c₄, by abel⟩
  · rintro ⟨c₁, c₂, c₃, c₄, rfl⟩
    exact ⟨c₁, c₂ • almostPiV2 n + (c₃ • almostPiV3 n + c₄ • almostPiV4 n),
      ⟨c₂, c₃ • almostPiV3 n + c₄ • almostPiV4 n,
        ⟨c₃, c₄ • almostPiV4 n, ⟨c₄, rfl⟩, rfl⟩, rfl⟩, by abel⟩

theorem almostPiMatrix_mem_almostPiSubspace (n : ℕ) (a b : ℝ) :
    almostPiMatrix n a b ∈ almostPiSubspace n := by
  rw [mem_almostPiSubspace_iff_exists]
  refine ⟨1, a, 1 - b, b, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, almostPiMatrix_apply,
    almostPiV1_apply, almostPiV2_apply, almostPiV3_apply, almostPiV4_apply]
  by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
  · have hij : i = j := Fin.ext (hi.trans hj.symm); simp [hj, hij]
  · have hij : i ≠ j := fun h ↦ hj (h ▸ hi); simp [hi, hj, hij]
  · have hij : i ≠ j := fun h ↦ hi (h ▸ hj); simp [hi, hj, hij]
  · by_cases hij : i = j <;> simp [hi, hj, hij]

private lemma perm_fix_zero_iff {n : ℕ} {q : Equiv.Perm (Fin n)}
    (hq : ∀ h : 0 < n, q ⟨0, h⟩ = ⟨0, h⟩) (i : Fin n) : (q i : ℕ) = 0 ↔ (i : ℕ) = 0 := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (Fin.pos i).ne'
  have h0 : q ⟨0, hpos⟩ = ⟨0, hpos⟩ := hq hpos
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [show i = ⟨0, hpos⟩ from Fin.ext h, h0]⟩
  have heq : q i = q ⟨0, hpos⟩ := by rw [h0]; exact Fin.ext h
  simpa using congr_arg Fin.val (q.injective heq)

private lemma perm_inv_fix_zero {n : ℕ} {q : Equiv.Perm (Fin n)}
    (hq : ∀ h : 0 < n, q ⟨0, h⟩ = ⟨0, h⟩) (h : 0 < n) : q⁻¹ ⟨0, h⟩ = ⟨0, h⟩ :=
  q.injective (by simp [hq h])

/-- Characterization of `almostPiSubspace n` as the subspace of symmetric matrices invariant under
conjugation by every permutation fixing index $0$. -/
theorem mem_almostPiSubspace_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ almostPiSubspace n ↔
      X.IsHermitian ∧
        ∀ q : Equiv.Perm (Fin n), (∀ h : 0 < n, q ⟨0, h⟩ = ⟨0, h⟩) →
          rpcdPermMatrix q * X * (rpcdPermMatrix q)ᵀ = X := by
  constructor
  · intro hX
    rcases mem_almostPiSubspace_iff_exists.mp hX with ⟨c₁, c₂, c₃, c₄, rfl⟩
    refine ⟨?_, fun q hq ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, almostPiV1_apply, almostPiV2_apply, almostPiV3_apply, almostPiV4_apply]
      by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> by_cases hij : i = j <;>
        simp [hi, hj, hij, eq_comm]
    · have hqi := perm_inv_fix_zero hq
      ext i j; rw [rpcdPermMatrix_mul_mul_transpose]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, almostPiV1_apply,
        almostPiV2_apply, almostPiV3_apply, almostPiV4_apply, ne_eq,
        perm_fix_zero_iff hqi, q⁻¹.injective.eq_iff]
  · rintro ⟨hsym, hinv⟩
    have hXT : ∀ i j : Fin n, X j i = X i j := fun i j ↦ by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hsym.eq i) j
    have hact : ∀ (q : Equiv.Perm (Fin n)), (∀ h : 0 < n, q ⟨0, h⟩ = ⟨0, h⟩) →
        ∀ i j : Fin n, X (q i) (q j) = X i j := fun q hq i j ↦ by
      simpa [rpcdPermMatrix_mul_mul_transpose] using
        congr_fun (congr_fun (hinv q⁻¹ (perm_inv_fix_zero hq)) i) j
    rw [mem_almostPiSubspace_iff_exists]
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨0, 0, 0, 0, by ext i; exact Fin.elim0 i⟩
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      let e0 : Fin n := ⟨0, hpos⟩
      by_cases hn1 : n = 1
      · subst hn1; exact ⟨X 0 0, 0, 0, 0, by ext i j; fin_cases i; fin_cases j; simp⟩
      · by_cases hn2 : n = 2
        · subst hn2
          refine ⟨X 0 0, X 0 1, X 1 1, 0, ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;> simp [hXT]
        · let e1 : Fin n := ⟨1, by omega⟩
          let e2 : Fin n := ⟨2, by omega⟩
          refine ⟨X e0 e0, X e0 e1, X e1 e1 - X e1 e2, X e1 e2, ?_⟩
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, almostPiV1_apply,
            almostPiV2_apply, almostPiV3_apply, almostPiV4_apply]
          have hswap_fix : ∀ k : Fin n, (k : ℕ) ≠ 0 →
              ∀ h : 0 < n, Equiv.swap e1 k ⟨0, h⟩ = ⟨0, h⟩ := fun k hk _ ↦
            Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ absurd (congr_arg Fin.val h) (by simp [e1]))
              (fun h ↦ hk (congr_arg Fin.val h).symm)
          by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
          · rw [show i = e0 from Fin.ext hi, show j = e0 from Fin.ext hj]; simp [e0]
          · rw [show i = e0 from Fin.ext hi]
            have hq := hact (Equiv.swap e1 j) (hswap_fix j hj) e0 e1
            rw [hswap_fix j hj hpos, Equiv.swap_apply_left] at hq
            simpa [hi, hj, e0] using hq
          · have hi0 : i ≠ e0 := fun h ↦ hi (congr_arg Fin.val h)
            rw [show j = e0 from Fin.ext hj, hXT]
            have hq := hact (Equiv.swap e1 i) (hswap_fix i hi) e0 e1
            rw [hswap_fix i hi hpos, Equiv.swap_apply_left] at hq
            simpa [hi, hj, e0, hi0] using hq
          · by_cases hij : i = j
            · subst hij
              have hq := hact (Equiv.swap e1 i) (hswap_fix i hi) e1 e1
              rw [Equiv.swap_apply_left] at hq
              simpa [hi] using hq
            · let q₁ : Equiv.Perm (Fin n) := Equiv.swap e1 i
              have hq₁_fix : ∀ h : 0 < n, q₁ ⟨0, h⟩ = ⟨0, h⟩ := hswap_fix i hi
              have hq₁_e2_ne0 : (q₁ e2 : ℕ) ≠ 0 := fun h0 ↦ by
                have h2 : (e2 : ℕ) = 0 := (perm_fix_zero_iff hq₁_fix e2).mp h0
                simp [e2] at h2
              have hq₁_e2_nei : q₁ e2 ≠ i := fun h ↦ by
                have : e2 = e1 := q₁.injective (h.trans (Equiv.swap_apply_left e1 i).symm)
                exact absurd (congr_arg Fin.val this) (by simp [e1, e2])
              let q : Equiv.Perm (Fin n) := Equiv.swap (q₁ e2) j * q₁
              have hq_fix : ∀ h : 0 < n, q ⟨0, h⟩ = ⟨0, h⟩ := fun h ↦ by
                simp only [q, Equiv.Perm.mul_apply, hq₁_fix h]
                exact Equiv.swap_apply_of_ne_of_ne
                  (fun heq ↦ hq₁_e2_ne0 (congr_arg Fin.val heq).symm)
                  (fun heq ↦ hj (congr_arg Fin.val heq).symm)
              have hq_e1 : q e1 = i := by
                simp only [q, Equiv.Perm.mul_apply, q₁, Equiv.swap_apply_left]
                exact Equiv.swap_apply_of_ne_of_ne hq₁_e2_nei.symm hij
              have hq_e2 : q e2 = j := by
                simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
              have hq_eq := hact q hq_fix e1 e2
              rw [hq_e1, hq_e2] at hq_eq
              simpa [hi, hj, hij] using hq_eq

/-- Conjugation equivariance of $\mathcal{M}_A^{\mathrm{RPCD}}$: if a permutation $q$ fixes $A$,
then conjugating $\mathcal{M}_A^{\mathrm{RPCD}}(X)$ by $P_q$ equals
$\mathcal{M}_A^{\mathrm{RPCD}}(P_q X P_q^\top)$. -/
theorem rpcdOp_perm_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (q : Equiv.Perm (Fin n))
    (hA : (rpcdPermMatrix q)ᵀ * A * rpcdPermMatrix q = A) (X : Matrix (Fin n) (Fin n) ℝ) :
    rpcdPermMatrix q * rpcdOp A X * (rpcdPermMatrix q)ᵀ =
      rpcdOp A (rpcdPermMatrix q * X * (rpcdPermMatrix q)ᵀ) := by
  set Q := rpcdPermMatrix q
  have hAq : Qᵀ * A = A * Qᵀ := by
    calc Qᵀ * A = (Qᵀ * A * Q) * Qᵀ := by
          simp only [Q, Matrix.mul_assoc, rpcdPermMatrix_mul_transpose, Matrix.mul_one]
      _ = A * Qᵀ := by rw [hA]
  have hgamma : ∀ p : Equiv.Perm (Fin n), gammaMatrix A (q * p) = gammaMatrix A p := fun p ↦ by
    rw [gammaMatrix_def, gammaMatrix_def, rpcdPermMatrix_mul, Matrix.transpose_mul]; congr 1
    calc (rpcdPermMatrix p)ᵀ * Qᵀ * A * (Q * rpcdPermMatrix p)
        = (rpcdPermMatrix p)ᵀ * (Qᵀ * A * Q) * rpcdPermMatrix p := by simp only [Matrix.mul_assoc]
      _ = (rpcdPermMatrix p)ᵀ * A * rpcdPermMatrix p := by rw [hA]
  have hepoch : ∀ p : Equiv.Perm (Fin n),
      rpcdEpochMatrix A (q * p) = Q * rpcdEpochMatrix A p * Qᵀ := fun p ↦ by
    rw [rpcdEpochMatrix_def, rpcdEpochMatrix_def, rpcdPermMatrix_mul, Matrix.transpose_mul,
      hgamma p, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, rpcdPermMatrix_mul_transpose]
    congr 1
    calc Q * rpcdPermMatrix p * (gammaMatrix A p)⁻¹ * ((rpcdPermMatrix p)ᵀ * Qᵀ) * A
        = Q * rpcdPermMatrix p * (gammaMatrix A p)⁻¹ * (rpcdPermMatrix p)ᵀ * (Qᵀ * A) := by
            simp only [Matrix.mul_assoc]
      _ = Q * rpcdPermMatrix p * (gammaMatrix A p)⁻¹ * (rpcdPermMatrix p)ᵀ * (A * Qᵀ) := by
            rw [hAq]
      _ = Q * (rpcdPermMatrix p * (gammaMatrix A p)⁻¹ * (rpcdPermMatrix p)ᵀ * A) * Qᵀ := by
            simp only [Matrix.mul_assoc]
  rw [rpcdOp_apply, rpcdOp_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  have hterm : ∀ p : Equiv.Perm (Fin n),
      Q * ((rpcdEpochMatrix A p)ᵀ * X * rpcdEpochMatrix A p) * Qᵀ =
        (rpcdEpochMatrix A (q * p))ᵀ * (Q * X * Qᵀ) * rpcdEpochMatrix A (q * p) := fun p ↦ by
    rw [hepoch p, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, rpcdPermMatrix_transpose_mul, Matrix.one_mul,
      ← Matrix.mul_assoc Qᵀ Q, rpcdPermMatrix_transpose_mul, Matrix.one_mul]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft q)
    (fun p ↦ (rpcdEpochMatrix A p)ᵀ * (Q * X * Qᵀ) * rpcdEpochMatrix A p)

/-- Lemma (`lem:almostpi`, `sec4.tex:105-133`, `sece.tex:75-126`): for the partially invariant
Hessian `almostPiMatrix n a b`, the RPCD operator $\mathcal{M}_A^{\mathrm{RPCD}}$ maps the
4-dimensional subspace $\mathcal{S}' = \mathrm{span}\{V_1, V_2, V_3, V_4\}$ into itself. -/
theorem rpcdOp_almostPi_closed (n : ℕ) (a b : ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ almostPiSubspace n) :
    rpcdOp (almostPiMatrix n a b) X ∈ almostPiSubspace n := by
  obtain ⟨hX_sym, hX_inv⟩ := mem_almostPiSubspace_iff.mp hX
  rw [mem_almostPiSubspace_iff]
  refine ⟨rpcdOp_isHermitian _ hX_sym, fun q hq ↦ ?_⟩
  have hA_inv : (rpcdPermMatrix q)ᵀ * almostPiMatrix n a b * rpcdPermMatrix q =
      almostPiMatrix n a b := by
    ext i j
    simp only [rpcdPermMatrix_transpose_mul_mul, almostPiMatrix_apply,
      q.injective.eq_iff, perm_fix_zero_iff hq]
  rw [rpcdOp_perm_conj q hA_inv X, hX_inv q hq]

/-! ### 3. Russo–Dye operator-norm bound (`sece.tex:181-210`, `eq:normupperbound2`) -/

private lemma inner_toEuclideanLin_conj {n : ℕ} (K Y : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (Kᵀ * Y * K).toEuclideanLin v⟫_ℝ =
      ⟪K.toEuclideanLin u, Y.toEuclideanLin (K.toEuclideanLin v)⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change ((Kᵀ * Y * K) *ᵥ WithLp.ofLp v) ⬝ᵥ WithLp.ofLp u =
    (Y *ᵥ (K *ᵥ WithLp.ofLp v)) ⬝ᵥ (K *ᵥ WithLp.ofLp u)
  rw [dotProduct_comm _ (WithLp.ofLp u), dotProduct_comm _ (K *ᵥ WithLp.ofLp u),
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Russo–Dye operator-norm bound for real Kraus maps
$\Phi(Z) = \sum_p w_p K_p^\top Z K_p$ with $w_p \ge 0$:
$\|\Phi(Y)\|_2 \le \|\Phi(I)\|_2 \|Y\|_2$. -/
theorem krausMap_l2_opNorm_le {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → ℝ) (hw : ∀ p, 0 ≤ w p) (K : ι → Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    ‖∑ p : ι, w p • ((K p)ᵀ * Y * K p)‖ ≤
      ‖∑ p : ι, w p • ((K p)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * K p)‖ * ‖Y‖ := by
  set M := ∑ p : ι, w p • ((K p)ᵀ * Y * K p)
  set P := ∑ p : ι, w p • ((K p)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * K p)
  set TM := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M
  set TP := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P
  set TY := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Y
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound TM (mul_nonneg (norm_nonneg P) (norm_nonneg Y))
    fun v ↦ ?_
  set u := TM v
  by_cases hu : u = 0
  · rw [hu, norm_zero]; positivity
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let Q : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ∑ p : ι, w p * ‖(K p).toEuclideanLin z‖ ^ 2
    have hQ_nn : ∀ z, 0 ≤ Q z := fun z ↦
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (sq_nonneg _)
    have hinner_M : ⟪u, TM v⟫_ℝ =
        ∑ p : ι, w p * ⟪(K p).toEuclideanLin u, Y.toEuclideanLin ((K p).toEuclideanLin v)⟫_ℝ := by
      have hlin : TM v = ∑ p : ι, w p • ((K p)ᵀ * Y * K p).toEuclideanLin v := by
        change M.toEuclideanLin v = _
        simp only [M, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [hlin, inner_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [real_inner_smul_right, inner_toEuclideanLin_conj]
    have hquad_P : ∀ z, Q z ≤ ‖P‖ * ‖z‖ ^ 2 := fun z ↦ by
      have hlin : TP z =
          ∑ p : ι, w p • ((K p)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * K p).toEuclideanLin z := by
        change P.toEuclideanLin z = _
        simp only [P, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      have hQP : Q z = ⟪z, TP z⟫_ℝ := by
        rw [hlin, inner_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin ((K p).toEuclideanLin z) =
            (K p).toEuclideanLin z := by
          apply WithLp.ofLp_injective 2
          change (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ _ = _; rw [Matrix.one_mulVec]; rfl
        rw [real_inner_smul_right, inner_toEuclideanLin_conj, hone, real_inner_self_eq_norm_sq]
      rw [hQP]
      have h1 : ⟪z, TP z⟫_ℝ ≤ ‖z‖ * ‖TP z‖ := real_inner_le_norm _ _
      have h2 : ‖TP z‖ ≤ ‖P‖ * ‖z‖ := by
        simpa [TP, Matrix.l2_opNorm_toEuclideanCLM] using TP.le_opNorm z
      nlinarith [norm_nonneg z]
    have hterm : ∀ p : ι,
        w p * ⟪(K p).toEuclideanLin u, Y.toEuclideanLin ((K p).toEuclideanLin v)⟫_ℝ ≤
          ‖Y‖ * ((Real.sqrt (w p) * ‖(K p).toEuclideanLin u‖) *
            (Real.sqrt (w p) * ‖(K p).toEuclideanLin v‖)) := fun p ↦ by
      have hcs := real_inner_le_norm ((K p).toEuclideanLin u)
        (Y.toEuclideanLin ((K p).toEuclideanLin v))
      have hY : ‖Y.toEuclideanLin ((K p).toEuclideanLin v)‖ ≤ ‖Y‖ * ‖(K p).toEuclideanLin v‖ := by
        change ‖TY ((K p).toEuclideanLin v)‖ ≤ ‖Y‖ * ‖(K p).toEuclideanLin v‖
        simpa [TY, Matrix.l2_opNorm_toEuclideanCLM] using TY.le_opNorm ((K p).toEuclideanLin v)
      have h1 : ⟪(K p).toEuclideanLin u, Y.toEuclideanLin ((K p).toEuclideanLin v)⟫_ℝ ≤
          ‖Y‖ * (‖(K p).toEuclideanLin u‖ * ‖(K p).toEuclideanLin v‖) := by
        nlinarith [norm_nonneg ((K p).toEuclideanLin u)]
      have hsqrt : Real.sqrt (w p) * Real.sqrt (w p) = w p := Real.mul_self_sqrt (hw p)
      calc w p * ⟪(K p).toEuclideanLin u, Y.toEuclideanLin ((K p).toEuclideanLin v)⟫_ℝ
          ≤ w p * (‖Y‖ * (‖(K p).toEuclideanLin u‖ * ‖(K p).toEuclideanLin v‖)) :=
            mul_le_mul_of_nonneg_left h1 (hw p)
        _ = ‖Y‖ * ((Real.sqrt (w p) * ‖(K p).toEuclideanLin u‖) *
              (Real.sqrt (w p) * ‖(K p).toEuclideanLin v‖)) := by
            linear_combination
              -(‖Y‖ * ‖(K p).toEuclideanLin u‖ * ‖(K p).toEuclideanLin v‖) * hsqrt
    have hcs_sum :
        ∑ p : ι, (Real.sqrt (w p) * ‖(K p).toEuclideanLin u‖) *
            (Real.sqrt (w p) * ‖(K p).toEuclideanLin v‖) ≤
          Real.sqrt (Q u) * Real.sqrt (Q v) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p ↦ Real.sqrt (w p) * ‖(K p).toEuclideanLin u‖)
        (fun p ↦ Real.sqrt (w p) * ‖(K p).toEuclideanLin v‖)
      have hsum_eq : ∀ z, ∑ p : ι, (Real.sqrt (w p) * ‖(K p).toEuclideanLin z‖) ^ 2 = Q z :=
        fun z ↦ Finset.sum_congr rfl fun p _ ↦ by rw [mul_pow, Real.sq_sqrt (hw p)]
      rw [hsum_eq u, hsum_eq v] at hsq
      rw [← Real.sqrt_mul (hQ_nn u)]
      exact Real.le_sqrt_of_sq_le hsq
    have hsqrt_le : ∀ z, Real.sqrt (Q z) ≤ Real.sqrt ‖P‖ * ‖z‖ := fun z ↦
      (Real.sqrt_le_sqrt (hquad_P z)).trans_eq
        (by rw [Real.sqrt_mul (norm_nonneg P), Real.sqrt_sq (norm_nonneg z)])
    have hprod_le : Real.sqrt (Q u) * Real.sqrt (Q v) ≤ ‖P‖ * ‖u‖ * ‖v‖ := by
      have h1 := mul_le_mul (hsqrt_le u) (hsqrt_le v) (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
      have hPsq : Real.sqrt ‖P‖ * Real.sqrt ‖P‖ = ‖P‖ := Real.mul_self_sqrt (norm_nonneg P)
      calc _ ≤ (Real.sqrt ‖P‖ * ‖u‖) * (Real.sqrt ‖P‖ * ‖v‖) := h1
        _ = ‖P‖ * ‖u‖ * ‖v‖ := by linear_combination (‖u‖ * ‖v‖) * hPsq
    have hnorm_sq : ‖u‖ ^ 2 ≤ ‖P‖ * ‖Y‖ * ‖v‖ * ‖u‖ := by
      calc ‖u‖ ^ 2 = ⟪u, TM v⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
        _ = ∑ p : ι, w p * ⟪(K p).toEuclideanLin u, Y.toEuclideanLin ((K p).toEuclideanLin v)⟫_ℝ :=
            hinner_M
        _ ≤ ∑ p : ι, ‖Y‖ * ((Real.sqrt (w p) * ‖(K p).toEuclideanLin u‖) *
              (Real.sqrt (w p) * ‖(K p).toEuclideanLin v‖)) :=
            Finset.sum_le_sum fun p _ ↦ hterm p
        _ = ‖Y‖ * ∑ p : ι, (Real.sqrt (w p) * ‖(K p).toEuclideanLin u‖) *
              (Real.sqrt (w p) * ‖(K p).toEuclideanLin v‖) := (Finset.mul_sum ..).symm
        _ ≤ ‖Y‖ * (‖P‖ * ‖u‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (hcs_sum.trans hprod_le) (norm_nonneg Y)
        _ = ‖P‖ * ‖Y‖ * ‖v‖ * ‖u‖ := by ring
    nlinarith

/-- Explicit Kraus-sum identity (`sece.tex:206-208`): for positive-definite $A$,
$A^{-1/2} \mathcal{M}_A^{\mathrm{RPCD}}(A) A^{-1/2}$ equals the average
$\frac{1}{n!} \sum_p (\widetilde{T}_{A, p}^{\mathrm{RPCD}})^\top
\widetilde{T}_{A, p}^{\mathrm{RPCD}}$. -/
theorem invSqrt_rpcdOp_self_invSqrt_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * rpcdOp A A * (CFC.sqrt A)⁻¹ =
      ((Nat.factorial n : ℝ))⁻¹ •
        ∑ p : Equiv.Perm (Fin n), (tildeRpcdEpoch A p)ᵀ * tildeRpcdEpoch A p := by
  have hsqrt : CFC.sqrt A * 1 * CFC.sqrt A = A := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  calc (CFC.sqrt A)⁻¹ * rpcdOp A A * (CFC.sqrt A)⁻¹
      = tildeRpcdOp A 1 := by rw [tildeRpcdOp_apply, hsqrt]
    _ = ((Nat.factorial n : ℝ))⁻¹ •
          ∑ p : Equiv.Perm (Fin n), (tildeRpcdEpoch A p)ᵀ * tildeRpcdEpoch A p := by
        rw [tildeRpcdOp_eq_sum hA 1]; simp only [Matrix.mul_one]

/-- Sun–Ye projection form (`sece.tex:209`): under unit diagonals,
$A^{-1/2} \mathcal{M}_A^{\mathrm{RPCD}}(A) A^{-1/2} =
\frac{1}{n!} \sum_p (Z_{p(n-1)} \cdots Z_{p(0)})^\top (Z_{p(n-1)} \cdots Z_{p(0)})$,
where $Z_i = I - v_i v_i^\top$ and $v_i$ is the $i$-th column of $A^{1/2}$. -/
theorem invSqrt_rpcdOp_self_invSqrt_eq_proj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hu : IsUnitDiag A) :
    (CFC.sqrt A)⁻¹ * rpcdOp A A * (CFC.sqrt A)⁻¹ =
      ((Nat.factorial n : ℝ))⁻¹ •
        ∑ p : Equiv.Perm (Fin n),
          (Fin.foldl n (fun acc ℓ ↦
              (1 - Matrix.vecMulVec (fun r ↦ CFC.sqrt A r (p ℓ))
                (fun r ↦ CFC.sqrt A r (p ℓ))) * acc) 1)ᵀ *
            (Fin.foldl n (fun acc ℓ ↦
              (1 - Matrix.vecMulVec (fun r ↦ CFC.sqrt A r (p ℓ))
                (fun r ↦ CFC.sqrt A r (p ℓ))) * acc) 1) := by
  rw [invSqrt_rpcdOp_self_invSqrt_eq hA]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ by rw [tildeRpcdEpoch_eq_foldl_proj hA hu p]

/-- Real eigenvalue specialization of the Russo–Dye bound (`eq:normupperbound2`, `sec4.tex:166`,
`sece.tex:181-201`): every real eigenvalue $\lambda$ of $\mathcal{M}_A^{\mathrm{RPCD}}$ satisfies
$|\lambda| \le \|A^{-1/2} \mathcal{M}_A^{\mathrm{RPCD}}(A) A^{-1/2}\|_2$. -/
theorem rpcdOp_eigenvalue_le_l2_opNorm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {lam : ℝ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ≠ 0) (heig : rpcdOp A X = lam • X) :
    |lam| ≤ ‖(CFC.sqrt A)⁻¹ * rpcdOp A A * (CFC.sqrt A)⁻¹‖ := by
  set Y := sqrtCongrEquiv hA X
  have hY_ne : Y ≠ 0 := fun h0 ↦ hX ((sqrtCongrEquiv hA).injective (h0.trans (map_zero _).symm))
  have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY_ne
  have htilde_eig : tildeRpcdOp A Y = lam • Y := by
    rw [tildeRpcdOp_eq_conj hA, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      heig, map_smul]
  have hbound : ‖tildeRpcdOp A Y‖ ≤
      ‖(CFC.sqrt A)⁻¹ * rpcdOp A A * (CFC.sqrt A)⁻¹‖ * ‖Y‖ := by
    have hsumY : tildeRpcdOp A Y =
        ∑ p : Equiv.Perm (Fin n),
          ((Nat.factorial n : ℝ))⁻¹ • ((tildeRpcdEpoch A p)ᵀ * Y * tildeRpcdEpoch A p) := by
      rw [tildeRpcdOp_eq_sum hA Y, Finset.smul_sum]
    have hsum1 : (CFC.sqrt A)⁻¹ * rpcdOp A A * (CFC.sqrt A)⁻¹ =
        ∑ p : Equiv.Perm (Fin n),
          ((Nat.factorial n : ℝ))⁻¹ •
            ((tildeRpcdEpoch A p)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * tildeRpcdEpoch A p) := by
      rw [invSqrt_rpcdOp_self_invSqrt_eq hA, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_one]
    rw [hsumY, hsum1]
    exact krausMap_l2_opNorm_le (fun _ ↦ ((Nat.factorial n : ℝ))⁻¹)
      (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (tildeRpcdEpoch A) Y
  rw [htilde_eig, norm_smul, Real.norm_eq_abs] at hbound
  exact le_of_mul_le_mul_right hbound hY_pos

/-- Kronecker matrix representation $\mathbb{E}[(T_A^{\mathrm{RPCD}})^\top \otimes
(T_A^{\mathrm{RPCD}})^\top]$ of $\mathcal{M}_A^{\mathrm{RPCD}}$ (`sec2.tex:184`, `sec4.tex:154`,
`sece.tex:171`). -/
noncomputable def rpcdKronMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  ((Nat.factorial n : ℝ))⁻¹ •
    ∑ p : Equiv.Perm (Fin n), (rpcdEpochMatrix A p)ᵀ ⊗ₖ (rpcdEpochMatrix A p)ᵀ

theorem rpcdKronMat_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    rpcdKronMat A = ((Nat.factorial n : ℝ))⁻¹ •
      ∑ p : Equiv.Perm (Fin n), (rpcdEpochMatrix A p)ᵀ ⊗ₖ (rpcdEpochMatrix A p)ᵀ := by rfl

private theorem rpcdKronMat_sim_tilde {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    let S := (CFC.sqrt A)⁻¹ ⊗ₖ (CFC.sqrt A)⁻¹
    let Sinv := CFC.sqrt A ⊗ₖ CFC.sqrt A
    S * Sinv = 1 ∧ Sinv * S = 1 ∧ S * rpcdKronMat A * Sinv = tildeRpcdKronMat A := by
  have hsqrt_tr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq
  have hinv_tr : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsqrt_tr]
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hsi : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have his : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 := Matrix.nonsing_inv_mul _ hunit
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, his, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, hsi, Matrix.one_kronecker_one]
  · refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    set X : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun r c ↦ (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ)) (c, r)
    have hX : Matrix.vec X = Pi.single j 1 := by ext ⟨c, r⟩; rfl
    rw [← hX, ← vec_tildeRpcdOp_eq hA X, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : (CFC.sqrt A ⊗ₖ CFC.sqrt A) *ᵥ Matrix.vec X =
        Matrix.vec ((sqrtCongrEquiv hA).symm X) := by
      have hk := Matrix.kronecker_mulVec_vec (CFC.sqrt A) X (CFC.sqrt A)
      rw [hsqrt_tr] at hk
      rw [hk, sqrtCongrEquiv_symm_apply]
    have h2 : ((CFC.sqrt A)⁻¹ ⊗ₖ (CFC.sqrt A)⁻¹) *ᵥ
          Matrix.vec (rpcdOp A ((sqrtCongrEquiv hA).symm X)) =
        Matrix.vec (tildeRpcdOp A X) := by
      have hk := Matrix.kronecker_mulVec_vec (CFC.sqrt A)⁻¹
        (rpcdOp A ((sqrtCongrEquiv hA).symm X)) (CFC.sqrt A)⁻¹
      rw [hinv_tr] at hk
      rw [hk, tildeRpcdOp_apply, sqrtCongrEquiv_symm_apply]
    rw [h1, rpcdKronMat_def, ← vec_rpcdOp_eq, h2]

private theorem complex_eigenvalue_isReal_of_real_isHermitian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.IsHermitian) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (K.map Complex.ofReal)) :
    μ.im = 0 ∧ ∃ w : ι → ℝ, w ≠ 0 ∧ K *ᵥ w = μ.re • w := by
  let Kℂ : Matrix ι ι ℂ := K.map Complex.ofReal
  have hdet0 : (μ • (1 : Matrix ι ι ℂ) - Kℂ).det = 0 := by
    rw [spectrum.mem_iff] at hμ
    have halg : algebraMap ℂ (Matrix ι ι ℂ) μ = μ • (1 : Matrix ι ι ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.algebraMap_eq_diagonal, hij]
    rw [halg, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
    exact hμ
  obtain ⟨z, hz0, hzeq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hKz : Kℂ *ᵥ z = μ • z := by
    have hsub : (μ • (1 : Matrix ι ι ℂ)) *ᵥ z - Kℂ *ᵥ z = 0 := by
      simpa [Matrix.sub_mulVec] using hzeq
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  have hKtr : Kᵀ = K := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hK
  have hKℂH : Kℂᴴ = Kℂ := by
    ext i j
    simp only [Kℂ, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun hKtr i) j)
  have hzz_ne : dotProduct (star z) z ≠ 0 := by
    have hre_pos : 0 < (dotProduct (star z) z).re := by
      obtain ⟨i₀, hi₀⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz0
      have hterm : ∀ i, 0 ≤ (star (z i) * z i).re := fun i ↦ by
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          neg_mul, sub_neg_eq_add]
        exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      have hpos₀ : 0 < (star (z i₀) * z i₀).re := by
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          neg_mul, sub_neg_eq_add]
        by_contra hle
        push Not at hle
        have hre0 : (z i₀).re = 0 := by
          nlinarith [mul_self_nonneg (z i₀).re, mul_self_nonneg (z i₀).im]
        have him0 : (z i₀).im = 0 := by
          nlinarith [mul_self_nonneg (z i₀).re, mul_self_nonneg (z i₀).im]
        exact hi₀ (Complex.ext hre0 him0)
      rw [dotProduct, Complex.re_sum]
      exact Finset.sum_pos' (fun i _ ↦ hterm i) ⟨i₀, Finset.mem_univ i₀, hpos₀⟩
    intro h0
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have h1 : dotProduct (star z) (Kℂ *ᵥ z) = μ * dotProduct (star z) z := by
    rw [hKz, dotProduct_smul, smul_eq_mul]
  have h2 : dotProduct (star z) (Kℂ *ᵥ z) = star μ * dotProduct (star z) z := by
    have hconj : star (Kℂ *ᵥ z) = star z ᵥ* Kℂᴴ := by
      rw [Matrix.star_mulVec]
    calc dotProduct (star z) (Kℂ *ᵥ z)
        = dotProduct (star z ᵥ* Kℂ) z := Matrix.dotProduct_mulVec (star z) Kℂ z
      _ = dotProduct (star z ᵥ* Kℂᴴ) z := by rw [hKℂH]
      _ = dotProduct (star (Kℂ *ᵥ z)) z := by rw [hconj]
      _ = dotProduct (star (μ • z)) z := by rw [hKz]
      _ = star μ * dotProduct (star z) z := by rw [star_smul, smul_dotProduct, smul_eq_mul]
  have hμstar : μ = star μ := mul_right_cancel₀ hzz_ne (h1.symm.trans h2)
  have him : μ.im = 0 := by
    have := congrArg Complex.im hμstar
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hre_eig : K *ᵥ (fun i ↦ (z i).re) = μ.re • (fun i ↦ (z i).re) := by
    ext i
    have hi := congrArg Complex.re (congrFun hKz i)
    simpa [Kℂ, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, him] using hi
  have him_eig : K *ᵥ (fun i ↦ (z i).im) = μ.re • (fun i ↦ (z i).im) := by
    ext i
    have hi := congrArg Complex.im (congrFun hKz i)
    simpa [Kℂ, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im, him] using hi
  by_cases hre0 : (fun i ↦ (z i).re) = 0
  · refine ⟨him, fun i ↦ (z i).im, ?_, him_eig⟩
    intro him0
    apply hz0
    funext i
    exact Complex.ext (congrFun hre0 i) (congrFun him0 i)
  · exact ⟨him, fun i ↦ (z i).re, hre0, hre_eig⟩

/-- Russo–Dye spectral-radius upper bound (`eq:normupperbound2`, `sec4.tex:166`,
`sece.tex:181-201`): for every positive-definite Hessian $A$, the complex spectral radius of
$\mathcal{M}_A^{\mathrm{RPCD}}$ (represented by its Kronecker matrix
$\mathbb{E}[(T_A^{\mathrm{RPCD}})^\top \otimes (T_A^{\mathrm{RPCD}})^\top]$) satisfies
$\rho(\mathcal{M}_A^{\mathrm{RPCD}}) \le
\|A^{-1/2} \mathcal{M}_A^{\mathrm{RPCD}}(A) A^{-1/2}\|_2$. -/
theorem rpcdKronMat_spectralRadius_le_l2_opNorm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    spectralRadius ℂ ((rpcdKronMat A).map Complex.ofReal) ≤
      ENNReal.ofReal ‖(CFC.sqrt A)⁻¹ * rpcdOp A A * (CFC.sqrt A)⁻¹‖ := by
  obtain ⟨hSSi, hSiS, hsim⟩ := rpcdKronMat_sim_tilde hA
  have hmap_mul : ∀ M N : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ,
      M.map Complex.ofReal * N.map Complex.ofReal = (M * N).map Complex.ofReal := fun M N ↦ by
    ext i j; simp [Matrix.mul_apply]
  have hmap_one : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)).map Complex.ofReal = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  set Sℂ := ((CFC.sqrt A)⁻¹ ⊗ₖ (CFC.sqrt A)⁻¹).map Complex.ofReal
  set Sinvℂ := (CFC.sqrt A ⊗ₖ CFC.sqrt A).map Complex.ofReal
  have hS_mul : Sℂ * Sinvℂ = 1 := by rw [hmap_mul, hSSi, hmap_one]
  have hSi_mul : Sinvℂ * Sℂ = 1 := by rw [hmap_mul, hSiS, hmap_one]
  have hsimℂ : Sℂ * (rpcdKronMat A).map Complex.ofReal * Sinvℂ =
      (tildeRpcdKronMat A).map Complex.ofReal := by
    rw [hmap_mul, hmap_mul, hsim]
  have hspec_eq : spectrum ℂ ((rpcdKronMat A).map Complex.ofReal) =
      spectrum ℂ ((tildeRpcdKronMat A).map Complex.ofReal) := by
    ext μ
    simp only [spectrum.mem_iff]
    have hconj : algebraMap ℂ _ μ - (tildeRpcdKronMat A).map Complex.ofReal =
        Sℂ * (algebraMap ℂ _ μ - (rpcdKronMat A).map Complex.ofReal) * Sinvℂ := by
      rw [← hsimℂ, Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS_mul]
    have hS_unit : IsUnit Sℂ := ⟨⟨Sℂ, Sinvℂ, hS_mul, hSi_mul⟩, rfl⟩
    have hSi_unit : IsUnit Sinvℂ := ⟨⟨Sinvℂ, Sℂ, hSi_mul, hS_mul⟩, rfl⟩
    rw [hconj]
    exact not_iff_not.mpr ⟨fun h ↦ (hS_unit.mul h).mul hSi_unit, fun h ↦ by
      have h' := (hSi_unit.mul h).mul hS_unit
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hSi_mul, Matrix.mul_one, ← Matrix.mul_assoc,
        hSi_mul, Matrix.one_mul] at h'
      exact h'⟩
  rw [spectralRadius_eq_of_unital, hspec_eq]
  refine iSup₂_le fun μ hμ ↦ ?_
  obtain ⟨him, w, hw0, hKw⟩ :=
    complex_eigenvalue_isReal_of_real_isHermitian (tildeRpcdKronMat_isHermitian hA) hμ
  set Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ w (j, i)
  have hYvec : Matrix.vec Y = w := by ext ⟨j, i⟩; rfl
  have hY0 : Y ≠ 0 := fun h0 ↦ hw0 (by rw [← hYvec, h0]; rfl)
  have hYeig : tildeRpcdOp A Y = μ.re • Y := by
    have hvec : Matrix.vec (tildeRpcdOp A Y) = Matrix.vec (μ.re • Y) := by
      rw [vec_tildeRpcdOp_eq hA Y, hYvec, hKw, Matrix.vec_smul, hYvec]
    ext i j
    exact congrFun hvec (j, i)
  set X := (sqrtCongrEquiv hA).symm Y
  have hX0 : X ≠ 0 := fun h0 ↦ hY0 (by simpa [X] using congrArg (sqrtCongrEquiv hA) h0)
  have hXeig : rpcdOp A X = μ.re • X := by
    have h1 := congrArg (sqrtCongrEquiv hA).symm hYeig
    rw [tildeRpcdOp_eq_conj hA, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      map_smul] at h1
    exact h1
  have hle := rpcdOp_eigenvalue_le_l2_opNorm hA hX0 hXeig
  have hnorm_eq : ‖μ‖ = |μ.re| := by
    have hμeq : μ = (μ.re : ℂ) := Complex.ext rfl (by simpa using him)
    calc ‖μ‖ = ‖(μ.re : ℂ)‖ := congrArg norm hμeq
      _ = |μ.re| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [ENNReal.ofReal, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
    Real.coe_toNNReal _ (norm_nonneg _), coe_nnNorm, hnorm_eq]
  exact hle

/-- Real-valued spectral-radius form of the Russo–Dye bound (`eq:normupperbound2`, `sec4.tex:166`,
`sece.tex:181-201`): for every positive-definite Hessian $A$,
$\rho(\mathbb{E}[(T_A^{\mathrm{RPCD}})^\top \otimes (T_A^{\mathrm{RPCD}})^\top]) \le
\|A^{-1/2} \mathcal{M}_A^{\mathrm{RPCD}}(A) A^{-1/2}\|_2$. -/
theorem rpcdKronMat_perronRoot_le_l2_opNorm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    (rpcdKronMat A).perronRoot ≤ ‖(CFC.sqrt A)⁻¹ * rpcdOp A A * (CFC.sqrt A)⁻¹‖ := by
  rw [Matrix.perronRoot_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (rpcdKronMat_spectralRadius_le_l2_opNorm hA)).trans_eq (ENNReal.toReal_ofReal (norm_nonneg _))

/-! ### 4. Perron–Frobenius theorem and eigenvector ratio (`lem:perronfrob`, `secg.tex:30-46`) -/

/-- Perron–Frobenius theorem for entrywise strictly positive real square matrices
(`lem:perronfrob`, `secg.tex:30-33`): every entrywise strictly positive real square matrix has a
strictly positive spectral radius $r$ and a strictly positive eigenvector $v$ for $r$, unique up
to positive scalar multiplication. -/
theorem perron_frobenius_positive {m : ℕ} [NeZero m] {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, 0 < M i j) :
    ∃ r : ℝ, 0 < r ∧
      spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal r ∧
      ∃ v : Fin m → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = r • v ∧
        (∀ w : Fin m → ℝ, (∀ i, 0 < w i) → M *ᵥ w = r • w → ∃ c : ℝ, 0 < c ∧ w = c • v) := by
  obtain ⟨r, hr, v, hv, hMv⟩ := Matrix.exists_mulVec_eq_smul_of_pos hM
  refine ⟨r, hr, Matrix.spectralRadius_eq_of_mulVec_eq_smul (fun i j ↦ (hM i j).le) hv hMv,
    v, hv, hMv, fun w hw hMw ↦ ?_⟩
  have hw0 : w ≠ 0 := fun h0 ↦ (hw ⟨0, NeZero.pos m⟩).ne' (congr_fun h0 ⟨0, NeZero.pos m⟩)
  exact Matrix.exists_pos_eq_smul_of_mulVec_eq_smul hM hv hMv (fun i ↦ (hw i).le) hw0 hMw

/-- Exact characteristic polynomial evaluation (`secg.tex:44`):
$p((1 - \frac{1}{n}) \sigma^2) = \frac{2(n - 1) \sigma^2 (\sigma - 1)}{n^2}$. -/
theorem rcdMat2x2_charpoly_eval_scaled {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    (rcdMat2x2 n σ).charpoly.eval ((1 - 1 / (n : ℝ)) * σ ^ 2) =
      2 * ((n : ℝ) - 1) * σ ^ 2 * (σ - 1) / (n : ℝ) ^ 2 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Matrix.charpoly_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [rcdMat2x2_trace hn, rcdMat2x2_det hn]; field_simp [hnr]; ring

/-- Entrywise strict positivity of `rcdMat2x2 n σ` and `rcdMat2x2Printed n σ` for
$n \ge 3$ and $\sigma \in (0, 1)$ (`secg.tex:29`). -/
theorem rcdMat2x2_pos {n : ℕ} (hn : 3 ≤ n) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    (∀ i j : Fin 2, 0 < rcdMat2x2 n σ i j) ∧
      (∀ i j : Fin 2, 0 < rcdMat2x2Printed n σ i j) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hpos : ∀ i j : Fin 2, 0 < rcdMat2x2 n σ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, rcdMat2x2_def, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;> positivity
  exact ⟨hpos, fun i j ↦ by rw [rcdMat2x2Printed_def, Matrix.transpose_apply]; exact hpos j i⟩

/-- Perron eigenvector component inequality (`secg.tex:36-46`): for $n \ge 3$ and
$\sigma \in (0, 1)$, any strictly positive eigenvector $v = [v_0, v_1]^\top$ of either
`rcdMat2x2 n σ` or `rcdMat2x2Printed n σ` satisfies $v_1 \le v_0$, and for
`rcdMat2x2Printed n σ` obeys the ratio formula
$v_0 / v_1 = (n r - \sigma^2 (n - 2)) / \sigma^2$. -/
theorem rcdMat2x2_perron_vec_ratio {n : ℕ} (hn : 3 ≤ n) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    (∀ (r : ℝ) (v : Fin 2 → ℝ), (∀ i, 0 < v i) → rcdMat2x2 n σ *ᵥ v = r • v → v 1 ≤ v 0) ∧
    (∀ (r : ℝ) (v : Fin 2 → ℝ), (∀ i, 0 < v i) → rcdMat2x2Printed n σ *ᵥ v = r • v →
      v 0 / v 1 = ((n : ℝ) * r - σ ^ 2 * ((n : ℝ) - 2)) / σ ^ 2 ∧ v 1 ≤ v 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hM00 : rcdMat2x2 n σ 0 0 = (n : ℝ)⁻¹ * ((n : ℝ) - 1 + (1 - σ) ^ 2) := by
    rw [rcdMat2x2_def]; rfl
  have hM01 : rcdMat2x2 n σ 0 1 = (n : ℝ)⁻¹ * σ ^ 2 := by rw [rcdMat2x2_def]; rfl
  have hM10 : rcdMat2x2 n σ 1 0 = (n : ℝ)⁻¹ * ((1 - σ) ^ 2 * ((n : ℝ) - 2)) := by
    rw [rcdMat2x2_def]; rfl
  have hM11 : rcdMat2x2 n σ 1 1 = (n : ℝ)⁻¹ * (σ ^ 2 * ((n : ℝ) - 2)) := by
    rw [rcdMat2x2_def]; rfl
  constructor
  · intro r v hv hMv
    have hrow0 := congr_fun hMv 0; have hrow1 := congr_fun hMv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      hM00, hM01, hM10, hM11] at hrow0 hrow1
    have hnr_gt : (n : ℝ) - 1 + (1 - σ) ^ 2 < (n : ℝ) * r := by
      have h1 : ((n : ℝ) - 1 + (1 - σ) ^ 2) * v 0 + σ ^ 2 * v 1 = (n : ℝ) * r * v 0 := by
        have := congr_arg (fun t ↦ (n : ℝ) * t) hrow0; field_simp [hn_pos.ne'] at this; linarith
      nlinarith [mul_pos (sq_pos_of_pos hσ0) (hv 1), hv 0]
    have hrow1' : (1 - σ) ^ 2 * ((n : ℝ) - 2) * v 0 =
        ((n : ℝ) * r - σ ^ 2 * ((n : ℝ) - 2)) * v 1 := by
      have := congr_arg (fun t ↦ (n : ℝ) * t) hrow1; field_simp [hn_pos.ne'] at this; linarith
    have hsum_lt : σ ^ 2 + (1 - σ) ^ 2 < 1 := by nlinarith [mul_pos hσ0 h1σ]
    have hcoeff_lt : (1 - σ) ^ 2 * ((n : ℝ) - 2) < (n : ℝ) * r - σ ^ 2 * ((n : ℝ) - 2) := by
      nlinarith [mul_lt_mul_of_pos_right hsum_lt hn2, sq_nonneg (1 - σ)]
    have hcpos : 0 < (1 - σ) ^ 2 * ((n : ℝ) - 2) := by positivity
    nlinarith [hv 1]
  · intro r v hv hMv
    have hrow0 := congr_fun hMv 0; have hrow1 := congr_fun hMv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      rcdMat2x2Printed_def, Matrix.transpose_apply, hM00, hM01, hM10, hM11] at hrow0 hrow1
    have hrow1' : σ ^ 2 * v 0 = ((n : ℝ) * r - σ ^ 2 * ((n : ℝ) - 2)) * v 1 := by
      have := congr_arg (fun t ↦ (n : ℝ) * t) hrow1; field_simp [hn_pos.ne'] at this; linarith
    have hratio : v 0 / v 1 = ((n : ℝ) * r - σ ^ 2 * ((n : ℝ) - 2)) / σ ^ 2 := by
      rw [div_eq_div_iff (hv 1).ne' (sq_pos_of_pos hσ0).ne']; linarith
    have hnr_gt : (n : ℝ) - 1 + (1 - σ) ^ 2 < (n : ℝ) * r := by
      have h1 : ((n : ℝ) - 1 + (1 - σ) ^ 2) * v 0 + (1 - σ) ^ 2 * ((n : ℝ) - 2) * v 1 =
          (n : ℝ) * r * v 0 := by
        have := congr_arg (fun t ↦ (n : ℝ) * t) hrow0; field_simp [hn_pos.ne'] at this; linarith
      nlinarith [mul_pos (mul_pos (sq_pos_of_pos h1σ) hn2) (hv 1), hv 0]
    have hsig_le : ((n : ℝ) - 1) * σ ^ 2 < (n : ℝ) * r := by
      have : σ ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg (1 - σ)]
    exact ⟨hratio, by nlinarith [sq_pos_of_pos hσ0, hv 1]⟩

/-! ### 5. Non-asymptotic comparison and erratum repair (`secg.tex:1-115`) -/

/-- Counterexample to the uniform prefactor $1/2$ claimed in `secg.tex:66` for all
$A \in \mathcal{A}_\sigma$ and all $x_0 \neq 0$: on `A = blockPiMatrix 3 2 (1 / 2)`
and `x₀ = ![0, 0, 1]` at $T = 6$, we have
$\mathbb{E}[\|x_6^{\mathrm{RCD}}\|^2] / \|x_0\|^2 = (2/3)^6 < \frac{1}{2} (3/4)^6$. -/
theorem nonasymptotic_rcd_uniform_half_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := blockPiMatrix 3 2 (1 / 2)
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, (1 : ℝ)]
    A ∈ hessianClass 3 (1 / 2) ∧ A.PosDef ∧ IsUnitDiag A ∧ sigmaParam A = 1 / 2 ∧
      x₀ ≠ 0 ∧ ‖x₀‖ ^ 2 = 1 ∧
      rcdExpNormSq A x₀ 6 / ‖x₀‖ ^ 2 = (2 / 3 : ℝ) ^ 6 ∧
      rcdExpNormSq A x₀ 6 / ‖x₀‖ ^ 2 <
        (1 / 2 : ℝ) * (1 - 1 / 3 + (1 - 1 / 2) ^ 2 / 3) ^ 6 := by
  intro A x₀
  have hA_mem : A ∈ hessianClass 3 (1 / 2) :=
    hessianClassPI_subset_hessianClass 3 (1 / 2)
      (mem_hessianClassPI_iff.mpr ⟨2, le_rfl, by omega, rfl⟩)
  have hnorm : ‖x₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [x₀]
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h2 := congr_arg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) h; simp [x₀] at h2
  have hexp : rcdExpNormSq A x₀ 6 = (2 / 3 : ℝ) ^ 6 := by
    rw [rcdExpNormSq_eq_dotProduct, rcdOp_pow_one_blockPiMatrix (by omega) (by omega)]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, x₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, zero_mul, zero_add, blockSpanMat_apply]
    norm_num
  refine ⟨hA_mem, posDef_of_mem_hessianClass (by norm_num) (by norm_num) hA_mem,
    isUnitDiag_of_mem_hessianClass hA_mem,
    sigmaParam_of_mem_hessianClass (by norm_num) (by norm_num) hA_mem,
    hx₀, hnorm, by rw [hexp, hnorm, div_one], by rw [hexp, hnorm, div_one]; norm_num⟩

private lemma diag_signVec_norm_sq {n : ℕ} {v : Fin n → ℝ} (hv : IsSignVec v)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ‖(Matrix.diagonal v).toEuclideanLin x₀‖ ^ 2 = ‖x₀‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ((Matrix.diagonal v).toEuclideanLin x₀) i = v i * x₀ i := by
    change (Matrix.diagonal v *ᵥ WithLp.ofLp x₀) i = _; simp [Matrix.mulVec_diagonal]
  rw [hi, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow,
    show v i ^ 2 = 1 by rw [sq, hv.sq_eq_one], one_mul]

/-- Repaired non-asymptotic RCD lower bound for full permutation-invariant Hessians ($k = n$,
with arbitrary sign flips): holds uniformly for every $x_0 \neq 0$ with prefactor $1$. -/
theorem nonasymptotic_rcd_lower_bound_full {n : ℕ} (hn : 2 ≤ n) (σ : ℝ)
    {v : Fin n → ℝ} (hv : IsSignVec v) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) (T : ℕ) :
    (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ^ T ≤
      rcdExpNormSq (piMatrix n σ ⊙ signFlipMat v) x₀ T / ‖x₀‖ ^ 2 := by
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  rw [le_div_iff₀ hnorm_pos, rcdExpNormSq_hadamard_signFlip _ hv, ← diag_signVec_norm_sq hv x₀]
  exact rcdExpNormSq_piMatrix_ge hn σ _ T

/-- Repaired non-asymptotic RCD lower bound for block-diagonal Hessians ($2 \le k \le n$, with
arbitrary sign flips): holds for every $x_0 \neq 0$ with explicit prefactor
$(\sum_{i < k} x_{0, i}^2) / \|x_0\|^2$. -/
theorem nonasymptotic_rcd_lower_bound_block {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (σ : ℝ)
    {v : Fin n → ℝ} (hv : IsSignVec v) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) (T : ℕ) :
    ((∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2) / ‖x₀‖ ^ 2) *
        (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ^ T ≤
      rcdExpNormSq (blockPiMatrix n k σ ⊙ signFlipMat v) x₀ T / ‖x₀‖ ^ 2 := by
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  set x' : EuclideanSpace ℝ (Fin n) := (Matrix.diagonal v).toEuclideanLin x₀
  have htop_eq : ∀ i : Fin k, (x' ⟨i.val, by omega⟩) ^ 2 = (x₀ ⟨i.val, by omega⟩) ^ 2 := fun i ↦ by
    have hi : x' ⟨i.val, by omega⟩ = v ⟨i.val, by omega⟩ * x₀ ⟨i.val, by omega⟩ := by
      change (Matrix.diagonal v *ᵥ WithLp.ofLp x₀) ⟨i.val, by omega⟩ = _
      simp [Matrix.mulVec_diagonal]
    rw [hi, mul_pow, show v ⟨i.val, by omega⟩ ^ 2 = 1 by rw [sq, hv.sq_eq_one], one_mul]
  have h1m_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast (by omega : 0 < n))]
    exact_mod_cast (by omega : 1 ≤ n)
  have htail_nn : 0 ≤ (1 - 1 / (n : ℝ)) ^ T *
      ∑ i : Fin n, if k ≤ i.val then (x' i) ^ 2 else 0 :=
    mul_nonneg (pow_nonneg h1m_nn T)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
  have hge := rcdExpNormSq_blockPiMatrix_ge hk2 hkn σ x' T
  simp_rw [htop_eq] at hge
  rw [rcdExpNormSq_hadamard_signFlip _ hv]
  calc ((∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2) / ‖x₀‖ ^ 2) *
          (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ^ T
      = ((1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ^ T *
          ∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2) / ‖x₀‖ ^ 2 := by ring
    _ ≤ rcdExpNormSq (blockPiMatrix n k σ) x' T / ‖x₀‖ ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) hnorm_pos.le

/-- For $1 \le k \le n$, Lebesgue-almost every initial point $x_0 \in \mathbb{R}^n$ is nonzero
and has a strictly positive first-block energy prefactor
$(\sum_{i < k} x_{0, i}^2) / \|x_0\|^2$. -/
theorem nonasymptotic_rcd_block_prefactor_pos_ae {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∀ᵐ x₀ : EuclideanSpace ℝ (Fin n) ∂MeasureTheory.volume,
      x₀ ≠ 0 ∧ 0 < (∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2) / ‖x₀‖ ^ 2 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {x | ∀ i : Fin k, x ⟨i.val, by omega⟩ = 0}
      add_mem' := fun {x y} hx hy i ↦ by
        change x ⟨i.val, by omega⟩ + y ⟨i.val, by omega⟩ = 0; rw [hx i, hy i, add_zero]
      zero_mem' := fun _ ↦ rfl
      smul_mem' := fun c x hx i ↦ by
        change c * x ⟨i.val, by omega⟩ = 0; rw [hx i, mul_zero] }
  have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
    let e0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ))
    have h0 := (htop.symm ▸ Submodule.mem_top : e0 ∈ S) ⟨0, by omega⟩; simp [e0] at h0
  have hae : ∀ᵐ x₀ : EuclideanSpace ℝ (Fin n) ∂MeasureTheory.volume,
      ∃ i : Fin k, x₀ ⟨i.val, by omega⟩ ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    convert MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume S hS_ne_top using 2
    ext x
    change (¬ ∃ i : Fin k, x ⟨i.val, by omega⟩ ≠ 0) ↔ ∀ i : Fin k, x ⟨i.val, by omega⟩ = 0
    push Not; rfl
  filter_upwards [hae] with x₀ ⟨i₀, hi₀⟩
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ hi₀ (by rw [h0]; rfl)
  exact ⟨hx₀, div_pos
    (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩)
    (sq_pos_of_pos (norm_pos_iff.mpr hx₀))⟩

private lemma mat2x2_pow_mulVec_le_rowSum {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ r c : Fin 2, 0 ≤ M r c) (K : ℕ) :
    let R := max (M 0 0 + M 0 1) (M 1 0 + M 1 1)
    0 ≤ (M ^ K *ᵥ ![1, 0]) 0 ∧ 0 ≤ (M ^ K *ᵥ ![1, 0]) 1 ∧
      (M ^ K *ᵥ ![1, 0]) 0 ≤ R ^ K ∧ (M ^ K *ᵥ ![1, 0]) 1 ≤ R ^ K := by
  intro R
  have hR_nn : 0 ≤ R := le_trans (add_nonneg (hM 0 0) (hM 0 1)) (le_max_left _ _)
  induction K with
  | zero => simp [Matrix.one_mulVec]
  | succ K ih =>
    obtain ⟨h0, h1, h0R, h1R⟩ := ih
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ']
    set v := M ^ K *ᵥ ![1, 0]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ⟨add_nonneg (mul_nonneg (hM 0 0) h0) (mul_nonneg (hM 0 1) h1),
      add_nonneg (mul_nonneg (hM 1 0) h0) (mul_nonneg (hM 1 1) h1),
      by nlinarith [hM 0 0, hM 0 1, le_max_left (M 0 0 + M 0 1) (M 1 0 + M 1 1),
        pow_nonneg hR_nn K],
      by nlinarith [hM 1 0, hM 1 1, le_max_right (M 0 0 + M 0 1) (M 1 0 + M 1 1),
        pow_nonneg hR_nn K]⟩

/-- Repaired non-asymptotic RPCD upper bound (`secg.tex:72-92`): for every $2 \le k \le n$,
$\sigma \in (0, 1]$, sign vector $v$, nonzero $x_0 \in \mathbb{R}^n$, and $K \in \mathbb{N}$,
letting $R = \|M_{A_k}^{\mathrm{RPCD}}\|_\infty$,
$\mathbb{E}[\|x_K^{\mathrm{RPCD}}\|^2] / \|x_0\|^2 \le (1 + k) R^K \le \sqrt{2(n^2 + 1)} R^K$. -/
theorem nonasymptotic_rpcd_upper_bound_rowSums {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {v : Fin n → ℝ} (hv : IsSignVec v)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) (K : ℕ) :
    let R := max (rpcdMat2x2 k σ 0 0 + rpcdMat2x2 k σ 0 1)
                 (rpcdMat2x2 k σ 1 0 + rpcdMat2x2 k σ 1 1)
    rpcdExpNormSq (blockPiMatrix n k σ ⊙ signFlipMat v) x₀ K / ‖x₀‖ ^ 2 ≤
        ((1 : ℝ) + (k : ℝ)) * R ^ K ∧
      rpcdExpNormSq (blockPiMatrix n k σ ⊙ signFlipMat v) x₀ K / ‖x₀‖ ^ 2 ≤
        Real.sqrt (2 * ((n : ℝ) ^ 2 + 1)) * R ^ K := by
  intro R
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hMnn := rpcdMat2x2_nonneg hk2 hσ0 hσ1
  have hR_nn : 0 ≤ R := le_trans (add_nonneg (hMnn 0 0) (hMnn 0 1)) (le_max_left _ _)
  have hconst_le : (1 : ℝ) + (k : ℝ) ≤ Real.sqrt (2 * ((n : ℝ) ^ 2 + 1)) := by
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + (k : ℝ))]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((n : ℝ) - 1)])
  suffices hmain : rpcdExpNormSq (blockPiMatrix n k σ ⊙ signFlipMat v) x₀ K / ‖x₀‖ ^ 2 ≤
      ((1 : ℝ) + (k : ℝ)) * R ^ K by
    exact ⟨hmain, hmain.trans (mul_le_mul_of_nonneg_right hconst_le (pow_nonneg hR_nn K))⟩
  by_cases hK : K = 0
  · subst hK; rw [rpcdExpNormSq_zero, div_self hnorm_pos.ne', pow_zero, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
    let x' : EuclideanSpace ℝ (Fin n) := (Matrix.diagonal v).toEuclideanLin x₀
    let y : Fin k → ℝ := fun i ↦ x' (Fin.castLE hkn i)
    have hsum_y_le : ∑ i : Fin k, y i ^ 2 ≤ ‖x₀‖ ^ 2 := by
      rw [← diag_signVec_norm_sq hv x₀, EuclideanSpace.norm_sq_eq]
      have hsub : ∑ i : Fin k, y i ^ 2 = ∑ i : Fin n, if i.val < k then (x' i) ^ 2 else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ ↦ Fin.castLE hkn i)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.castLE_injective hkn h)
          (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsub]
      refine Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    have hcs_y : (∑ i : Fin k, y i) ^ 2 ≤ (k : ℝ) * ‖x₀‖ ^ 2 := by
      have h1 : (∑ i : Fin k, y i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, y i ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k))) (f := y)
      exact h1.trans (mul_le_mul_of_nonneg_left hsum_y_le (Nat.cast_nonneg k))
    have hquad_eq :
        rpcdExpNormSq (blockPiMatrix n k σ ⊙ signFlipMat v) x₀ K =
          (rpcdMat2x2 k σ ^ K *ᵥ ![1, 0]) 0 * (∑ i : Fin k, y i ^ 2) +
            (rpcdMat2x2 k σ ^ K *ᵥ ![1, 0]) 1 * (∑ i : Fin k, y i) ^ 2 := by
      rw [rpcdExpNormSq_hadamard_signFlip _ hv,
        rpcdExpNormSq_eq_dotProduct
          (fun i ↦ by rw [(blockPiMatrix_isUnitDiag n k σ).apply i]; norm_num),
        rpcdOp_blockPiMatrix_pow_one hkn σ hK1, rpcdOp_piMatrix_pow_one hk2 σ K]
      have hsum_of_lt : ∀ f : Fin n → ℝ, (∀ r : Fin n, k ≤ (r : ℕ) → f r = 0) →
          ∑ r : Fin n, f r = ∑ r : Fin k, f (Fin.castLE hkn r) := fun f hf ↦ by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun r : Fin n ↦ r.val < k))
          (fun r _ hr ↦ hf r (not_lt.mp (by simpa using hr)))]
        refine Finset.sum_bij (fun r hr ↦ ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
          (fun r _ ↦ ⟨Fin.castLE hkn r, by simp [r.isLt], Fin.ext rfl⟩) (fun _ _ ↦ rfl)
      have hblock_quad : ∀ M : Matrix (Fin k) (Fin k) ℝ,
          WithLp.ofLp x' ⬝ᵥ (blockEmbed n M *ᵥ WithLp.ofLp x') = y ⬝ᵥ (M *ᵥ y) := fun M ↦ by
        simp only [dotProduct, Matrix.mulVec]
        rw [hsum_of_lt _ fun i hi ↦ by
          rw [Finset.sum_eq_zero fun j _ ↦ by simp [blockEmbed_apply, not_lt.mpr hi], mul_zero]]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
        rw [hsum_of_lt _ fun j hj ↦ by simp [blockEmbed_apply, not_lt.mpr hj]]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [blockEmbed_apply, i.isLt, j.isLt, y]
      rw [hblock_quad, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        show y ⬝ᵥ y = ∑ i : Fin k, y i ^ 2 by simp [dotProduct, sq],
        show y ⬝ᵥ (onesMat k *ᵥ y) = (∑ i : Fin k, y i) ^ 2 by
          simp only [dotProduct, Matrix.mulVec, onesMat_apply, one_mul, sq, ← Finset.sum_mul]]
    obtain ⟨_, _, hαR, hβR⟩ := mat2x2_pow_mulVec_le_rowSum hMnn K
    rw [div_le_iff₀ hnorm_pos, hquad_eq]
    have h1 := mul_le_mul hαR hsum_y_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (pow_nonneg hR_nn K)
    have h2 := mul_le_mul hβR hcs_y (sq_nonneg _) (pow_nonneg hR_nn K)
    linarith

/-- Finite-epoch crossing lemma (`secg.tex:94-115`, `eq:newineq`): if $0 \le R_1 < R_2$ and
$c_1, c_2 > 0$, then $c_2 R_1^K < c_1 R_2^K$ for all sufficiently large $K$. -/
theorem exists_epoch_threshold_of_lt {c₁ c₂ R₁ R₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR₁ : 0 ≤ R₁) (hlt : R₁ < R₂) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → c₂ * R₁ ^ K < c₁ * R₂ ^ K := by
  have hR₂ : 0 < R₂ := lt_of_le_of_lt hR₁ hlt
  have hlim : Filter.Tendsto (fun K : ℕ ↦ (R₁ / R₂) ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR₁ hR₂.le) ((div_lt_one hR₂).mpr hlt)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (div_pos hc₁ hc₂)))
  refine ⟨K₀, fun K hK ↦ ?_⟩
  have hmul := mul_lt_mul_of_pos_left (hK₀ K hK) (mul_pos hc₂ (pow_pos hR₂ K))
  have hlhs : c₂ * R₂ ^ K * (R₁ / R₂) ^ K = c₂ * R₁ ^ K := by
    rw [div_pow]; field_simp [(pow_pos hR₂ K).ne']
  have hrhs : c₂ * R₂ ^ K * (c₁ / c₂) = c₁ * R₂ ^ K := by field_simp [hc₂.ne']
  linarith

/-- Non-asymptotic finite-epoch superiority of RPCD over RCD (`secg.tex:94-115`): whenever
$2 \le k \le n$, $\sigma \in (0, 1)$, $x_0$ has a non-vanishing first $k$-block, and
$\|M_{A_k}^{\mathrm{RPCD}}\|_\infty \le \max\{(1 - 1/n)^n, (1 - \sigma/n)^{2n}\}$, there exists
an epoch threshold $K_0$ beyond which RPCD achieves strictly smaller expected squared error than
$n K$ steps of RCD. -/
theorem nonasymptotic_rpcd_beats_rcd_of_rowSum_le {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {v : Fin n → ℝ} (hv : IsSignVec v)
    {x₀ : EuclideanSpace ℝ (Fin n)} (htop : 0 < ∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2)
    (hrow : max (rpcdMat2x2 k σ 0 0 + rpcdMat2x2 k σ 0 1)
                (rpcdMat2x2 k σ 1 0 + rpcdMat2x2 k σ 1 1) ≤
      max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n))) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      rpcdExpNormSq (blockPiMatrix n k σ ⊙ signFlipMat v) x₀ K <
        rcdExpNormSq (blockPiMatrix n k σ ⊙ signFlipMat v) x₀ (n * K) := by
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ by
    have : ∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2 = 0 := by simp [h0]
    linarith
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hMnn := rpcdMat2x2_nonneg hk2 hσ0 hσ1.le
  have hR₁_nn : 0 ≤ max (rpcdMat2x2 k σ 0 0 + rpcdMat2x2 k σ 0 1)
      (rpcdMat2x2 k σ 1 0 + rpcdMat2x2 k σ 1 1) :=
    le_trans (add_nonneg (hMnn 0 0) (hMnn 0 1)) (le_max_left _ _)
  have hgap := hrow.trans_lt (strict_gap_rcd_vs_rpcd_threshold (by omega) hσ0 hσ1)
  obtain ⟨K₀, hK₀⟩ := exists_epoch_threshold_of_lt (div_pos htop hnorm_pos)
    (by positivity : (0 : ℝ) < 1 + (k : ℝ)) hR₁_nn hgap
  refine ⟨K₀, fun K hK ↦ ?_⟩
  have hup := (nonasymptotic_rpcd_upper_bound_rowSums hk2 hkn hσ0 hσ1.le hv hx₀ K).1
  have hlo := nonasymptotic_rcd_lower_bound_block hk2 hkn σ hv hx₀ (n * K)
  rw [pow_mul] at hlo
  exact (div_lt_div_iff_of_pos_right hnorm_pos).mp
    (lt_of_le_of_lt hup (lt_of_lt_of_le (hK₀ K hK) hlo))

/-! ### 6. Joint intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness: $n = 3$, $\sigma = 1/2$,
$A = \mathrm{blockPiMatrix}\, 3\, 2\, (1/2) \odot \mathrm{signFlipMat}\, ![1, -1, 1]$, and
$x_0 = ![1, 2, 3]$ simultaneously satisfy every standing and block hypothesis of the paper. -/
theorem intended_domain_nonvacuity :
    let v : Fin 3 → ℝ := ![1, -1, 1]
    let A : Matrix (Fin 3) (Fin 3) ℝ := blockPiMatrix 3 2 (1 / 2) ⊙ signFlipMat v
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 3]
    2 ≤ (3 : ℕ) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      IsSignVec v ∧ A ∈ hessianClass 3 (1 / 2) ∧ A.PosDef ∧ IsUnitDiag A ∧
      sigmaParam A = 1 / 2 ∧ x₀ ≠ 0 ∧
      0 < ∑ i : Fin 2, (x₀ ⟨i.val, by omega⟩) ^ 2 := by
  intro v A x₀
  have hv : IsSignVec v := (isSignVec_def _).mpr fun i ↦ by fin_cases i <;> simp [v]
  have hA : A ∈ hessianClass 3 (1 / 2) := mem_hessianClass_iff.mpr
    ⟨blockPiMatrix 3 2 (1 / 2), mem_hessianClassPI_iff.mpr ⟨2, le_rfl, by omega, rfl⟩, v, hv, rfl⟩
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) h; simp [x₀] at h0
  have htop : 0 < ∑ i : Fin 2, (x₀ ⟨i.val, by omega⟩) ^ 2 := by
    rw [Fin.sum_univ_two]; simp [x₀]; norm_num
  exact ⟨by omega, by norm_num, by norm_num, hv, hA,
    posDef_of_mem_hessianClass (by norm_num) (by norm_num) hA,
    isUnitDiag_of_mem_hessianClass hA,
    sigmaParam_of_mem_hessianClass (by norm_num) (by norm_num) hA, hx₀, htop⟩

end

end Papers.arxiv_2505_23152
