module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10144.BlockVandermonde

/-!
# Chain-of-Solvents Factorization for Fundamental Matrix Polynomials

Repaired chain-of-solvents representation of fundamental matrix polynomials and deterministic
well-posedness sufficiency for block Vandermonde invertibility under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), from Section 2.4 of Nian Shao, *A structural bound
for cluster robustness of randomized small-block Lanczos*
(`arXiv_new.tex:397-555, 608-633`, `arXiv:2507.10144v2`).

## Main declarations
- `leftEval_cast`, `scalarEval_cast`, `subRightMul`, `subRightMul_apply`, `leftEval_subRightMul`,
  `scalarEval_sub_right_mul`.
- `chainInner`, `chainSolventFactor`, `chainOmegaHat`, `chainBHat`, `IsChainWellPosed`,
  `chainSolventFactor_mul_chainBHat`, `IsChainWellPosed.isUnit_chainOmegaHat`.
- `chainProdAux`, `scalarEval_chainProdAux`, `chainPolyZero`, `scalarEval_chainPolyZero_eq_prod`,
  `isFundamentalPoly_chainPolyZero`, `fundamentalPoly_zero_eq_chainPolyZero`,
  `scalarEval_fundamentalPoly_zero_eq_prod`.
- `cycleToFront`, `chainInnerAt`, `chainSolventFactorAt`, `chainOmegaHatAt`, `chainBHatAt`,
  `chainPolyAt`, `IsAllCycleChainWellPosed`, `isFundamentalPoly_chainPolyAt`,
  `isUnit_blockVandermonde_of_allCycleChainWellPosed`, `fundamentalPoly_eq_chainPolyAt`,
  `scalarEval_fundamentalPoly_eq_prod`, `l2OpNorm_scalarEval_fundamentalPoly_le_of_chain`.
- `exists_chainOfSolvents_fin3_fin2_witness`.
- `litChainInner`, `litChainSolventFactor`, `litChainOmegaHat`, `litChainBHat`,
  `IsLitChainWellPosed`, `litChainProdAux`, `litChainPolyZero`,
  `scalarEval_litChainPolyZero_eq_prod`, `exists_litChainPolyZero_ne_fundamentalPoly_zero`.

## Source correspondence
- `arXiv_new.tex`, Section 2.4: `[Dennis1976, Def. 4.1]`, Lemma 3
  (`\label{lem:Chain}`, `\eqref{eq:deffp1}`, lines 397–555),
  deterministic sufficiency of Proposition 3 (`\label{prop:wellpose}`, lines 563–602), and
  Theorem 1 (`\label{thm:Chain}`, `\eqref{eq:deffp}`, lines 608–633).

## Formalization Notes
- `arXiv_new.tex` (`arXiv:2507.10144v2`, lines 231, 402–413,
  520–554, 625–632, `\eqref{eq:deffp1}`,
  `\eqref{eq:deffp}`):
  the paper fixes $\prod_{i=1}^d A_i = A_1 \dotsb A_d$, yet writes the ascending product
  $(\lambda I - \widehat{B}_2)\dotsb(\lambda I - \widehat{B}_d) S_{1,d}^{-1}$ with the forward
  recurrence $S_{i,i} = I_b$, $S_{i,j} = B_i S_{i,j-1} - S_{i,j-1}\widehat{B}_j$
  ($j = i+1,\dots,d$). The induction proof peels $(\lambda I - \widehat{B}_d), \dots,
  (\lambda I - \widehat{B}_2)$ on the left, producing the descending product
  $(\lambda I - \widehat{B}_d)\dotsb(\lambda I - \widehat{B}_2)\widetilde{S}_1^{-1}$ with the
  backward recurrence $R_{i,d+1} = I_b$, $R_{i,j} = B_i R_{i,j+1} - R_{i,j+1}\widehat{B}_j$
  ($j = d,\dots,i+1$), $\widetilde{S}_i := R_{i,i+1}$. Both agree for $d \le 2$ (and commuting
  solvents) but disagree for $d \ge 3$ with general non-commuting solvents.
  `exists_litChainPolyZero_ne_fundamentalPoly_zero` exhibits a concrete $d = 3, b = 2$
  Case-1 counterexample where `IsLitChainWellPosed` and `IsUnit (blockVandermonde B)` both hold
  yet `litChainPolyZero` fails `IsFundamentalPoly B 0` and differs from `fundamentalPoly B 0`
  at `0`.
-/
public section
namespace Papers.arxiv_2507_10144
open scoped Matrix Matrix.Norms.L2Operator
/-! ### 1. Right Linear Multiplication and Index-Cast Evaluation -/
section SubRightMul

/-- Left evaluation is invariant under index-type casting of the coefficient tuple. -/
@[simp] theorem leftEval_cast {R : Type*} [Semiring R] {m n b : ℕ} (h : n = m)
    (Φ : Fin m → Matrix (Fin b) (Fin b) R) (X : Matrix (Fin b) (Fin b) R) :
    leftEval (fun r : Fin n ↦ Φ (Fin.cast h r)) X = leftEval Φ X := by
  change (∑ r : Fin n, X ^ (r : ℕ) * Φ (Fin.cast h r)) = ∑ i : Fin m, X ^ (i : ℕ) * Φ i
  exact Equiv.sum_comp (finCongr h) fun i ↦ X ^ (i : ℕ) * Φ i

/-- Scalar evaluation is invariant under index-type casting of the coefficient tuple. -/
@[simp] theorem scalarEval_cast {R : Type*} [Semiring R] {m n b : ℕ} (h : n = m)
    (Φ : Fin m → Matrix (Fin b) (Fin b) R) (lam : R) :
    scalarEval (fun r : Fin n ↦ Φ (Fin.cast h r)) lam = scalarEval Φ lam := by
  change (∑ r : Fin n, lam ^ (r : ℕ) • Φ (Fin.cast h r)) = ∑ i : Fin m, lam ^ (i : ℕ) • Φ i
  exact Equiv.sum_comp (finCongr h) fun i ↦ lam ^ (i : ℕ) • Φ i

/-- Coefficient tuple of `Φ(λ)(λ I - M)`, sending `Φ` of length `m` to length `m + 1`. -/
def subRightMul {R : Type*} [Ring R] {m b : ℕ} (Φ : Fin m → Matrix (Fin b) (Fin b) R)
    (M : Matrix (Fin b) (Fin b) R) : Fin (m + 1) → Matrix (Fin b) (Fin b) R :=
  fun k ↦ (if hk : 0 < k.1 then Φ ⟨k.1 - 1, by omega⟩ else 0) -
    (if hkm : k.1 < m then Φ ⟨k.1, hkm⟩ * M else 0)

/-- Entrywise evaluation of `subRightMul`. -/
@[grind =] theorem subRightMul_apply {R : Type*} [Ring R] {m b : ℕ}
    (Φ : Fin m → Matrix (Fin b) (Fin b) R) (M : Matrix (Fin b) (Fin b) R) (k : Fin (m + 1)) :
    subRightMul Φ M k = (if hk : 0 < k.1 then Φ ⟨k.1 - 1, by omega⟩ else 0) -
      (if hkm : k.1 < m then Φ ⟨k.1, hkm⟩ * M else 0) := by rfl

/-- Right multiplication on a zero-length polynomial produces the zero polynomial. -/
@[simp] theorem subRightMul_fin_zero {R : Type*} [Ring R] {b : ℕ}
    (Φ : Fin 0 → Matrix (Fin b) (Fin b) R) (M : Matrix (Fin b) (Fin b) R) :
    subRightMul Φ M = 0 := by funext k; simp [subRightMul_apply]

/-- Left evaluation of `subRightMul Φ M` satisfies
`leftEval (subRightMul Φ M) X = X * leftEval Φ X - leftEval Φ X * M`. -/
theorem leftEval_subRightMul {R : Type*} [Ring R] {m b : ℕ}
    (Φ : Fin m → Matrix (Fin b) (Fin b) R) (M X : Matrix (Fin b) (Fin b) R) :
    leftEval (subRightMul Φ M) X = X * leftEval Φ X - leftEval Φ X * M := by
  change (∑ k : Fin (m + 1), X ^ (k : ℕ) * subRightMul Φ M k) =
    X * (∑ i : Fin m, X ^ (i : ℕ) * Φ i) - (∑ i : Fin m, X ^ (i : ℕ) * Φ i) * M
  rw [Finset.sum_congr rfl (fun k _ ↦ by rw [subRightMul_apply, mul_sub]), Finset.sum_sub_distrib]
  congr 1
  · rw [Fin.sum_univ_succ, Finset.mul_sum]; simp [pow_succ', mul_assoc]
  · rw [Fin.sum_univ_castSucc, Finset.sum_mul]; simp [mul_assoc]

/-- Over a commutative ring, `scalarEval (subRightMul Φ M) lam` multiplies `scalarEval Φ lam`
on the right by `lam • 1 - M`. -/
theorem scalarEval_sub_right_mul {R : Type*} [CommRing R] {m b : ℕ}
    (Φ : Fin m → Matrix (Fin b) (Fin b) R) (M : Matrix (Fin b) (Fin b) R) (lam : R) :
    scalarEval (subRightMul Φ M) lam =
      scalarEval Φ lam * (lam • (1 : Matrix (Fin b) (Fin b) R) - M) := by
  rw [← leftEval_smul_one, ← leftEval_smul_one, leftEval_subRightMul, mul_sub]; congr 1; ext r s
  simp [Matrix.mul_apply, Matrix.one_apply, smul_eq_mul, mul_comm]

end SubRightMul
/-! ### 2. Repaired Backward Chain-of-Solvents Construction -/
section ChainConstruction

private noncomputable def chainInnerStep {b : ℕ} (Bi : Matrix (Fin b) (Fin b) ℝ)
    (kMax : ℕ) (BHatLt : (s : ℕ) → s < kMax → Matrix (Fin b) (Fin b) ℝ) :
    (k : ℕ) → k ≤ kMax → Matrix (Fin b) (Fin b) ℝ
  | 0, _ => 1
  | k + 1, hk => let prev := chainInnerStep Bi kMax BHatLt k (Nat.le_of_succ_le hk)
      Bi * prev - prev * BHatLt k hk

private noncomputable def chainBHatRev {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (t : Fin d) : Matrix (Fin b) (Fin b) ℝ :=
  let S := chainInnerStep (B t.rev) t.1
    (fun s hs ↦ chainBHatRev B Ω lam ⟨s, lt_trans hs t.2⟩) t.1 le_rfl
  let Om := Ω t.rev * S; Om⁻¹ * Matrix.diagonal (lam t.rev) * Om
termination_by t.1

/-- Modified solvent matrix in the backward chain-of-solvents recursion. -/
noncomputable def chainBHat {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) : Matrix (Fin b) (Fin b) ℝ :=
  chainBHatRev B Ω lam i.rev

/-- Backward inner recurrence in the chain-of-solvents construction. -/
noncomputable def chainInner {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) : ℕ → Matrix (Fin b) (Fin b) ℝ
  | 0 => 1
  | k + 1 => if _ : k < i.rev.1 then
      let prev := chainInner B Ω lam i k
      B i * prev - prev * chainBHat B Ω lam ⟨d - 1 - k, by omega⟩
    else 0
/-- Base case of the backward inner recurrence `chainInner` at step `0`. -/
@[simp, grind =] theorem chainInner_zero {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) : chainInner B Ω lam i 0 = 1 := by rfl

/-- Step recurrence for `chainInner` when `k < i.rev.1`. -/
theorem chainInner_succ {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) {k : ℕ} (hk : k < i.rev.1) :
    chainInner B Ω lam i (k + 1) = B i * chainInner B Ω lam i k -
      chainInner B Ω lam i k * chainBHat B Ω lam ⟨d - 1 - k, by omega⟩ := by
  change (if _ : k < i.rev.1 then _ else 0) = _; split_ifs; rfl

/-- Accumulated solvent similarity factor at node `i` in the backward chain-of-solvents. -/
noncomputable def chainSolventFactor {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) : Matrix (Fin b) (Fin b) ℝ :=
  chainInner B Ω lam i i.rev.1
/-- Definitional expansion of `chainSolventFactor`. -/
theorem chainSolventFactor_def {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) :
    chainSolventFactor B Ω lam i = chainInner B Ω lam i i.rev.1 := by rfl
/-- Transformed eigenvector matrix `Ω i * chainSolventFactor B Ω lam i`. -/
noncomputable def chainOmegaHat {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) : Matrix (Fin b) (Fin b) ℝ :=
  Ω i * chainSolventFactor B Ω lam i
/-- Definitional expansion of `chainOmegaHat`. -/
theorem chainOmegaHat_def {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) :
    chainOmegaHat B Ω lam i = Ω i * chainSolventFactor B Ω lam i := by rfl

private lemma chainInnerStep_eq_chainInner {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (t : Fin d) (k : ℕ) (hk : k ≤ t.1) :
    chainInnerStep (B t.rev) t.1 (fun s hs ↦ chainBHatRev B Ω lam ⟨s, lt_trans hs t.2⟩) k hk =
      chainInner B Ω lam t.rev k := by
  induction k with
  | zero => simp [chainInnerStep]
  | succ k ih =>
    have hkt : k < t.1 := Nat.lt_of_succ_le hk
    rw [chainInnerStep, chainInner_succ B Ω lam t.rev (by simpa [Fin.rev_rev] using hkt),
      ih (Nat.le_of_succ_le hk)]
    congr 2; rw [chainBHat, show (⟨d - 1 - k, by omega⟩ : Fin d).rev = ⟨k, lt_trans hkt t.2⟩ by
      ext; simp [Fin.val_rev]; omega]

/-- Definitional expansion of `chainBHat`. -/
theorem chainBHat_def {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) : chainBHat B Ω lam i =
      (chainOmegaHat B Ω lam i)⁻¹ * Matrix.diagonal (lam i) * chainOmegaHat B Ω lam i := by
  rw [chainBHat, chainBHatRev]
  have hS := chainInnerStep_eq_chainInner B Ω lam i.rev i.rev.1 le_rfl
  simp only [Fin.rev_rev] at hS ⊢; rw [hS, ← chainSolventFactor_def, ← chainOmegaHat_def]

/-- Well-posedness predicate for the chain-of-solvents construction. -/
def IsChainWellPosed {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) : Prop :=
  (∀ i : Fin d, IsUnit (Ω i)) ∧ (∀ i : Fin d, IsUnit (chainSolventFactor B Ω lam i))

/-- Characterization of `IsChainWellPosed`. -/
@[grind =] theorem isChainWellPosed_iff {d b : ℕ}
    (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : Fin d → Fin b → ℝ) :
    IsChainWellPosed B Ω lam ↔
      (∀ i : Fin d, IsUnit (Ω i)) ∧ (∀ i : Fin d, IsUnit (chainSolventFactor B Ω lam i)) := Iff.rfl

/-- At the last node `d - 1`, `chainSolventFactor` equals `1`. -/
theorem chainSolventFactor_last {d b : ℕ} (hd : 1 ≤ d)
    (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : Fin d → Fin b → ℝ) :
    chainSolventFactor B Ω lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 := by
  rw [chainSolventFactor_def, show (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d).rev.1 = 0 by
    simp [Fin.val_rev]; omega, chainInner_zero]
/-- At the last node `d - 1`, `chainOmegaHat` coincides with `Ω ⟨d - 1, _⟩`. -/
theorem chainOmegaHat_last {d b : ℕ} (hd : 1 ≤ d) (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) : chainOmegaHat B Ω lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ =
      Ω ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
  rw [chainOmegaHat_def, chainSolventFactor_last hd, Matrix.mul_one]
/-- At the last node `d - 1`, `chainBHat` reduces to
`(Ω ⟨d - 1, _⟩)⁻¹ * Matrix.diagonal (lam ⟨d - 1, _⟩) * Ω ⟨d - 1, _⟩`. -/
theorem chainBHat_last {d b : ℕ} (hd : 1 ≤ d) (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) : chainBHat B Ω lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ =
      (Ω ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)⁻¹ * Matrix.diagonal (lam ⟨d - 1,
        Nat.sub_lt hd Nat.one_pos⟩) * Ω ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
  rw [chainBHat_def, chainOmegaHat_last hd]

private lemma matrix_mul_inv_rev_of_isUnit {b : ℕ} {A C : Matrix (Fin b) (Fin b) ℝ}
    (hA : IsUnit A) (hC : IsUnit C) : (A * C)⁻¹ = C⁻¹ * A⁻¹ := Matrix.inv_eq_right_inv <| by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, Matrix.mul_nonsing_inv C
    ((Matrix.isUnit_iff_isUnit_det C).mp hC), Matrix.one_mul,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)]

/-- Conjugation identity at any well-posed step:
`chainSolventFactor B Ω lam i * chainBHat B Ω lam i = B i * chainSolventFactor B Ω lam i`. -/
theorem chainSolventFactor_mul_chainBHat {d b : ℕ}
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ} {i : Fin d}
    (hB : B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) (hΩ : IsUnit (Ω i))
    (hS : IsUnit (chainSolventFactor B Ω lam i)) :
    chainSolventFactor B Ω lam i * chainBHat B Ω lam i = B i * chainSolventFactor B Ω lam i := by
  rw [chainBHat_def, chainOmegaHat_def, matrix_mul_inv_rev_of_isUnit hΩ hS, hB]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (chainSolventFactor B Ω lam i),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS), Matrix.one_mul]

/-- Under `IsChainWellPosed`, every `chainOmegaHat B Ω lam i` is a unit. -/
theorem IsChainWellPosed.isUnit_chainOmegaHat {d b : ℕ}
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hwp : IsChainWellPosed B Ω lam) (i : Fin d) : IsUnit (chainOmegaHat B Ω lam i) := by
  rw [chainOmegaHat_def]; exact (hwp.1 i).mul (hwp.2 i)

end ChainConstruction

/-! ### 3. Descending Product Polynomial and Repaired First-Node Formula -/

section DescendingProduct

/-- Recursive coefficient constructor for the descending product of linear factors. -/
def chainProdAux {d b : ℕ} (BHat : Fin d → Matrix (Fin b) (Fin b) ℝ) :
    (m : ℕ) → Fin (m + 1) → Matrix (Fin b) (Fin b) ℝ
  | 0 => fun _ ↦ 1
  | m + 1 => subRightMul (chainProdAux BHat m)
      (if _ : m < d then BHat ⟨d - 1 - m, by omega⟩ else 0)
/-- Base case of `chainProdAux` at length `0`. -/
@[simp] theorem chainProdAux_zero {d b : ℕ} (BHat : Fin d → Matrix (Fin b) (Fin b) ℝ) :
    chainProdAux BHat 0 = fun _ ↦ 1 := by rfl

/-- Step recurrence for `chainProdAux`. -/
theorem chainProdAux_succ {d b : ℕ} (BHat : Fin d → Matrix (Fin b) (Fin b) ℝ) (m : ℕ) :
    chainProdAux BHat (m + 1) = subRightMul (chainProdAux BHat m)
      (if _ : m < d then BHat ⟨d - 1 - m, by omega⟩ else 0) := by rfl

/-- Step recurrence for `chainProdAux` when `m < d`. -/
theorem chainProdAux_succ_of_lt {d b : ℕ} (BHat : Fin d → Matrix (Fin b) (Fin b) ℝ) {m : ℕ}
    (hm : m < d) : chainProdAux BHat (m + 1) =
      subRightMul (chainProdAux BHat m) (BHat ⟨d - 1 - m, by omega⟩) := by
  rw [chainProdAux_succ]; split_ifs; rfl

/-- Scalar evaluation of `chainProdAux BHat m` equals the descending ordered matrix product. -/
theorem scalarEval_chainProdAux {d b : ℕ} (BHat : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (m : ℕ) (hm : m ≤ d) (μ : ℝ) : scalarEval (chainProdAux BHat m) μ =
      (List.ofFn fun t : Fin m ↦ (μ • (1 : Matrix (Fin b) (Fin b) ℝ) -
        BHat ⟨d - 1 - t.1, by omega⟩)).prod := by
  induction m with
  | zero =>
    simp only [chainProdAux_zero, List.ofFn_zero, List.prod_nil]
    change (∑ i : Fin 1, μ ^ (i : ℕ) • (1 : Matrix (Fin b) (Fin b) ℝ)) = 1
    simp
  | succ m ih => rw [chainProdAux_succ_of_lt BHat (Nat.lt_of_succ_le hm),
      scalarEval_sub_right_mul, ih (Nat.le_of_succ_le hm), List.ofFn_succ', List.prod_concat]; rfl

section PolyZeroDefs
variable {d b : ℕ} (hd : 1 ≤ d) (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : Fin d → Fin b → ℝ)

/-- Repaired chain-of-solvents candidate for the `0`-th fundamental matrix polynomial. -/
noncomputable def chainPolyZero : Fin d → Matrix (Fin b) (Fin b) ℝ := fun r ↦
  chainProdAux (chainBHat B Ω lam) (d - 1) (Fin.cast (by omega) r) *
    (chainSolventFactor B Ω lam ⟨0, hd⟩)⁻¹
/-- Definitional expansion of `chainPolyZero`. -/
theorem chainPolyZero_def : chainPolyZero hd B Ω lam = fun r ↦
    chainProdAux (chainBHat B Ω lam) (d - 1) (Fin.cast (by omega) r) *
      (chainSolventFactor B Ω lam ⟨0, hd⟩)⁻¹ := by rfl

/-- Entrywise evaluation of `chainPolyZero`. -/
@[grind =] theorem chainPolyZero_apply (r : Fin d) : chainPolyZero hd B Ω lam r =
    chainProdAux (chainBHat B Ω lam) (d - 1) (Fin.cast (by omega) r) *
      (chainSolventFactor B Ω lam ⟨0, hd⟩)⁻¹ := by rfl

/-- Scalar lambda-matrix evaluation of `chainPolyZero` equals the descending linear-factor
product multiplied on the right by `(chainSolventFactor B Ω lam ⟨0, hd⟩)⁻¹`. -/
theorem scalarEval_chainPolyZero_eq_prod (μ : ℝ) :
    scalarEval (chainPolyZero hd B Ω lam) μ = (List.ofFn fun t : Fin (d - 1) ↦
      (μ • (1 : Matrix (Fin b) (Fin b) ℝ) -
        chainBHat B Ω lam (Fin.cast (Nat.sub_add_cancel hd) (Fin.castSucc t).rev))).prod *
        (chainSolventFactor B Ω lam ⟨0, hd⟩)⁻¹ := by
  rw [chainPolyZero_def, scalarEval_mul_right, scalarEval_cast,
    scalarEval_chainProdAux (chainBHat B Ω lam) (d - 1) (Nat.sub_le d 1) μ]
  refine congrArg (· * _) (congrArg List.prod (congrArg List.ofFn (funext fun t ↦ ?_)))
  congr 2; ext; simp [Fin.val_rev]

end PolyZeroDefs

private lemma leftEval_chainProdAux_eq_chainInner {d b : ℕ}
    (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : Fin d → Fin b → ℝ) (i : Fin d) (k : ℕ)
    (hk : k ≤ i.rev.1) : leftEval (chainProdAux (chainBHat B Ω lam) k) (B i) =
      chainInner B Ω lam i k := by
  induction k with
  | zero =>
    simp only [chainProdAux_zero, chainInner_zero]
    change (∑ k : Fin 1, B i ^ (k : ℕ) * (1 : Matrix (Fin b) (Fin b) ℝ)) = 1
    simp
  | succ k ih => rw [chainProdAux_succ_of_lt _ (lt_trans (Nat.lt_of_succ_le hk) i.rev.isLt),
      leftEval_subRightMul, ih (Nat.le_of_succ_le hk),
      chainInner_succ B Ω lam i (Nat.lt_of_succ_le hk)]

private lemma leftEval_chainProdAux_add_eq_zero {d b : ℕ}
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hwp : IsChainWellPosed B Ω lam) (j : Fin d) (r : ℕ) :
    leftEval (chainProdAux (chainBHat B Ω lam) (j.rev.1 + 1 + r)) (B j) = 0 := by
  induction r with
  | zero =>
    change leftEval (chainProdAux (chainBHat B Ω lam) (j.rev.1 + 1)) (B j) = 0
    rw [chainProdAux_succ_of_lt _ j.rev.isLt, leftEval_subRightMul,
      leftEval_chainProdAux_eq_chainInner B Ω lam j j.rev.1 le_rfl, ← chainSolventFactor_def,
      show (⟨d - 1 - j.rev.1, by omega⟩ : Fin d) = j by ext; simp [Fin.val_rev]; omega,
      chainSolventFactor_mul_chainBHat (hB j) (hwp.1 j) (hwp.2 j), sub_self]
  | succ r ih =>
    change leftEval (chainProdAux (chainBHat B Ω lam) ((j.rev.1 + 1 + r) + 1)) (B j) = 0
    rw [chainProdAux_succ, leftEval_subRightMul, ih, Matrix.mul_zero, Matrix.zero_mul, sub_self]

/-- **Repaired first-node chain factorization**: assuming `1 ≤ d`, spectral decompositions
`B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i`, and `IsChainWellPosed B Ω lam`,
`chainPolyZero hd B Ω lam` is a `0`-th fundamental matrix polynomial for `B`. -/
theorem isFundamentalPoly_chainPolyZero {d b : ℕ} (hd : 1 ≤ d)
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hwp : IsChainWellPosed B Ω lam) :
    IsFundamentalPoly B ⟨0, hd⟩ (chainPolyZero hd B Ω lam) := by
  rw [isFundamentalPoly_iff]; intro j; rw [chainPolyZero_def, leftEval_mul_right, leftEval_cast]
  by_cases hj : j = ⟨0, hd⟩
  · subst hj; rw [← show (⟨0, hd⟩ : Fin d).rev.1 = d - 1 by simp [Fin.val_rev],
      leftEval_chainProdAux_eq_chainInner B Ω lam ⟨0, hd⟩ _ le_rfl, ← chainSolventFactor_def,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hwp.2 ⟨0, hd⟩)),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show j.rev.1 + 1 ≤ d - 1 by
      simp [Fin.val_rev]; omega)
    rw [hr, leftEval_chainProdAux_add_eq_zero hB hwp j r, Matrix.zero_mul,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj]

/-- When `blockVandermonde B` is invertible and `IsChainWellPosed B Ω lam` holds,
`fundamentalPoly B ⟨0, hd⟩ = chainPolyZero hd B Ω lam`. -/
theorem fundamentalPoly_zero_eq_chainPolyZero {d b : ℕ} (hd : 1 ≤ d)
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hwp : IsChainWellPosed B Ω lam) (hV : IsUnit (blockVandermonde B)) :
    fundamentalPoly B ⟨0, hd⟩ = chainPolyZero hd B Ω lam :=
  fundamentalPoly_eq_of_isFundamentalPoly hV (isFundamentalPoly_chainPolyZero hd hB hwp)

/-- Product formula for `scalarEval (fundamentalPoly B ⟨0, hd⟩) μ`. -/
theorem scalarEval_fundamentalPoly_zero_eq_prod {d b : ℕ} (hd : 1 ≤ d)
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hwp : IsChainWellPosed B Ω lam) (hV : IsUnit (blockVandermonde B)) (μ : ℝ) :
    scalarEval (fundamentalPoly B ⟨0, hd⟩) μ = (List.ofFn fun t : Fin (d - 1) ↦
      (μ • (1 : Matrix (Fin b) (Fin b) ℝ) -
        chainBHat B Ω lam (Fin.cast (Nat.sub_add_cancel hd) (Fin.castSucc t).rev))).prod *
        (chainSolventFactor B Ω lam ⟨0, hd⟩)⁻¹ := by
  rw [fundamentalPoly_zero_eq_chainPolyZero hd hB hwp hV, scalarEval_chainPolyZero_eq_prod]

end DescendingProduct

/-! ### 4. Cyclic Front-Swap Permutation and General-Node Chain Factorization -/

section CycleToFrontAndThmChain

/-- Permutation of `Fin d` moving node `k` to position `0`, shifting `0, ..., k - 1` up by
one index (`i ↦ i - 1` on `1 ≤ i ≤ k`), and fixing `k < i`. -/
def cycleToFront {d : ℕ} (k : Fin d) : Equiv.Perm (Fin d) where
  toFun i := if i.1 = 0 then k else if i.1 ≤ k.1 then ⟨i.1 - 1, by omega⟩ else i
  invFun i := if i.1 = k.1 then ⟨0, k.pos⟩
    else if h : i.1 < k.1 then ⟨i.1 + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ h) k.isLt⟩ else i
  left_inv i := by
    have := k.isLt; ext; dsimp only
    by_cases h0 : i.1 = 0; · simp [h0]
    by_cases hk1 : i.1 ≤ k.1
    · simp [h0, hk1, show i.1 - 1 ≠ k.1 by omega, show i.1 - 1 < k.1 by omega]; omega
    · simp [h0, hk1, show i.1 ≠ k.1 by omega, show ¬ i.1 < k.1 by omega]
  right_inv i := by
    have := k.isLt; ext; dsimp only
    by_cases h1 : i.1 = k.1; · simp [h1]
    by_cases h2 : i.1 < k.1
    · simp [h1, h2, show i.1 + 1 ≤ k.1 by omega]
    · simp [h1, h2, show i.1 ≠ 0 by omega, show ¬ i.1 ≤ k.1 by omega]

theorem cycleToFront_zero {d : ℕ} (hd : 1 ≤ d) : cycleToFront (⟨0, hd⟩ : Fin d) = 1 := by
  ext i; dsimp [cycleToFront]; by_cases h : i.1 = 0 <;> simp [h]
@[simp] theorem cycleToFront_apply_zero {d : ℕ} (k : Fin d) : cycleToFront k ⟨0, k.pos⟩ = k := by
  simp [cycleToFront]
theorem cycleToFront_apply_of_le {d : ℕ} (k i : Fin d) (hi0 : 0 < i.1) (hik : i.1 ≤ k.1) :
    cycleToFront k i = ⟨i.1 - 1, by omega⟩ := by
  dsimp [cycleToFront]; split_ifs <;> first | rfl | (exfalso; omega)
theorem cycleToFront_apply_of_gt {d : ℕ} (k i : Fin d) (hki : k.1 < i.1) : cycleToFront k i = i :=
  by dsimp [cycleToFront]; split_ifs <;> first | rfl | (exfalso; omega)
@[simp] theorem cycleToFront_symm_apply_self {d : ℕ} (k : Fin d) :
    (cycleToFront k).symm k = ⟨0, k.pos⟩ := by simp [cycleToFront]
theorem cycleToFront_symm_apply_of_lt {d : ℕ} (k i : Fin d) (hik : i.1 < k.1) :
    (cycleToFront k).symm i = ⟨i.1 + 1, by have := k.isLt; omega⟩ := by
  dsimp [cycleToFront, Equiv.symm]; split_ifs <;> first | rfl | (exfalso; omega)
theorem cycleToFront_symm_apply_of_gt {d : ℕ} (k i : Fin d) (hki : k.1 < i.1) :
    (cycleToFront k).symm i = i := by
  dsimp [cycleToFront, Equiv.symm]; split_ifs <;> first | rfl | (exfalso; omega)

section CycleAtDefs
variable {d b : ℕ} (k : Fin d) (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : Fin d → Fin b → ℝ)

/-- Inner chain recurrence relative to front-swapped node `k`. -/
noncomputable def chainInnerAt (i : Fin d) (m : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  chainInner (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k) i m
/-- Definitional expansion of `chainInnerAt`. -/
theorem chainInnerAt_def (i : Fin d) (m : ℕ) : chainInnerAt k B Ω lam i m =
    chainInner (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k) i m := by rfl
/-- Solvent similarity factor relative to front-swapped node `k`. -/
noncomputable def chainSolventFactorAt (i : Fin d) : Matrix (Fin b) (Fin b) ℝ :=
  chainSolventFactor (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k) i
/-- Definitional expansion of `chainSolventFactorAt`. -/
theorem chainSolventFactorAt_def (i : Fin d) : chainSolventFactorAt k B Ω lam i =
    chainSolventFactor (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k) i := by rfl
/-- Transformed eigenvector matrix relative to front-swapped node `k`. -/
noncomputable def chainOmegaHatAt (i : Fin d) : Matrix (Fin b) (Fin b) ℝ :=
  chainOmegaHat (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k) i
/-- Definitional expansion of `chainOmegaHatAt`. -/
theorem chainOmegaHatAt_def (i : Fin d) : chainOmegaHatAt k B Ω lam i =
    chainOmegaHat (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k) i := by rfl
/-- Modified solvent relative to front-swapped node `k`. -/
noncomputable def chainBHatAt (i : Fin d) : Matrix (Fin b) (Fin b) ℝ :=
  chainBHat (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k) i
/-- Definitional expansion of `chainBHatAt`. -/
theorem chainBHatAt_def (i : Fin d) : chainBHatAt k B Ω lam i =
    chainBHat (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k) i := by rfl
/-- Repaired chain-of-solvents candidate for the `k`-th fundamental matrix polynomial. -/
noncomputable def chainPolyAt : Fin d → Matrix (Fin b) (Fin b) ℝ :=
  chainPolyZero (Nat.succ_le_of_lt k.pos) (B ∘ cycleToFront k) (Ω ∘ cycleToFront k)
    (lam ∘ cycleToFront k)
/-- Definitional expansion of `chainPolyAt`. -/
theorem chainPolyAt_def : chainPolyAt k B Ω lam = chainPolyZero (Nat.succ_le_of_lt k.pos)
    (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k) := by rfl
/-- Entrywise evaluation of `chainPolyAt`. -/
@[grind =] theorem chainPolyAt_apply (r : Fin d) : chainPolyAt k B Ω lam r =
    chainPolyZero (Nat.succ_le_of_lt k.pos) (B ∘ cycleToFront k) (Ω ∘ cycleToFront k)
      (lam ∘ cycleToFront k) r := by rfl

end CycleAtDefs

/-- At `k = 0`, `chainPolyAt` reduces to `chainPolyZero`. -/
theorem chainPolyAt_zero {d b : ℕ} (hd : 1 ≤ d) (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) : chainPolyAt ⟨0, hd⟩ B Ω lam = chainPolyZero hd B Ω lam := by
  simp [chainPolyAt_def, cycleToFront_zero hd]

/-- Simultaneous well-posedness predicate across all front-swapped cyclic orderings. -/
def IsAllCycleChainWellPosed {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) : Prop :=
  ∀ k : Fin d, IsChainWellPosed (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k)

/-- Characterization of `IsAllCycleChainWellPosed`. -/
@[grind =] theorem isAllCycleChainWellPosed_iff {d b : ℕ}
    (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : Fin d → Fin b → ℝ) :
    IsAllCycleChainWellPosed B Ω lam ↔ ∀ k : Fin d,
      IsChainWellPosed (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k) := Iff.rfl

/-- **Repaired general-node chain factorization**: if
`B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i` for all `i` and `IsChainWellPosed` holds for the
`k`-th front-swap ordering, then `chainPolyAt k B Ω lam` is a `k`-th fundamental matrix
polynomial for `B`. -/
theorem isFundamentalPoly_chainPolyAt {d b : ℕ} (k : Fin d)
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hwp : IsChainWellPosed (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k)) :
    IsFundamentalPoly B k (chainPolyAt k B Ω lam) := by
  have hfp := (isFundamentalPoly_iff _ _ _).mp <| isFundamentalPoly_chainPolyZero
    (Nat.succ_le_of_lt k.pos) (fun i ↦ hB (cycleToFront k i)) hwp
  rw [isFundamentalPoly_iff]; intro j; have hj := hfp ((cycleToFront k).symm j)
  change leftEval (chainPolyAt k B Ω lam) (B ((cycleToFront k) ((cycleToFront k).symm j))) =
      if (cycleToFront k).symm j = ⟨0, k.pos⟩ then 1 else 0 at hj
  rw [Equiv.apply_symm_apply] at hj; simpa only [Equiv.symm_apply_eq, cycleToFront_apply_zero]
    using hj

/-- **Deterministic well-posedness sufficiency for block Vandermonde invertibility**: if
`B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i` for all `i` and `IsAllCycleChainWellPosed B Ω lam`
holds, then `blockVandermonde B` is invertible. -/
theorem isUnit_blockVandermonde_of_allCycleChainWellPosed {d b : ℕ}
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hall : IsAllCycleChainWellPosed B Ω lam) : IsUnit (blockVandermonde B) := by
  let W : Matrix (Fin d × Fin b) (Fin d × Fin b) ℝ :=
    Matrix.of fun p q ↦ chainPolyAt q.1 B Ω lam p.1 p.2 q.2
  have hBW : blockVandermonde B * W = 1 := by
    ext ⟨j, u⟩ ⟨k, v⟩
    have hfp := (isFundamentalPoly_iff _ _ _).mp
      (isFundamentalPoly_chainPolyAt k hB ((isAllCycleChainWellPosed_iff _ _ _).mp hall k)) j
    change (∑ p : Fin d × Fin b, blockVandermonde B (j, u) p * W p (k, v)) =
      (1 : Matrix (Fin d × Fin b) (Fin d × Fin b) ℝ) (j, u) (k, v)
    rw [Fintype.sum_prod_type]
    have hleft : (∑ r : Fin d, ∑ w : Fin b,
        blockVandermonde B (j, u) (r, w) * W (r, w) (k, v)) =
        (leftEval (chainPolyAt k B Ω lam) (B j)) u v := by
      change (∑ r : Fin d, ∑ w : Fin b, blockVandermonde B (j, u) (r, w) *
        chainPolyAt k B Ω lam r w v) =
        (∑ r : Fin d, B j ^ (r : ℕ) * chainPolyAt k B Ω lam r) u v
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      conv_rhs => rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [blockVandermonde_apply]
    rw [hleft, hfp]
    by_cases hjk : j = k <;> simp [hjk, Matrix.one_apply]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr <|
    IsUnit.of_mul_eq_one W.det (by rw [← Matrix.det_mul, hBW, Matrix.det_one])

/-- When `blockVandermonde B` is invertible and the `k`-th cycle chain is well-posed,
`fundamentalPoly B k = chainPolyAt k B Ω lam`. -/
theorem fundamentalPoly_eq_chainPolyAt {d b : ℕ} (k : Fin d)
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hwp : IsChainWellPosed (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k))
    (hV : IsUnit (blockVandermonde B)) : fundamentalPoly B k = chainPolyAt k B Ω lam :=
  fundamentalPoly_eq_of_isFundamentalPoly hV (isFundamentalPoly_chainPolyAt k hB hwp)

/-- Descending-product formula for `scalarEval (fundamentalPoly B k) μ`. -/
theorem scalarEval_fundamentalPoly_eq_prod {d b : ℕ} (k : Fin d)
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hwp : IsChainWellPosed (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k))
    (hV : IsUnit (blockVandermonde B)) (μ : ℝ) :
    scalarEval (fundamentalPoly B k) μ = (List.ofFn fun t : Fin (d - 1) ↦
      (μ • (1 : Matrix (Fin b) (Fin b) ℝ) - chainBHatAt k B Ω lam
        (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt k.pos)) (Fin.castSucc t).rev))).prod *
        (chainSolventFactorAt k B Ω lam ⟨0, Nat.succ_le_of_lt k.pos⟩)⁻¹ := by
  rw [fundamentalPoly_eq_chainPolyAt k hB hwp hV, chainPolyAt_def,
    scalarEval_chainPolyZero_eq_prod]; rfl

private lemma norm_list_ofFn_prod_le {n b : ℕ} (f : Fin n → Matrix (Fin b) (Fin b) ℝ) :
    ‖(List.ofFn f).prod‖ ≤ ∏ t : Fin n, ‖f t‖ := by
  induction n with
  | zero =>
    simpa using show ‖(1 : Matrix (Fin b) (Fin b) ℝ)‖ ≤ 1 by
      rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [show Matrix.toEuclideanRectCLM (1 : Matrix (Fin b) (Fin b) ℝ) x = x from
        WithLp.ofLp_injective 2 (by ext i; simp), one_mul]
  | succ n ih =>
    rw [List.ofFn_succ', List.prod_concat, Fin.prod_univ_castSucc]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (ih fun t ↦ f t.castSucc) (norm_nonneg _))

/-- Spectral operator-norm bound for `scalarEval (fundamentalPoly B k) μ` from its descending
chain-of-solvents product. -/
theorem l2OpNorm_scalarEval_fundamentalPoly_le_of_chain {d b : ℕ} (k : Fin d)
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hwp : IsChainWellPosed (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k))
    (hV : IsUnit (blockVandermonde B)) (μ : ℝ) :
    ‖scalarEval (fundamentalPoly B k) μ‖ ≤
      (∏ t : Fin (d - 1), ‖μ • (1 : Matrix (Fin b) (Fin b) ℝ) - chainBHatAt k B Ω lam
        (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt k.pos)) (Fin.castSucc t).rev)‖) *
        ‖(chainSolventFactorAt k B Ω lam ⟨0, Nat.succ_le_of_lt k.pos⟩)⁻¹‖ :=
  (scalarEval_fundamentalPoly_eq_prod k hB hwp hV μ ▸ Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (norm_list_ofFn_prod_le _) (norm_nonneg _))

end CycleToFrontAndThmChain
/-! ### 5. Concrete `d = 3, b = 2` Non-Vacuity Witness -/
section NonVacuityWitness

private def chainWitnessLam : Fin 3 → Fin 2 → ℝ := ![![0, 1], ![2, 3], ![4, 5]]
private def chainWitnessOmega : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, 2], ![0, 1]], Matrix.of ![![1, 0], ![1, 1]]]

private lemma isUnit_of_det_ne_zero_fin2 {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det ≠ 0) :
    IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h)

private lemma eq_of_mul_left_eq_of_isUnit {b : ℕ} {S A H : Matrix (Fin b) (Fin b) ℝ}
    (hS : IsUnit S) (h : S * A = S * H) : A = H := by
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  rw [← Matrix.one_mul A, ← Matrix.nonsing_inv_mul S hdet, Matrix.mul_assoc, h,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]

private lemma fin2_b_eq {Om L D M : Matrix (Fin 2) (Fin 2) ℝ} (hL : L * Om = 1)
    (hM : L * D * Om = M) : Om⁻¹ * D * Om = M := by rw [Matrix.inv_eq_left_inv hL, hM]

private lemma chainWellPosed_fin3_of {B Ω : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ}
    {lam : Fin 3 → Fin 2 → ℝ} (hB : ∀ i, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hΩ : ∀ i, IsUnit (Ω i)) {S1 BH1 S0 : Matrix (Fin 2) (Fin 2) ℝ} (hS1 : B 1 - B 2 = S1)
    (hS1_det : S1.det ≠ 0) (hBH1 : S1 * BH1 = B 1 * S1)
    (hS0 : B 0 * (B 0 - B 2) - (B 0 - B 2) * BH1 = S0) (hS0_det : S0.det ≠ 0) :
    IsChainWellPosed B Ω lam ∧ chainBHat B Ω lam 1 = BH1 := by
  have hS2 : chainSolventFactor B Ω lam 2 = 1 := chainSolventFactor_last (by omega) B Ω lam
  have hBH2 : chainBHat B Ω lam 2 = B 2 := by
    simpa [hS2] using
      chainSolventFactor_mul_chainBHat (hB 2) (hΩ 2) (by rw [hS2]; exact isUnit_one)
  have hS1_eq : chainSolventFactor B Ω lam 1 = S1 := by
    rw [chainSolventFactor_def]; change chainInner B Ω lam 1 1 = S1
    rw [chainInner_succ B Ω lam 1 (by decide), chainInner_zero, Matrix.mul_one, Matrix.one_mul,
      show (⟨3 - 1 - 0, by omega⟩ : Fin 3) = 2 from rfl, hBH2, hS1]
  have hS1_u : IsUnit (chainSolventFactor B Ω lam 1) := isUnit_of_det_ne_zero_fin2 (by rwa [hS1_eq])
  have hBH1_eq : chainBHat B Ω lam 1 = BH1 := eq_of_mul_left_eq_of_isUnit hS1_u <| by
    rw [chainSolventFactor_mul_chainBHat (hB 1) (hΩ 1) hS1_u, hS1_eq, hBH1]
  have hS0_eq : chainSolventFactor B Ω lam 0 = S0 := by
    rw [chainSolventFactor_def]; change chainInner B Ω lam 0 2 = S0
    rw [chainInner_succ B Ω lam 0 (by decide), chainInner_succ B Ω lam 0 (by decide),
      chainInner_zero, Matrix.mul_one, Matrix.one_mul, show (⟨3 - 1 - 0, by omega⟩ : Fin 3) = 2
      from rfl, show (⟨3 - 1 - 1, by omega⟩ : Fin 3) = 1 from rfl, hBH2, hBH1_eq, hS0]
  have hS0_u : IsUnit (chainSolventFactor B Ω lam 0) := isUnit_of_det_ne_zero_fin2 (by rwa [hS0_eq])
  refine ⟨(isChainWellPosed_iff _ _ _).mpr ⟨hΩ, fun i ↦ ?_⟩, hBH1_eq⟩; fin_cases i
  exacts [hS0_u, hS1_u,
    by change IsUnit (chainSolventFactor B Ω lam 2); rw [hS2]; exact isUnit_one]

private lemma chainFin3Check {B Ω : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ} {lam : Fin 3 → Fin 2 → ℝ}
    (hB : ∀ i, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) (hΩ : ∀ i, IsUnit (Ω i))
    (S1 BH1 S0 : Matrix (Fin 2) (Fin 2) ℝ) (hS1 : ∀ r s, (B 1 - B 2) r s = S1 r s)
    (hS1_det : S1.det ≠ 0) (hBH1 : ∀ r s, (S1 * BH1) r s = (B 1 * S1) r s)
    (hS0 : ∀ r s, (B 0 * (B 0 - B 2) - (B 0 - B 2) * BH1) r s = S0 r s) (hS0_det : S0.det ≠ 0) :
    IsChainWellPosed B Ω lam ∧ chainBHat B Ω lam 1 = BH1 :=
  chainWellPosed_fin3_of hB hΩ (Matrix.ext hS1) hS1_det (Matrix.ext hBH1) (Matrix.ext hS0) hS0_det

private lemma chainTripleCheck {B Ω : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ} {lam : Fin 3 → Fin 2 → ℝ}
    (hB : ∀ i, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) (hΩ : ∀ i, IsUnit (Ω i))
    {k : Fin 3} (a b c : Fin 3) (h0 : cycleToFront k 0 = a) (h1 : cycleToFront k 1 = b)
    (h2 : cycleToFront k 2 = c) (S1 BH1 S0 : Matrix (Fin 2) (Fin 2) ℝ)
    (hS1 : ∀ r s, (B b - B c) r s = S1 r s) (hS1_det : S1.det ≠ 0)
    (hBH1 : ∀ r s, (S1 * BH1) r s = (B b * S1) r s)
    (hS0 : ∀ r s, (B a * (B a - B c) - (B a - B c) * BH1) r s = S0 r s) (hS0_det : S0.det ≠ 0) :
    IsChainWellPosed (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k) :=
  (chainWellPosed_fin3_of (fun _ ↦ hB _) (fun _ ↦ hΩ _)
    (by rw [h1, h2]; exact Matrix.ext hS1) hS1_det (by rw [h1]; exact Matrix.ext hBH1)
    (by rw [h0, h2]; exact Matrix.ext hS0) hS0_det).1

private noncomputable def chainWitnessB : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i ↦ (chainWitnessOmega i)⁻¹ * Matrix.diagonal (chainWitnessLam i) * chainWitnessOmega i

private lemma chainWitnessB_0 : chainWitnessB 0 = Matrix.of ![![0, -1], ![0, 1]] :=
  fin2_b_eq (L := Matrix.of ![![1, -1], ![0, 1]])
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [chainWitnessOmega, Matrix.mul_apply])
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [chainWitnessOmega, chainWitnessLam,
      Matrix.mul_apply, Matrix.vecMul])

private lemma chainWitnessB_1 : chainWitnessB 1 = Matrix.of ![![2, -2], ![0, 3]] :=
  fin2_b_eq (L := Matrix.of ![![1, -2], ![0, 1]])
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [chainWitnessOmega, Matrix.mul_apply])
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [chainWitnessOmega, chainWitnessLam,
      Matrix.mul_apply, Matrix.vecMul]; norm_num)

private lemma chainWitnessB_2 : chainWitnessB 2 = Matrix.of ![![4, 0], ![1, 5]] :=
  fin2_b_eq (L := Matrix.of ![![1, 0], ![-1, 1]])
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [chainWitnessOmega, Matrix.mul_apply])
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [chainWitnessOmega, chainWitnessLam,
      Matrix.mul_apply, Matrix.vecMul]; norm_num)

private lemma chainWitnessOmega_isUnit : ∀ i : Fin 3, IsUnit (chainWitnessOmega i) := fun i ↦ by
  fin_cases i <;> exact isUnit_of_det_ne_zero_fin2 (by simp [chainWitnessOmega, Matrix.det_fin_two])

private lemma chainWitnessLam_disj :
    ∀ i j : Fin 3, i ≠ j → ∀ r s : Fin 2, chainWitnessLam i r ≠ chainWitnessLam j s :=
  fun i j hij r s ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      fin_cases r <;> fin_cases s <;> simp [chainWitnessLam]

private lemma chainWitness_wp0_and :
    IsChainWellPosed chainWitnessB chainWitnessOmega chainWitnessLam ∧
      chainBHat chainWitnessB chainWitnessOmega chainWitnessLam 1 =
        Matrix.of ![![-1, -6], ![2, 6]] := by
  refine chainFin3Check (B := chainWitnessB) (fun _ ↦ rfl) chainWitnessOmega_isUnit
    (Matrix.of ![![-2, -2], ![-1, -2]]) (Matrix.of ![![-1, -6], ![2, 6]])
    (Matrix.of ![![-1, -14], ![6, 14]])
    ?_ (by simp [Matrix.det_fin_two]; norm_num) ?_ ?_ (by simp [Matrix.det_fin_two]; norm_num)
  all_goals
    intro r s; simp only [chainWitnessB_0, chainWitnessB_1, chainWitnessB_2]
    fin_cases r <;> fin_cases s <;> simp <;> norm_num

private lemma chainWitness_allCycle :
    IsAllCycleChainWellPosed chainWitnessB chainWitnessOmega chainWitnessLam := by
  rw [isAllCycleChainWellPosed_iff]; intro k; fin_cases k
  · change IsChainWellPosed (chainWitnessB ∘ cycleToFront ⟨0, by omega⟩)
      (chainWitnessOmega ∘ cycleToFront ⟨0, by omega⟩)
      (chainWitnessLam ∘ cycleToFront ⟨0, by omega⟩)
    rw [cycleToFront_zero (by omega : 1 ≤ 3), Equiv.Perm.coe_one, Function.comp_id,
      Function.comp_id, Function.comp_id]; exact chainWitness_wp0_and.1
  · refine chainTripleCheck (B := chainWitnessB) (fun _ ↦ rfl) chainWitnessOmega_isUnit 1 0 2
      (by decide) (by decide) (by decide) (Matrix.of ![![-4, -1], ![-1, -4]])
      (Matrix.of ![![-(1 / 3 : ℝ), -(4 / 3 : ℝ)], ![(1 / 3 : ℝ), (4 / 3 : ℝ)]])
      (Matrix.of ![![-(2 : ℝ), 0], ![-(8 / 3 : ℝ), -(14 / 3 : ℝ)]])
      ?_ (by simp [Matrix.det_fin_two]; norm_num) ?_ ?_ (by simp [Matrix.det_fin_two])
    all_goals
      intro r s; simp only [chainWitnessB_0, chainWitnessB_1, chainWitnessB_2]
      fin_cases r <;> fin_cases s <;> simp <;> norm_num
  · refine chainTripleCheck (B := chainWitnessB) (fun _ ↦ rfl) chainWitnessOmega_isUnit 2 0 1
      (by decide) (by decide) (by decide) (Matrix.of ![![-2, 1], ![0, -2]])
      (Matrix.of ![![0, -(1 / 2 : ℝ)], ![0, 1]]) (Matrix.of ![![8, 7], ![7, (21 / 2 : ℝ)]])
      ?_ (by simp [Matrix.det_fin_two]) ?_ ?_ (by simp [Matrix.det_fin_two]; norm_num)
    all_goals
      intro r s; simp only [chainWitnessB_0, chainWitnessB_1, chainWitnessB_2]
      fin_cases r <;> fin_cases s <;> simp <;> norm_num

private lemma chainWitness_isUnit_vandermonde : IsUnit (blockVandermonde chainWitnessB) :=
  isUnit_blockVandermonde_of_allCycleChainWellPosed (fun _ ↦ rfl) chainWitness_allCycle

/-- Concrete `d = 3, b = 2` non-vacuity witness with non-diagonal invertible `Ω i`, pairwise
disjoint spectra, non-commuting solvents `chainBHat B Ω lam 1 * B 2 ≠ B 2 * chainBHat B Ω lam 1`,
`IsAllCycleChainWellPosed B Ω lam`, invertible `blockVandermonde B`, and exact fundamental
polynomial representations `fundamentalPoly B k = chainPolyAt k B Ω lam` for all `k : Fin 3`. -/
theorem exists_chainOfSolvents_fin3_fin2_witness :
    ∃ (lam : Fin 3 → Fin 2 → ℝ) (Ω : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i
      (∀ i : Fin 3, IsUnit (Ω i)) ∧ (∃ i : Fin 3, Ω i ≠ Matrix.diagonal (Matrix.diag (Ω i))) ∧
        (∀ i j : Fin 3, i ≠ j → ∀ r s : Fin 2, lam i r ≠ lam j s) ∧
        IsAllCycleChainWellPosed B Ω lam ∧ IsUnit (blockVandermonde B) ∧
        chainBHat B Ω lam 1 * B 2 ≠ B 2 * chainBHat B Ω lam 1 ∧
        ∀ k : Fin 3, IsFundamentalPoly B k (chainPolyAt k B Ω lam) ∧
          fundamentalPoly B k = chainPolyAt k B Ω lam := by
  have hΩ_nondiag : ∃ i : Fin 3,
      chainWitnessOmega i ≠ Matrix.diagonal (Matrix.diag (chainWitnessOmega i)) :=
    ⟨0, fun h ↦ by have h01 := congrFun (congrFun h 0) 1; simp [chainWitnessOmega] at h01⟩
  have hnoncomm : chainBHat chainWitnessB chainWitnessOmega chainWitnessLam 1 * chainWitnessB 2 ≠
      chainWitnessB 2 * chainBHat chainWitnessB chainWitnessOmega chainWitnessLam 1 :=
    fun hcomm ↦ by
      have h00 := congrFun (congrFun hcomm 0) 0
      rw [chainWitness_wp0_and.2, chainWitnessB_2] at h00; simp at h00
  exact ⟨chainWitnessLam, chainWitnessOmega, chainWitnessOmega_isUnit, hΩ_nondiag,
    chainWitnessLam_disj, chainWitness_allCycle, chainWitness_isUnit_vandermonde, hnoncomm,
    fun k ↦ ⟨isFundamentalPoly_chainPolyAt k (fun _ ↦ rfl)
      ((isAllCycleChainWellPosed_iff _ _ _).mp chainWitness_allCycle k),
      fundamentalPoly_eq_chainPolyAt k (fun _ ↦ rfl)
        ((isAllCycleChainWellPosed_iff _ _ _).mp chainWitness_allCycle k)
        chainWitness_isUnit_vandermonde⟩⟩

end NonVacuityWitness

/-! ### 6. Literal Forward Chain-of-Solvents and Case-1 Counterexample -/

section LiteralChainCounterexample

private noncomputable def litChainBHatRev {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (t : Fin d) : Matrix (Fin b) (Fin b) ℝ :=
  let S := chainInnerStep (B t.rev) t.1
    (fun s _ ↦ litChainBHatRev B Ω lam ⟨t.1 - 1 - s, by omega⟩) t.1 le_rfl
  let Om := Ω t.rev * S; Om⁻¹ * Matrix.diagonal (lam t.rev) * Om
termination_by t.1

/-- Modified solvent matrix `\widehat{B}_i` in the literal forward chain-of-solvents recursion
(`arXiv_new.tex:403`). -/
noncomputable def litChainBHat {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) : Matrix (Fin b) (Fin b) ℝ :=
  litChainBHatRev B Ω lam i.rev

/-- Literal forward inner recurrence `S_{i,i+k}` in the chain-of-solvents construction
(`arXiv_new.tex:407`): `S_{i,i} = 1` and
`S_{i,i+k+1} = B_i S_{i,i+k} - S_{i,i+k} \widehat{B}_{i+k+1}`. -/
noncomputable def litChainInner {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) : ℕ → Matrix (Fin b) (Fin b) ℝ
  | 0 => 1
  | k + 1 => if hk : k < i.rev.1 then
      let prev := litChainInner B Ω lam i k
      have hk' : i.1 + k + 1 < d := by have := i.isLt; simp only [Fin.val_rev] at hk; omega
      B i * prev - prev * litChainBHat B Ω lam ⟨i.1 + k + 1, hk'⟩
    else 0

/-- Base case of the literal forward inner recurrence `litChainInner` at step `0`. -/
theorem litChainInner_zero {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) : litChainInner B Ω lam i 0 = 1 := by rfl

/-- Step recurrence for `litChainInner` when `k < i.rev.1`. -/
theorem litChainInner_succ {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) {k : ℕ} (hk : k < i.rev.1) :
    litChainInner B Ω lam i (k + 1) = B i * litChainInner B Ω lam i k -
      litChainInner B Ω lam i k * litChainBHat B Ω lam ⟨i.1 + k + 1, by
        have := i.isLt; simp only [Fin.val_rev] at hk; omega⟩ := by
  change (if _ : k < i.rev.1 then _ else 0) = _; split_ifs; rfl

/-- Accumulated solvent similarity factor `S_{i,d}` in the literal forward chain-of-solvents
(`arXiv_new.tex:405-407`). -/
noncomputable def litChainSolventFactor {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) : Matrix (Fin b) (Fin b) ℝ :=
  litChainInner B Ω lam i i.rev.1

/-- Transformed eigenvector matrix `\widehat{\Omega}_i = \Omega_i S_{i,d}` in the literal
forward chain-of-solvents (`arXiv_new.tex:402`). -/
noncomputable def litChainOmegaHat {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) : Matrix (Fin b) (Fin b) ℝ :=
  Ω i * litChainSolventFactor B Ω lam i

private lemma chainInnerStep_eq_litChainInner {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (t : Fin d) (k : ℕ) (hk : k ≤ t.1) :
    chainInnerStep (B t.rev) t.1
        (fun s _ ↦ litChainBHatRev B Ω lam ⟨t.1 - 1 - s, by omega⟩) k hk =
      litChainInner B Ω lam t.rev k := by
  induction k with
  | zero => simp [chainInnerStep, litChainInner_zero]
  | succ k ih =>
    have hkt : k < t.1 := Nat.lt_of_succ_le hk
    rw [chainInnerStep, litChainInner_succ B Ω lam t.rev (by simpa [Fin.rev_rev] using hkt),
      ih (Nat.le_of_succ_le hk)]
    congr 2; rw [litChainBHat]; congr 1; ext; simp [Fin.val_rev]; omega

/-- Conjugation expansion of `litChainBHat` in terms of `litChainOmegaHat`. -/
theorem litChainBHat_eq {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (i : Fin d) : litChainBHat B Ω lam i =
      (litChainOmegaHat B Ω lam i)⁻¹ * Matrix.diagonal (lam i) * litChainOmegaHat B Ω lam i := by
  rw [litChainBHat, litChainBHatRev]
  have hS := chainInnerStep_eq_litChainInner B Ω lam i.rev i.rev.1 le_rfl
  simp only [Fin.rev_rev] at hS ⊢; rw [hS]; rfl

/-- At the last node `d - 1`, `litChainSolventFactor` equals `1`. -/
theorem litChainSolventFactor_last {d b : ℕ} (hd : 1 ≤ d)
    (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : Fin d → Fin b → ℝ) :
    litChainSolventFactor B Ω lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 := by
  change litChainInner B Ω lam ⟨d - 1, _⟩ (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d).rev.1 = 1
  rw [show (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d).rev.1 = 0 by simp [Fin.val_rev]; omega,
    litChainInner_zero]

/-- Conjugation identity at any well-posed literal forward step:
`litChainSolventFactor B Ω lam i * litChainBHat B Ω lam i = B i * litChainSolventFactor B Ω lam i`.
-/
theorem litChainSolventFactor_mul_litChainBHat {d b : ℕ}
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ} {i : Fin d}
    (hB : B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) (hΩ : IsUnit (Ω i))
    (hS : IsUnit (litChainSolventFactor B Ω lam i)) :
    litChainSolventFactor B Ω lam i * litChainBHat B Ω lam i =
      B i * litChainSolventFactor B Ω lam i := by
  rw [litChainBHat_eq]
  change litChainSolventFactor B Ω lam i * ((Ω i * litChainSolventFactor B Ω lam i)⁻¹ *
    Matrix.diagonal (lam i) * (Ω i * litChainSolventFactor B Ω lam i)) = _
  rw [matrix_mul_inv_rev_of_isUnit hΩ hS, hB]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (litChainSolventFactor B Ω lam i),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS), Matrix.one_mul]

/-- Well-posedness predicate for the literal forward chain-of-solvents construction: all `Ω i`
and all `S_{i,d}` (`litChainSolventFactor B Ω lam i`) are invertible. -/
def IsLitChainWellPosed {d b : ℕ} (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) : Prop :=
  (∀ i : Fin d, IsUnit (Ω i)) ∧ (∀ i : Fin d, IsUnit (litChainSolventFactor B Ω lam i))

/-- Characterization of `IsLitChainWellPosed`. -/
@[grind =] theorem isLitChainWellPosed_iff {d b : ℕ}
    (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : Fin d → Fin b → ℝ) :
    IsLitChainWellPosed B Ω lam ↔
      (∀ i : Fin d, IsUnit (Ω i)) ∧ (∀ i : Fin d, IsUnit (litChainSolventFactor B Ω lam i)) :=
  Iff.rfl

/-- Recursive coefficient constructor for the literal ascending product of linear factors
`(\lambda I - \widehat{B}_2) \dotsb (\lambda I - \widehat{B}_d)` (0-based indices `1, ..., d - 1`).
-/
def litChainProdAux {d b : ℕ} (BHat : Fin d → Matrix (Fin b) (Fin b) ℝ) :
    (m : ℕ) → Fin (m + 1) → Matrix (Fin b) (Fin b) ℝ
  | 0 => fun _ ↦ 1
  | m + 1 => subRightMul (litChainProdAux BHat m)
      (if hm : 1 + m < d then BHat ⟨1 + m, hm⟩ else 0)

/-- Base case of `litChainProdAux` at length `0`. -/
theorem litChainProdAux_zero {d b : ℕ} (BHat : Fin d → Matrix (Fin b) (Fin b) ℝ) :
    litChainProdAux BHat 0 = fun _ ↦ 1 := by rfl

/-- Step recurrence for `litChainProdAux` when `1 + m < d`. -/
theorem litChainProdAux_succ_of_lt {d b : ℕ} (BHat : Fin d → Matrix (Fin b) (Fin b) ℝ) {m : ℕ}
    (hm : 1 + m < d) : litChainProdAux BHat (m + 1) =
      subRightMul (litChainProdAux BHat m) (BHat ⟨1 + m, hm⟩) := by
  change subRightMul (litChainProdAux BHat m)
      (if h : 1 + m < d then BHat ⟨1 + m, h⟩ else 0) = _
  split_ifs; rfl

/-- Scalar evaluation of `litChainProdAux BHat m` equals the ascending ordered matrix product. -/
theorem scalarEval_litChainProdAux {d b : ℕ} (BHat : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (m : ℕ) (hm : m ≤ d - 1) (μ : ℝ) : scalarEval (litChainProdAux BHat m) μ =
      (List.ofFn fun t : Fin m ↦ (μ • (1 : Matrix (Fin b) (Fin b) ℝ) -
        BHat ⟨1 + t.1, by omega⟩)).prod := by
  induction m with
  | zero =>
    simp only [litChainProdAux_zero, List.ofFn_zero, List.prod_nil]
    change (∑ i : Fin 1, μ ^ (i : ℕ) • (1 : Matrix (Fin b) (Fin b) ℝ)) = 1
    simp
  | succ m ih =>
    rw [litChainProdAux_succ_of_lt BHat (by omega), scalarEval_sub_right_mul,
      ih (Nat.le_of_succ_le hm), List.ofFn_succ', List.prod_concat]
    rfl

/-- Literal forward chain-of-solvents formula candidate for the `0`-th fundamental matrix
polynomial (`arXiv_new.tex`, Eq. `\eqref{eq:deffp1}`). -/
noncomputable def litChainPolyZero {d b : ℕ} (hd : 1 ≤ d)
    (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : Fin d → Fin b → ℝ) :
    Fin d → Matrix (Fin b) (Fin b) ℝ := fun r ↦
  litChainProdAux (litChainBHat B Ω lam) (d - 1) (Fin.cast (by omega) r) *
    (litChainSolventFactor B Ω lam ⟨0, hd⟩)⁻¹

/-- Scalar lambda-matrix evaluation of `litChainPolyZero` equals the literal ascending
linear-factor product multiplied on the right by `(litChainSolventFactor B Ω lam ⟨0, hd⟩)⁻¹`. -/
theorem scalarEval_litChainPolyZero_eq_prod {d b : ℕ} (hd : 1 ≤ d)
    (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : Fin d → Fin b → ℝ) (μ : ℝ) :
    scalarEval (litChainPolyZero hd B Ω lam) μ =
      (List.ofFn fun t : Fin (d - 1) ↦ (μ • 1 -
        litChainBHat B Ω lam ⟨1 + t.1, by omega⟩)).prod *
        (litChainSolventFactor B Ω lam ⟨0, hd⟩)⁻¹ := by
  change scalarEval (fun r ↦ litChainProdAux (litChainBHat B Ω lam) (d - 1)
    (Fin.cast (by omega) r) * (litChainSolventFactor B Ω lam ⟨0, hd⟩)⁻¹) μ = _
  rw [scalarEval_mul_right, scalarEval_cast,
    scalarEval_litChainProdAux (litChainBHat B Ω lam) (d - 1) le_rfl μ]

/-- **Case-1 counterexample for literal Lemma 3 and Theorem 1**: at `d = 3, b = 2`, on
`chainWitnessLam` and `chainWitnessOmega`,
all `Ω i` are invertible, spectra are pairwise disjoint, `blockVandermonde B` is invertible, and
all literal forward solvent factors `S_{i,d}` (`det S_{2,2} = 1`, `det S_{1,2} = 2`,
`det S_{0,2} = 80`) are invertible (`IsLitChainWellPosed B Ω lam`), yet `litChainPolyZero` fails
`IsFundamentalPoly B 0` and differs from `fundamentalPoly B 0` at `μ = 0`. -/
theorem exists_litChainPolyZero_ne_fundamentalPoly_zero :
    ∃ (lam : Fin 3 → Fin 2 → ℝ) (Ω : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i
      (∀ i : Fin 3, IsUnit (Ω i)) ∧
      (∀ i j : Fin 3, i ≠ j → ∀ r s : Fin 2, lam i r ≠ lam j s) ∧
      IsUnit (blockVandermonde B) ∧
      IsLitChainWellPosed B Ω lam ∧
      ¬ IsFundamentalPoly B 0 (litChainPolyZero (by decide : 1 ≤ 3) B Ω lam) ∧
      scalarEval (litChainPolyZero (by decide : 1 ≤ 3) B Ω lam) 0 ≠
        scalarEval (fundamentalPoly B 0) 0 := by
  let Ω := chainWitnessOmega; let lam := chainWitnessLam; let B := chainWitnessB
  have hB_eq : ∀ i : Fin 3, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i := fun _ ↦ rfl
  have hS2_lit : litChainSolventFactor B Ω lam 2 = 1 :=
    litChainSolventFactor_last (by omega) B Ω lam
  have hBH2_lit : litChainBHat B Ω lam 2 = B 2 := by
    simpa [hS2_lit] using litChainSolventFactor_mul_litChainBHat (hB_eq 2)
      (chainWitnessOmega_isUnit 2) (by rw [hS2_lit]; exact isUnit_one)
  have hS1_lit : litChainSolventFactor B Ω lam 1 = Matrix.of ![![-2, -2], ![-1, -2]] := by
    change litChainInner B Ω lam 1 1 = _
    rw [litChainInner_succ B Ω lam 1 (by decide), litChainInner_zero, Matrix.mul_one,
      Matrix.one_mul, show (⟨(1 : Fin 3).1 + 0 + 1, by decide⟩ : Fin 3) = 2 from rfl, hBH2_lit]
    ext r s; simp only [B, chainWitnessB_1, chainWitnessB_2]; fin_cases r <;> fin_cases s <;>
      simp <;> norm_num
  have hS1_lit_u : IsUnit (litChainSolventFactor B Ω lam 1) :=
    isUnit_of_det_ne_zero_fin2 (by rw [hS1_lit]; simp [Matrix.det_fin_two]; norm_num)
  have hBH1_lit : litChainBHat B Ω lam 1 = Matrix.of ![![-1, -6], ![2, 6]] :=
    eq_of_mul_left_eq_of_isUnit hS1_lit_u <| by
      rw [litChainSolventFactor_mul_litChainBHat (hB_eq 1) (chainWitnessOmega_isUnit 1) hS1_lit_u,
        hS1_lit]
      ext r s; simp only [B, chainWitnessB_1]; fin_cases r <;> fin_cases s <;> simp <;> norm_num
  have hS0_lit : litChainSolventFactor B Ω lam 0 = Matrix.of ![![-7, -20], ![11, 20]] := by
    change litChainInner B Ω lam 0 2 = _
    rw [litChainInner_succ B Ω lam 0 (by decide), litChainInner_succ B Ω lam 0 (by decide),
      litChainInner_zero, Matrix.mul_one, Matrix.one_mul,
      show (⟨(0 : Fin 3).1 + 0 + 1, by decide⟩ : Fin 3) = 1 from rfl,
      show (⟨(0 : Fin 3).1 + 1 + 1, by decide⟩ : Fin 3) = 2 from rfl, hBH1_lit, hBH2_lit]
    ext r s; simp only [B, chainWitnessB_0, chainWitnessB_2]; fin_cases r <;> fin_cases s <;>
      simp <;> norm_num
  have hS0_lit_u : IsUnit (litChainSolventFactor B Ω lam 0) :=
    isUnit_of_det_ne_zero_fin2 (by rw [hS0_lit]; simp [Matrix.det_fin_two]; norm_num)
  have hlit_wp : IsLitChainWellPosed B Ω lam :=
    (isLitChainWellPosed_iff _ _ _).mpr ⟨chainWitnessOmega_isUnit, fun i ↦ by
      fin_cases i
      · exact hS0_lit_u
      · exact hS1_lit_u
      · change IsUnit (litChainSolventFactor B Ω lam 2); rw [hS2_lit]; exact isUnit_one⟩
  have hS0_lit_inv : (litChainSolventFactor B Ω lam 0)⁻¹ =
      Matrix.of ![![(1 / 4 : ℝ), (1 / 4 : ℝ)], ![-(11 / 80 : ℝ), -(7 / 80 : ℝ)]] :=
    Matrix.inv_eq_right_inv <| by
      rw [hS0_lit]; ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply] <;> norm_num
  have hS2_rep : chainSolventFactor B Ω lam 2 = 1 := chainSolventFactor_last (by omega) B Ω lam
  have hBH2_rep : chainBHat B Ω lam 2 = B 2 := by
    simpa [hS2_rep] using chainSolventFactor_mul_chainBHat (hB_eq 2)
      (chainWitnessOmega_isUnit 2) (by rw [hS2_rep]; exact isUnit_one)
  have hS0_rep : chainSolventFactor B Ω lam 0 = Matrix.of ![![-1, -14], ![6, 14]] := by
    rw [chainSolventFactor_def]; change chainInner B Ω lam 0 2 = _
    rw [chainInner_succ B Ω lam 0 (by decide), chainInner_succ B Ω lam 0 (by decide),
      chainInner_zero, Matrix.mul_one, Matrix.one_mul,
      show (⟨3 - 1 - 0, by omega⟩ : Fin 3) = 2 from rfl,
      show (⟨3 - 1 - 1, by omega⟩ : Fin 3) = 1 from rfl,
      hBH2_rep, chainWitness_wp0_and.2]
    ext r s; simp only [B, chainWitnessB_0, chainWitnessB_2]; fin_cases r <;> fin_cases s <;>
      simp <;> norm_num
  have hS0_rep_inv : (chainSolventFactor B Ω lam 0)⁻¹ =
      Matrix.of ![![(1 / 5 : ℝ), (1 / 5 : ℝ)], ![-(3 / 35 : ℝ), -(1 / 70 : ℝ)]] :=
    Matrix.inv_eq_right_inv <| by
      rw [hS0_rep]; ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply] <;> norm_num
  have hne : scalarEval (litChainPolyZero (by decide : 1 ≤ 3) B Ω lam) 0 ≠
      scalarEval (fundamentalPoly B 0) 0 := by
    intro heq
    have hL := scalarEval_litChainPolyZero_eq_prod (by decide : 1 ≤ 3) B Ω lam 0
    have hR := scalarEval_fundamentalPoly_zero_eq_prod (by decide : 1 ≤ 3) hB_eq
      chainWitness_wp0_and.1 chainWitness_isUnit_vandermonde 0
    have h00 := congrFun (congrFun (hL.symm.trans (heq.trans hR)) 0) 0
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one,
      zero_smul, zero_sub, neg_mul_neg] at h00
    change (((litChainBHat B Ω lam 1 * litChainBHat B Ω lam 2) *
        (litChainSolventFactor B Ω lam 0)⁻¹) 0 0) =
      (((chainBHat B Ω lam 2 * chainBHat B Ω lam 1) *
        (chainSolventFactor B Ω lam 0)⁻¹) 0 0) at h00
    rw [hBH1_lit, hBH2_lit, hS0_lit_inv, hBH2_rep, chainWitness_wp0_and.2, hS0_rep_inv] at h00
    simp [B, chainWitnessB_2, Matrix.mul_apply] at h00
    norm_num at h00
  have hnotfp : ¬ IsFundamentalPoly B 0 (litChainPolyZero (by decide : 1 ≤ 3) B Ω lam) :=
    fun hfp ↦ hne (congrArg (fun F ↦ scalarEval F 0)
      (fundamentalPoly_eq_of_isFundamentalPoly chainWitness_isUnit_vandermonde hfp).symm)
  exact ⟨lam, Ω, chainWitnessOmega_isUnit, chainWitnessLam_disj, chainWitness_isUnit_vandermonde,
    hlit_wp, hnotfp, hne⟩

end LiteralChainCounterexample

end Papers.arxiv_2507_10144
