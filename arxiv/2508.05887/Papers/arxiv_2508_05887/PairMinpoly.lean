module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Nicola Bastianello,
   Themistoklis Charalambous, Karl H. Johansson, "Distributed Optimization and Learning for
   Automated Stepsize Selection with Finite Time Coordination", arXiv:2508.05887 (v1),
   https://arxiv.org/abs/2508.05887, DOI: https://doi.org/10.1109/CDC57313.2025.11312517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Charpoly.Minpoly
public import Papers.arxiv_2508_05887.RatioConsensus

/-!
# Minimal Polynomial of a Matrix Pair, Linear Recurrence, and Quotient Polynomial

This module formalizes the first part of Section III.B (Definition 1 and Equations (2)–(4)) of
`arXiv:2508.05887v1`:

1. **Minimal polynomial of a matrix pair (Definition 1)**:
   For a weight matrix $P \in \mathbb{R}^{V \times V}$ and node $v_i \in V$, we define the minimal
   polynomial `pairMinpoly P i` ($q_i(s) = s^{M_i+1} + \sum_{j=0}^{M_i} \alpha_j^{(i)} s^j$) of
   the matrix pair $[P, e_i^\top]$ as the unique monic polynomial of lowest degree $M_i + 1$
   (`pairMinpolyDeg P i + 1`) satisfying $e_i^\top q_i(P) = 0$, proving $1 \le M_i + 1 \le |V|$.
2. **Linear recurrence, $z$-transform rational representation, and quotient polynomial $p_i(z)$
   (Equations (2)–(4))**:
   We prove the time-shifted linear recurrence $\sum_{j=0}^{M_i+1} \alpha_j^{(i)} w_i^{[t+j]} = 0$
   (Equation (2)) for $w^{[t]} = P^t w^{[0]}$, the $z$-transform numerator/denominator
   rational representation $W_i(z)$ (Equation (3)), the root condition $q_i(1) = 0$ for
   primitive column-stochastic $P$, and the exact factorization $q_i(z) = (z - 1) p_i(z)$ defining
   $p_i(z) = \sum_{j=0}^{M_i} \beta_j^{(i)} z^j$ (`ftercPoly P i`, `ftercBeta P i`, Equation (4))
   with leading coefficient $\beta_{M_i}^{(i)} = 1$.

## Main declarations

- `Papers.«arxiv-2508.05887».pairMinpoly`,
  `Papers.«arxiv-2508.05887».pairMinpolyDeg`,
  `Papers.«arxiv-2508.05887».pairMinpoly_monic`,
  `Papers.«arxiv-2508.05887».single_vecMul_aeval_pairMinpoly`,
  `Papers.«arxiv-2508.05887».pairMinpoly_dvd_iff`,
  `Papers.«arxiv-2508.05887».pairMinpoly_unique`,
  `Papers.«arxiv-2508.05887».natDegree_pairMinpoly_eq_succ`,
  `Papers.«arxiv-2508.05887».natDegree_pairMinpoly_le_card`,
  `Papers.«arxiv-2508.05887».pairMinpolyDeg_succ_le_card`
- `Papers.«arxiv-2508.05887».sum_pairMinpoly_coeff_ratioConsensusY_eq_zero`,
  `Papers.«arxiv-2508.05887».zTransformNum`,
  `Papers.«arxiv-2508.05887».zTransformRat`,
  `Papers.«arxiv-2508.05887».ftercPoly`,
  `Papers.«arxiv-2508.05887».ftercBeta`,
  `Papers.«arxiv-2508.05887».pairMinpoly_eq_X_sub_one_mul_ftercPoly`,
  `Papers.«arxiv-2508.05887».ftercBeta_top_eq_one`,
  `Papers.«arxiv-2508.05887».single_vecMul_aeval_ftercPoly_vecMul`,
  `Papers.«arxiv-2508.05887».eval_pairMinpoly_ne_zero_of_one_lt_abs`,
  `Papers.«arxiv-2508.05887».hasSum_ratioConsensusY_mul_inv_pow_eq_zTransformRat`

## Source correspondence

- `main_old7_UPLOAD_Arxiv.tex` (`arXiv:2508.05887v1`):
  - Section III.B, Definition 1 (lines 317–321): `pairMinpoly`, `pairMinpolyDeg`,
    `pairMinpoly_monic`, `single_vecMul_aeval_pairMinpoly`, `pairMinpoly_unique`.
  - Section III.B, Equation (2) (lines 323–327):
    `sum_pairMinpoly_coeff_ratioConsensusY_eq_zero`.
  - Section III.B, Equation (3) (lines 328–334):
    `zTransformNum`, `zTransformRat`, `eval_pairMinpoly_ne_zero_of_one_lt_abs`,
    `hasSum_ratioConsensusY_mul_inv_pow_eq_zTransformRat`.
  - Section III.B, Equation (4) (lines 334–338, 423):
    `ftercPoly`, `ftercBeta`, `pairMinpoly_eq_X_sub_one_mul_ftercPoly`, `ftercBeta_top_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2508_05887

open Finset Matrix Module Polynomial
open scoped Matrix

/-! ### 1. Minimal Polynomial of a Matrix Pair $[P, e_i^\top]$ (Definition 1) -/

section MinimalPolynomialOfPair

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The transpose linear endomorphism $v \mapsto P^\top v$ on $\mathbb{R}^V$. -/
noncomputable abbrev transposeEnd (P : Matrix V V ℝ) : Module.End ℝ (V → ℝ) :=
  Matrix.toLin' Pᵀ

private lemma transposeEnd_pow_apply (P : Matrix V V ℝ) (n : ℕ) (v : V → ℝ) :
    ((transposeEnd P) ^ n) v = (Pᵀ ^ n) *ᵥ v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, transposeEnd,
      toLin'_apply, mulVec_mulVec]

private lemma aeval_transpose (P : Matrix V V ℝ) (q : ℝ[X]) :
    aeval Pᵀ q = (aeval P q)ᵀ := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add, map_add, hp, hr, transpose_add]
  | monomial n a =>
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, transpose_pow]

private lemma toLin'_transpose_aeval_single (P : Matrix V V ℝ) (q : ℝ[X]) (i : V) :
    aeval (transposeEnd P) q (Pi.single i (1 : ℝ)) =
      Pi.single i (1 : ℝ) ᵥ* aeval P q := by
  have hmul : ∀ v : V → ℝ, aeval (transposeEnd P) q v = (aeval Pᵀ q) *ᵥ v := by
    intro v
    induction q using Polynomial.induction_on' with
    | add p r hp hr =>
      rw [map_add, map_add, LinearMap.add_apply, hp, hr, add_mulVec]
    | monomial n a =>
      simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, transposeEnd_pow_apply, smul_mulVec]
  rw [hmul, aeval_transpose, mulVec_transpose]

private lemma isCyclicVector_restrict_krylov {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : Module.End ℝ M) (v : M) :
    Module.End.IsCyclicVector (f.restrict (f.krylovSubmodule_mem_invtSubmodule v))
      ⟨v, f.mem_krylovSubmodule_self v⟩ := by
  let g : Module.End ℝ (f.krylovSubmodule v) :=
    f.restrict (f.krylovSubmodule_mem_invtSubmodule v)
  let v₀ : f.krylovSubmodule v := ⟨v, f.mem_krylovSubmodule_self v⟩
  rw [Module.End.isCyclicVector_iff_span_eq_top, eq_top_iff]
  have hpow_coe : ∀ n : ℕ, ((g ^ n) v₀ : M) = (f ^ n) v := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact congr_arg f ih
  have hmem_all : ∀ p : ℝ[X],
      (⟨aeval f p v, Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨p, rfl⟩⟩ :
        f.krylovSubmodule v) ∈
        Submodule.span ℝ (Set.range fun n : ℕ ↦ (g ^ n) v₀) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hadd : (⟨aeval f (p + q) v,
          Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨p + q, rfl⟩⟩ :
            f.krylovSubmodule v) =
          ⟨aeval f p v, Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨p, rfl⟩⟩ +
          ⟨aeval f q v, Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨q, rfl⟩⟩ := by
        ext
        simp
      rw [hadd]
      exact add_mem hp hq
    | monomial n a =>
      have hmon : (⟨aeval f (monomial n a) v,
          Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨monomial n a, rfl⟩⟩ :
            f.krylovSubmodule v) =
          a • (g ^ n) v₀ := by
        ext
        simp [Algebra.algebraMap_eq_smul_one, hpow_coe]
      rw [hmon]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨n, rfl⟩)
  rintro ⟨x, hx⟩ -
  obtain ⟨p, rfl⟩ := Module.End.mem_krylovSubmodule_iff_exists_aeval.mp hx
  exact hmem_all p

/-- The restricted Krylov endomorphism associated to the matrix pair $[P, e_i^\top]$. -/
noncomputable def pairKrylovEnd (P : Matrix V V ℝ) (i : V) :
    Module.End ℝ ((transposeEnd P).krylovSubmodule (Pi.single i (1 : ℝ))) :=
  (transposeEnd P).restrict
    ((transposeEnd P).krylovSubmodule_mem_invtSubmodule (Pi.single i (1 : ℝ)))

/-- **Definition 1 (Minimal Polynomial of a Matrix Pair $[P, e_i^\top]$)**:
For a square matrix $P \in \mathbb{R}^{V \times V}$ and node $v_i \in V$, `pairMinpoly P i` is
the unique monic polynomial $q_i(s)$ of lowest degree satisfying $e_i^\top q_i(P) = 0$. -/
noncomputable def pairMinpoly (P : Matrix V V ℝ) (i : V) : ℝ[X] :=
  minpoly ℝ (pairKrylovEnd P i)

/-- Definitional unfolding of `pairMinpoly`. -/
lemma pairMinpoly_def (P : Matrix V V ℝ) (i : V) :
    pairMinpoly P i = minpoly ℝ (pairKrylovEnd P i) := rfl

/-- The degree offset $M_i = \deg(q_i) - 1$ of the minimal polynomial $q_i(s)$ of $[P, e_i^\top]$,
so that $\deg(q_i) = M_i + 1$ as in Definition 1 (`arXiv:2508.05887v1`, line 319). -/
noncomputable def pairMinpolyDeg (P : Matrix V V ℝ) (i : V) : ℕ :=
  (pairMinpoly P i).natDegree - 1

/-- Definitional unfolding of `pairMinpolyDeg`. -/
lemma pairMinpolyDeg_def (P : Matrix V V ℝ) (i : V) :
    pairMinpolyDeg P i = (pairMinpoly P i).natDegree - 1 := rfl

/-- The minimal polynomial $q_i(s)$ of $[P, e_i^\top]$ is monic. -/
theorem pairMinpoly_monic (P : Matrix V V ℝ) (i : V) : (pairMinpoly P i).Monic :=
  minpoly.monic (LinearMap.isIntegral (pairKrylovEnd P i))

/-- The minimal polynomial $q_i(s)$ is nonzero. -/
theorem pairMinpoly_ne_zero (P : Matrix V V ℝ) (i : V) : pairMinpoly P i ≠ 0 :=
  (pairMinpoly_monic P i).ne_zero

/-- A polynomial $q \in \mathbb{R}[X]$ annihilates `pairKrylovEnd P i` if and only if
$e_i^\top q(P) = 0$. -/
theorem aeval_pairKrylovEnd_eq_zero_iff (P : Matrix V V ℝ) (i : V) (q : ℝ[X]) :
    aeval (pairKrylovEnd P i) q = 0 ↔ Pi.single i (1 : ℝ) ᵥ* aeval P q = 0 := by
  let v₀ : (transposeEnd P).krylovSubmodule (Pi.single i (1 : ℝ)) :=
    ⟨Pi.single i (1 : ℝ), (transposeEnd P).mem_krylovSubmodule_self _⟩
  have hcyc : (pairKrylovEnd P i).IsCyclicVector v₀ :=
    isCyclicVector_restrict_krylov (transposeEnd P) (Pi.single i (1 : ℝ))
  rw [hcyc.aeval_eq_zero_iff_krylovEval_eq_zero]
  have hcomm : ((transposeEnd P).krylovSubmodule (Pi.single i (1 : ℝ))).subtype ∘ₗ
      pairKrylovEnd P i =
      transposeEnd P ∘ₗ
        ((transposeEnd P).krylovSubmodule (Pi.single i (1 : ℝ))).subtype := by
    ext y
    rfl
  have hev : ((pairKrylovEnd P i).krylovEval v₀ q : V → ℝ) =
      aeval (transposeEnd P) q (Pi.single i (1 : ℝ)) := by
    simpa only [LinearMap.comp_apply, Submodule.coe_subtype, Module.End.krylovEval_apply] using
      LinearMap.congr_fun (Module.End.comp_krylovEval_of_intertwine hcomm v₀) q
  rw [← Submodule.coe_eq_zero, hev, toLin'_transpose_aeval_single]

/-- The minimal polynomial $q_i(s)$ of $[P, e_i^\top]$ satisfies $e_i^\top q_i(P) = 0$. -/
theorem single_vecMul_aeval_pairMinpoly (P : Matrix V V ℝ) (i : V) :
    Pi.single i (1 : ℝ) ᵥ* aeval P (pairMinpoly P i) = 0 :=
  (aeval_pairKrylovEnd_eq_zero_iff P i (pairMinpoly P i)).mp (minpoly.aeval ℝ (pairKrylovEnd P i))

/-- Entrywise form of $e_i^\top q_i(P) = 0$: the $i$-th row of $q_i(P)$ vanishes. -/
@[simp] theorem aeval_pairMinpoly_apply (P : Matrix V V ℝ) (i j : V) :
    (aeval P (pairMinpoly P i)) i j = 0 := by
  have h := congrFun (single_vecMul_aeval_pairMinpoly P i) j
  simpa [vecMul, dotProduct, Pi.single_apply] using h

/-- For any polynomial $q \in \mathbb{R}[X]$, $q_i \mid q$ if and only if $e_i^\top q(P) = 0$. -/
theorem pairMinpoly_dvd_iff (P : Matrix V V ℝ) (i : V) (q : ℝ[X]) :
    pairMinpoly P i ∣ q ↔ Pi.single i (1 : ℝ) ᵥ* aeval P q = 0 := by
  rw [← aeval_pairKrylovEnd_eq_zero_iff, pairMinpoly, ← RingHom.mem_ker,
    minpoly.ker_aeval_eq_span_minpoly, Ideal.mem_span_singleton]

/-- **Uniqueness in Definition 1**: Any monic polynomial $q \in \mathbb{R}[X]$ satisfying
$e_i^\top q(P) = 0$ and $\deg(q) \le \deg(q_i)$ equals `pairMinpoly P i`. -/
theorem pairMinpoly_unique {P : Matrix V V ℝ} {i : V} {q : ℝ[X]} (hq_monic : q.Monic)
    (hq_ann : Pi.single i (1 : ℝ) ᵥ* aeval P q = 0)
    (hq_deg : q.natDegree ≤ (pairMinpoly P i).natDegree) :
    q = pairMinpoly P i :=
  Polynomial.eq_of_monic_of_dvd_of_natDegree_le (pairMinpoly_monic P i) hq_monic
    ((pairMinpoly_dvd_iff P i q).mpr hq_ann) hq_deg

/-- The minimal polynomial $q_i(s)$ of $[P, e_i^\top]$ has strictly positive degree. -/
theorem natDegree_pairMinpoly_pos (P : Matrix V V ℝ) (i : V) :
    0 < (pairMinpoly P i).natDegree := by
  let v₀ : (transposeEnd P).krylovSubmodule (Pi.single i (1 : ℝ)) :=
    ⟨Pi.single i (1 : ℝ), (transposeEnd P).mem_krylovSubmodule_self (Pi.single i (1 : ℝ))⟩
  have hne : v₀ ≠ 0 := by
    intro h
    have hval : (v₀ : V → ℝ) i = 0 := congrFun (congrArg Subtype.val h) i
    simp [v₀] at hval
  have : Nontrivial ((transposeEnd P).krylovSubmodule (Pi.single i (1 : ℝ))) :=
    ⟨⟨v₀, 0, hne⟩⟩
  exact LinearMap.natDegree_minpoly_pos (pairKrylovEnd P i)

/-- In the notation of Definition 1, $\deg(q_i) = M_i + 1$ (`pairMinpolyDeg P i + 1`). -/
theorem natDegree_pairMinpoly_eq_succ (P : Matrix V V ℝ) (i : V) :
    (pairMinpoly P i).natDegree = pairMinpolyDeg P i + 1 := by
  have hpos := natDegree_pairMinpoly_pos P i
  rw [pairMinpolyDeg]
  omega

/-- The minimal polynomial $q_i(s)$ of $[P, e_i^\top]$ divides the characteristic polynomial
of $P$. -/
theorem pairMinpoly_dvd_charpoly (P : Matrix V V ℝ) (i : V) :
    pairMinpoly P i ∣ P.charpoly := by
  rw [pairMinpoly_dvd_iff, Matrix.aeval_self_charpoly, vecMul_zero]

/-- The degree $M_i + 1$ of $q_i(s)$ is at most $|V|$. -/
theorem natDegree_pairMinpoly_le_card (P : Matrix V V ℝ) (i : V) :
    (pairMinpoly P i).natDegree ≤ Fintype.card V := by
  have hdvd := pairMinpoly_dvd_charpoly P i
  have hle := Polynomial.natDegree_le_of_dvd hdvd (Matrix.charpoly_monic P).ne_zero
  rwa [Matrix.charpoly_natDegree_eq_dim] at hle

/-- In the notation of Definition 1, $M_i + 1 \le |V|$. -/
theorem pairMinpolyDeg_succ_le_card (P : Matrix V V ℝ) (i : V) :
    pairMinpolyDeg P i + 1 ≤ Fintype.card V := by
  rw [← natDegree_pairMinpoly_eq_succ]
  exact natDegree_pairMinpoly_le_card P i

end MinimalPolynomialOfPair

/-! ### 2. Recurrence, $z$-Transform, and Quotient Polynomial $p_i(z)$ (Equations (2)–(4)) -/

section RecurrenceAndQuotientPoly

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any polynomial $q \in \mathbb{R}[X]$ and trajectory $w^{[t]} = P^t w^{[0]}$, the
time-shifted linear combination $\sum_{j=0}^{\deg q} q_j w_i^{[t+j]}$ equals the $i$-th component
of $q(P) w^{[t]}$. -/
theorem sum_coeff_ratioConsensusY_eq_aeval_mulVec (P : Matrix V V ℝ) (q : ℝ[X])
    (w0 : V → ℝ) (t : ℕ) (i : V) :
    ∑ j ∈ range (q.natDegree + 1), q.coeff j * ratioConsensusY P w0 (t + j) i =
      (aeval P q *ᵥ ratioConsensusY P w0 t) i := by
  have hpow : ∀ j : ℕ, ratioConsensusY P w0 (t + j) = (P ^ j) *ᵥ ratioConsensusY P w0 t := by
    intro j
    rw [ratioConsensusY_def, ratioConsensusY_def, add_comm t j, pow_add, mulVec_mulVec]
  simp_rw [hpow]
  rw [aeval_eq_sum_range]
  simp only [mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, sum_mul, mul_assoc]

/-- **Equation (2)**:
For the iteration $w^{[t+1]} = P w^{[t]}$ (`ratioConsensusY P w0`), the node trajectory $w_i^{[t]}$
satisfies the linear recurrence $\sum_{j=0}^{M_i+1} \alpha_j^{(i)} w_i^{[t+j]} = 0$ for all
$t \in \mathbb{N}$, where $\alpha_j^{(i)} = (\mathrm{pairMinpoly}\ P\ i).\mathrm{coeff}\ j$. -/
theorem sum_pairMinpoly_coeff_ratioConsensusY_eq_zero (P : Matrix V V ℝ) (w0 : V → ℝ)
    (i : V) (t : ℕ) :
    ∑ j ∈ range (pairMinpolyDeg P i + 2),
        (pairMinpoly P i).coeff j * ratioConsensusY P w0 (t + j) i = 0 := by
  have hdeg : pairMinpolyDeg P i + 2 = (pairMinpoly P i).natDegree + 1 := by
    rw [natDegree_pairMinpoly_eq_succ]
  rw [hdeg, sum_coeff_ratioConsensusY_eq_aeval_mulVec]
  simp [mulVec, dotProduct, aeval_pairMinpoly_apply]

/-- The leading coefficient $\alpha_{M_i+1}^{(i)}$ of `pairMinpoly P i` equals $1$. -/
@[simp] theorem pairMinpoly_coeff_succ_deg (P : Matrix V V ℝ) (i : V) :
    (pairMinpoly P i).coeff (pairMinpolyDeg P i + 1) = 1 := by
  rw [← natDegree_pairMinpoly_eq_succ, ← Polynomial.leadingCoeff,
    (pairMinpoly_monic P i).leadingCoeff]

/-- The numerator polynomial $\sum_{j=1}^{M_i+1} \alpha_j^{(i)} \sum_{\ell=0}^{j-1} w_i^{[\ell]}
z^{j-\ell}$ of the $z$-transform $W_i(z)$ in Equation (3). -/
noncomputable def zTransformNum (P : Matrix V V ℝ) (w0 : V → ℝ) (i : V) : ℝ[X] :=
  ∑ j ∈ Icc 1 (pairMinpolyDeg P i + 1),
    C ((pairMinpoly P i).coeff j) *
      ∑ ℓ ∈ range j, C (ratioConsensusY P w0 ℓ i) * X ^ (j - ℓ)

/-- Definitional unfolding of `zTransformNum`. -/
lemma zTransformNum_def (P : Matrix V V ℝ) (w0 : V → ℝ) (i : V) :
    zTransformNum P w0 i =
      ∑ j ∈ Icc 1 (pairMinpolyDeg P i + 1),
        C ((pairMinpoly P i).coeff j) *
          ∑ ℓ ∈ range j, C (ratioConsensusY P w0 ℓ i) * X ^ (j - ℓ) := rfl

/-- **Equation (3)**:
The rational $z$-transform function $W_i(z) = \frac{\sum_{j=1}^{M_i+1} \alpha_j^{(i)}
\sum_{\ell=0}^{j-1} w_i^{[\ell]} z^{j-\ell}}{q_i(z)}$. -/
noncomputable def zTransformRat (P : Matrix V V ℝ) (w0 : V → ℝ) (i : V) (z : ℝ) : ℝ :=
  (zTransformNum P w0 i).eval z / (pairMinpoly P i).eval z

/-- Definitional unfolding of `zTransformRat`. -/
lemma zTransformRat_def (P : Matrix V V ℝ) (w0 : V → ℝ) (i : V) (z : ℝ) :
    zTransformRat P w0 i z = (zTransformNum P w0 i).eval z / (pairMinpoly P i).eval z := rfl

/-- **Equation (4)**:
The quotient polynomial $p_i(z) \triangleq \frac{q_i(z)}{z - 1} =
\sum_{j=0}^{M_i} \beta_j^{(i)} z^j$ obtained by dividing `pairMinpoly P i` by $z - 1$. -/
noncomputable def ftercPoly (P : Matrix V V ℝ) (i : V) : ℝ[X] :=
  pairMinpoly P i /ₘ (X - 1)

/-- Definitional unfolding of `ftercPoly`. -/
lemma ftercPoly_def (P : Matrix V V ℝ) (i : V) :
    ftercPoly P i = pairMinpoly P i /ₘ (X - 1) := rfl

/-- The coefficient vector $\bm{\beta}_i = [\beta_i^{[0]}, \ldots, \beta_i^{[M_i]}]^\top$ of
$p_i(z)$ defined in Equation (4). -/
noncomputable def ftercBeta (P : Matrix V V ℝ) (i : V) :
    Fin (pairMinpolyDeg P i + 1) → ℝ :=
  fun j : Fin (pairMinpolyDeg P i + 1) ↦ (ftercPoly P i).coeff (j : ℕ)

/-- Definitional unfolding of `ftercBeta`. -/
lemma ftercBeta_def (P : Matrix V V ℝ) (i : V) :
    ftercBeta P i = fun j : Fin (pairMinpolyDeg P i + 1) ↦ (ftercPoly P i).coeff (j : ℕ) := rfl

/-- Evaluation of `ftercBeta P i` at index `j`. -/
@[simp, grind =] theorem ftercBeta_apply (P : Matrix V V ℝ) (i : V)
    (j : Fin (pairMinpolyDeg P i + 1)) :
    ftercBeta P i j = (ftercPoly P i).coeff (j : ℕ) := rfl

/-- The polynomial `ftercPoly P i` has degree $M_i = \mathrm{pairMinpolyDeg}\ P\ i$. -/
theorem natDegree_ftercPoly (P : Matrix V V ℝ) (i : V) :
    (ftercPoly P i).natDegree = pairMinpolyDeg P i := by
  have hmon : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  have hdeg : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
  rw [ftercPoly, Polynomial.natDegree_divByMonic (pairMinpoly P i) hmon, hdeg, pairMinpolyDeg]

/-- Evaluating $p_i(z)$ at $z = 1$ gives the sum of coefficients $\mathbf{1}^\top \bm{\beta}_i$. -/
theorem eval_one_ftercPoly_eq_sum_ftercBeta (P : Matrix V V ℝ) (i : V) :
    (ftercPoly P i).eval 1 = ∑ j : Fin (pairMinpolyDeg P i + 1), ftercBeta P i j := by
  rw [Polynomial.eval_eq_sum_range, natDegree_ftercPoly, ← Fin.sum_univ_eq_sum_range]
  simp [ftercBeta]

/-- The row vector $e_i^\top p_i(P)$ is nonzero (by degree minimality of $q_i$). -/
theorem single_vecMul_aeval_ftercPoly_ne_zero (P : Matrix V V ℝ) (i : V) :
    Pi.single i (1 : ℝ) ᵥ* aeval P (ftercPoly P i) ≠ 0 := by
  intro hzero
  have hdvd := (pairMinpoly_dvd_iff P i (ftercPoly P i)).mpr hzero
  have hne : ftercPoly P i ≠ 0 := by
    have hmon : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
    have hdeg : (X - 1 : ℝ[X]).degree ≤ (pairMinpoly P i).degree := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero,
        Polynomial.degree_eq_natDegree (pairMinpoly_ne_zero P i)]
      have h1 : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
      rw [h1]
      exact WithBot.coe_le_coe.mpr (natDegree_pairMinpoly_pos P i)
    exact (Polynomial.divByMonic_eq_zero_iff hmon).not.mpr (not_lt_of_ge hdeg)
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  rw [natDegree_ftercPoly, natDegree_pairMinpoly_eq_succ] at hle
  omega

variable [Nonempty V]

/-- For a primitive column-stochastic matrix $P$, $1$ is a root of $q_i(z)$ (`pairMinpoly P i`). -/
theorem eval_one_pairMinpoly_eq_zero {P : Matrix V V ℝ} (hcol : P ∈ colStochastic ℝ V)
    (hprim : P.IsPrimitive) (i : V) :
    (pairMinpoly P i).eval 1 = 0 := by
  let π := rightStationaryVec hcol hprim
  have hpow : ∀ n : ℕ, (P ^ n) *ᵥ π = π := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_rightStationaryVec]
  have haeval : (aeval P (pairMinpoly P i) *ᵥ π) i = (pairMinpoly P i).eval 1 * π i := by
    have h0 := sum_coeff_ratioConsensusY_eq_aeval_mulVec P (pairMinpoly P i) π 0 i
    simp only [ratioConsensusY_def, zero_add, hpow, pow_zero, one_mulVec] at h0
    rw [← h0, Polynomial.eval_eq_sum_range, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have hzero : (aeval P (pairMinpoly P i) *ᵥ π) i = 0 := by
    simp [mulVec, dotProduct, aeval_pairMinpoly_apply]
  rw [hzero] at haeval
  exact (mul_eq_zero.mp haeval.symm).resolve_right (rightStationaryVec_pos hcol hprim i).ne'

/-- For a primitive column-stochastic matrix $P$, $X - 1$ divides `pairMinpoly P i`. -/
theorem X_sub_one_dvd_pairMinpoly {P : Matrix V V ℝ} (hcol : P ∈ colStochastic ℝ V)
    (hprim : P.IsPrimitive) (i : V) :
    (X - 1 : ℝ[X]) ∣ pairMinpoly P i := by
  rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  exact eval_one_pairMinpoly_eq_zero hcol hprim i

/-- **Exact factorization of Equation (4)**:
For a primitive column-stochastic matrix $P$, $q_i(z) = (z - 1) p_i(z)$. -/
theorem pairMinpoly_eq_X_sub_one_mul_ftercPoly {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (i : V) :
    pairMinpoly P i = (X - 1) * ftercPoly P i := by
  obtain ⟨p, hp⟩ := X_sub_one_dvd_pairMinpoly hcol hprim i
  have hmon : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  have hdiv : ftercPoly P i = p := by
    rw [ftercPoly, hp, Polynomial.mul_divByMonic_cancel_left p hmon]
  rw [hdiv, hp]

/-- Commuted factorization $q_i(z) = p_i(z) (z - 1)$. -/
theorem pairMinpoly_eq_ftercPoly_mul_X_sub_one {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (i : V) :
    pairMinpoly P i = ftercPoly P i * (X - 1) := by
  rw [pairMinpoly_eq_X_sub_one_mul_ftercPoly hcol hprim i, mul_comm]

/-- For a primitive column-stochastic matrix $P$, the quotient polynomial `ftercPoly P i` is
monic. -/
theorem ftercPoly_monic {P : Matrix V V ℝ} (hcol : P ∈ colStochastic ℝ V)
    (hprim : P.IsPrimitive) (i : V) : (ftercPoly P i).Monic := by
  have hmonX : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  have hprod : ((X - 1) * ftercPoly P i).Monic :=
    pairMinpoly_eq_X_sub_one_mul_ftercPoly hcol hprim i ▸ pairMinpoly_monic P i
  exact hmonX.of_mul_monic_left hprod

/-- **Equation (7) Normalization (line 423)**:
For a primitive column-stochastic matrix $P$, the leading entry $\beta_i^{[M_i]}$ of
$\bm{\beta}_i$ equals $1$. -/
theorem ftercBeta_top_eq_one {P : Matrix V V ℝ} (hcol : P ∈ colStochastic ℝ V)
    (hprim : P.IsPrimitive) (i : V) :
    ftercBeta P i (Fin.last (pairMinpolyDeg P i)) = 1 := by
  rw [ftercBeta_apply, Fin.val_last, ← natDegree_ftercPoly, ← Polynomial.leadingCoeff,
    (ftercPoly_monic hcol hprim i).leadingCoeff]

/-- For a primitive column-stochastic matrix $P$, $e_i^\top p_i(P)$ is a left $1$-eigenvector of
$P$: $(e_i^\top p_i(P)) P = e_i^\top p_i(P)$. -/
theorem single_vecMul_aeval_ftercPoly_vecMul {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (i : V) :
    (Pi.single i (1 : ℝ) ᵥ* aeval P (ftercPoly P i)) ᵥ* P =
      Pi.single i (1 : ℝ) ᵥ* aeval P (ftercPoly P i) := by
  have h0 : Pi.single i (1 : ℝ) ᵥ* aeval P (pairMinpoly P i) = 0 :=
    single_vecMul_aeval_pairMinpoly P i
  rw [pairMinpoly_eq_ftercPoly_mul_X_sub_one hcol hprim i, map_mul, aeval_sub, aeval_X,
    aeval_one, Matrix.mul_sub, Matrix.mul_one, vecMul_sub, ← vecMul_vecMul] at h0
  exact sub_eq_zero.mp h0

end RecurrenceAndQuotientPoly

section ZTransformIdentity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **No Unstable Poles Outside the Unit Disk (Section III.B line 334)**:
For any column-stochastic matrix $P$, the minimal polynomial `pairMinpoly P i` has no real root $z$
with $|z| > 1$. -/
theorem eval_pairMinpoly_ne_zero_of_one_lt_abs {P : Matrix V V ℝ} (hcol : P ∈ colStochastic ℝ V)
    (i : V) {z : ℝ} (hz : 1 < |z|) :
    (pairMinpoly P i).eval z ≠ 0 := by
  intro hz0
  have hchar0 : P.charpoly.eval z = 0 := by
    obtain ⟨r, hr⟩ := pairMinpoly_dvd_charpoly P i
    rw [hr, Polynomial.eval_mul, hz0, zero_mul]
  have hdet0 : (z • (1 : Matrix V V ℝ) - P).det = 0 := by
    have hev : P.charpoly.eval z = (z • (1 : Matrix V V ℝ) - P).det := by
      rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [Matrix.charmatrix]
      · simp [Matrix.charmatrix, hab]
    rwa [← hev]
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hPv : P *ᵥ v = z • v := by
    have h1 : (z • (1 : Matrix V V ℝ)) *ᵥ v - P *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_ker
    have h2 : (z • (1 : Matrix V V ℝ)) *ᵥ v = z • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h2, sub_eq_zero] at h1
    exact h1.symm
  have hsum_pos : 0 < ∑ j : V, |v j| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
    exact sum_pos' (fun k _ ↦ abs_nonneg _) ⟨j, mem_univ j, abs_pos.mpr hj⟩
  have hcol_nonneg : ∀ a b, 0 ≤ P a b := (mem_colStochastic_iff_sum.mp hcol).1
  have hcol_sum : ∀ b, ∑ a : V, P a b = 1 := (mem_colStochastic_iff_sum.mp hcol).2
  have hbound : |z| * ∑ j : V, |v j| ≤ ∑ j : V, |v j| := by
    calc |z| * ∑ j : V, |v j|
        = ∑ j : V, |z * v j| := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ ↦ (abs_mul z (v j)).symm
      _ = ∑ j : V, |(P *ᵥ v) j| := by
            refine sum_congr rfl fun j _ ↦ ?_
            have hj := congrFun hPv j
            simpa [Pi.smul_apply, smul_eq_mul] using congrArg abs hj.symm
      _ ≤ ∑ j : V, ∑ k : V, P j k * |v k| := by
            refine sum_le_sum fun j _ ↦ ?_
            rw [mulVec, dotProduct]
            calc |∑ k : V, P j k * v k|
                ≤ ∑ k : V, |P j k * v k| := abs_sum_le_sum_abs _ _
              _ = ∑ k : V, P j k * |v k| := by
                    refine sum_congr rfl fun k _ ↦ ?_
                    rw [abs_mul, abs_of_nonneg (hcol_nonneg j k)]
      _ = ∑ k : V, (∑ j : V, P j k) * |v k| := by
            rw [sum_comm]
            simp_rw [sum_mul]
      _ = ∑ k : V, |v k| := by
            simp_rw [hcol_sum, one_mul]
  linarith [mul_lt_mul_of_pos_right hz hsum_pos]

private lemma sum_abs_ratioConsensusY_le {P : Matrix V V ℝ} (hcol : P ∈ colStochastic ℝ V)
    (w0 : V → ℝ) (t : ℕ) :
    ∑ j : V, |ratioConsensusY P w0 t j| ≤ ∑ j : V, |w0 j| := by
  have hcol_nonneg : ∀ a b, 0 ≤ P a b := (mem_colStochastic_iff_sum.mp hcol).1
  have hcol_sum : ∀ b, ∑ a : V, P a b = 1 := (mem_colStochastic_iff_sum.mp hcol).2
  induction t with
  | zero => simp
  | succ t ih =>
    calc ∑ j : V, |ratioConsensusY P w0 (t + 1) j|
        = ∑ j : V, |(P *ᵥ ratioConsensusY P w0 t) j| := by simp [ratioConsensusY_succ]
      _ ≤ ∑ j : V, ∑ k : V, P j k * |ratioConsensusY P w0 t k| := by
            refine sum_le_sum fun j _ ↦ ?_
            rw [mulVec, dotProduct]
            calc |∑ k : V, P j k * ratioConsensusY P w0 t k|
                ≤ ∑ k : V, |P j k * ratioConsensusY P w0 t k| := abs_sum_le_sum_abs _ _
              _ = ∑ k : V, P j k * |ratioConsensusY P w0 t k| := by
                    refine sum_congr rfl fun k _ ↦ ?_
                    rw [abs_mul, abs_of_nonneg (hcol_nonneg j k)]
      _ = ∑ k : V, (∑ j : V, P j k) * |ratioConsensusY P w0 t k| := by
            rw [sum_comm]
            simp_rw [sum_mul]
      _ = ∑ k : V, |ratioConsensusY P w0 t k| := by
            simp_rw [hcol_sum, one_mul]
      _ ≤ ∑ j : V, |w0 j| := ih

/-- **Equation (3) Unilateral $z$-Transform Series Identity (line 331)**:
For any column-stochastic matrix $P$, initial state $w^{[0]}$, node $v_i \in V$, and real
$z$ with $|z| > 1$, the unilateral $z$-transform series
$\sum_{t=0}^\infty w_i^{[t]} z^{-t}$ converges to the rational function `zTransformRat P w0 i z`. -/
theorem hasSum_ratioConsensusY_mul_inv_pow_eq_zTransformRat {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (w0 : V → ℝ) (i : V) {z : ℝ} (hz : 1 < |z|) :
    HasSum (fun t : ℕ ↦ ratioConsensusY P w0 t i * (z⁻¹) ^ t) (zTransformRat P w0 i z) := by
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hz
    linarith
  have hinv_lt : |z⁻¹| < 1 := by
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hgeom : Summable (fun t : ℕ ↦ (∑ k : V, |w0 k|) * |z⁻¹| ^ t) :=
    (summable_geometric_of_lt_one (abs_nonneg _) hinv_lt).mul_left _
  have hsumm : Summable (fun t : ℕ ↦ ratioConsensusY P w0 t i * (z⁻¹) ^ t) := by
    refine Summable.of_norm_bounded hgeom fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg _) t)
    exact (single_le_sum (fun k _ ↦ abs_nonneg _) (mem_univ i)).trans
      (sum_abs_ratioConsensusY_le hcol w0 t)
  set S : ℝ := ∑' t : ℕ, ratioConsensusY P w0 t i * (z⁻¹) ^ t
  have hS : HasSum (fun t : ℕ ↦ ratioConsensusY P w0 t i * (z⁻¹) ^ t) S := hsumm.hasSum
  have hshift : ∀ j : ℕ,
      HasSum (fun t : ℕ ↦ ratioConsensusY P w0 (t + j) i * (z⁻¹) ^ t)
        (z ^ j * S - ∑ ℓ ∈ range j, ratioConsensusY P w0 ℓ i * z ^ (j - ℓ)) := by
    intro j
    have h1 : HasSum (fun t : ℕ ↦ ratioConsensusY P w0 (t + j) i * (z⁻¹) ^ (t + j))
        (S - ∑ ℓ ∈ range j, ratioConsensusY P w0 ℓ i * (z⁻¹) ^ ℓ) :=
      (hasSum_nat_add_iff' (f := fun t : ℕ ↦ ratioConsensusY P w0 t i * (z⁻¹) ^ t) j).mpr hS
    have h2 := h1.mul_left (z ^ j)
    have hlhs : (fun t : ℕ ↦ z ^ j * (ratioConsensusY P w0 (t + j) i * (z⁻¹) ^ (t + j))) =
        fun t : ℕ ↦ ratioConsensusY P w0 (t + j) i * (z⁻¹) ^ t := by
      ext t
      have hcancel : z ^ j * (z⁻¹) ^ j = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hz_ne, one_pow]
      calc z ^ j * (ratioConsensusY P w0 (t + j) i * (z⁻¹) ^ (t + j))
          = ratioConsensusY P w0 (t + j) i * (z⁻¹) ^ t * (z ^ j * (z⁻¹) ^ j) := by
              rw [pow_add]; ring
        _ = ratioConsensusY P w0 (t + j) i * (z⁻¹) ^ t := by rw [hcancel, mul_one]
    have hrhs : z ^ j * (S - ∑ ℓ ∈ range j, ratioConsensusY P w0 ℓ i * (z⁻¹) ^ ℓ) =
        z ^ j * S - ∑ ℓ ∈ range j, ratioConsensusY P w0 ℓ i * z ^ (j - ℓ) := by
      rw [mul_sub, mul_sum]
      congr 1
      refine sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓj : ℓ ≤ j := Nat.le_of_lt (mem_range.mp hℓ)
      have hpow : z ^ j * (z⁻¹) ^ ℓ = z ^ (j - ℓ) := by
        calc z ^ j * (z⁻¹) ^ ℓ
            = z ^ (j - ℓ + ℓ) * (z⁻¹) ^ ℓ := by rw [Nat.sub_add_cancel hℓj]
          _ = z ^ (j - ℓ) * (z ^ ℓ * (z⁻¹) ^ ℓ) := by rw [pow_add, mul_assoc]
          _ = z ^ (j - ℓ) := by rw [← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, mul_one]
      calc z ^ j * (ratioConsensusY P w0 ℓ i * (z⁻¹) ^ ℓ)
          = ratioConsensusY P w0 ℓ i * (z ^ j * (z⁻¹) ^ ℓ) := by ring
        _ = ratioConsensusY P w0 ℓ i * z ^ (j - ℓ) := by rw [hpow]
    rwa [hlhs, hrhs] at h2
  have hsum_all : HasSum
      (fun t : ℕ ↦ ∑ j ∈ range (pairMinpolyDeg P i + 2),
        (pairMinpoly P i).coeff j * (ratioConsensusY P w0 (t + j) i * (z⁻¹) ^ t))
      (∑ j ∈ range (pairMinpolyDeg P i + 2), (pairMinpoly P i).coeff j *
        (z ^ j * S - ∑ ℓ ∈ range j, ratioConsensusY P w0 ℓ i * z ^ (j - ℓ))) :=
    hasSum_sum fun j _ ↦ (hshift j).mul_left ((pairMinpoly P i).coeff j)
  have hzero_fn : (fun t : ℕ ↦ ∑ j ∈ range (pairMinpolyDeg P i + 2),
        (pairMinpoly P i).coeff j * (ratioConsensusY P w0 (t + j) i * (z⁻¹) ^ t)) =
      fun _ ↦ 0 := by
    ext t
    have hrec := sum_pairMinpoly_coeff_ratioConsensusY_eq_zero P w0 i t
    calc ∑ j ∈ range (pairMinpolyDeg P i + 2),
          (pairMinpoly P i).coeff j * (ratioConsensusY P w0 (t + j) i * (z⁻¹) ^ t)
        = (∑ j ∈ range (pairMinpolyDeg P i + 2),
            (pairMinpoly P i).coeff j * ratioConsensusY P w0 (t + j) i) * (z⁻¹) ^ t := by
              rw [sum_mul]
              refine sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hrec, zero_mul]
  rw [hzero_fn] at hsum_all
  have heq0 : ∑ j ∈ range (pairMinpolyDeg P i + 2), (pairMinpoly P i).coeff j *
        (z ^ j * S - ∑ ℓ ∈ range j, ratioConsensusY P w0 ℓ i * z ^ (j - ℓ)) = 0 :=
    hsum_all.unique hasSum_zero
  have heval_q : ∑ j ∈ range (pairMinpolyDeg P i + 2), (pairMinpoly P i).coeff j * (z ^ j * S) =
      (pairMinpoly P i).eval z * S := by
    rw [Polynomial.eval_eq_sum_range, natDegree_pairMinpoly_eq_succ, sum_mul]
    refine sum_congr rfl fun j _ ↦ by ring
  have heval_num : ∑ j ∈ range (pairMinpolyDeg P i + 2), (pairMinpoly P i).coeff j *
        ∑ ℓ ∈ range j, ratioConsensusY P w0 ℓ i * z ^ (j - ℓ) =
      (zTransformNum P w0 i).eval z := by
    rw [zTransformNum_def, ← coe_evalRingHom, map_sum]
    simp only [map_mul, map_sum, coe_evalRingHom, eval_C, eval_pow, eval_X]
    rw [Finset.sum_range_succ']
    simp only [range_zero, sum_empty, mul_zero, add_zero]
    refine sum_nbij' (fun j ↦ j + 1) (fun j ↦ j - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
    · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
    · intro j _; omega
    · intro j hj; rw [mem_Icc] at hj; omega
    · intro j _; rfl
  have hmul_eq : (pairMinpoly P i).eval z * S = (zTransformNum P w0 i).eval z := by
    have hsplit : ∑ j ∈ range (pairMinpolyDeg P i + 2), (pairMinpoly P i).coeff j *
          (z ^ j * S - ∑ ℓ ∈ range j, ratioConsensusY P w0 ℓ i * z ^ (j - ℓ)) =
        (pairMinpoly P i).eval z * S - (zTransformNum P w0 i).eval z := by
      simp_rw [mul_sub, sum_sub_distrib, heval_q, heval_num]
    linarith
  have hq_ne : (pairMinpoly P i).eval z ≠ 0 := eval_pairMinpoly_ne_zero_of_one_lt_abs hcol i hz
  have hS_eq : S = zTransformRat P w0 i z := by
    rw [zTransformRat_def, eq_div_iff hq_ne, mul_comm, hmul_eq]
  rwa [hS_eq] at hS

end ZTransformIdentity

end Papers.arxiv_2508_05887
