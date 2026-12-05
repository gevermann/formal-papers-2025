module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388v1,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixChernoff
public import Papers.arxiv_2507_09388.Concentration
public import Papers.arxiv_2507_09388.Likelihood

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Edge-DP Likelihood Hessian Spectrum and Matrix Chernoff Concentration
Complete-graph Laplacian projection onto $\mathbf{1}^\perp$, deterministic upper and lower
Hessian bounds for `edgeNegLogLik`, and Matrix Chernoff concentration of the unweighted
Laplacian spectral gap (Lemma 6.3, `lm: spectrum of likelihood Hessian`) for `arXiv:2507.09388v1`.

## Main declarations
- `sum_pair_sub_sq_eq_mul_norm_sq`, `onesPerpSubspace`, `finrank_onesPerpSubspace`,
  `pairDiffBasisVec`, `norm_vecMulVec_pairDiffBasisVec_le`,
  `sum_pair_vecMulVec_pairDiffBasisVec_eq`, `le_quadForm_of_smul_one_le_sum_vecMulVec`.
- `edgeNegLogLik_hessian_upper_of_edgeDegreeEvent`, `EdgeHessianEvent`,
  `edgeNegLogLik_hessian_lower_of_edgeHessianEvent`, `edgeHessian_concentration`,
  `edgeSpectrum_concentration`, `edgeNegLogLik_hessian_spectrum_concentration`.

## Source correspondence
From `arXiv:2507.09388v1`: `6_Proofs_Edge_Privacy.tex`, Lemma
`\label{lm: spectrum of likelihood Hessian}` and Propositions `\label{prop: inductive step 1}`,
`\label{prop: inductive step 4}`.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2507_09388

/-! ### 1. Complete-Graph Laplacian & `1⊥` Orthonormal Subspace Helpers -/

private lemma two_mul_sum_pair_eq_sum_sum {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, g j i = g i j) (hdiag : ∀ i, g i i = 0) :
    2 * ∑ e : Pair n, g e.fst e.snd = ∑ i : Fin n, ∑ j : Fin n, g i j := by
  have hlt : ∑ e : Pair n, g e.fst e.snd =
      ∑ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun e _ ↦ e.1) (fun e _ ↦ Finset.mem_filter.mpr ⟨mem_univ _, e.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩,
        mem_univ _, rfl⟩) (fun _ _ ↦ by simp only [Pair.fst_def, Pair.snd_def])
  have hgt : ∑ e : Pair n, g e.fst e.snd =
      ∑ p : Fin n × Fin n, if p.2 < p.1 then g p.1 p.2 else 0 := by
    rw [hlt]; refine Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun p ↦ ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hsym p.1 p.2]
  rw [two_mul]
  calc (∑ e : Pair n, g e.fst e.snd) + (∑ e : Pair n, g e.fst e.snd)
      = (∑ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 0) +
          (∑ p : Fin n × Fin n, if p.2 < p.1 then g p.1 p.2 else 0) :=
          congr_arg₂ (· + ·) hlt hgt
    _ = ∑ p : Fin n × Fin n,
          ((if p.1 < p.2 then g p.1 p.2 else 0) + (if p.2 < p.1 then g p.1 p.2 else 0)) :=
          Finset.sum_add_distrib.symm
    _ = ∑ p : Fin n × Fin n, g p.1 p.2 := Finset.sum_congr rfl fun p _ ↦ by
          rcases lt_trichotomy p.1 p.2 with h1 | h1 | h1
          · simp [h1, not_lt.mpr h1.le]
          · simp [h1, hdiag p.2]
          · simp [h1, not_lt.mpr h1.le]
    _ = ∑ i : Fin n, ∑ j : Fin n, g i j := Fintype.sum_prod_type' _

/-- Complete-graph Laplacian identity on $\mathbf{1}^\perp$:
$\sum_{i < j} (u_i - u_j)^2 = n \|u\|_2^2$ whenever $\sum_i u_i = 0$. -/
theorem sum_pair_sub_sq_eq_mul_norm_sq {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (hu : ∑ i : Fin n, u i = 0) :
    ∑ e : Pair n, (u e.fst - u e.snd) ^ 2 = (n : ℝ) * ‖u‖ ^ 2 := by
  have h2 := two_mul_sum_pair_eq_sum_sum (fun i j ↦ (u i - u j) ^ 2)
    (fun i j ↦ by ring) (fun i ↦ by ring)
  have hsum : ∑ i : Fin n, ∑ j : Fin n, (u i - u j) ^ 2 = 2 * ((n : ℝ) * ‖u‖ ^ 2) := by
    calc ∑ i : Fin n, ∑ j : Fin n, (u i - u j) ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, (u i ^ 2 - 2 * u i * u j + u j ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin n, ((n : ℝ) * u i ^ 2 + ∑ j : Fin n, u j ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum,
                hu, mul_zero, sub_zero]
      _ = (n : ℝ) * (∑ i : Fin n, u i ^ 2) + (n : ℝ) * (∑ j : Fin n, u j ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * ((n : ℝ) * ‖u‖ ^ 2) := by rw [EuclideanSpace.real_norm_sq_eq]; ring
  linarith

/-- Subspace $\mathbf{1}^\perp \subset \ell_2(\mathrm{Fin}\,n)$ of zero-sum vectors. -/
noncomputable def onesPerpSubspace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.ker (innerSL ℝ (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))).toLinearMap

lemma onesPerpSubspace_def (n : ℕ) : onesPerpSubspace n =
    LinearMap.ker (innerSL ℝ (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))).toLinearMap := by rfl

@[simp] lemma mem_onesPerpSubspace_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ onesPerpSubspace n ↔ ∑ i : Fin n, u i = 0 := by
  rw [onesPerpSubspace_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

lemma finrank_onesPerpSubspace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (onesPerpSubspace n) = n - 1 := by
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := (innerSL ℝ ones).toLinearMap
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsurj : Function.Surjective f := fun r ↦ ⟨(r / (n : ℝ)) • ones, by
    change inner ℝ ones ((r / (n : ℝ)) • ones) = r
    rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [ones, dotProduct, div_mul_cancel₀ r hn0]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    finrank_euclideanSpace_fin] at hrk
  change 1 + Module.finrank ℝ (onesPerpSubspace n) = n at hrk
  omega

lemma nonempty_finrank_onesPerpSubspace {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (Fin (Module.finrank ℝ (onesPerpSubspace n))) :=
  ⟨⟨0, by rw [finrank_onesPerpSubspace (by omega)]; omega⟩⟩

lemma card_finrank_onesPerpSubspace_le {n : ℕ} :
    (Fintype.card (Fin (Module.finrank ℝ (onesPerpSubspace n))) : ℝ) ≤ n := by
  rw [Fintype.card_fin]
  exact_mod_cast (Submodule.finrank_le (onesPerpSubspace n)).trans_eq finrank_euclideanSpace_fin

/-- Coordinates of $\mathbf{e}_i - \mathbf{e}_j \in \mathbf{1}^\perp$ in the standard
orthonormal basis of `onesPerpSubspace n`. -/
noncomputable def pairDiffBasisVec {n : ℕ} (e : Pair n) :
    Fin (Module.finrank ℝ (onesPerpSubspace n)) → ℝ :=
  fun k ↦ WithLp.ofLp ((stdOrthonormalBasis ℝ (onesPerpSubspace n)).repr
    ⟨pairDiffVec e, (mem_onesPerpSubspace_iff).mpr (sum_pairDiffVec e)⟩) k

lemma pairDiffBasisVec_def {n : ℕ} (e : Pair n) :
    pairDiffBasisVec e = fun k ↦ WithLp.ofLp ((stdOrthonormalBasis ℝ (onesPerpSubspace n)).repr
      ⟨pairDiffVec e, (mem_onesPerpSubspace_iff).mpr (sum_pairDiffVec e)⟩) k := by rfl

private lemma isSymm_vecMulVec_self {d : Type*} (v : d → ℝ) :
    (Matrix.vecMulVec v v).IsSymm := by ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma isSymm_finset_sum_mat {d ι : Type*} {s : Finset ι}
    {f : ι → Matrix d d ℝ} (hf : ∀ a ∈ s, (f a).IsSymm) : (∑ a ∈ s, f a).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => exact Matrix.isSymm_zero
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma dotProduct_mulVec_vecMulVec_self {d : Type*} [Fintype d] (v x : d → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  calc ∑ i : d, x i * ∑ j : d, v i * v j * x j
      = ∑ i : d, (v i * x i) * ∑ j : d, v j * x j := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : d, v i * x i) ^ 2 := by rw [← Finset.sum_mul, sq]

lemma posSemidef_vecMulVec_pairDiffBasisVec {n : ℕ} (e : Pair n) :
    (Matrix.vecMulVec (pairDiffBasisVec e) (pairDiffBasisVec e)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_vecMulVec_self _)) fun x ↦ ?_
  rw [star_trivial, dotProduct_mulVec_vecMulVec_self]; exact sq_nonneg _

private lemma dotProduct_pairDiffBasisVec_eq {n : ℕ} (e : Pair n)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ∑ i : Fin n, u i = 0) :
    pairDiffBasisVec e ⬝ᵥ WithLp.ofLp ((stdOrthonormalBasis ℝ (onesPerpSubspace n)).repr
      ⟨u, mem_onesPerpSubspace_iff.mpr hu⟩) = u e.fst - u e.snd := by
  let b := stdOrthonormalBasis ℝ (onesPerpSubspace n)
  let xe : onesPerpSubspace n := ⟨pairDiffVec e, mem_onesPerpSubspace_iff.mpr (sum_pairDiffVec e)⟩
  let xu : onesPerpSubspace n := ⟨u, mem_onesPerpSubspace_iff.mpr hu⟩
  calc pairDiffBasisVec e ⬝ᵥ WithLp.ofLp (b.repr xu)
      = inner ℝ (b.repr xe) (b.repr xu) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    _ = inner ℝ xe xu := b.repr.inner_map_map xe xu
    _ = inner ℝ (pairDiffVec e) u := rfl
    _ = u e.fst - u e.snd := inner_pairDiffVec e u

lemma norm_vecMulVec_pairDiffBasisVec_le {n : ℕ} (hn : 2 ≤ n) (e : Pair n) :
    ‖Matrix.vecMulVec (pairDiffBasisVec e) (pairDiffBasisVec e)‖ ≤ 2 := by
  have _ : Nonempty (Fin (Module.finrank ℝ (onesPerpSubspace n))) :=
    nonempty_finrank_onesPerpSubspace hn
  have hpsd := posSemidef_vecMulVec_pairDiffBasisVec e
  rw [← hpsd.lambdaMax_eq_norm,
    (Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian).lambdaMax_le_iff_le_smul_one]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul 2).sub
      (isSymm_vecMulVec_self _))) fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_mulVec_vecMulVec_self, sub_nonneg]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (pairDiffBasisVec e) x
  have hnorm_v : ∑ k, (pairDiffBasisVec e k) ^ 2 = 2 := by
    let b := stdOrthonormalBasis ℝ (onesPerpSubspace n)
    let xe : onesPerpSubspace n :=
      ⟨pairDiffVec e, mem_onesPerpSubspace_iff.mpr (sum_pairDiffVec e)⟩
    have hsq : ∑ k, (pairDiffBasisVec e k) ^ 2 = ‖b.repr xe‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rw [hsq, b.repr.norm_map, show ‖xe‖ ^ 2 = ‖pairDiffVec e‖ ^ 2 from rfl,
      EuclideanSpace.real_norm_sq_eq, sum_sq_pairDiffVec]
  rw [hnorm_v] at hcs
  exact hcs.trans_eq (by simp [dotProduct, sq])

private lemma eq_of_isSymm_dotProduct_mulVec_eq {d : Type*} [Fintype d]
    {A B : Matrix d d ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x : d → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  classical
  let M : Matrix d d ℝ := A - B; have hMsym : M.IsSymm := hA.sub hB
  have hM0 : ∀ x : d → ℝ, x ⬝ᵥ (M *ᵥ x) = 0 := fun x ↦ by
    simp only [M, Matrix.sub_mulVec, dotProduct_sub, h x, sub_self]
  have hdiag : ∀ i : d, M i i = 0 := fun i ↦ by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hM0 (Pi.single i 1)
  ext i j; rcases eq_or_ne i j with rfl | hij
  · exact sub_eq_zero.mp (hdiag i)
  · have hij' := hM0 (Pi.single i 1 + Pi.single j 1)
    have hsim : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
        (M *ᵥ (Pi.single i 1 + Pi.single j 1)) = M i i + M i j + M j i + M j j := by
      simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, add_mul, mul_add,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [hsim, hdiag i, hdiag j, hMsym.apply i j] at hij'
    exact sub_eq_zero.mp (by linarith : M i j = 0)

lemma sum_pair_vecMulVec_pairDiffBasisVec_eq {n : ℕ} (hn : 2 ≤ n) :
    ∑ e : Pair n, Matrix.vecMulVec (pairDiffBasisVec e) (pairDiffBasisVec e) =
      (n : ℝ) • (1 : Matrix (Fin (Module.finrank ℝ (onesPerpSubspace n)))
        (Fin (Module.finrank ℝ (onesPerpSubspace n))) ℝ) := by
  let _ : Nonempty (Fin (Module.finrank ℝ (onesPerpSubspace n))) :=
    nonempty_finrank_onesPerpSubspace hn
  refine eq_of_isSymm_dotProduct_mulVec_eq
    (isSymm_finset_sum_mat fun e _ ↦ isSymm_vecMulVec_self _)
    (Matrix.isSymm_one.smul (n : ℝ)) fun x ↦ ?_
  let b := stdOrthonormalBasis ℝ (onesPerpSubspace n)
  let xu : onesPerpSubspace n := b.repr.symm (WithLp.toLp 2 x)
  let u : EuclideanSpace ℝ (Fin n) := xu.1
  have hu : ∑ i : Fin n, u i = 0 := mem_onesPerpSubspace_iff.mp xu.2
  have hrep : b.repr xu = WithLp.toLp 2 x := b.repr.apply_symm_apply _
  have hnorm : ‖u‖ ^ 2 = x ⬝ᵥ x := by
    have h1 : ‖u‖ ^ 2 = ‖b.repr xu‖ ^ 2 := by rw [b.repr.norm_map]; rfl
    rw [h1, hrep, EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hdot : ∀ e : Pair n, pairDiffBasisVec e ⬝ᵥ x = u e.fst - u e.snd := fun e ↦ by
    rw [show x = WithLp.ofLp (b.repr xu) by rw [hrep]]
    exact dotProduct_pairDiffBasisVec_eq e u hu
  rw [Matrix.sum_mulVec, dotProduct_sum]; simp_rw [dotProduct_mulVec_vecMulVec_self, hdot]
  rw [sum_pair_sub_sq_eq_mul_norm_sq u hu, hnorm, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]

lemma le_quadForm_of_smul_one_le_sum_vecMulVec {n : ℕ} (hn : 2 ≤ n) {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (_hc : ∀ a ∈ s, 0 ≤ c a) (pfn : ι → Pair n) {μ : ℝ}
    (hM : μ ≤ (∑ a ∈ s, c a •
      Matrix.vecMulVec (pairDiffBasisVec (pfn a)) (pairDiffBasisVec (pfn a))).lambdaMin)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ∑ i : Fin n, u i = 0) :
    μ * ‖u‖ ^ 2 ≤ ∑ a ∈ s, c a * (u (pfn a).fst - u (pfn a).snd) ^ 2 := by
  have _ : Nonempty (Fin (Module.finrank ℝ (onesPerpSubspace n))) :=
    nonempty_finrank_onesPerpSubspace hn
  let M := ∑ a ∈ s, c a •
    Matrix.vecMulVec (pairDiffBasisVec (pfn a)) (pairDiffBasisVec (pfn a))
  have hMsym : M.IsSymm := isSymm_finset_sum_mat fun a _ ↦ (isSymm_vecMulVec_self _).smul (c a)
  have hlo : μ • (1 : Matrix (Fin (Module.finrank ℝ (onesPerpSubspace n)))
      (Fin (Module.finrank ℝ (onesPerpSubspace n))) ℝ) ≤ M :=
    (hMsym.le_lambdaMin_iff_smul_one_le μ).mp hM
  let b := stdOrthonormalBasis ℝ (onesPerpSubspace n)
  let xu : onesPerpSubspace n := ⟨u, mem_onesPerpSubspace_iff.mpr hu⟩
  let x : Fin (Module.finrank ℝ (onesPerpSubspace n)) → ℝ := WithLp.ofLp (b.repr xu)
  have hq := (Matrix.le_iff.mp hlo).re_dotProduct_nonneg x
  simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
  have hx_sq : x ⬝ᵥ x = ‖u‖ ^ 2 := by
    have h1 : ‖b.repr xu‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [x, dotProduct, sq]
    rw [← h1, b.repr.norm_map]; rfl
  have hxM : x ⬝ᵥ (M *ᵥ x) = ∑ a ∈ s, c a * (u (pfn a).fst - u (pfn a).snd) ^ 2 := by
    simp only [M, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_mulVec_vecMulVec_self]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [dotProduct_pairDiffBasisVec_eq (pfn a) u hu]
  rw [hx_sq, hxM] at hq; exact hq

/-! ### 2. Deterministic Hessian Bounds and `EdgeHessianEvent` -/

private lemma inner_toEuclideanLin_vecMulVec_self {n : ℕ} (w u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin (Matrix.vecMulVec (WithLp.ofLp w) (WithLp.ofLp w)) u) =
      (inner ℝ w u) ^ 2 := by
  change inner ℝ u (Matrix.toLpLin 2 2
    (Matrix.vecMulVec (WithLp.ofLp w) (WithLp.ofLp w)) u) = (inner ℝ w u) ^ 2
  rw [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (Matrix.vecMulVec (WithLp.ofLp w) (WithLp.ofLp w) *ᵥ WithLp.ofLp u) ⬝ᵥ
    WithLp.ofLp u = (inner ℝ w u) ^ 2
  rw [dotProduct_comm, dotProduct_mulVec_vecMulVec_self, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]

private lemma inner_toEuclideanLin_hessian_edgeNegLogLik {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (Y : EdgeDataset n) (v u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin
      (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (edgeNegLogLik F Y) v) u) =
      ∑ e : Pair n, edgeTermCurv F (Y e) e v * (u e.fst - u e.snd) ^ 2 := by
  rw [hessianMatrix_edgeNegLogLik hF Y v, map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, inner_toEuclideanLin_vecMulVec_self,
    inner_pairDiffVec]

private lemma sum_edge_sq_pair_eq_sum_deg_sq {n : ℕ} (Y : EdgeDataset n)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∑ e : Pair n, (if Y e ≠ .unobserved then (1 : ℝ) else 0) * (u e.fst ^ 2 + u e.snd ^ 2) =
      ∑ i : Fin n, edgeDegree Y i * u i ^ 2 := by
  have hind : ∀ e : Pair n,
      (if Y e ≠ .unobserved then (1 : ℝ) else 0) * (u e.fst ^ 2 + u e.snd ^ 2) =
      ∑ i : Fin n, (if (e.fst = i ∨ e.snd = i) ∧ Y e ≠ .unobserved then (1 : ℝ) else 0) *
        u i ^ 2 := fun e ↦ by
    by_cases hy : Y e = .unobserved
    · simp [hy]
    · simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte, one_mul, and_true]
      have hsplit : ∀ i : Fin n, (if e.fst = i ∨ e.snd = i then (1 : ℝ) else 0) * u i ^ 2 =
          (if e.fst = i then u i ^ 2 else 0) + (if e.snd = i then u i ^ 2 else 0) := fun i ↦ by
        rcases eq_or_ne e.fst i with h1 | h1 <;> rcases eq_or_ne e.snd i with h2 | h2
        · exact absurd (h1.trans h2.symm) e.ne
        all_goals simp only [Pair.fst_def, Pair.snd_def] at h1 h2; simp [h1, h2]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hind]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, edgeDegree_def]

/-- Deterministic upper bound on $\nabla^2 \mathcal{L}(v; Y)$ under the degree regularity event
$\mathcal{A}_0$ (`EdgeDegreeEvent p Y`). -/
theorem edgeNegLogLik_hessian_upper_of_edgeDegreeEvent {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) {Y : EdgeDataset n} (hdeg : EdgeDegreeEvent p Y)
    (v u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin
      (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (edgeNegLogLik F Y) v) u) ≤
      3 * κ₂ * (n : ℝ) * p * ‖u‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; have hu0 : u = 0 := by ext i; exact Fin.elim0 i
    simp [hu0]
  have hκ₂ : 0 < κ₂ := hF.κ₂_pos
  rw [inner_toEuclideanLin_hessian_edgeNegLogLik hF Y v u]
  have hcurv : ∀ e : Pair n, edgeTermCurv F (Y e) e v ≤
      κ₂ * (if Y e ≠ .unobserved then (1 : ℝ) else 0) := fun e ↦ by
    by_cases hy : Y e = .unobserved
    · rw [edgeTermCurv_def, hy]; simp
    · simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
      exact (edgeTermCurv_bounds hF (Y e) e v).2
  have hle1 : ∑ e : Pair n, edgeTermCurv F (Y e) e v * (u e.fst - u e.snd) ^ 2 ≤
      κ₂ * ∑ e : Pair n, (if Y e ≠ .unobserved then (1 : ℝ) else 0) *
        (2 * (u e.fst ^ 2 + u e.snd ^ 2)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right (hcurv e) (sq_nonneg (u e.fst - u e.snd))
    have h2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u e.fst + u e.snd)] :
      (u e.fst - u e.snd) ^ 2 ≤ 2 * (u e.fst ^ 2 + u e.snd ^ 2)) (mul_nonneg hκ₂.le
      (by split_ifs <;> norm_num : 0 ≤ if Y e ≠ .unobserved then (1 : ℝ) else 0))
    linarith [h1, h2]
  have hrewrite : κ₂ * ∑ e : Pair n, (if Y e ≠ .unobserved then (1 : ℝ) else 0) *
      (2 * (u e.fst ^ 2 + u e.snd ^ 2)) =
      2 * κ₂ * ∑ i : Fin n, edgeDegree Y i * u i ^ 2 := by
    rw [← sum_edge_sq_pair_eq_sum_deg_sq Y u, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdeg_sum : ∑ i : Fin n, edgeDegree Y i * u i ^ 2 ≤
      ∑ i : Fin n, (3 * (n : ℝ) * p / 2) * u i ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (edgeDegreeEvent_iff.mp hdeg i).2 (sq_nonneg (u i))
  have hsum_eq : 2 * κ₂ * ∑ i : Fin n, (3 * (n : ℝ) * p / 2) * u i ^ 2 =
      3 * κ₂ * (n : ℝ) * p * ‖u‖ ^ 2 := by
    rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]; ring
  exact hle1.trans ((hrewrite ▸ mul_le_mul_of_nonneg_left hdeg_sum (by positivity)).trans_eq
    hsum_eq)

/-- Unweighted comparison-graph Laplacian lower-spectral event $\lambda_2(L_{\mathcal{G}}) \ge
np / 2$ on $\mathbf{1}^\perp$. -/
def EdgeHessianEvent {n : ℕ} (p : ℝ) (Y : EdgeDataset n) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, u i = 0 →
    (n : ℝ) * p / 2 * ‖u‖ ^ 2 ≤
      ∑ e : Pair n, (if Y e ≠ .unobserved then (1 : ℝ) else 0) * (u e.fst - u e.snd) ^ 2

@[simp] lemma edgeHessianEvent_iff {n : ℕ} {p : ℝ} {Y : EdgeDataset n} :
    EdgeHessianEvent p Y ↔
      ∀ u : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, u i = 0 →
        (n : ℝ) * p / 2 * ‖u‖ ^ 2 ≤
          ∑ e : Pair n, (if Y e ≠ .unobserved then (1 : ℝ) else 0) * (u e.fst - u e.snd) ^ 2 :=
  Iff.rfl

/-- Deterministic lower bound on $\nabla^2 \mathcal{L}(v; Y)$ restricted to $\mathbf{1}^\perp$,
holding simultaneously for all `v` with $\|v - \theta^*\|_\infty \le 1$. -/
theorem edgeNegLogLik_hessian_lower_of_edgeHessianEvent {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {Y : EdgeDataset n} (hhess : EdgeHessianEvent p Y) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖WithLp.ofLp (v - θs)‖ ≤ 1) {u : EuclideanSpace ℝ (Fin n)}
    (hu : ∑ i : Fin n, u i = 0) :
    (n : ℝ) * p / (2 * κ₂) * ‖u‖ ^ 2 ≤
      inner ℝ u (Matrix.toEuclideanLin
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (edgeNegLogLik F Y) v) u) := by
  rw [inner_toEuclideanLin_hessian_edgeNegLogLik hF Y v u]
  have hθs_bd : ∀ i : Fin n, |θs i| ≤ 1 := ((mem_paramBall_iff).mp hθs).1
  have hv_bd : ∀ i : Fin n, |v i| ≤ 2 := fun i ↦ by
    have hdiff : |v i - θs i| ≤ 1 := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
        (norm_le_pi_norm (WithLp.ofLp (v - θs)) i).trans hv
    have htri : |v i| ≤ |v i - θs i| + |θs i| := by
      simpa only [sub_add_cancel] using abs_add_le (v i - θs i) (θs i)
    linarith [hθs_bd i]
  have hcurv : ∀ e : Pair n, (1 / κ₂) * (if Y e ≠ .unobserved then (1 : ℝ) else 0) ≤
      edgeTermCurv F (Y e) e v := fun e ↦ by
    have hpair : |v e.fst - v e.snd| ≤ 4 :=
      (abs_sub (v e.fst) (v e.snd)).trans (by linarith [hv_bd e.fst, hv_bd e.snd])
    cases hYe : Y e with
    | unobserved => simp [edgeTermCurv_def]
    | firstWins =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, mul_one, edgeTermCurv_def]
      exact (inv_lt_deriv2_pairLoss hF true hpair).le
    | secondWins =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, mul_one, edgeTermCurv_def]
      exact (inv_lt_deriv2_pairLoss hF false hpair).le
  have hsum_le : (1 / κ₂) * ∑ e : Pair n,
      (if Y e ≠ .unobserved then (1 : ℝ) else 0) * (u e.fst - u e.snd) ^ 2 ≤
      ∑ e : Pair n, edgeTermCurv F (Y e) e v * (u e.fst - u e.snd) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hcurv e) (sq_nonneg _)
  have hlow := mul_le_mul_of_nonneg_left (hhess u hu) (div_nonneg zero_le_one hF.κ₂_pos.le)
  exact ((by ring : (1 / κ₂) * ((n : ℝ) * p / 2 * ‖u‖ ^ 2) =
    (n : ℝ) * p / (2 * κ₂) * ‖u‖ ^ 2) ▸ hlow).trans hsum_le

/-! ### 3. Matrix Chernoff Concentration for `EdgeHessianEvent` (Lemma 6.3) -/

private lemma integral_edgePairLaw_matrix {d : Type*} [Fintype d] [DecidableEq d]
    {p ρij : ℝ} (hp0 : 0 ≤ p) (hρ0 : 0 ≤ ρij) (hρ1 : ρij ≤ 1) (A : Matrix d d ℝ) :
    ∫ o : EdgeObs, (if o ≠ .unobserved then (1 : ℝ) else 0) • A ∂(edgePairLaw p ρij) =
      p • A := by
  have isFin := fun (c : ℝ) (x : EdgeObs) ↦
    (⟨by simp [Measure.dirac_apply' _ MeasurableSet.univ, ENNReal.ofReal_lt_top]⟩ :
      IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x))
  have _ := isFin (1 - p) .unobserved; have _ := isFin (p * ρij) .firstWins
  have _ := isFin (p * (1 - ρij)) .secondWins
  rw [edgePairLaw_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp only [integral_smul_measure, integral_dirac, ne_eq, not_true_eq_false, ↓reduceIte,
    zero_smul, smul_zero, reduceCtorEq, not_false_eq_true, one_smul, zero_add,
    ENNReal.toReal_ofReal (mul_nonneg hp0 hρ0),
    ENNReal.toReal_ofReal (mul_nonneg hp0 (sub_nonneg.mpr hρ1))]
  rw [← add_smul]; congr 1; ring

/-- Unweighted comparison-graph Laplacian lower-spectral step of **Lemma 6.3**
(`lm: spectrum of likelihood Hessian`): under $p \ge 176 \log n / n$, the unweighted graph
Laplacian satisfies $\lambda_2(L_{\mathcal{G}}) \ge np / 2$ with probability at least
$1 - n^{-10}$. See `edgeNegLogLik_hessian_spectrum_concentration` for the combined two-sided
likelihood Hessian bound. -/
theorem edgeHessian_concentration {n : ℕ} {p : ℝ} {ρ : Fin n → Fin n → ℝ} (hn : 2 ≤ n)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hnp : 176 * Real.log n / n ≤ p)
    (hρ : IsPairwiseProbMatrix ρ) :
    (edgeDataMeasure p ρ).real { Y | ¬ EdgeHessianEvent p Y } ≤ (n : ℝ) ^ (-10 : ℤ) := by
  have _ : Nonempty (Fin (Module.finrank ℝ (onesPerpSubspace n))) :=
    nonempty_finrank_onesPerpSubspace hn
  have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 hρ
  have _ : ∀ e : Pair n, IsProbabilityMeasure (edgePairLaw p (ρ e.fst e.snd)) :=
    fun e ↦ isProbabilityMeasure_edgePairLaw hp0.le hp1 (hρ.nonneg _ _) (hρ.le_one _ _)
  let d := Module.finrank ℝ (onesPerpSubspace n)
  let ν : Pair n → Measure EdgeObs := fun e ↦ edgePairLaw p (ρ e.fst e.snd)
  let φ : Pair n → EdgeObs → Matrix (Fin d) (Fin d) ℝ := fun e o ↦
    (if o ≠ .unobserved then (1 : ℝ) else 0) •
      Matrix.vecMulVec (pairDiffBasisVec e) (pairDiffBasisVec e)
  let X : Pair n → EdgeDataset n → Matrix (Fin d) (Fin d) ℝ := fun e Y ↦ φ e (Y e)
  have hX_ind : iIndepFun X (edgeDataMeasure p ρ) := by
    rw [edgeDataMeasure_def]; exact iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX_meas : ∀ e : Pair n, AEMeasurable (X e) (edgeDataMeasure p ρ) := fun e ↦
    ((Measurable.of_discrete (f := φ e)).comp (measurable_pi_apply e)).aemeasurable
  have hX_psd : ∀ e ∈ (Finset.univ : Finset (Pair n)),
      ∀ᵐ Y ∂(edgeDataMeasure p ρ), (X e Y).PosSemidef := fun e _ ↦
    Filter.Eventually.of_forall fun Y ↦
      (posSemidef_vecMulVec_pairDiffBasisVec e).smul (by split_ifs <;> norm_num)
  have hX_bdd : ∀ e ∈ (Finset.univ : Finset (Pair n)),
      ∀ᵐ Y ∂(edgeDataMeasure p ρ), ‖X e Y‖ ≤ (2 : ℝ) := fun e _ ↦
    Filter.Eventually.of_forall fun Y ↦ by
      dsimp only [X, φ]; rw [norm_smul, Real.norm_eq_abs]
      by_cases hy : Y e = .unobserved
      · simp [hy]
      · simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte, abs_one, one_mul]
        exact norm_vecMulVec_pairDiffBasisVec_le hn e
  have hX_mean : ∑ e : Pair n, ∫ Y, X e Y ∂(edgeDataMeasure p ρ) =
      ((n : ℝ) * p) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hterm : ∀ e : Pair n, ∫ Y, X e Y ∂(edgeDataMeasure p ρ) =
        p • Matrix.vecMulVec (pairDiffBasisVec e) (pairDiffBasisVec e) := fun e ↦ by
      rw [edgeDataMeasure_def]; change ∫ Y, φ e (Function.eval e Y) ∂(Measure.pi ν) = _
      rw [← integral_map (measurable_pi_apply e).aemeasurable
          (Measurable.of_discrete (f := φ e)).aestronglyMeasurable,
        (measurePreserving_eval ν e).map_eq]
      exact integral_edgePairLaw_matrix hp0.le (hρ.nonneg _ _) (hρ.le_one _ _) _
    simp_rw [hterm, ← Finset.smul_sum, sum_pair_vecMulVec_pairDiffBasisVec_eq hn, smul_smul,
      mul_comm p (n : ℝ)]
  have hμ_min : (n : ℝ) * p ≤
      (∑ e : Pair n, ∫ Y, X e Y ∂(edgeDataMeasure p ρ)).lambdaMin := by
    rw [hX_mean, Matrix.isSymm_one.lambdaMin_smul (mul_pos (by exact_mod_cast (by omega : 0 < n))
      hp0).le, Matrix.lambdaMin_one, mul_one]
  have hchernoff := Matrix.matrix_chernoff_lambdaMin_le (μ := edgeDataMeasure p ρ)
    hX_ind hX_meas hX_psd (by norm_num : (0 : ℝ) < 2) hX_bdd hμ_min
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hsub : { Y : EdgeDataset n | ¬ EdgeHessianEvent p Y } ⊆
      { Y : EdgeDataset n | (∑ e : Pair n, X e Y).lambdaMin ≤ (1 - 1 / 2) * ((n : ℝ) * p) } := by
    intro Y hY; simp only [Set.mem_ofPred_eq] at hY ⊢; by_contra! hlt; apply hY; intro u hu
    dsimp only [X, φ] at hlt
    simpa only [id_eq] using le_quadForm_of_smul_one_le_sum_vecMulVec hn Finset.univ
      (fun e ↦ if Y e ≠ .unobserved then (1 : ℝ) else 0) (fun _ _ ↦ by split_ifs <;> norm_num)
      id (μ := (n : ℝ) * p / 2) (by simp only [id_eq]; linarith) u hu
  have hrate : (1 / 8 : ℝ) ≤ Matrix.chernoffLowerRate (1 / 2) := by
    rw [Matrix.chernoffLowerRate_def]
    have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
    rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnp' : 176 * Real.log n ≤ (n : ℝ) * p := (div_le_iff₀' hn_pos).mp hnp
  have hexp_le : -(((n : ℝ) * p) / 2) * Matrix.chernoffLowerRate (1 / 2) ≤
      -((11 : ℝ) * Real.log n) := by
    have h2 := mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ ((n : ℝ) * p) / 2)
    linarith
  have htail : (Fintype.card (Fin d) : ℝ) *
      Real.exp (-(((n : ℝ) * p) / 2) * Matrix.chernoffLowerRate (1 / 2)) ≤
      (n : ℝ) ^ (-10 : ℤ) := by
    have hmul := mul_le_mul (card_finrank_onesPerpSubspace_le (n := n))
      (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le hn_pos.le
    refine hmul.trans_eq ?_
    rw [show -((11 : ℝ) * Real.log n) = -(((11 : ℕ) : ℝ) * Real.log n) by ring, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log hn_pos, show (-10 : ℤ) = 1 + (-(11 : ℤ)) by norm_num,
      zpow_add₀ hn_pos.ne', zpow_one, zpow_neg]
    norm_cast
  exact (measureReal_mono hsub).trans (hchernoff.trans htail)

/-- Combined edge-DP degree and Laplacian spectral regularity concentration (`A₀` and
`EdgeHessianEvent`) with failure probability at most `3 * n ^ (-10)`. -/
theorem edgeSpectrum_concentration {n : ℕ} {p : ℝ} {ρ : Fin n → Fin n → ℝ} (hn : 2 ≤ n)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hnp : 176 * Real.log n / n ≤ p)
    (hρ : IsPairwiseProbMatrix ρ) :
    (edgeDataMeasure p ρ).real { Y | ¬ (EdgeDegreeEvent p Y ∧ EdgeHessianEvent p Y) } ≤
      3 * (n : ℝ) ^ (-10 : ℤ) := by
  have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 hρ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
  have hnp160 : 160 * Real.log n / n ≤ p :=
    (div_le_div_of_nonneg_right (by linarith) hn_pos.le).trans hnp
  have hdeg := edgeDegree_concentration hn hp0 hp1 hnp160 hρ
  have hhess := edgeHessian_concentration hn hp0 hp1 hnp hρ
  have hsub : { Y : EdgeDataset n | ¬ (EdgeDegreeEvent p Y ∧ EdgeHessianEvent p Y) } ⊆
      { Y | ¬ EdgeDegreeEvent p Y } ∪ { Y | ¬ EdgeHessianEvent p Y } := fun Y hY ↦ by
    simpa only [Set.mem_union, Set.mem_ofPred_eq, not_and_or] using hY
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- **Lemma 6.3** (`\label{lm: spectrum of likelihood Hessian}`,
`6_Proofs_Edge_Privacy.tex:216-223`): with probability at least $1 - 3 n^{-10}$ under
$p \ge 176 \log n / n$, simultaneously for all $v \in \mathbb{R}^n$ with
$\|v - \theta^*\|_\infty \le 1$, the negative log-likelihood Hessian $\nabla^2 \mathcal{L}(v; Y)$
satisfies $\frac{n p}{2 \kappa_2} \|u\|_2^2 \le u^\top \nabla^2 \mathcal{L}(v; Y) u$ for all
$u \in \mathbf{1}^\perp$ and
$u^\top \nabla^2 \mathcal{L}(v; Y) u \le 3 \kappa_2 n p \|u\|_2^2$ for all
$u \in \mathbb{R}^n$. -/
theorem edgeNegLogLik_hessian_spectrum_concentration {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hnp : 176 * Real.log n / n ≤ p) {θs : EuclideanSpace ℝ (Fin n)}
    (hθs : θs ∈ ParamBall n) :
    (edgeDataMeasure p (parametricProbMatrix F θs)).real
      { Y | ¬ (∀ v : EuclideanSpace ℝ (Fin n), ‖WithLp.ofLp (v - θs)‖ ≤ 1 →
          (∀ u : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, u i = 0 →
            (n : ℝ) * p / (2 * κ₂) * ‖u‖ ^ 2 ≤
              inner ℝ u (Matrix.toEuclideanLin
                (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
                  (edgeNegLogLik F Y) v) u)) ∧
          (∀ u : EuclideanSpace ℝ (Fin n),
            inner ℝ u (Matrix.toEuclideanLin
              (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
                (edgeNegLogLik F Y) v) u) ≤
              3 * κ₂ * (n : ℝ) * p * ‖u‖ ^ 2)) } ≤
      3 * (n : ℝ) ^ (-10 : ℤ) := by
  have hρ := isPairwiseProbMatrix_parametric hF θs
  have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 hρ
  refine (measureReal_mono ?_).trans (edgeSpectrum_concentration hn hp0 hp1 hnp hρ)
  exact fun _ hY h ↦ hY fun v hv ↦
    ⟨fun u hu ↦ edgeNegLogLik_hessian_lower_of_edgeHessianEvent hF hθs h.2 hv hu,
      fun u ↦ edgeNegLogLik_hessian_upper_of_edgeDegreeEvent hF h.1 v u⟩

end Papers.arxiv_2507_09388
