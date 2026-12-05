module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noémie C. Combe, "Quantum Geometry insights
   in Deep Learning", arXiv:2503.02655 (v1), https://arxiv.org/abs/2503.02655. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Probability.Independence.Integration

/-!
# Wishart Matrices, Wishart Cones, and Monge–Ampère Domain Geometry

Formalizes Theorem 1 and Section 3.2 of Combe, *Quantum Geometry insights in Deep Learning*
(`arXiv:2503.02655v1`), under standard Lean axioms:

* **Gaussian linear pushforward**: Pushing forward $Z \sim \mathcal{N}(0, I_m)$ under
  $z \mapsto W z$ ($W \in \mathbb{R}^{n \times m}$) produces the multivariate Gaussian
  $\mathcal{N}(0, W W^T)$ with covariance matrix $S = W W^T$.
* **Wishart distribution $W_n(m, I)$**: Pushing forward a random $n \times m$ matrix $W$ with
  independent standard Gaussian entries under $W \mapsto W W^T$ defines a probability measure
  supported on the Wishart cone with expected covariance $\mathbb{E}[S] = m I_n$.
* **Wishart cone characterization**:
  $\mathcal{W}_{n,m} = \{ W W^T \mid W \in \mathbb{R}^{n \times m} \}$ equals
  $\{ S \in \mathrm{PSD}_n(\mathbb{R}) \mid \mathrm{rank}(S) \le \min(n, m) \}$.
  It is positive-homogeneous for all $n, m$, and coincides with the full positive semidefinite
  cone (a pointed convex cone) if and only if $n \le m$ (or $n = 0$).
* **Monge–Ampère domain geometry**: The open positive definite interior $\Omega_n$ admits a
  transitive $\mathrm{GL}_n(\mathbb{R})$ congruence action and carries the strictly convex
  Cheng–Yau barrier potential $\Phi(S) = -\log \det S$ with positive-definite Hessian
  metric $g_S(H, K) = \mathrm{tr}(S^{-1} H S^{-1} K)$ and elliptic Monge–Ampère
  determinant identity $\prod_{i \le j} (\lambda_i \lambda_j)^{-1} = (\det S)^{-(n+1)}$.

## Main declarations

* `Papers.arxiv_2503_02655.gaussian_linear_pushforward_law`: Law of $W Z$ for
  $Z \sim \mathcal{N}(0, I_m)$.
* `Papers.arxiv_2503_02655.gaussian_linear_pushforward_covariance`: Covariance of $W Z$
  is $W W^T$.
* `Papers.arxiv_2503_02655.wishartMeasure`: Wishart probability distribution $W_n(m, I)$.
* `Papers.arxiv_2503_02655.wishartMeasure_entry_integral`: $\mathbb{E}[S_{ij}] = m \delta_{ij}$.
* `Papers.arxiv_2503_02655.wishartCone`: Wishart cone
  $\{ W W^T \mid W \in \mathbb{R}^{n \times m} \}$.
* `Papers.arxiv_2503_02655.mem_wishartCone_iff_posSemidef_and_rank_le`: Exact PSD + rank
  characterization of `wishartCone n m`.
* `Papers.arxiv_2503_02655.wishartCone_eq_posSemidef_of_le`: Full PSD cone equality for $n \le m$.
* `Papers.arxiv_2503_02655.wishartCone_add_closed_iff`: Exact convexity criterion
  $n \le m \vee n = 0$.
* `Papers.arxiv_2503_02655.logDetBarrier`: Cheng–Yau barrier $\Phi(S) = -\log \det S$.
* `Papers.arxiv_2503_02655.mongeAmpere_hessian_eigenvalue_prod`: Elliptic Monge–Ampère
  determinant identity $\prod_{i \le j} (\lambda_i \lambda_j)^{-1} = (\det S)^{-(n+1)}$.

## Source correspondence

* `main.tex`, Section 1.1 (`Theorem 1`, lines 54–59) and
  Section 3.2 (`Wishart matrices and Wishart cones`, lines 275–420, Eqs. (7)–(10) and `Theorem 1`).

## Formalization Notes

* In `main.tex` lines 57, 342, and 389–401, Theorem 1 states that
  $\{ W W^T : W \in \mathbb{R}^{n \times m} \}$ is closed under addition (convex) without assuming
  $m \ge n$. For $1 \le m < n$, the rank bound $\mathrm{rank}(S) \le \min(n, m) = m < n$ fails
  under addition (see `wishartCone_add_closed_iff` and `ErrataCounterexamples.lean`). Also line 56
  writes $\mathcal{N}_n(m, I)$ as a typo for $W_n(m, I)$, and line 382 writes
  $(\lambda W)(\lambda W)^T$ instead of $(\sqrt{\lambda} W)(\sqrt{\lambda} W)^T$.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2503_02655

/-! ### 1. Gaussian Linear Pushforward and Covariance Matrix -/

section GaussianPushforward

/-- Continuous linear map on Euclidean spaces induced by an $n \times m$ real matrix `W`. -/
@[expose] noncomputable def rectEuclideanCLM {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) W).toContinuousLinearMap

lemma rectEuclideanCLM_ofLp {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    (rectEuclideanCLM W z).ofLp = W *ᵥ z.ofLp := rfl

lemma rectEuclideanCLM_apply {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    rectEuclideanCLM W z i = (W *ᵥ z.ofLp) i := rfl

/-- Adjoint of `rectEuclideanCLM W` is `rectEuclideanCLM Wᵀ`. -/
lemma adjoint_rectEuclideanCLM {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    (rectEuclideanCLM W).adjoint = rectEuclideanCLM Wᵀ := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, rectEuclideanCLM_ofLp, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pushing forward $Z \sim \mathcal{N}(0, I_m)$ under the linear map $z \mapsto W z$ yields the
multivariate Gaussian distribution $\mathcal{N}(0, W W^T)$. -/
theorem gaussian_linear_pushforward_law {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).map (rectEuclideanCLM W) =
      multivariateGaussian 0 (W * Wᵀ) := by
  have hpos : (W * Wᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose W
  apply Measure.ext_of_charFun
  ext t
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin n)) t).comp (rectEuclideanCLM W)
  have hcf_map :
      charFun ((stdGaussian (EuclideanSpace ℝ (Fin m))).map (rectEuclideanCLM W)) t =
        charFunDual (stdGaussian (EuclideanSpace ℝ (Fin m))) L := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFunDual_apply]
    congr 1; ext z; simp [L, real_inner_comm]
  have hL : L = InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin m))
      (rectEuclideanCLM Wᵀ t) := by
    ext z
    have h_adj := ContinuousLinearMap.adjoint_inner_left (rectEuclideanCLM W) z t
    rw [adjoint_rectEuclideanCLM] at h_adj
    simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDualMap_apply_apply]
    rw [real_inner_comm, h_adj, real_inner_comm]
  rw [hcf_map, hL, charFunDual_stdGaussian, charFun_multivariateGaussian hpos]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hnorm :
      ‖InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin m)) (rectEuclideanCLM Wᵀ t)‖ ^ 2 =
      t.ofLp ⬝ᵥ (W * Wᵀ) *ᵥ t.ofLp := by
    rw [LinearIsometry.norm_map, ← real_inner_self_eq_norm_sq]
    have hadj2 := ContinuousLinearMap.adjoint_inner_left
      (rectEuclideanCLM W) (rectEuclideanCLM Wᵀ t) t
    rw [adjoint_rectEuclideanCLM] at hadj2
    rw [hadj2]
    simp [rectEuclideanCLM_ofLp, ← Matrix.mulVec_mulVec, PiLp.inner_apply, dotProduct, mul_comm]
  norm_cast
  rw [hnorm]
  congr 1
  ring

/-- The covariance bilinear form of $X = W Z$ ($Z \sim \mathcal{N}(0, I_m)$) is given by the
matrix $S = W W^T$. -/
theorem gaussian_linear_pushforward_covariance {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    covarianceBilin
        ((stdGaussian (EuclideanSpace ℝ (Fin m))).map (rectEuclideanCLM W)) u v =
      u.ofLp ⬝ᵥ (W * Wᵀ) *ᵥ v.ofLp := by
  have hpos : (W * Wᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose W
  rw [gaussian_linear_pushforward_law, covarianceBilin_multivariateGaussian hpos]

/-- Entrywise coordinate covariance $\mathrm{Cov}(X_i, X_j) = (W W^T)_{ij}$ for $X = W Z$. -/
theorem gaussian_linear_pushforward_cov_entry {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin n) :
    cov[fun x : EuclideanSpace ℝ (Fin n) ↦ x i, fun x : EuclideanSpace ℝ (Fin n) ↦ x j;
        (stdGaussian (EuclideanSpace ℝ (Fin m))).map (rectEuclideanCLM W)] =
      (W * Wᵀ) i j := by
  have hpos : (W * Wᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose W
  rw [gaussian_linear_pushforward_law, covariance_eval_multivariateGaussian hpos]

end GaussianPushforward

/-! ### 2. Wishart Cone Characterization and Convexity Criterion -/

section WishartCone

/-- The Wishart cone $\mathcal{W}_{n,m} = \{ W W^T \mid W \in \mathbb{R}^{n \times m} \}$ of
covariance matrices generated by $n \times m$ weight matrices. -/
@[expose] def wishartCone (n m : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { S | ∃ W : Matrix (Fin n) (Fin m) ℝ, S = W * Wᵀ }

lemma mem_wishartCone_iff {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    S ∈ wishartCone n m ↔ ∃ W : Matrix (Fin n) (Fin m) ℝ, S = W * Wᵀ := Iff.rfl

/-- Every matrix $S \in \mathcal{W}_{n,m}$ is positive semidefinite. -/
lemma posSemidef_of_mem_wishartCone {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ wishartCone n m) : S.PosSemidef := by
  rcases hS with ⟨W, rfl⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose W

/-- Every matrix $S \in \mathcal{W}_{n,m}$ has rank at most $\min(n, m)$. -/
lemma rank_le_min_of_mem_wishartCone {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ wishartCone n m) : S.rank ≤ min n m := by
  rcases hS with ⟨W, rfl⟩
  refine le_min ?_ ?_
  · exact (Matrix.rank_mul_le_left W Wᵀ).trans (by simpa using Matrix.rank_le_height W)
  · exact (Matrix.rank_mul_le_left W Wᵀ).trans (by simpa using Matrix.rank_le_width W)

private noncomputable def wishartDiagEntry {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hherm : S.IsHermitian) (emb : {i : Fin n // hherm.eigenvalues i ≠ 0} ↪ Fin m)
    (i : Fin n) (j : Fin m) : ℝ :=
  if h : hherm.eigenvalues i ≠ 0 then
    if emb ⟨i, h⟩ = j then Real.sqrt (hherm.eigenvalues i) else 0
  else 0

private lemma wishartDiagEntry_of_eq_zero {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hherm : S.IsHermitian) (emb : {i : Fin n // hherm.eigenvalues i ≠ 0} ↪ Fin m)
    {i : Fin n} (hi : hherm.eigenvalues i = 0) (j : Fin m) :
    wishartDiagEntry hherm emb i j = 0 := by
  simp [wishartDiagEntry, hi]

private lemma wishartDiagEntry_of_ne_zero {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hherm : S.IsHermitian) (emb : {i : Fin n // hherm.eigenvalues i ≠ 0} ↪ Fin m)
    {i : Fin n} (hi : hherm.eigenvalues i ≠ 0) (j : Fin m) :
    wishartDiagEntry hherm emb i j =
      if emb ⟨i, hi⟩ = j then Real.sqrt (hherm.eigenvalues i) else 0 := by
  simp [wishartDiagEntry, hi]

/-- **Characterization of the Wishart cone**: a matrix $S \in \mathbb{R}^{n \times n}$
belongs to $\mathcal{W}_{n,m}$ if and only if $S$ is positive semidefinite and
$\mathrm{rank}(S) \le \min(n, m)$. -/
theorem mem_wishartCone_iff_posSemidef_and_rank_le {n m : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} :
    S ∈ wishartCone n m ↔ S.PosSemidef ∧ S.rank ≤ min n m := by
  refine ⟨fun h ↦ ⟨posSemidef_of_mem_wishartCone h, rank_le_min_of_mem_wishartCone h⟩, ?_⟩
  rintro ⟨hpos, hrank⟩
  have hherm : S.IsHermitian := hpos.isHermitian
  have hcard : Fintype.card {i : Fin n // hherm.eigenvalues i ≠ 0} ≤ m := by
    rw [← hherm.rank_eq_card_non_zero_eigs]
    exact hrank.trans (min_le_right n m)
  let emb : {i : Fin n // hherm.eigenvalues i ≠ 0} ↪ Fin m :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  let U : Matrix (Fin n) (Fin n) ℝ := (hherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin m) ℝ := Matrix.of (wishartDiagEntry hherm emb)
  refine ⟨U * D, ?_⟩
  have hDD : D * Dᵀ = Matrix.diagonal hherm.eigenvalues := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, D, Matrix.of_apply]
    by_cases hi : hherm.eigenvalues i = 0
    · simp [wishartDiagEntry_of_eq_zero hherm emb hi, hi]
    · simp only [wishartDiagEntry_of_ne_zero hherm emb hi]
      by_cases hik : i = k
      · subst hik
        rw [Finset.sum_eq_single (emb ⟨i, hi⟩)]
        · simp [wishartDiagEntry_of_ne_zero hherm emb hi,
            Real.mul_self_sqrt (hpos.eigenvalues_nonneg i)]
        · intro j _ hj; simp [Ne.symm hj]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · simp only [hik, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hk : hherm.eigenvalues k = 0
        · simp [wishartDiagEntry_of_eq_zero hherm emb hk]
        · simp only [wishartDiagEntry_of_ne_zero hherm emb hk]
          split_ifs with h1 h2
          · exfalso
            have hinj : (⟨i, hi⟩ : {i // hherm.eigenvalues i ≠ 0}) = ⟨k, hk⟩ :=
              emb.injective (h1.trans h2.symm)
            exact hik (congrArg Subtype.val hinj)
          · ring
          · ring
          · ring
  have hspec := hherm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
  calc S = U * Matrix.diagonal (RCLike.ofReal ∘ hherm.eigenvalues) * Uᵀ := hspec
    _ = U * (D * Dᵀ) * Uᵀ := by simp [hDD]
    _ = (U * D) * (U * D)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The zero matrix lies in `wishartCone n m`. -/
lemma zero_mem_wishartCone (n m : ℕ) : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ wishartCone n m :=
  ⟨0, by simp⟩

/-- Positive homogeneity of the Wishart cone: for any `c ≥ 0` and $S \in \mathcal{W}_{n,m}$,
$c S = (\sqrt{c} W)(\sqrt{c} W)^T \in \mathcal{W}_{n,m}$. -/
lemma smul_mem_wishartCone {n m : ℕ} {c : ℝ} (hc : 0 ≤ c) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ wishartCone n m) : c • S ∈ wishartCone n m := by
  rcases hS with ⟨W, rfl⟩
  refine ⟨Real.sqrt c • W, ?_⟩
  simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc]

/-- In the full-rank regime $n \le m$, the Wishart cone coincides with the entire cone of
$n \times n$ positive semidefinite matrices. -/
theorem wishartCone_eq_posSemidef_of_le {n m : ℕ} (hnm : n ≤ m) :
    wishartCone n m = { S : Matrix (Fin n) (Fin n) ℝ | S.PosSemidef } := by
  ext S
  rw [mem_wishartCone_iff_posSemidef_and_rank_le]
  simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro _
  rw [Nat.min_eq_left hnm]
  simpa using Matrix.rank_le_height S

/-- In the full-rank regime $n \le m$, the Wishart cone is a
`PointedCone ℝ (Matrix (Fin n) (Fin n) ℝ)`. -/
def wishartPointedCone (n m : ℕ) (hnm : n ≤ m) : PointedCone ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := wishartCone n m
  zero_mem' := zero_mem_wishartCone n m
  add_mem' {A B} hA hB := by
    rw [wishartCone_eq_posSemidef_of_le hnm] at hA hB ⊢
    exact hA.add hB
  smul_mem' c A hA := smul_mem_wishartCone c.2 hA

/-- **Exact convexity criterion for the Wishart cone**: $\mathcal{W}_{n,m}$ is closed under
matrix addition if and only if $n \le m$, $n = 0$, or $m = 0$. -/
theorem wishartCone_add_closed_iff (n m : ℕ) :
    (∀ S₁ ∈ wishartCone n m, ∀ S₂ ∈ wishartCone n m, S₁ + S₂ ∈ wishartCone n m) ↔
      n ≤ m ∨ n = 0 ∨ m = 0 := by
  refine ⟨fun hadd ↦ ?_, ?_⟩
  · by_contra! hnot
    rcases hnot with ⟨hmn, hn0, hm0⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    let E : Fin n → Matrix (Fin n) (Fin n) ℝ := fun k ↦ Matrix.single k k (1 : ℝ)
    have hE_mem : ∀ k : Fin n, E k ∈ wishartCone n m := by
      intro k
      rw [mem_wishartCone_iff_posSemidef_and_rank_le]
      refine ⟨?_, ?_⟩
      · have hdiag : E k = Matrix.diagonal (Pi.single k (1 : ℝ)) := by
          ext i j
          by_cases hi : i = k <;> by_cases hj : j = k <;>
            simp [E, Matrix.single, Matrix.diagonal_apply, hi, hj, Ne.symm]
        rw [hdiag, Matrix.posSemidef_diagonal_iff]
        intro i; by_cases hik : i = k <;> simp [hik]
      · have hle1 : (E k).rank ≤ 1 := by
          let v : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = k then (1 : ℝ) else 0
          have hv : E k = v * vᵀ := by
            ext i j
            by_cases hi : i = k <;> by_cases hj : j = k <;>
              simp [E, v, Matrix.mul_apply, Matrix.single, Matrix.of_apply, hi, hj, Ne.symm]
          rw [hv]
          exact (Matrix.rank_mul_le_left v vᵀ).trans (by simpa using Matrix.rank_le_width v)
        exact hle1.trans (Nat.le_min.mpr ⟨hn_pos, hm_pos⟩)
    have hsum_mem : ∀ s : Finset (Fin n), (∑ k ∈ s, E k) ∈ wishartCone n m := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using zero_mem_wishartCone n m
      | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact hadd _ (hE_mem a) _ ih
    have hone : (∑ k : Fin n, E k) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp only [Matrix.sum_apply, E, Matrix.single, Matrix.of_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs with hx
        · exact absurd (hx.1.symm.trans hx.2) hij
        · rfl
    have hone_mem : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ wishartCone n m := by
      rw [← hone]; exact hsum_mem Finset.univ
    have hrank1 := rank_le_min_of_mem_wishartCone hone_mem
    rw [Matrix.rank_one, Fintype.card_fin] at hrank1
    omega
  · rintro (hnm | rfl | rfl) S₁ h₁ S₂ h₂
    · rw [wishartCone_eq_posSemidef_of_le hnm] at h₁ h₂ ⊢
      exact h₁.add h₂
    · exact ⟨0, Subsingleton.elim _ _⟩
    · rcases h₁ with ⟨W₁, rfl⟩
      rcases h₂ with ⟨W₂, rfl⟩
      exact ⟨0, by ext i j; simp⟩

end WishartCone

/-! ### 3. Wishart Distribution $W_n(m, I)$ -/

section WishartDistribution

/-- Standard Gaussian matrix measure on `Matrix (Fin n) (Fin m) ℝ` with independent
$\mathcal{N}(0, 1)$ entries. -/
@[expose] noncomputable def standardGaussianMatrixMeasure (n m : ℕ) :
    Measure (Matrix (Fin n) (Fin m) ℝ) :=
  (Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)).map
    (fun f ↦ Matrix.of fun i j ↦ f (i, j))

private lemma measurable_of_curry (n m : ℕ) :
    Measurable (fun f : Fin n × Fin m → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) := by
  change Measurable (fun (f : Fin n × Fin m → ℝ) (i : Fin n) (j : Fin m) ↦ f (i, j))
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  exact measurable_pi_apply (i, j)

instance isProbabilityMeasure_standardGaussianMatrixMeasure (n m : ℕ) :
    IsProbabilityMeasure (standardGaussianMatrixMeasure n m) where
  measure_univ := by
    rw [standardGaussianMatrixMeasure,
      Measure.map_apply (measurable_of_curry n m) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- The Wishart distribution $W_n(m, I)$ on `Matrix (Fin n) (Fin n) ℝ`, defined as the law of
$S = W W^T$ where $W$ has independent $\mathcal{N}(0, 1)$ entries. -/
@[expose] noncomputable def wishartMeasure (n m : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (standardGaussianMatrixMeasure n m).map (fun W ↦ W * Wᵀ)

private lemma measurable_mul_transpose (n m : ℕ) :
    Measurable (fun W : Matrix (Fin n) (Fin m) ℝ ↦ W * Wᵀ) := by
  change Measurable (fun (W : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin n) ↦
    ∑ k : Fin m, W i k * W j k)
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  fun_prop

instance isProbabilityMeasure_wishartMeasure (n m : ℕ) :
    IsProbabilityMeasure (wishartMeasure n m) where
  measure_univ := by
    rw [wishartMeasure, Measure.map_apply (measurable_mul_transpose n m) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- The Wishart cone is Borel measurable as the continuous image of $\mathbb{R}^{n \times m}$. -/
lemma measurableSet_wishartCone (n m : ℕ) : MeasurableSet (wishartCone n m) := by
  let g : (Fin n × Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun f ↦ (Matrix.of fun i j ↦ f (i, j)) * (Matrix.of fun i j ↦ f (i, j))ᵀ
  have hcont : Continuous g := by
    change Continuous (fun (f : Fin n × Fin m → ℝ) (i : Fin n) (j : Fin n) ↦
      ∑ k : Fin m, f (i, k) * f (j, k))
    fun_prop
  have hrange : wishartCone n m = Set.range g := by
    ext S
    simp only [wishartCone, Set.mem_ofPred_eq, Set.mem_range, g]
    refine ⟨fun ⟨W, hW⟩ ↦ ⟨fun p ↦ W p.1 p.2, ?_⟩, fun ⟨f, hf⟩ ↦ ⟨_, hf.symm⟩⟩
    ext i j
    simp [hW, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hrange]
  obtain ⟨K, hK_comp, hK_eq⟩ := isSigmaCompact_range hcont
  rw [← hK_eq]
  exact MeasurableSet.iUnion fun k ↦ (hK_comp k).measurableSet

/-- Every sample from the Wishart distribution $W_n(m, I)$ lies in the Wishart cone
$\mathcal{W}_{n,m}$. -/
theorem ae_mem_wishartCone_wishartMeasure (n m : ℕ) :
    ∀ᵐ S ∂(wishartMeasure n m), S ∈ wishartCone n m := by
  rw [wishartMeasure]
  refine (ae_map_iff (measurable_mul_transpose n m).aemeasurable
    (measurableSet_wishartCone n m)).mpr ?_
  exact Filter.Eventually.of_forall fun W ↦ ⟨W, rfl⟩

/-- Expected covariance matrix under the Wishart distribution $W_n(m, I)$:
$\mathbb{E}[S_{ij}] = m \delta_{ij}$, i.e. $\mathbb{E}[S] = m I_n$. -/
theorem wishartMeasure_entry_integral (n m : ℕ) (i j : Fin n) :
    ∫ S, S i j ∂(wishartMeasure n m) = if i = j then (m : ℝ) else 0 := by
  have h_eval_sq : Measurable (fun S : Matrix (Fin n) (Fin n) ℝ ↦ S i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have h_eval_rect : Measurable (fun W : Matrix (Fin n) (Fin m) ℝ ↦ (W * Wᵀ) i j) :=
    h_eval_sq.comp (measurable_mul_transpose n m)
  rw [wishartMeasure, integral_map (measurable_mul_transpose n m).aemeasurable
    h_eval_sq.aestronglyMeasurable, standardGaussianMatrixMeasure,
    integral_map (measurable_of_curry n m).aemeasurable h_eval_rect.aestronglyMeasurable]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hint2 : ∀ p : Fin n × Fin m,
      MemLp (fun f : Fin n × Fin m → ℝ ↦ f p) 2
        (Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)) := by
    intro p
    have hint_id : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
      IsGaussian.memLp_dual (gaussianReal 0 1) (ContinuousLinearMap.id ℝ ℝ) 2 (by simp)
    rw [← (measurePreserving_eval (fun _ : Fin n × Fin m ↦ gaussianReal 0 1) p).map_eq] at hint_id
    exact (memLp_map_measure_iff hint_id.aestronglyMeasurable
      (measurable_pi_apply p).aemeasurable).mp hint_id
  have hsum_int_able : ∀ s : Finset (Fin m),
      Integrable (fun f : Fin n × Fin m → ℝ ↦ ∑ k ∈ s, f (i, k) * f (j, k))
        (Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hint2 (i, a)).integrable_mul (hint2 (j, a))).add ih
  have hsum_int : ∀ s : Finset (Fin m),
      (∫ f : Fin n × Fin m → ℝ, ∑ k ∈ s, f (i, k) * f (j, k)
        ∂Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)) =
      ∑ k ∈ s, ∫ f : Fin n × Fin m → ℝ, f (i, k) * f (j, k)
        ∂Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hadd := integral_add ((hint2 (i, a)).integrable_mul (hint2 (j, a))) (hsum_int_able s)
        dsimp only [Pi.mul_apply] at hadd
        rw [hadd, ih]
  rw [hsum_int]
  have hterm : ∀ k : Fin m,
      (∫ f : Fin n × Fin m → ℝ, f (i, k) * f (j, k)
        ∂Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)) =
      if i = j then (1 : ℝ) else 0 := by
    intro k
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq :
          (∫ f : Fin n × Fin m → ℝ, f (i, k) * f (i, k)
            ∂Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)) =
          ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 := by
        have hcomp := integral_map
          (μ := Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1))
          (measurable_pi_apply (i, k)).aemeasurable
          (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
        rw [(measurePreserving_eval (fun _ : Fin n × Fin m ↦ gaussianReal 0 1) (i, k)).map_eq]
          at hcomp
        simpa [sq] using hcomp.symm
      rw [hsq]
      have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral (measurable_id.aemeasurable)] at hvar
      simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one, id_eq] at hvar
      exact hvar
    · simp only [hij, ↓reduceIte]
      have hiindep : ProbabilityTheory.iIndepFun
          (fun (p : Fin n × Fin m) (f : Fin n × Fin m → ℝ) ↦ f p)
          (Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)) :=
        ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
      have hindep : ProbabilityTheory.IndepFun (fun f : Fin n × Fin m → ℝ ↦ f (i, k))
          (fun f : Fin n × Fin m → ℝ ↦ f (j, k))
          (Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)) :=
        hiindep.indepFun (by simp [hij])
      have hint_i : Integrable (fun f : Fin n × Fin m → ℝ ↦ f (i, k))
          (Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)) :=
        (hint2 (i, k)).integrable one_le_two
      have hint_j : Integrable (fun f : Fin n × Fin m → ℝ ↦ f (j, k))
          (Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)) :=
        (hint2 (j, k)).integrable one_le_two
      rw [hindep.integral_fun_mul_eq_mul_integral hint_i.aestronglyMeasurable
        hint_j.aestronglyMeasurable]
      have hzero_i : (∫ f : Fin n × Fin m → ℝ, f (i, k)
          ∂Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)) = 0 := by
        have hcomp := integral_map
          (μ := Measure.pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1))
          (measurable_pi_apply (i, k)).aemeasurable
          (f := fun x : ℝ ↦ x) (by fun_prop)
        rw [(measurePreserving_eval (fun _ : Fin n × Fin m ↦ gaussianReal 0 1) (i, k)).map_eq]
          at hcomp
        simpa [integral_id_gaussianReal] using hcomp.symm
      rw [hzero_i, zero_mul]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

end WishartDistribution

/-! ### 4. Monge–Ampère Domain Structure on the Open Positive Definite Cone -/

section MongeAmpereDomain

/-- The open positive definite cone $\Omega_n = \{ S \in \mathbb{R}^{n \times n} \mid S \succ 0 \}$,
forming the interior of the full-rank Wishart cone. -/
@[expose] def posDefConeSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { S | S.PosDef }

/-- Transitive congruence action of $\mathrm{GL}_n(\mathbb{R})$ on the open cone $\Omega_n$:
for any $S_1, S_2 \in \Omega_n$, there exists $g \in \mathrm{GL}_n(\mathbb{R})$ such that
$g S_1 g^T = S_2$. -/
theorem posDef_congruence_transitive {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) ℝ,
      (g : Matrix (Fin n) (Fin n) ℝ) * S₁ * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ = S₂ := by
  obtain ⟨C₁, hC₁⟩ := h₁.exists_generalLinearGroup_mul_transpose_eq
  obtain ⟨C₂, hC₂⟩ := h₂.exists_generalLinearGroup_mul_transpose_eq
  refine ⟨C₂ * C₁⁻¹, ?_⟩
  have hinv : ((C₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      (C₁ : Matrix (Fin n) (Fin n) ℝ) = 1 := Units.inv_mul C₁
  have hinvT : (C₁ : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      ((C₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  have hcoe : ((C₂ * C₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (C₂ : Matrix (Fin n) (Fin n) ℝ) *
        ((C₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := rfl
  rw [hcoe]
  calc ((C₂ : Matrix (Fin n) (Fin n) ℝ) *
          ((C₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) * S₁ *
        ((C₂ : Matrix (Fin n) (Fin n) ℝ) *
          ((C₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))ᵀ
      = (C₂ : Matrix (Fin n) (Fin n) ℝ) *
          (((C₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            (C₁ : Matrix (Fin n) (Fin n) ℝ)) *
          ((C₁ : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            ((C₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
          (C₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          rw [← hC₁, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (C₂ : Matrix (Fin n) (Fin n) ℝ) * (C₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          rw [hinv, hinvT, Matrix.mul_one, Matrix.mul_one]
    _ = S₂ := hC₂

/-- Canonical Cheng–Yau / Koecher Monge–Ampère barrier potential
$\Phi(S) = -\log \det(S)$ on the open positive definite cone $\Omega_n$. -/
@[expose] noncomputable def logDetBarrier {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -Real.log S.det

lemma logDetBarrier_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    logDetBarrier S = -Real.log S.det := rfl

/-- $\Phi(S) = -\log \det(S)$ is strictly convex on the open Wishart cone $\Omega_n$. -/
theorem strictConvexOn_logDetBarrier (n : ℕ) :
    StrictConvexOn ℝ (posDefConeSet n) (logDetBarrier (n := n)) :=
  Matrix.strictConvexOn_neg_log_det_posDef

/-- Boundary blow-up: $\Phi(S_k) \to +\infty$ as $S_k \in \Omega_n$ approaches the
boundary $\partial \Omega_n$. -/
theorem tendsto_logDetBarrier_atTop_of_not_posDef {n : ℕ} {α : Type*} {l : Filter α}
    {f : α → Matrix (Fin n) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hf : Tendsto f l (𝓝 S)) (hpd : ∀ᶠ x in l, (f x).PosDef) (hS : ¬ S.PosDef) :
    Tendsto (fun x ↦ logDetBarrier (f x)) l atTop :=
  Matrix.tendsto_neg_log_det_atTop_of_not_posDef hf hpd hS

open scoped Matrix.Norms.Operator in
/-- First directional derivative of $\Phi(S) = -\log \det(S)$ at $S \in \Omega_n$
is $D\Phi(S)[H] = -\mathrm{tr}(S^{-1} H)$. -/
theorem fderiv_logDetBarrier_apply {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (logDetBarrier (n := n)) S H = -(S⁻¹ * H).trace := by
  have h := DFunLike.congr_fun (Matrix.hasFDerivAt_log_det_of_posDef hS).neg.fderiv H
  change (fderiv ℝ (-(fun M : Matrix (Fin n) (Fin n) ℝ ↦ Real.log M.det)) S) H =
    -(S⁻¹ * H).trace
  exact h

/-- Cheng–Yau Riemannian metric $g_S(H, K) = \mathrm{tr}(S^{-1} H S^{-1} K)$ on the
open positive definite cone $\Omega_n$. -/
@[expose] noncomputable def chengYauMetric {n : ℕ} (S H K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (S⁻¹ * H * S⁻¹ * K).trace

lemma chengYauMetric_def {n : ℕ} (S H K : Matrix (Fin n) (Fin n) ℝ) :
    chengYauMetric S H K = (S⁻¹ * H * S⁻¹ * K).trace := rfl

/-- The Cheng–Yau metric $g_S(H, H) = \mathrm{tr}(S^{-1} H S^{-1} H)$ is
strictly positive for every nonzero symmetric tangent matrix $H$ at $S \succ 0$. -/
theorem chengYauMetric_self_pos {n : ℕ} {S H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hH_symm : H.IsSymm) (hH_ne : H ≠ 0) :
    0 < chengYauMetric S H H := by
  have hsqrt_inv_herm : (CFC.sqrt S)⁻¹.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg S).posSemidef.inv.isHermitian
  let Y : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt S)⁻¹ * H * (CFC.sqrt S)⁻¹
  have hY_symm : Yᵀ = Y := by
    have h1 : (CFC.sqrt S)⁻¹ᵀ = (CFC.sqrt S)⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsqrt_inv_herm
    simp only [Y, Matrix.transpose_mul, Matrix.mul_assoc, h1, hH_symm.eq]
  have hsqrt_det_ne : (CFC.sqrt S).det ≠ 0 := by
    rw [Matrix.PosSemidef.det_sqrt hS.posSemidef]
    simpa using Real.sqrt_ne_zero'.mpr hS.det_pos
  have hY_ne : Y ≠ 0 := by
    intro hY0
    have hmul : (CFC.sqrt S) * Y * (CFC.sqrt S) = 0 := by simp [hY0]
    simp only [Y, ← Matrix.mul_assoc] at hmul
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hsqrt_det_ne),
      Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hsqrt_det_ne),
      Matrix.mul_one] at hmul
    exact hH_ne hmul
  have hsq_eq : (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  have htrace_eq : chengYauMetric S H H = (Yᵀ * Y).trace := by
    rw [hY_symm, chengYauMetric_def]
    calc (S⁻¹ * H * S⁻¹ * H).trace
        = ((CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ * H * ((CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹) * H).trace := by
            rw [hsq_eq]
      _ = ((CFC.sqrt S)⁻¹ * ((CFC.sqrt S)⁻¹ * H * (CFC.sqrt S)⁻¹ *
            ((CFC.sqrt S)⁻¹ * H))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((CFC.sqrt S)⁻¹ * H * (CFC.sqrt S)⁻¹ *
            ((CFC.sqrt S)⁻¹ * H) * (CFC.sqrt S)⁻¹).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (Y * Y).trace := by
            simp only [Y, Matrix.mul_assoc]
  rw [htrace_eq]
  have hnonneg : 0 ≤ (Yᵀ * Y).trace := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg
  refine lt_of_le_of_ne hnonneg (Ne.symm ?_)
  rw [ne_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  exact hY_ne

/-- **Elliptic Monge–Ampère determinant identity on $\Omega_n$**: on the symmetric matrix space
$\mathrm{Sym}_n(\mathbb{R})$ of dimension $n(n+1)/2$, the product of the Hessian eigenvalues
$(\lambda_i \lambda_j)^{-1}$ ($1 \le i \le j \le n$) of $\Phi(S) = -\log \det S$ equals
$(\det S)^{-(n+1)} = \exp((n+1)\Phi(S))$. -/
theorem mongeAmpere_hessian_eigenvalue_prod {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ici i, (d i * d j)⁻¹) =
      ((Matrix.diagonal d).det)⁻¹ ^ (n + 1) := by
  have hprod_all :
      (∏ i : Fin n, ∏ j : Fin n, (d i * d j)⁻¹) =
        (∏ i : Fin n, ∏ j ∈ Finset.Ici i, (d i * d j)⁻¹) ^ 2 /
          (∏ i : Fin n, (d i * d i)⁻¹) := by
    have hsplit : ∀ i : Fin n,
        (∏ j : Fin n, (d i * d j)⁻¹) =
          (∏ j ∈ Finset.Ici i, (d i * d j)⁻¹) * (∏ j ∈ Finset.Iio i, (d i * d j)⁻¹) := by
      intro i
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Ici, Finset.mem_Iio] at hj1 hj2; omega)]
      congr 1; ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Ici,
        Finset.mem_Iio, true_iff]; omega
    simp_rw [hsplit, Finset.prod_mul_distrib]
    have hswap :
        (∏ i : Fin n, ∏ j ∈ Finset.Iio i, (d i * d j)⁻¹) *
          (∏ i : Fin n, (d i * d i)⁻¹) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ici i, (d i * d j)⁻¹ := by
      have hcomm :
          (∏ i : Fin n, ∏ j ∈ Finset.Iio i, (d i * d j)⁻¹) =
            ∏ j : Fin n, ∏ i ∈ Finset.Ioi j, (d j * d i)⁻¹ := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
            Finset.mem_Ioi, true_and] at hp ⊢; exact hp
        · intro p₁ _ p₂ _ h; ext <;> simp_all
        · intro q hq; refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi,
            Finset.mem_Iio, true_and] at hq ⊢; exact hq
        · intro p _; rw [mul_comm]
      rw [hcomm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hici : Finset.Ici i = insert i (Finset.Ioi i) := by
        ext j; simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi]; omega
      rw [hici, Finset.prod_insert (by simp), mul_comm]
    have hdiag_ne : (∏ i : Fin n, (d i * d i)⁻¹) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (mul_ne_zero (hd i).ne' (hd i).ne')
    calc (∏ i : Fin n, ∏ j ∈ Finset.Ici i, (d i * d j)⁻¹) *
            (∏ i : Fin n, ∏ j ∈ Finset.Iio i, (d i * d j)⁻¹)
        = (∏ i : Fin n, ∏ j ∈ Finset.Ici i, (d i * d j)⁻¹) *
            (((∏ i : Fin n, ∏ j ∈ Finset.Iio i, (d i * d j)⁻¹) *
              (∏ i : Fin n, (d i * d i)⁻¹)) / (∏ i : Fin n, (d i * d i)⁻¹)) := by
            rw [mul_div_assoc, div_self hdiag_ne, mul_one]
      _ = (∏ i : Fin n, ∏ j ∈ Finset.Ici i, (d i * d j)⁻¹) ^ 2 /
            (∏ i : Fin n, (d i * d i)⁻¹) := by
            rw [hswap, sq, mul_div_assoc]
  have hleft :
      (∏ i : Fin n, ∏ j : Fin n, (d i * d j)⁻¹) =
        ((Matrix.diagonal d).det)⁻¹ ^ (2 * n) := by
    simp only [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Matrix.det_diagonal, Finset.prod_inv_distrib]
    rw [Finset.prod_pow, ← Finset.prod_inv_distrib, ← pow_add, two_mul]
  have hdiag_eq :
      (∏ i : Fin n, (d i * d i)⁻¹) = ((Matrix.diagonal d).det)⁻¹ ^ 2 := by
    simp only [mul_inv, Finset.prod_mul_distrib, Matrix.det_diagonal, ← Finset.prod_inv_distrib, sq]
  have hsq :
      (∏ i : Fin n, ∏ j ∈ Finset.Ici i, (d i * d j)⁻¹) ^ 2 =
        (((Matrix.diagonal d).det)⁻¹ ^ (n + 1)) ^ 2 := by
    have hdiag_ne : (∏ i : Fin n, (d i * d i)⁻¹) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (mul_ne_zero (hd i).ne' (hd i).ne')
    have h1 : (∏ i : Fin n, ∏ j ∈ Finset.Ici i, (d i * d j)⁻¹) ^ 2 =
        (∏ i : Fin n, ∏ j : Fin n, (d i * d j)⁻¹) * (∏ i : Fin n, (d i * d i)⁻¹) := by
      rw [hprod_all, div_mul_cancel₀ _ hdiag_ne]
    rw [h1, hleft, hdiag_eq, ← pow_add]
    ring
  have hpos_lhs : 0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ici i, (d i * d j)⁻¹ :=
    Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦
      inv_nonneg.mpr (mul_nonneg (hd i).le (hd j).le)
  have hpos_rhs : 0 ≤ ((Matrix.diagonal d).det)⁻¹ ^ (n + 1) := by
    rw [Matrix.det_diagonal]
    exact pow_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun i _ ↦ (hd i).le)) _
  exact (sq_eq_sq₀ hpos_lhs hpos_rhs).mp hsq

end MongeAmpereDomain

end Papers.arxiv_2503_02655
