module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, Jeremy Coulson, "Online Subspace
   Learning on Flag Manifolds for System Identification", arXiv:2511.06416,
   https://arxiv.org/abs/2511.06416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Geometry.Riemannian.FlagManifold
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2511_06416.SubspaceGeometry
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Section 4: Online Subspace Learning on Flag Manifolds (`FRONT` and `GREAT`)

Formalizes Section 4 (`v2/paper_v2.tex`, lines 117–240) of Jin and Coulson, *Online Subspace
Learning on Flag Manifolds for System Identification* (`arXiv:2511.06416`), under standard Lean
axioms inside `namespace Papers.«arxiv-2511.06416»`.

## Main declarations

* **Data windows, PCA & Flag Trick costs**: `dataWindowMatrix`, `grassmannCost`,
  `grassmannCost_eq_frobenius_sq`, `flagTrickMatrix`, `flagCost`, `flagCost_eq_frobenius_sq`,
  `flagCost_singleton_eq_grassmannCost`.
* **Closed-form optimality of PCA and Flag Trick**: `pcaSubspace`,
  `grassmannCost_pcaSubspace_eq`, `grassmannCost_ge_sum_tail_singularValues`,
  `exists_grassmannCost_minimizer`, `pcaFlag`, `flagCost_pcaFlag_eq`,
  `flagCost_ge_canonicalSVD`, `exists_flagCost_minimizer`.
* **Smoothness and Riemannian gradient descent (`FRONT` & `GREAT`)**: `contMDiff_grassmannCost`,
  `mdifferentiable_grassmannCost`, `contMDiff_flagCost`, `mdifferentiable_flagCost`,
  `frontStep`, `frontInnerIterate`, `frontOuterUpdate`, `frontRun`, `frontInnerState`,
  `greatStep`, `greatInnerIterate`, `greatOuterUpdate`, `greatRun`, `greatInnerState`.
* **Algorithm equivalence and Proposition 1**: `Algorithm`, `Algorithm.iterate`,
  `AlgorithmsEquivalent`, `algorithmsEquivalent_iff_eq`, `TimeAlgorithm`,
  `TimeAlgorithm.runFrom`, `TimeAlgorithmsEquivalent`, `frontStep_singletonRiemannianIsometry`,
  `frontOuterUpdate_singletonRiemannianIsometry`,
  `algorithmsEquivalent_frontOuterUpdate_greatOuterUpdate`,
  `frontRun_singletonRiemannianIsometry`, `chordalDist_frontRun_singleton_eq_greatRun`,
  and concrete `(3, ![1])` non-vacuity witness.
-/

public section

namespace Papers.arxiv_2511_06416

noncomputable section

open Module Set
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### 1. Data Window, Cost Functions, and Closed-Form Optimality -/

section WindowAndCosts

/-- Sliding data window matrix $W_t = [w_{t-T+1} \;\cdots\; w_t] \in \mathbb{R}^{p \times T}$. -/
def dataWindowMatrix {p : ℕ} (w : ℕ → Fin p → ℝ) (T t : ℕ) : Matrix (Fin p) (Fin T) ℝ :=
  Matrix.of fun i s ↦ w (t + 1 - T + s.1) i

theorem dataWindowMatrix_def {p : ℕ} (w : ℕ → Fin p → ℝ) (T t : ℕ) :
    dataWindowMatrix w T t = Matrix.of fun i s ↦ w (t + 1 - T + s.1) i := by rfl

@[simp]
theorem dataWindowMatrix_apply {p : ℕ} (w : ℕ → Fin p → ℝ) (T t : ℕ) (i : Fin p) (s : Fin T) :
    dataWindowMatrix w T t i s = w (t + 1 - T + s.1) i := by rfl

/-- Column `s` of `dataWindowMatrix w T t` equals `w (t - (T - 1) + s)` when `1 ≤ T ≤ t + 1`. -/
theorem dataWindowMatrix_col {p : ℕ} (w : ℕ → Fin p → ℝ) {T t : ℕ}
    (hT : 1 ≤ T) (ht : T - 1 ≤ t) (s : Fin T) :
    (fun i ↦ dataWindowMatrix w T t i s) = w (t - (T - 1) + s.1) := by
  funext i; simp only [dataWindowMatrix_apply]; congr 2; omega

/-- When `1 ≤ T` and `T - 1 ≤ t`, the last column of `dataWindowMatrix w T t` is `w t`. -/
theorem dataWindowMatrix_last_col {p : ℕ} (w : ℕ → Fin p → ℝ) {T t : ℕ}
    (hT : 1 ≤ T) (ht : T - 1 ≤ t) :
    (fun i ↦ dataWindowMatrix w T t i ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩) = w t := by
  rw [dataWindowMatrix_col w hT ht]; congr 1; simp only; omega

/-- Grassmannian PCA cost $g_W(\bm{U}) = \|W - \Pi_{\bm{U}} W\|_F^2$. -/
def grassmannCost {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (U : Manifold.RealGrassmannian p r) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin T, (W - U.projectorMatrix * W) i j ^ 2

theorem grassmannCost_def {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (U : Manifold.RealGrassmannian p r) :
    grassmannCost W U = ∑ i : Fin p, ∑ j : Fin T, (W - U.projectorMatrix * W) i j ^ 2 := by rfl

theorem grassmannCost_nonneg {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (U : Manifold.RealGrassmannian p r) : 0 ≤ grassmannCost W U :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm formulation `grassmannCost W U = ‖W - U.projectorMatrix * W‖ ^ 2`. -/
theorem grassmannCost_eq_frobenius_sq {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (U : Manifold.RealGrassmannian p r) :
    grassmannCost W U = ‖W - U.projectorMatrix * W‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, grassmannCost_def]
  simp only [sq]

/-- Flag-trick averaged projector matrix $\frac{1}{d} \sum_{i=1}^d \Pi_{\bm{U}_i}$. -/
def flagTrickMatrix {p d : ℕ} {q : Fin d → ℕ}
    (F : Manifold.RealFlagManifold p q) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / (d : ℝ)) • ∑ i : Fin d, F.projectorMatrix i

theorem flagTrickMatrix_def {p d : ℕ} {q : Fin d → ℕ} (F : Manifold.RealFlagManifold p q) :
    flagTrickMatrix F = (1 / (d : ℝ)) • ∑ i : Fin d, F.projectorMatrix i := by rfl

@[simp]
theorem flagTrickMatrix_apply {p d : ℕ} {q : Fin d → ℕ} (F : Manifold.RealFlagManifold p q)
    (a b : Fin p) :
    flagTrickMatrix F a b = (1 / (d : ℝ)) * ∑ i : Fin d, F.projectorMatrix i a b := by
  simp [flagTrickMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

theorem flagTrickMatrix_isSymm {p d : ℕ} {q : Fin d → ℕ} (F : Manifold.RealFlagManifold p q) :
    (flagTrickMatrix F).IsSymm := by
  rw [Matrix.IsSymm, flagTrickMatrix_def, Matrix.transpose_smul, Matrix.transpose_sum]
  simp_rw [Manifold.RealFlagManifold.projectorMatrix_transpose]

@[simp]
theorem flagTrickMatrix_transpose {p d : ℕ} {q : Fin d → ℕ} (F : Manifold.RealFlagManifold p q) :
    (flagTrickMatrix F)ᵀ = flagTrickMatrix F :=
  flagTrickMatrix_isSymm F

@[simp]
theorem flagTrickMatrix_zero_dim {p : ℕ} {q : Fin 0 → ℕ} (F : Manifold.RealFlagManifold p q) :
    flagTrickMatrix F = 0 := by simp [flagTrickMatrix_def]

@[simp]
theorem flagTrickMatrix_ofGrassmannian {p r : ℕ} (U : Manifold.RealGrassmannian p r) :
    flagTrickMatrix (Manifold.RealFlagManifold.ofGrassmannian U) = U.projectorMatrix := by
  simp [flagTrickMatrix_def]

/-- Flag-trick cost $f_W(\bm{U}_{1:d}) = \|W - \frac{1}{d} \sum_{i=1}^d \Pi_{\bm{U}_i} W\|_F^2$.
-/
def flagCost {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (F : Manifold.RealFlagManifold p q) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin T, (W - flagTrickMatrix F * W) i j ^ 2

theorem flagCost_def {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (F : Manifold.RealFlagManifold p q) :
    flagCost W F = ∑ i : Fin p, ∑ j : Fin T, (W - flagTrickMatrix F * W) i j ^ 2 := by rfl

theorem flagCost_nonneg {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (F : Manifold.RealFlagManifold p q) : 0 ≤ flagCost W F :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm formulation `flagCost W F = ‖W - flagTrickMatrix F * W‖ ^ 2`. -/
theorem flagCost_eq_frobenius_sq {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (F : Manifold.RealFlagManifold p q) :
    flagCost W F = ‖W - flagTrickMatrix F * W‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, flagCost_def]
  simp only [sq]

theorem flagCost_ofGrassmannian {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (U : Manifold.RealGrassmannian p r) :
    flagCost W (Manifold.RealFlagManifold.ofGrassmannian U) = grassmannCost W U := by
  simp [flagCost_def, grassmannCost_def]

@[simp]
theorem flagCost_toGrassmannian {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (F : Manifold.RealFlagManifold p ![r]) :
    flagCost W F = grassmannCost W (Manifold.RealFlagManifold.toGrassmannian F) := by
  rw [← flagCost_ofGrassmannian, Manifold.RealFlagManifold.ofGrassmannian_toGrassmannian]

private lemma sum_sq_entries_mul_orthogonal_left {p T : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : Uᵀ * U = 1) (A : Matrix (Fin p) (Fin T) ℝ) :
    ∑ i : Fin p, ∑ j : Fin T, (U * A) i j ^ 2 = ∑ k : Fin p, ∑ j : Fin T, A k j ^ 2 := by
  have htr (B : Matrix (Fin p) (Fin T) ℝ) :
      ∑ i : Fin p, ∑ j : Fin T, B i j ^ 2 = (Bᵀ * B).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_comm
  rw [htr, htr]
  have hmul : (U * A)ᵀ * (U * A) = Aᵀ * A := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  rw [hmul]

private lemma sum_sq_entries_row_mul_orthogonal_right {p T : ℕ} {V : Matrix (Fin T) (Fin T) ℝ}
    (hV : Vᵀ * V = 1) (A : Matrix (Fin p) (Fin T) ℝ) (i : Fin p) :
    ∑ j : Fin T, (A * Vᵀ) i j ^ 2 = ∑ j : Fin T, A i j ^ 2 := by
  have hrow (B : Matrix (Fin p) (Fin T) ℝ) : ∑ j : Fin T, B i j ^ 2 = (B * Bᵀ) i i := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [hrow, hrow]
  have hmul : (A * Vᵀ) * (A * Vᵀ)ᵀ = A * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
  rw [hmul]

private lemma submatrix_mul_transpose_eq_diagonal {p m : ℕ} (U : Matrix (Fin p) (Fin p) ℝ)
    (hm : m ≤ p) :
    U.submatrix id (Fin.castLE hm) * (U.submatrix id (Fin.castLE hm))ᵀ =
      U * Matrix.diagonal (fun k : Fin p ↦ if k.1 < m then (1 : ℝ) else 0) * Uᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq]
  have hsum : ∀ x : Fin p,
      (∑ k : Fin p, U a k * (if k = x then if k.1 < m then (1 : ℝ) else 0 else 0)) * U b x =
        if x.1 < m then U a x * U b x else 0 := fun x ↦ by
    rw [Finset.sum_eq_single x]
    · by_cases hx : x.1 < m <;> simp [hx]
    · intro k _ hkx; simp [hkx]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsum, ← Finset.sum_filter]
  refine Finset.sum_bij (s := Finset.univ)
    (t := Finset.univ.filter fun x : Fin p ↦ x.1 < m) (fun l _ ↦ Fin.castLE hm l)
    (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)
    (fun x hx ↦ ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_sq_entries_sub_diagonal_proj {p T : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : Uᵀ * U = 1) (W : Matrix (Fin p) (Fin T) ℝ) (f : Fin p → ℝ) :
    ∑ i : Fin p, ∑ j : Fin T, (W - (U * Matrix.diagonal f * Uᵀ) * W) i j ^ 2 =
      ∑ k : Fin p, (1 - f k) ^ 2 * ∑ j : Fin T, (Uᵀ * W) k j ^ 2 := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hfac : W - (U * Matrix.diagonal f * Uᵀ) * W =
      U * (Matrix.diagonal (fun k ↦ 1 - f k) * (Uᵀ * W)) := by
    have hdiag : Matrix.diagonal (fun k : Fin p ↦ 1 - f k) = 1 - Matrix.diagonal f := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hdiag, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hU', Matrix.one_mul]
  rw [hfac, sum_sq_entries_mul_orthogonal_left hU]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [ite_true]; ring

private lemma abel_sum_le {p : ℕ} {c a b : Fin p → ℝ}
    (hc_nonneg : ∀ k, 0 ≤ c k) (hc_mono : Monotone c)
    (hle : ∀ m : Fin p,
      ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ m.1 ≤ k.1), b k ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ m.1 ≤ k.1), a k) :
    ∑ k : Fin p, c k * b k ≤ ∑ k : Fin p, c k * a k := by
  let δ (m : Fin p) : ℝ :=
    if _h : m.1 = 0 then c m
    else c m - c ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩
  have hδ_nonneg (m : Fin p) : 0 ≤ δ m := by
    dsimp [δ]; split_ifs with h0
    · exact hc_nonneg m
    · exact sub_nonneg.mpr (hc_mono (Nat.sub_le m.1 1))
  have hc_eq (n : ℕ) : ∀ k : Fin p, k.1 = n →
      ∑ m ∈ Finset.univ.filter (fun m : Fin p ↦ m.1 ≤ k.1), δ m = c k := by
    induction n with
    | zero =>
        intro k hk
        have hfilt : Finset.univ.filter (fun m : Fin p ↦ m.1 ≤ k.1) = {k} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, hk]; omega
        rw [hfilt, Finset.sum_singleton]; simp [δ, hk]
    | succ n ih =>
        intro k hk
        let prev : Fin p := ⟨n, by omega⟩
        have hfilt : Finset.univ.filter (fun m : Fin p ↦ m.1 ≤ k.1) =
            insert k (Finset.univ.filter (fun m : Fin p ↦ m.1 ≤ prev.1)) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, prev, hk]; omega
        have hnot : k ∉ Finset.univ.filter (fun m : Fin p ↦ m.1 ≤ prev.1) := by
          simp [prev, hk]
        rw [hfilt, Finset.sum_insert hnot, ih prev rfl]
        have hδk : δ k = c k - c prev := by
          have hk0 : k.1 ≠ 0 := by omega
          have hprev : prev = ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ :=
            Fin.ext (by simp [prev, hk])
          dsimp [δ]; split_ifs; · omega
          · rw [hprev]
        rw [hδk]; ring
  have hrew (x : Fin p → ℝ) :
      ∑ k : Fin p, c k * x k =
        ∑ m : Fin p, δ m * ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ m.1 ≤ k.1), x k := by
    calc ∑ k : Fin p, c k * x k
        = ∑ k : Fin p,
            (∑ m ∈ Finset.univ.filter (fun m : Fin p ↦ m.1 ≤ k.1), δ m) * x k := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hc_eq k.1 k rfl]
      _ = ∑ k : Fin p, ∑ m : Fin p, if m.1 ≤ k.1 then δ m * x k else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul, Finset.sum_filter]
      _ = ∑ m : Fin p, ∑ k : Fin p, if m.1 ≤ k.1 then δ m * x k else 0 := Finset.sum_comm
      _ = ∑ m : Fin p, δ m * ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ m.1 ≤ k.1), x k := by
          refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.mul_sum, Finset.sum_filter]
  rw [hrew b, hrew a]
  exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hle m) (hδ_nonneg m)

private lemma sum_tail_singularValues_eq_fin_p {p T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (m : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (min T p) ↦ m ≤ j.1),
        ((W.toEuclideanLin).singularValues j.1) ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ m ≤ k.1),
        ((W.toEuclideanLin).singularValues k.1) ^ 2 := by
  rw [← Finset.sum_filter_ne_zero (s := Finset.univ.filter (fun j : Fin (min T p) ↦ m ≤ j.1)),
    ← Finset.sum_filter_ne_zero (s := Finset.univ.filter (fun k : Fin p ↦ m ≤ k.1))]
  symm
  refine Finset.sum_bij
    (fun k hk ↦ ⟨k.1, lt_min (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      by_contra hlt
      have hge : Module.finrank ℝ (EuclideanSpace ℝ (Fin T)) ≤ k.1 := by
        simpa [finrank_euclideanSpace_fin] using not_lt.mp hlt
      exact hk.2 (by rw [W.toEuclideanLin.singularValues_of_finrank_le hge, zero_pow two_ne_zero]))
      k.2⟩)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact ⟨hk.1, hk.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min T p) → ℕ) h))
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 (min_le_right T p)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, hj.2⟩,
        Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_tail_singularValues_le_of_rank_le {p T k : ℕ}
    (W : Matrix (Fin p) (Fin T) ℝ) {B : Matrix (Fin p) (Fin T) ℝ} (hB : B.rank ≤ k) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (min T p) ↦ k ≤ j.1),
        ((W.toEuclideanLin).singularValues j.1) ^ 2 ≤
      (open scoped Matrix.Norms.Frobenius in ‖W - B‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  have h := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le W hB
  have hcard : min (Fintype.card (Fin T)) (Fintype.card (Fin p)) = min T p := by simp
  refine (Finset.sum_bij (fun j _ ↦ Fin.cast hcard.symm j)
    (fun j hj ↦ by simpa using hj) (fun _ _ _ _ h' ↦ Fin.cast_injective _ h')
    (fun j hj ↦ ⟨Fin.cast hcard j, by simpa using hj, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).trans_le h

private lemma sum_tail_singularValues_le_row_sq {p T : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : Uᵀ * U = 1) (W : Matrix (Fin p) (Fin T) ℝ) (m : ℕ) (hm : m ≤ p) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ m ≤ k.1),
        ((W.toEuclideanLin).singularValues k.1) ^ 2 ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ m ≤ k.1), ∑ j : Fin T, (Uᵀ * W) k j ^ 2 := by
  let Um : Matrix (Fin p) (Fin m) ℝ := U.submatrix id (Fin.castLE hm)
  let P : Matrix (Fin p) (Fin p) ℝ := Um * Umᵀ
  have hrank : (P * W).rank ≤ m := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hcomp : (P * W).toEuclideanLin = Um.toEuclideanLin ∘ₗ (Umᵀ * W).toEuclideanLin := by
      dsimp only [P]; rw [Matrix.mul_assoc, Matrix.toLpLin_mul_same 2]
    rw [hcomp]
    calc Module.finrank ℝ (LinearMap.range (Um.toEuclideanLin ∘ₗ (Umᵀ * W).toEuclideanLin))
        ≤ Module.finrank ℝ (LinearMap.range Um.toEuclideanLin) :=
          Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.finrank_range_le _
      _ = m := finrank_euclideanSpace_fin
  have hbound := sum_tail_singularValues_le_of_rank_le W hrank
  have hnorm : (open scoped Matrix.Norms.Frobenius in ‖W - P * W‖ ^ 2) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ m ≤ k.1), ∑ j : Fin T, (Uᵀ * W) k j ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq]
    dsimp only [P, Um]
    rw [submatrix_mul_transpose_eq_diagonal U hm, sum_sq_entries_sub_diagonal_proj hU]
    have hterm : ∀ k : Fin p,
        (1 - if k.1 < m then (1 : ℝ) else 0) ^ 2 * ∑ j : Fin T, (Uᵀ * W) k j ^ 2 =
          if m ≤ k.1 then ∑ j : Fin T, (Uᵀ * W) k j ^ 2 else 0 := fun k ↦ by
      by_cases h1 : k.1 < m
      · have h2 : ¬ m ≤ k.1 := by omega
        simp [h1, h2]
      · have h2 : m ≤ k.1 := by omega
        simp [h1, h2]
    simp_rw [hterm, ← Finset.sum_filter]
  rw [← sum_tail_singularValues_eq_fin_p W m, ← hnorm]
  exact hbound

private lemma canonicalSVD_row_sq {p T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (k : Fin p) :
    ∑ j : Fin T, ((Matrix.canonicalFullSVD W).Uᵀ * W) k j ^ 2 =
      ((W.toEuclideanLin).singularValues k.1) ^ 2 := by
  let D := Matrix.canonicalFullSVD W
  have hD := Matrix.isFullSVD_canonicalFullSVD W
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hD.1
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin T) ℝ).mp hD.2.1
  have hUW : D.Uᵀ * W = D.sigmaMatrix * D.Vᵀ := by
    calc D.Uᵀ * W = D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) := by
          rw [← Matrix.FullSVD.eval_def, ← hD.2.2.2.2]
      _ = (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.sigmaMatrix * D.Vᵀ := by rw [hU, Matrix.one_mul]
  rw [hUW, sum_sq_entries_row_mul_orthogonal_right hV]
  by_cases hk : k.1 < T
  · have hlt : k.1 < min p T := lt_min k.2 hk
    have hsingle : ∑ j : Fin T, D.sigmaMatrix k j ^ 2 = D.s ⟨k.1, hlt⟩ ^ 2 := by
      rw [Finset.sum_eq_single ⟨k.1, hk⟩]
      · simp [Matrix.FullSVD.sigmaMatrix_apply]
      · intro j _ hjk
        have hne : k.1 ≠ j.1 := fun h ↦ hjk (Fin.ext h.symm)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle, hD.singularValues_eq ⟨k.1, hlt⟩]
  · have hzero : ∑ j : Fin T, D.sigmaMatrix k j ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k.1 ≠ j.1 := fun h ↦ hk (h ▸ j.2)
      simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
    have hge : Module.finrank ℝ (EuclideanSpace ℝ (Fin T)) ≤ k.1 := by
      simpa [finrank_euclideanSpace_fin] using not_lt.mp hk
    rw [hzero, W.toEuclideanLin.singularValues_of_finrank_le hge, zero_pow two_ne_zero]

/-- Orthogonality `(canonicalFullSVD W).Uᵀ * (canonicalFullSVD W).U = 1`. -/
theorem canonicalSVD_orthogonal {p T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) :
    (Matrix.canonicalFullSVD W).Uᵀ * (Matrix.canonicalFullSVD W).U = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp (Matrix.isFullSVD_canonicalFullSVD W).1

/-- Monotonicity of a singleton flag profile `![r]`. -/
theorem singleton_monotone (r : ℕ) : Monotone ![r] := fun i j _ ↦ by
  rw [Fin.eq_zero i, Fin.eq_zero j]

/-- Top-`r` left singular subspace of `W`, attaining the closed-form PCA minimum when `r ≤ p`. -/
def pcaSubspace {p T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) {r : ℕ} (hr : r ≤ p) :
    Manifold.RealGrassmannian p r :=
  Manifold.RealFlagManifold.toGrassmannian
    (Manifold.RealFlagManifold.ofOrthonormalMatrix (Matrix.canonicalFullSVD W).U
      (canonicalSVD_orthogonal W) (singleton_monotone r)
      (fun j ↦ by rw [Fin.eq_zero j]; exact hr))

theorem pcaSubspace_def {p T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) {r : ℕ} (hr : r ≤ p) :
    pcaSubspace W hr =
      Manifold.RealFlagManifold.toGrassmannian
        (Manifold.RealFlagManifold.ofOrthonormalMatrix (Matrix.canonicalFullSVD W).U
          (canonicalSVD_orthogonal W) (singleton_monotone r)
          (fun j ↦ by rw [Fin.eq_zero j]; exact hr)) := by rfl

/-- Closed-form PCA optimal value: `grassmannCost W (pcaSubspace W hr)` equals
$\sum_{j \ge r} \sigma_j(W)^2$. -/
theorem grassmannCost_pcaSubspace_eq {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (hr : r ≤ p) :
    grassmannCost W (pcaSubspace W hr) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min T p) ↦ r ≤ j.1),
        ((W.toEuclideanLin).singularValues j.1) ^ 2 := by
  let U := (Matrix.canonicalFullSVD W).U
  have hU : Uᵀ * U = 1 := canonicalSVD_orthogonal W
  have hproj : (pcaSubspace W hr).projectorMatrix =
      U * Matrix.diagonal (fun k : Fin p ↦ if k.1 < r then (1 : ℝ) else 0) * Uᵀ := by
    rw [pcaSubspace_def, Manifold.RealFlagManifold.projectorMatrix_toGrassmannian,
      Manifold.RealFlagManifold.projectorMatrix_ofOrthonormalMatrix]
    exact submatrix_mul_transpose_eq_diagonal U hr
  rw [grassmannCost_def, hproj, sum_sq_entries_sub_diagonal_proj hU]
  have hterm : ∀ k : Fin p,
      (1 - if k.1 < r then (1 : ℝ) else 0) ^ 2 * ∑ j : Fin T, (Uᵀ * W) k j ^ 2 =
        if r ≤ k.1 then ((W.toEuclideanLin).singularValues k.1) ^ 2 else 0 := fun k ↦ by
    rw [canonicalSVD_row_sq W k]
    split_ifs <;> simp <;> omega
  simp_rw [hterm, ← Finset.sum_filter, sum_tail_singularValues_eq_fin_p W r]

/-- **Eckart–Young–Mirsky lower bound for PCA**: `grassmannCost W U` is bounded below by
$\sum_{j \ge r} \sigma_j(W)^2$. -/
theorem grassmannCost_ge_sum_tail_singularValues {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (U : Manifold.RealGrassmannian p r) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (min T p) ↦ r ≤ j.1),
        ((W.toEuclideanLin).singularValues j.1) ^ 2 ≤ grassmannCost W U := by
  have hrank : (U.projectorMatrix * W).rank ≤ r := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hcomp : (U.projectorMatrix * W).toEuclideanLin =
        U.projectorMatrix.toEuclideanLin ∘ₗ W.toEuclideanLin :=
      Matrix.toLpLin_mul_same 2 _ _
    have hrange : LinearMap.range U.projectorMatrix.toEuclideanLin = U.submodule := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, U.toEuclideanCLM_projectorMatrix,
        U.range_starProjection]
    rw [hcomp]
    calc Module.finrank ℝ (LinearMap.range (U.projectorMatrix.toEuclideanLin ∘ₗ W.toEuclideanLin))
        ≤ Module.finrank ℝ (LinearMap.range U.projectorMatrix.toEuclideanLin) :=
          Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      _ = r := by rw [hrange, U.finrank_submodule]
  open scoped Matrix.Norms.Frobenius in
  rw [grassmannCost_eq_frobenius_sq]
  exact sum_tail_singularValues_le_of_rank_le W hrank

/-- **Closed-form global optimality of PCA** on `RealGrassmannian p r`. -/
theorem exists_grassmannCost_minimizer {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (hr : r ≤ p) :
    ∃ U : Manifold.RealGrassmannian p r,
      ∀ V : Manifold.RealGrassmannian p r, grassmannCost W U ≤ grassmannCost W V :=
  ⟨pcaSubspace W hr, fun V ↦
    (grassmannCost_pcaSubspace_eq W hr).le.trans (grassmannCost_ge_sum_tail_singularValues W V)⟩

/-- Top-`q_d` left singular partial flag of `W`, attaining the closed-form Flag Trick minimum. -/
def pcaFlag {p d T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) {q : Fin d → ℕ}
    (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ p) :
    Manifold.RealFlagManifold p q :=
  Manifold.RealFlagManifold.ofOrthonormalMatrix (Matrix.canonicalFullSVD W).U
    (canonicalSVD_orthogonal W) hq_mono hq_le

theorem pcaFlag_def {p d T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) {q : Fin d → ℕ}
    (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ p) :
    pcaFlag W hq_mono hq_le =
      Manifold.RealFlagManifold.ofOrthonormalMatrix (Matrix.canonicalFullSVD W).U
        (canonicalSVD_orthogonal W) hq_mono hq_le := by rfl

private def flagTrickSpectrum {p d : ℕ} (q : Fin d → ℕ) (k : Fin p) : ℝ :=
  (1 / (d : ℝ)) * ((Finset.univ.filter fun j : Fin d ↦ k.1 < q j).card : ℝ)

private lemma flagTrickSpectrum_le_one {p d : ℕ} (q : Fin d → ℕ) (k : Fin p) :
    flagTrickSpectrum q k ≤ 1 := by
  dsimp [flagTrickSpectrum]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hcard : ((Finset.univ.filter fun j : Fin d ↦ k.1 < q j).card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin d)
    rw [one_div, inv_mul_le_one₀ (Nat.cast_pos.mpr hd)]
    exact hcard

private lemma flagTrickSpectrum_antitone {p d : ℕ} (q : Fin d → ℕ) :
    Antitone (flagTrickSpectrum (p := p) q) := by
  intro a b hab
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_le_of_lt hab hj

private lemma flagTrickMatrix_eq_of_orthonormal {p d : ℕ} {q : Fin d → ℕ}
    {F : Manifold.RealFlagManifold p q} {U : Matrix (Fin p) (Fin p) ℝ}
    (hproj : ∀ j : Fin d, F.projectorMatrix j =
      U.submatrix id (Fin.castLE (F.le_ambient j)) *
        (U.submatrix id (Fin.castLE (F.le_ambient j)))ᵀ) :
    flagTrickMatrix F = U * Matrix.diagonal (flagTrickSpectrum q) * Uᵀ := by
  have hsum : (∑ j : Fin d, F.projectorMatrix j) =
      U * Matrix.diagonal (fun k : Fin p ↦
        ((Finset.univ.filter fun j : Fin d ↦ k.1 < q j).card : ℝ)) * Uᵀ := by
    simp_rw [hproj, submatrix_mul_transpose_eq_diagonal U]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 2; ext a b
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [flagTrickMatrix_def, hsum, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext a b
  by_cases hab : a = b
  · subst hab; simp [Matrix.smul_apply, flagTrickSpectrum]
  · simp [Matrix.smul_apply, hab]

private lemma flagCost_eq_sum_spectrum {p d T : ℕ} {q : Fin d → ℕ}
    (W : Matrix (Fin p) (Fin T) ℝ) (F : Manifold.RealFlagManifold p q)
    {U : Matrix (Fin p) (Fin p) ℝ} (hU : Uᵀ * U = 1)
    (hproj : ∀ j : Fin d, F.projectorMatrix j =
      U.submatrix id (Fin.castLE (F.le_ambient j)) *
        (U.submatrix id (Fin.castLE (F.le_ambient j)))ᵀ) :
    flagCost W F =
      ∑ k : Fin p, (1 - flagTrickSpectrum q k) ^ 2 * ∑ j : Fin T, (Uᵀ * W) k j ^ 2 := by
  rw [flagCost_def, flagTrickMatrix_eq_of_orthonormal hproj,
    sum_sq_entries_sub_diagonal_proj hU]

/-- Closed-form Flag Trick optimal value on `pcaFlag W hq_mono hq_le`. -/
theorem flagCost_pcaFlag_eq {p d T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) {q : Fin d → ℕ}
    (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ p) :
    flagCost W (pcaFlag W hq_mono hq_le) =
      ∑ k : Fin p,
        (1 - (1 / (d : ℝ)) * ((Finset.univ.filter fun j : Fin d ↦ k.1 < q j).card : ℝ)) ^ 2 *
          ((W.toEuclideanLin).singularValues k.1) ^ 2 := by
  have hproj : ∀ j : Fin d, (pcaFlag W hq_mono hq_le).projectorMatrix j =
      (Matrix.canonicalFullSVD W).U.submatrix id
          (Fin.castLE ((pcaFlag W hq_mono hq_le).le_ambient j)) *
        ((Matrix.canonicalFullSVD W).U.submatrix id
          (Fin.castLE ((pcaFlag W hq_mono hq_le).le_ambient j)))ᵀ := fun j ↦ by
    rw [pcaFlag_def, Manifold.RealFlagManifold.projectorMatrix_ofOrthonormalMatrix]
  rw [flagCost_eq_sum_spectrum W (pcaFlag W hq_mono hq_le) (canonicalSVD_orthogonal W) hproj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [canonicalSVD_row_sq W k]; rfl

/-- **Flag Trick spectral lower bound**: `flagCost W F` is bounded below by its value at
`pcaFlag W F.monotone_profile F.le_ambient`. -/
theorem flagCost_ge_canonicalSVD {p d T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    {q : Fin d → ℕ} (F : Manifold.RealFlagManifold p q) :
    flagCost W (pcaFlag W F.monotone_profile F.le_ambient) ≤ flagCost W F := by
  obtain ⟨U, hU, _, hUprop⟩ := F.exists_orthonormalMatrix
  have hproj : ∀ j : Fin d, F.projectorMatrix j =
      U.submatrix id (Fin.castLE (F.le_ambient j)) *
        (U.submatrix id (Fin.castLE (F.le_ambient j)))ᵀ := fun j ↦ (hUprop j).2
  rw [flagCost_eq_sum_spectrum W F hU hproj, flagCost_pcaFlag_eq W F.monotone_profile F.le_ambient]
  refine abel_sum_le (fun _ ↦ sq_nonneg _) (fun a b hab ↦ ?_) fun m ↦
    sum_tail_singularValues_le_row_sq hU W m.1 m.isLt.le
  exact pow_le_pow_left₀ (sub_nonneg.mpr (flagTrickSpectrum_le_one q a))
    (sub_le_sub_left (flagTrickSpectrum_antitone q hab) 1) 2

/-- **Closed-form global optimality of the Flag Trick** (Szwagier–Pennec) on
`RealFlagManifold p q`. -/
theorem exists_flagCost_minimizer {p d T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) {q : Fin d → ℕ}
    (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ p) :
    ∃ F : Manifold.RealFlagManifold p q,
      ∀ G : Manifold.RealFlagManifold p q, flagCost W F ≤ flagCost W G :=
  ⟨pcaFlag W hq_mono hq_le, fun G ↦ by
    have heq : pcaFlag W hq_mono hq_le = pcaFlag W G.monotone_profile G.le_ambient := rfl
    rw [heq]
    exact flagCost_ge_canonicalSVD W G⟩

end WindowAndCosts

/-! ### 2. Smoothness, RGD Step, `FRONT`, and `GREAT` -/

section SmoothnessAndRGD

open scoped ContDiff Manifold Matrix.Norms.Operator

/-- Local `l∞` operator topology on real matrices for smoothness proofs on `RealFlagManifold`. -/
local instance instFlagTrackingMatrixLinftyOpTop (m n : Type*) [Fintype m] [Fintype n] :
    TopologicalSpace (Matrix m n ℝ) :=
  Matrix.linftyOpTopologicalSpace m n ℝ

/-- Local seminormed group instance derived from a normed group for manifold differentiability. -/
local instance instFlagTrackingNormedToSeminormed {E : Type*} [NormedAddCommGroup E] :
    SeminormedAddCommGroup E :=
  NormedAddCommGroup.toSeminormedAddCommGroup

private def matEntryCLM (p : ℕ) (a b : Fin p) : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun M := M a b
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Smoothness (`C^∞`) of `grassmannCost W` on `RealGrassmannian p r`. -/
theorem contMDiff_grassmannCost {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) :
    ContMDiff (Manifold.RealGrassmannian.model p r) 𝓘(ℝ) ∞ (grassmannCost (r := r) W) := by
  have heq : grassmannCost (r := r) W = fun U : Manifold.RealGrassmannian p r ↦
      ∑ i : Fin p, ∑ j : Fin T,
        (W i j - ∑ k : Fin p, matEntryCLM p i k U.projectorMatrix * W k j) ^ 2 := rfl
  rw [heq]
  refine ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦ ?_
  refine (contMDiff_const.sub (ContMDiff.sum fun k _ ↦ ?_)).pow 2
  exact ((matEntryCLM p i k).contDiff.contMDiff.comp
    Manifold.RealGrassmannian.contMDiff_projectorMatrix).mul contMDiff_const

theorem mdifferentiable_grassmannCost {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) :
    MDifferentiable (Manifold.RealGrassmannian.model p r) 𝓘(ℝ) (grassmannCost (r := r) W) :=
  (contMDiff_grassmannCost W).mdifferentiable (by simp)

/-- Smoothness (`C^∞`) of `flagCost W` on `RealFlagManifold p q`. -/
theorem contMDiff_flagCost {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ) :
    ContMDiff (Manifold.RealFlagManifold.model p q) 𝓘(ℝ) ∞ (flagCost (q := q) W) := by
  have heq : flagCost (q := q) W = fun F : Manifold.RealFlagManifold p q ↦
      ∑ i : Fin p, ∑ j : Fin T,
        (W i j - ∑ k : Fin p,
          ((1 / (d : ℝ)) * ∑ l : Fin d, matEntryCLM p i k (F.projectorMatrix l)) *
            W k j) ^ 2 := by
    funext F
    simp only [flagCost_def, Matrix.sub_apply, Matrix.mul_apply, flagTrickMatrix_apply]
    rfl
  rw [heq]
  refine ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦ ?_
  refine (contMDiff_const.sub (ContMDiff.sum fun k _ ↦ ?_)).pow 2
  refine (contMDiff_const.mul (ContMDiff.sum fun l _ ↦ ?_)).mul contMDiff_const
  exact (matEntryCLM p i k).contDiff.contMDiff.comp
    (Manifold.RealFlagManifold.contMDiff_projectorMatrix l)

theorem mdifferentiable_flagCost {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ) :
    MDifferentiable (Manifold.RealFlagManifold.model p q) 𝓘(ℝ) (flagCost (q := q) W) :=
  (contMDiff_flagCost W).mdifferentiable (by simp)

/-- Auxiliary recursion executing a time-dependent update map `step` from start time `t₀`. -/
def streamIter {M : Type*} (step : ℕ → M → M) (t₀ : ℕ) (U₀ : M) : ℕ → M
  | 0 => U₀
  | m + 1 => step (t₀ + m) (streamIter step t₀ U₀ m)

@[simp] theorem streamIter_zero {M : Type*} (step : ℕ → M → M) (t₀ : ℕ) (U₀ : M) :
    streamIter step t₀ U₀ 0 = U₀ := by rfl

@[simp] theorem streamIter_succ {M : Type*} (step : ℕ → M → M) (t₀ : ℕ) (U₀ : M) (m : ℕ) :
    streamIter step t₀ U₀ (m + 1) = step (t₀ + m) (streamIter step t₀ U₀ m) := by rfl

theorem streamIter_sub_succ {M : Type*} (step : ℕ → M → M) (t₀ : ℕ) (U₀ : M)
    {t : ℕ} (ht : t₀ ≤ t) :
    streamIter step t₀ U₀ (t + 1 - t₀) = step t (streamIter step t₀ U₀ (t - t₀)) := by
  have hsub : t + 1 - t₀ = (t - t₀) + 1 := by omega
  have hadd : t₀ + (t - t₀) = t := by omega
  rw [hsub, streamIter_succ, hadd]

/-- Single Riemannian gradient descent step of `FRONT` on `RealFlagManifold p q`. -/
def frontStep {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (F : Manifold.RealFlagManifold p q) : Manifold.RealFlagManifold p q :=
  TauCeti.Manifold.riemannianExp (Manifold.RealFlagManifold.model p q)
    (Manifold.RealFlagManifold p q) F
    (-(α • TauCeti.Manifold.mgradient (Manifold.RealFlagManifold.model p q) (flagCost W) F))

theorem frontStep_def {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (F : Manifold.RealFlagManifold p q) :
    frontStep W α F =
      TauCeti.Manifold.riemannianExp (Manifold.RealFlagManifold.model p q)
        (Manifold.RealFlagManifold p q) F
        (-(α • TauCeti.Manifold.mgradient (Manifold.RealFlagManifold.model p q)
          (flagCost W) F)) := by rfl

/-- `k` inner Riemannian gradient steps of `FRONT`. -/
def frontInnerIterate {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (k : ℕ) (F : Manifold.RealFlagManifold p q) : Manifold.RealFlagManifold p q :=
  (frontStep W α)^[k] F

theorem frontInnerIterate_def {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (k : ℕ) (F : Manifold.RealFlagManifold p q) :
    frontInnerIterate W α k F = (frontStep W α)^[k] F := by rfl

@[simp] theorem frontInnerIterate_zero {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (α : ℝ) (F : Manifold.RealFlagManifold p q) : frontInnerIterate W α 0 F = F := by rfl

@[simp] theorem frontInnerIterate_succ {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (α : ℝ) (k : ℕ) (F : Manifold.RealFlagManifold p q) :
    frontInnerIterate W α (k + 1) F = frontStep W α (frontInnerIterate W α k F) := by
  rw [frontInnerIterate_def, Function.iterate_succ_apply', ← frontInnerIterate_def]

/-- Outer update $\hat{\bm{U}}_{1:d}^{t+1} = \hat{\bm{U}}_{1:d}^{t, K}$ of `FRONT`. -/
def frontOuterUpdate {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (K : ℕ) (F : Manifold.RealFlagManifold p q) : Manifold.RealFlagManifold p q :=
  (frontStep W α)^[K] F

theorem frontOuterUpdate_def {p d T : ℕ} {q : Fin d → ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (K : ℕ) (F : Manifold.RealFlagManifold p q) :
    frontOuterUpdate W α K F = (frontStep W α)^[K] F := by rfl

/-- Streaming execution of Algorithm `FRONT`, returning $\hat{\bm{U}}_{1:d}^t$ from `U₀` at
`T - 1`. -/
def frontRun {p d : ℕ} {q : Fin d → ℕ} (T K : ℕ) (U₀ : Manifold.RealFlagManifold p q)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t : ℕ) : Manifold.RealFlagManifold p q :=
  streamIter (fun s F ↦ frontOuterUpdate (dataWindowMatrix w T s) (α s) K F) (T - 1) U₀
    (t - (T - 1))

theorem frontRun_def {p d : ℕ} {q : Fin d → ℕ} (T K : ℕ) (U₀ : Manifold.RealFlagManifold p q)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t : ℕ) :
    frontRun T K U₀ w α t =
      streamIter (fun s F ↦ frontOuterUpdate (dataWindowMatrix w T s) (α s) K F) (T - 1) U₀
        (t - (T - 1)) := by rfl

@[simp] theorem frontRun_init {p d : ℕ} {q : Fin d → ℕ} (T K : ℕ)
    (U₀ : Manifold.RealFlagManifold p q) (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) :
    frontRun T K U₀ w α (T - 1) = U₀ := by simp [frontRun_def]

theorem frontRun_succ {p d : ℕ} {q : Fin d → ℕ} (T K : ℕ) (U₀ : Manifold.RealFlagManifold p q)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) {t : ℕ} (ht : T - 1 ≤ t) :
    frontRun T K U₀ w α (t + 1) =
      frontOuterUpdate (dataWindowMatrix w T t) (α t) K (frontRun T K U₀ w α t) :=
  streamIter_sub_succ _ _ _ ht

/-- Inner iterate state $\hat{\bm{U}}_{1:d}^{t, k}$ in `FRONT`. -/
def frontInnerState {p d : ℕ} {q : Fin d → ℕ} (T K : ℕ) (U₀ : Manifold.RealFlagManifold p q)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t k : ℕ) : Manifold.RealFlagManifold p q :=
  frontInnerIterate (dataWindowMatrix w T t) (α t) k (frontRun T K U₀ w α t)

theorem frontInnerState_def {p d : ℕ} {q : Fin d → ℕ} (T K : ℕ)
    (U₀ : Manifold.RealFlagManifold p q) (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t k : ℕ) :
    frontInnerState T K U₀ w α t k =
      frontInnerIterate (dataWindowMatrix w T t) (α t) k (frontRun T K U₀ w α t) := by rfl

@[simp] theorem frontInnerState_zero {p d : ℕ} {q : Fin d → ℕ} (T K : ℕ)
    (U₀ : Manifold.RealFlagManifold p q) (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t : ℕ) :
    frontInnerState T K U₀ w α t 0 = frontRun T K U₀ w α t := by simp [frontInnerState_def]

@[simp] theorem frontInnerState_succ {p d : ℕ} {q : Fin d → ℕ} (T K : ℕ)
    (U₀ : Manifold.RealFlagManifold p q) (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t k : ℕ) :
    frontInnerState T K U₀ w α t (k + 1) =
      frontStep (dataWindowMatrix w T t) (α t) (frontInnerState T K U₀ w α t k) := by
  simp [frontInnerState_def]

theorem frontInnerState_last {p d : ℕ} {q : Fin d → ℕ} (T K : ℕ)
    (U₀ : Manifold.RealFlagManifold p q) (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ)
    {t : ℕ} (ht : T - 1 ≤ t) :
    frontInnerState T K U₀ w α t K = frontRun T K U₀ w α (t + 1) := by
  rw [frontInnerState_def, frontRun_succ T K U₀ w α ht]; rfl

/-- Single Riemannian gradient descent step of `GREAT` on `RealGrassmannian p r`. -/
def greatStep {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (U : Manifold.RealGrassmannian p r) : Manifold.RealGrassmannian p r :=
  TauCeti.Manifold.riemannianExp (Manifold.RealGrassmannian.model p r)
    (Manifold.RealGrassmannian p r) U
    (-(α • TauCeti.Manifold.mgradient (Manifold.RealGrassmannian.model p r)
      (grassmannCost W) U))

theorem greatStep_def {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (U : Manifold.RealGrassmannian p r) :
    greatStep W α U =
      TauCeti.Manifold.riemannianExp (Manifold.RealGrassmannian.model p r)
        (Manifold.RealGrassmannian p r) U
        (-(α • TauCeti.Manifold.mgradient (Manifold.RealGrassmannian.model p r)
          (grassmannCost W) U)) := by rfl

/-- `k` inner Riemannian gradient steps of `GREAT`. -/
def greatInnerIterate {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (k : ℕ) (U : Manifold.RealGrassmannian p r) : Manifold.RealGrassmannian p r :=
  (greatStep W α)^[k] U

theorem greatInnerIterate_def {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (k : ℕ) (U : Manifold.RealGrassmannian p r) :
    greatInnerIterate W α k U = (greatStep W α)^[k] U := by rfl

@[simp] theorem greatInnerIterate_zero {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (U : Manifold.RealGrassmannian p r) : greatInnerIterate W α 0 U = U := by rfl

@[simp] theorem greatInnerIterate_succ {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (k : ℕ) (U : Manifold.RealGrassmannian p r) :
    greatInnerIterate W α (k + 1) U = greatStep W α (greatInnerIterate W α k U) := by
  rw [greatInnerIterate_def, Function.iterate_succ_apply', ← greatInnerIterate_def]

/-- Outer update $\hat{\bm{U}}^{t+1} = \hat{\bm{U}}^{t, K}$ of `GREAT`. -/
def greatOuterUpdate {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (K : ℕ) (U : Manifold.RealGrassmannian p r) : Manifold.RealGrassmannian p r :=
  (greatStep W α)^[K] U

theorem greatOuterUpdate_def {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ)
    (K : ℕ) (U : Manifold.RealGrassmannian p r) :
    greatOuterUpdate W α K U = (greatStep W α)^[K] U := by rfl

/-- Streaming execution of Algorithm `GREAT`, returning $\hat{\bm{U}}^t$ from `U₀` at `T - 1`. -/
def greatRun {p r : ℕ} (T K : ℕ) (U₀ : Manifold.RealGrassmannian p r)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t : ℕ) : Manifold.RealGrassmannian p r :=
  streamIter (fun s U ↦ greatOuterUpdate (dataWindowMatrix w T s) (α s) K U) (T - 1) U₀
    (t - (T - 1))

theorem greatRun_def {p r : ℕ} (T K : ℕ) (U₀ : Manifold.RealGrassmannian p r)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t : ℕ) :
    greatRun T K U₀ w α t =
      streamIter (fun s U ↦ greatOuterUpdate (dataWindowMatrix w T s) (α s) K U) (T - 1) U₀
        (t - (T - 1)) := by rfl

@[simp] theorem greatRun_init {p r : ℕ} (T K : ℕ) (U₀ : Manifold.RealGrassmannian p r)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) : greatRun T K U₀ w α (T - 1) = U₀ := by
  simp [greatRun_def]

theorem greatRun_succ {p r : ℕ} (T K : ℕ) (U₀ : Manifold.RealGrassmannian p r)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) {t : ℕ} (ht : T - 1 ≤ t) :
    greatRun T K U₀ w α (t + 1) =
      greatOuterUpdate (dataWindowMatrix w T t) (α t) K (greatRun T K U₀ w α t) :=
  streamIter_sub_succ _ _ _ ht

/-- Inner iterate state $\hat{\bm{U}}^{t, k}$ in `GREAT`. -/
def greatInnerState {p r : ℕ} (T K : ℕ) (U₀ : Manifold.RealGrassmannian p r)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t k : ℕ) : Manifold.RealGrassmannian p r :=
  greatInnerIterate (dataWindowMatrix w T t) (α t) k (greatRun T K U₀ w α t)

theorem greatInnerState_def {p r : ℕ} (T K : ℕ) (U₀ : Manifold.RealGrassmannian p r)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t k : ℕ) :
    greatInnerState T K U₀ w α t k =
      greatInnerIterate (dataWindowMatrix w T t) (α t) k (greatRun T K U₀ w α t) := by rfl

@[simp] theorem greatInnerState_zero {p r : ℕ} (T K : ℕ) (U₀ : Manifold.RealGrassmannian p r)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t : ℕ) :
    greatInnerState T K U₀ w α t 0 = greatRun T K U₀ w α t := by simp [greatInnerState_def]

@[simp] theorem greatInnerState_succ {p r : ℕ} (T K : ℕ) (U₀ : Manifold.RealGrassmannian p r)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t k : ℕ) :
    greatInnerState T K U₀ w α t (k + 1) =
      greatStep (dataWindowMatrix w T t) (α t) (greatInnerState T K U₀ w α t k) := by
  simp [greatInnerState_def]

theorem greatInnerState_last {p r : ℕ} (T K : ℕ) (U₀ : Manifold.RealGrassmannian p r)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) {t : ℕ} (ht : T - 1 ≤ t) :
    greatInnerState T K U₀ w α t K = greatRun T K U₀ w α (t + 1) := by
  rw [greatInnerState_def, greatRun_succ T K U₀ w α ht]; rfl

/-! ### 3. Algorithm Equivalence and Proposition 1 (`FRONT` vs `GREAT`) -/

/-- Autonomous iterative update mapping $\mathcal{A} : M \to M$ on a manifold `M`. -/
abbrev Algorithm (M : Type*) := M → M

/-- `t`-fold execution $U^t = \mathcal{A}^t(U^0)$ of an autonomous algorithm `𝒜`. -/
def Algorithm.iterate {M : Type*} (𝒜 : Algorithm M) (U₀ : M) (t : ℕ) : M := 𝒜^[t] U₀

theorem Algorithm.iterate_def {M : Type*} (𝒜 : Algorithm M) (U₀ : M) (t : ℕ) :
    𝒜.iterate U₀ t = 𝒜^[t] U₀ := by rfl

@[simp] theorem Algorithm.iterate_zero {M : Type*} (𝒜 : Algorithm M) (U₀ : M) :
    𝒜.iterate U₀ 0 = U₀ := by rfl

@[simp] theorem Algorithm.iterate_succ {M : Type*} (𝒜 : Algorithm M) (U₀ : M) (t : ℕ) :
    𝒜.iterate U₀ (t + 1) = 𝒜 (𝒜.iterate U₀ t) := by
  rw [Algorithm.iterate_def, Function.iterate_succ_apply', ← Algorithm.iterate_def]

/-- Equivalence of autonomous algorithms: `U⁰ = V⁰` implies `Uᵗ = Vᵗ` for all `t ≥ 1`. -/
def AlgorithmsEquivalent {M : Type*} (𝒜₁ 𝒜₂ : Algorithm M) : Prop :=
  ∀ U₀ V₀ : M, U₀ = V₀ → ∀ t : ℕ, 1 ≤ t → 𝒜₁^[t] U₀ = 𝒜₂^[t] V₀

@[simp] theorem algorithmsEquivalent_iff {M : Type*} (𝒜₁ 𝒜₂ : Algorithm M) :
    AlgorithmsEquivalent 𝒜₁ 𝒜₂ ↔
      ∀ U₀ V₀ : M, U₀ = V₀ → ∀ t : ℕ, 1 ≤ t → 𝒜₁^[t] U₀ = 𝒜₂^[t] V₀ := by rfl

theorem algorithmsEquivalent_iff_eq {M : Type*} (𝒜₁ 𝒜₂ : Algorithm M) :
    AlgorithmsEquivalent 𝒜₁ 𝒜₂ ↔ 𝒜₁ = 𝒜₂ := by
  refine ⟨fun h ↦ funext fun U₀ ↦ ?_, fun h ↦ by subst h; intro _ _ heq t _; rw [heq]⟩
  simpa using h U₀ U₀ rfl 1 le_rfl

/-- Time-indexed non-autonomous algorithm `𝒜 : ℕ → M → M`. -/
abbrev TimeAlgorithm (M : Type*) := ℕ → M → M

/-- Streaming trajectory of `𝒜` starting at `t₀` with initial state `U₀`. -/
def TimeAlgorithm.runFrom {M : Type*} (𝒜 : TimeAlgorithm M) (t₀ : ℕ) (U₀ : M) (t : ℕ) : M :=
  streamIter 𝒜 t₀ U₀ (t - t₀)

theorem TimeAlgorithm.runFrom_def {M : Type*} (𝒜 : TimeAlgorithm M) (t₀ : ℕ) (U₀ : M)
    (t : ℕ) : 𝒜.runFrom t₀ U₀ t = streamIter 𝒜 t₀ U₀ (t - t₀) := by rfl

@[simp] theorem TimeAlgorithm.runFrom_init {M : Type*} (𝒜 : TimeAlgorithm M) (t₀ : ℕ)
    (U₀ : M) : 𝒜.runFrom t₀ U₀ t₀ = U₀ := by simp [TimeAlgorithm.runFrom_def]

theorem TimeAlgorithm.runFrom_succ {M : Type*} (𝒜 : TimeAlgorithm M) (t₀ : ℕ) (U₀ : M)
    {t : ℕ} (ht : t₀ ≤ t) :
    𝒜.runFrom t₀ U₀ (t + 1) = 𝒜 t (𝒜.runFrom t₀ U₀ t) :=
  streamIter_sub_succ 𝒜 t₀ U₀ ht

/-- Equivalence of non-autonomous streaming algorithms starting from time `t₀`. -/
def TimeAlgorithmsEquivalent {M : Type*} (t₀ : ℕ) (𝒜₁ 𝒜₂ : TimeAlgorithm M) : Prop :=
  ∀ U₀ V₀ : M, U₀ = V₀ → ∀ t : ℕ, t₀ + 1 ≤ t → 𝒜₁.runFrom t₀ U₀ t = 𝒜₂.runFrom t₀ V₀ t

@[simp] theorem timeAlgorithmsEquivalent_iff {M : Type*} (t₀ : ℕ) (𝒜₁ 𝒜₂ : TimeAlgorithm M) :
    TimeAlgorithmsEquivalent t₀ 𝒜₁ 𝒜₂ ↔
      ∀ U₀ V₀ : M, U₀ = V₀ → ∀ t : ℕ, t₀ + 1 ≤ t →
        𝒜₁.runFrom t₀ U₀ t = 𝒜₂.runFrom t₀ V₀ t := by rfl

theorem timeAlgorithmsEquivalent_of_eqOn {M : Type*} (t₀ : ℕ) {𝒜₁ 𝒜₂ : TimeAlgorithm M}
    (h : ∀ t : ℕ, t₀ ≤ t → 𝒜₁ t = 𝒜₂ t) : TimeAlgorithmsEquivalent t₀ 𝒜₁ 𝒜₂ := by
  intro U₀ V₀ hUV t ht; subst hUV
  have hrec : ∀ m : ℕ, 𝒜₁.runFrom t₀ U₀ (t₀ + m) = 𝒜₂.runFrom t₀ U₀ (t₀ + m) := by
    intro m; induction m with
    | zero => simp
    | succ j ih =>
        rw [← add_assoc, 𝒜₁.runFrom_succ t₀ U₀ (Nat.le_add_right _ _),
          𝒜₂.runFrom_succ t₀ U₀ (Nat.le_add_right _ _), ih, h (t₀ + j) (Nat.le_add_right _ _)]
  have hadd : t₀ + (t - t₀) = t := by omega
  rw [← hadd]; exact hrec (t - t₀)

theorem flagCost_singleton_eq_grassmannCost {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (U : Manifold.RealGrassmannian p r) :
    flagCost W (Manifold.RealFlagManifold.singletonRiemannianIsometry p r U) =
      grassmannCost W U := by
  simp [Manifold.RealFlagManifold.singletonRiemannianIsometry_apply]

theorem flagCost_singleton_symm_eq_grassmannCost {p r T : ℕ} (W : Matrix (Fin p) (Fin T) ℝ)
    (F : Manifold.RealFlagManifold p ![r]) :
    flagCost W F =
      grassmannCost W ((Manifold.RealFlagManifold.singletonRiemannianIsometry p r).symm F) := by
  simp [Manifold.RealFlagManifold.singletonRiemannianIsometry_symm_apply]

/-- **Proposition 1 (Single RGD Step)**: `frontStep` on `RealFlagManifold p ![r]` coincides with
`greatStep` on `RealGrassmannian p r` under `singletonRiemannianIsometry p r`. -/
theorem frontStep_singletonRiemannianIsometry {p r T : ℕ}
    (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ) (U : Manifold.RealGrassmannian p r) :
    frontStep W α (Manifold.RealFlagManifold.singletonRiemannianIsometry p r U) =
      Manifold.RealFlagManifold.singletonRiemannianIsometry p r (greatStep W α U) := by
  let Φ := Manifold.RealFlagManifold.singletonRiemannianIsometry p r
  have hcomp : flagCost W ∘ Φ = grassmannCost W := funext (flagCost_singleton_eq_grassmannCost W)
  have hgrad := Manifold.RealFlagManifold.mfderiv_singletonRiemannianIsometry_mgradient
    (mdifferentiable_flagCost W (Φ U))
  rw [hcomp] at hgrad
  rw [frontStep_def, greatStep_def]
  change TauCeti.Manifold.riemannianExp (Manifold.RealFlagManifold.model p ![r])
      (Manifold.RealFlagManifold p ![r]) (Φ U)
      (-(α • TauCeti.Manifold.mgradient (Manifold.RealFlagManifold.model p ![r]) (flagCost W)
        (Φ U))) =
    Φ (TauCeti.Manifold.riemannianExp (Manifold.RealGrassmannian.model p r)
      (Manifold.RealGrassmannian p r) U
      (-(α • TauCeti.Manifold.mgradient (Manifold.RealGrassmannian.model p r)
        (grassmannCost W) U)))
  rw [← hgrad, ← map_smul, ← map_neg]
  exact Manifold.RealFlagManifold.riemannianExp_singletonRiemannianIsometry U _

theorem frontStep_singleton_symm {p r T : ℕ}
    (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ) (F : Manifold.RealFlagManifold p ![r]) :
    (Manifold.RealFlagManifold.singletonRiemannianIsometry p r).symm (frontStep W α F) =
      greatStep W α ((Manifold.RealFlagManifold.singletonRiemannianIsometry p r).symm F) := by
  let Φ := Manifold.RealFlagManifold.singletonRiemannianIsometry p r
  have h := frontStep_singletonRiemannianIsometry W α (Φ.symm F)
  rw [Φ.apply_symm_apply] at h
  have hs := congrArg Φ.symm h
  rwa [Φ.symm_apply_apply] at hs

theorem frontInnerIterate_singletonRiemannianIsometry {p r T : ℕ}
    (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ) (k : ℕ) (U : Manifold.RealGrassmannian p r) :
    frontInnerIterate W α k (Manifold.RealFlagManifold.singletonRiemannianIsometry p r U) =
      Manifold.RealFlagManifold.singletonRiemannianIsometry p r (greatInnerIterate W α k U) := by
  have hsemi : Function.Semiconj (Manifold.RealFlagManifold.singletonRiemannianIsometry p r)
      (greatStep W α) (frontStep W α) := fun V ↦
    (frontStep_singletonRiemannianIsometry W α V).symm
  exact (hsemi.iterate_right k U).symm

/-- **Proposition 1 (Outer Update)**: `frontOuterUpdate` on `RealFlagManifold p ![r]` coincides
with `greatOuterUpdate` under `singletonRiemannianIsometry p r`. -/
theorem frontOuterUpdate_singletonRiemannianIsometry {p r T : ℕ}
    (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ) (K : ℕ) (U : Manifold.RealGrassmannian p r) :
    frontOuterUpdate W α K (Manifold.RealFlagManifold.singletonRiemannianIsometry p r U) =
      Manifold.RealFlagManifold.singletonRiemannianIsometry p r (greatOuterUpdate W α K U) :=
  frontInnerIterate_singletonRiemannianIsometry W α K U

/-- **Proposition 1 (Autonomous Equivalence on `Gr(p, r)`)**. -/
theorem algorithmsEquivalent_frontOuterUpdate_greatOuterUpdate {p r T : ℕ}
    (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ) (K : ℕ) :
    AlgorithmsEquivalent
      (fun U : Manifold.RealGrassmannian p r ↦
        (Manifold.RealFlagManifold.singletonRiemannianIsometry p r).symm
          (frontOuterUpdate W α K
            (Manifold.RealFlagManifold.singletonRiemannianIsometry p r U)))
      (greatOuterUpdate W α K) := by
  rw [algorithmsEquivalent_iff_eq]; funext U
  rw [frontOuterUpdate_singletonRiemannianIsometry]
  exact (Manifold.RealFlagManifold.singletonRiemannianIsometry p r).symm_apply_apply _

/-- **Proposition 1 (Autonomous Equivalence on `Flag(p, (r))`)**. -/
theorem algorithmsEquivalent_frontOuterUpdate_greatOuterUpdate_flag {p r T : ℕ}
    (W : Matrix (Fin p) (Fin T) ℝ) (α : ℝ) (K : ℕ) :
    AlgorithmsEquivalent (frontOuterUpdate W α K)
      (fun F : Manifold.RealFlagManifold p ![r] ↦
        Manifold.RealFlagManifold.singletonRiemannianIsometry p r
          (greatOuterUpdate W α K
            ((Manifold.RealFlagManifold.singletonRiemannianIsometry p r).symm F))) := by
  rw [algorithmsEquivalent_iff_eq]; funext F
  let Φ := Manifold.RealFlagManifold.singletonRiemannianIsometry p r
  conv_lhs => rw [← Φ.apply_symm_apply F]
  exact frontOuterUpdate_singletonRiemannianIsometry W α K (Φ.symm F)

/-- **Proposition 1 (Full Streaming Trajectory)**: `FRONT` on `RealFlagManifold p ![r]` tracks
the exact `singletonRiemannianIsometry p r` image of `GREAT`. -/
theorem frontRun_singletonRiemannianIsometry {p r : ℕ} (T K : ℕ)
    (U₀ : Manifold.RealGrassmannian p r) (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t : ℕ) :
    frontRun T K (Manifold.RealFlagManifold.singletonRiemannianIsometry p r U₀) w α t =
      Manifold.RealFlagManifold.singletonRiemannianIsometry p r (greatRun T K U₀ w α t) := by
  rw [frontRun_def, greatRun_def]
  induction (t - (T - 1)) with
  | zero => rfl
  | succ m ih =>
      rw [streamIter_succ, streamIter_succ, ih]
      exact frontOuterUpdate_singletonRiemannianIsometry _ _ _ _

theorem frontInnerState_singletonRiemannianIsometry {p r : ℕ} (T K : ℕ)
    (U₀ : Manifold.RealGrassmannian p r) (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t k : ℕ) :
    frontInnerState T K (Manifold.RealFlagManifold.singletonRiemannianIsometry p r U₀) w α t k =
      Manifold.RealFlagManifold.singletonRiemannianIsometry p r
        (greatInnerState T K U₀ w α t k) := by
  rw [frontInnerState_def, greatInnerState_def, frontRun_singletonRiemannianIsometry]
  exact frontInnerIterate_singletonRiemannianIsometry _ _ _ _

theorem timeAlgorithmsEquivalent_frontRun_greatRun {p r : ℕ} (T K : ℕ)
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) :
    TimeAlgorithmsEquivalent (T - 1)
      (fun t U ↦
        (Manifold.RealFlagManifold.singletonRiemannianIsometry p r).symm
          (frontOuterUpdate (dataWindowMatrix w T t) (α t) K
            (Manifold.RealFlagManifold.singletonRiemannianIsometry p r U)))
      (fun t U ↦ greatOuterUpdate (dataWindowMatrix w T t) (α t) K U) := by
  refine timeAlgorithmsEquivalent_of_eqOn (T - 1) fun t _ ↦ ?_; funext U
  rw [frontOuterUpdate_singletonRiemannianIsometry]
  exact (Manifold.RealFlagManifold.singletonRiemannianIsometry p r).symm_apply_apply _

/-- Distance preservation: the chordal distance to any true subspace sequence coincides for
`FRONT` on `Flag(p, (r))` and `GREAT` on `Gr(p, r)`. -/
theorem chordalDist_frontRun_singleton_eq_greatRun {p r m : ℕ} (T K : ℕ)
    (U₀ : Manifold.RealGrassmannian p r) (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ)
    (U_true : ℕ → Manifold.RealGrassmannian p m) (t : ℕ) :
    grassmannChordalDist
        ((Manifold.RealFlagManifold.singletonRiemannianIsometry p r).symm
          (frontRun T K (Manifold.RealFlagManifold.singletonRiemannianIsometry p r U₀) w α t))
        (U_true t) =
      grassmannChordalDist (greatRun T K U₀ w α t) (U_true t) := by
  rw [frontRun_singletonRiemannianIsometry,
    (Manifold.RealFlagManifold.singletonRiemannianIsometry p r).symm_apply_apply]

theorem subspaceChordalDist_frontRun_singleton_eq_greatRun {p r : ℕ} (T K : ℕ)
    (U₀ : Manifold.RealGrassmannian p r) (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ)
    (U_true : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin p))) (t : ℕ) :
    subspaceChordalDist
        ((frontRun T K (Manifold.RealFlagManifold.singletonRiemannianIsometry p r U₀)
            w α t).subspace 0)
        (U_true t) =
      subspaceChordalDist (greatRun T K U₀ w α t).submodule (U_true t) := by
  rw [frontRun_singletonRiemannianIsometry,
    Manifold.RealFlagManifold.singletonRiemannianIsometry_apply,
    Manifold.RealFlagManifold.subspace_ofGrassmannian]

/-! ### 4. Concrete Non-Vacuity Witness on `(p, ![r]) = (3, ![1])` -/

private def exampleBasisMat (k : Fin 3) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = k then 1 else 0

private lemma exampleBasisMat_isStiefel (k : Fin 3) :
    (exampleBasisMat k)ᵀ * exampleBasisMat k = 1 := by
  ext a b; fin_cases a; fin_cases b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, exampleBasisMat, Matrix.of_apply,
    Matrix.one_apply, ite_true, Fin.sum_univ_three]
  fin_cases k <;> simp

/-- First coordinate line in `RealGrassmannian 3 1`. -/
def exampleGrThreeOneA : Manifold.RealGrassmannian 3 1 :=
  Manifold.RealFlagManifold.toGrassmannian
    (Manifold.RealFlagManifold.ofOrthonormalMatrix (exampleBasisMat 0)
      (exampleBasisMat_isStiefel 0) (singleton_monotone 1) (fun j ↦ by rw [Fin.eq_zero j]; simp))

/-- Third coordinate line in `RealGrassmannian 3 1`. -/
def exampleGrThreeOneB : Manifold.RealGrassmannian 3 1 :=
  Manifold.RealFlagManifold.toGrassmannian
    (Manifold.RealFlagManifold.ofOrthonormalMatrix (exampleBasisMat 2)
      (exampleBasisMat_isStiefel 2) (singleton_monotone 1) (fun j ↦ by rw [Fin.eq_zero j]; simp))

theorem exampleGrThreeOneA_ne_B : exampleGrThreeOneA ≠ exampleGrThreeOneB := by
  intro h
  have hproj := congrFun (congrFun (congrArg Manifold.RealGrassmannian.projectorMatrix h) 0) 0
  simp only [exampleGrThreeOneA, exampleGrThreeOneB,
    Manifold.RealFlagManifold.projectorMatrix_toGrassmannian,
    Manifold.RealFlagManifold.projectorMatrix_ofOrthonormalMatrix, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, exampleBasisMat,
    Matrix.of_apply] at hproj
  norm_num at hproj

/-- Concrete data vector `e₀ ∈ ℝ^{3 × 1}` for the `(3, ![1])` non-vacuity instantiation. -/
def exampleWindowThreeOne : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = (0 : Fin 3) then 1 else 0

theorem exampleWindowThreeOne_def :
    exampleWindowThreeOne = Matrix.of fun i _ ↦ if i = (0 : Fin 3) then 1 else 0 := by rfl

@[simp] theorem exampleWindowThreeOne_apply (i : Fin 3) (j : Fin 1) :
    exampleWindowThreeOne i j = if i = 0 then 1 else 0 := by rfl

private lemma exampleGrThreeOne_proj (k : Fin 3) :
    (Manifold.RealFlagManifold.toGrassmannian
      (Manifold.RealFlagManifold.ofOrthonormalMatrix (exampleBasisMat k)
        (exampleBasisMat_isStiefel k) (singleton_monotone 1)
        (fun j ↦ by rw [Fin.eq_zero j]; simp))).projectorMatrix =
      Matrix.of fun i j : Fin 3 ↦ if i = k ∧ j = k then 1 else 0 := by
  ext i j
  rw [Manifold.RealFlagManifold.projectorMatrix_toGrassmannian,
    Manifold.RealFlagManifold.projectorMatrix_ofOrthonormalMatrix, Matrix.mul_apply,
    Finset.sum_eq_single ⟨0, by simp⟩
      (fun x _ hx ↦ absurd (Fin.ext (by have := x.2; simp at this; omega)) hx)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [exampleBasisMat]

theorem exampleGrThreeOne_costs :
    grassmannCost exampleWindowThreeOne exampleGrThreeOneA = 0 ∧
      grassmannCost exampleWindowThreeOne exampleGrThreeOneB = 1 := by
  have hA : exampleGrThreeOneA.projectorMatrix * exampleWindowThreeOne =
      exampleWindowThreeOne := by
    ext i j; rw [exampleGrThreeOneA, exampleGrThreeOne_proj, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp
  have hB : exampleGrThreeOneB.projectorMatrix * exampleWindowThreeOne = 0 := by
    ext i j; rw [exampleGrThreeOneB, exampleGrThreeOne_proj, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_⟩
  · rw [grassmannCost_def, hA]; simp
  · rw [grassmannCost_def, hB, sub_zero, Fin.sum_univ_three]; simp

/-- Instantiation of `frontStep` on `(p, ![r]) = (3, ![1])`. -/
def exampleThreeOne_frontStep : Manifold.RealFlagManifold 3 ![1] :=
  frontStep exampleWindowThreeOne (1 / 2)
    (Manifold.RealFlagManifold.singletonRiemannianIsometry 3 1 exampleGrThreeOneA)

/-- Instantiation of `frontOuterUpdate` on `(p, ![r]) = (3, ![1])` with `K = 2`. -/
def exampleThreeOne_frontOuterUpdate : Manifold.RealFlagManifold 3 ![1] :=
  frontOuterUpdate exampleWindowThreeOne (1 / 2) 2
    (Manifold.RealFlagManifold.singletonRiemannianIsometry 3 1 exampleGrThreeOneB)

theorem exampleThreeOne_frontStep_eq :
    exampleThreeOne_frontStep =
      Manifold.RealFlagManifold.singletonRiemannianIsometry 3 1
        (greatStep exampleWindowThreeOne (1 / 2) exampleGrThreeOneA) :=
  frontStep_singletonRiemannianIsometry exampleWindowThreeOne (1 / 2) exampleGrThreeOneA

theorem exampleThreeOne_frontOuterUpdate_eq :
    exampleThreeOne_frontOuterUpdate =
      Manifold.RealFlagManifold.singletonRiemannianIsometry 3 1
        (greatOuterUpdate exampleWindowThreeOne (1 / 2) 2 exampleGrThreeOneB) :=
  frontOuterUpdate_singletonRiemannianIsometry exampleWindowThreeOne (1 / 2) 2 exampleGrThreeOneB

theorem exampleThreeOne_algorithmsEquivalent :
    AlgorithmsEquivalent
      (fun U : Manifold.RealGrassmannian 3 1 ↦
        (Manifold.RealFlagManifold.singletonRiemannianIsometry 3 1).symm
          (frontOuterUpdate exampleWindowThreeOne (1 / 2) 2
            (Manifold.RealFlagManifold.singletonRiemannianIsometry 3 1 U)))
      (greatOuterUpdate exampleWindowThreeOne (1 / 2) 2) :=
  algorithmsEquivalent_frontOuterUpdate_greatOuterUpdate exampleWindowThreeOne (1 / 2) 2

end SmoothnessAndRGD

end

end Papers.arxiv_2511_06416
