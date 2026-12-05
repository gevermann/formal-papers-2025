module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Jesse Chan, Akil Narayan,
   "Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures",
   arXiv:2510.14916 (v3), https://arxiv.org/abs/2510.14916v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2510_14916.CaratheodorySteinitz
public import Papers.arxiv_2510_14916.GivensUpDowndate

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Chebyshev Systems and Streaming SCSP Pruning

This module formalizes Chebyshev systems and 1D cokernel uniqueness, permutation and scaling
invariance of minimum-norm pruning selection under unique minimizers, and the streaming
Carathéodory–Steinitz pruning algorithm (`SCSP`, Algorithm 2), following Sections 3.1 and 4 of
`arXiv:2510.14916` under standard Lean axioms. (The Givens-QR accelerated variant `GSCSP` and
Table 1 complexity/storage bounds live in `GivensStreamingPruning.lean`.)

## Main declarations

* `IsChebyshevSystem`, `IsChebyshevSystem.det_ne_zero`, `IsChebyshevSystem.rank_submatrix_eq`,
  `IsChebyshevSystem.finrank_ker_transpose_eq_one`, `IsChebyshevSystem.ker_transpose_unique`,
  `IsChebyshevSystem.ker_transpose_entry_ne_zero`: Chebyshev system definition, full-rank
  submatrices, 1D cokernel uniqueness, and nonvanishing entries of cokernel vectors.
* `finrank_ker_transpose_eq_one_of_rank_eq`, `exists_smul_eq_of_rank_eq`,
  `ker_transpose_entry_ne_zero_of_submatrix_det_ne_zero`: general rank-`N` 1D cokernel lemmas
  usable without global Chebyshev assumptions.
* `selectPruneStep_minNormSigSelect_perm_scale_invariant`: row-permutation and nonzero-scaling
  invariance of minimum-norm pruning steps under unique minimizers.
* `SCSPState`, `scspInit`, `scspStep`, `scspStateAt`, `scspAlgorithm`, `scspAlgorithmSteps`,
  `SCSPInvariant`, `scspAlgorithm_spec`, `scspStep_eq_of_unique_of_nonneg`,
  `scspStep_eq_of_unique`, `scspAlgorithm_exact_steps_of_unique`,
  `scspAlgorithm_exact_steps_of_chebyshev`: streaming CSP algorithm (`Algorithm 2`) with
  termination, moment/positivity/support invariants, step-by-step trace, and exact `M - N`
  step count.
* `scspLoopCond_iff_active_length_gt`, `scspV3StateAt`, `scspV3Run`, `scspV3Algorithm`,
  `scspV3AlgorithmSteps`, `scspV3StateAt_eq_scspStateAt`, `scspV3Algorithm_eq_scspAlgorithm`,
  `scspV3Algorithm_spec`: exact equivalence with the v3 `\While{$|S| > N$}` loop guard.

## Source correspondence

* `contents.tex` (`arXiv:2510.14916`):
  - Section `\label{sec:csp-algorithms}`, Algorithm `\label{alg:scsp}` (`contents.tex:203-218`):
    `SCSPState`, `scspInit`, `scspStep`, `scspStateAt`, `scspAlgorithm`, `scspAlgorithmSteps`,
    `scspAlgorithm_spec`, `scspV3StateAt`, `scspV3Run`, `scspV3Algorithm`,
    `scspV3StateAt_eq_scspStateAt`, `scspV3Algorithm_eq_scspAlgorithm`.
  - Section `\label{sec:stability}` (`contents.tex:336-364`): `IsChebyshevSystem`,
    `IsChebyshevSystem.rank_submatrix_eq`, `IsChebyshevSystem.ker_transpose_unique`,
    `IsChebyshevSystem.ker_transpose_entry_ne_zero`,
    `selectPruneStep_minNormSigSelect_perm_scale_invariant`, `scspStep_eq_of_unique`,
    `scspAlgorithm_exact_steps_of_unique`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_14916

/-! ### 1. Chebyshev Systems and 1D Cokernel Uniqueness -/

section ChebyshevAndCokernel

/-- A Vandermonde-like matrix $\mathbf{V} \in \mathbb{R}^{M \times N}$ forms a *Chebyshev system*
if every $N \times N$ row submatrix $\mathbf{V}_{S\ast}$ ($\lvert S \rvert = N$) is nonsingular
(`contents.tex:336-338`). -/
def IsChebyshevSystem {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) : Prop :=
  ∀ (S : Finset (Fin M)) (hS : S.card = N), (V.submatrix (S.orderEmbOfFin hS) id).det ≠ 0

/-- Definitional unfolding of `IsChebyshevSystem`. -/
theorem isChebyshevSystem_def {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) :
    IsChebyshevSystem V ↔
      ∀ (S : Finset (Fin M)) (hS : S.card = N),
        (V.submatrix (S.orderEmbOfFin hS) id).det ≠ 0 := by
  rfl

@[simp, grind =]
theorem isChebyshevSystem_iff {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ} :
    IsChebyshevSystem V ↔
      ∀ (S : Finset (Fin M)) (hS : S.card = N),
        (V.submatrix (S.orderEmbOfFin hS) id).det ≠ 0 := by
  rfl

/-- For a Chebyshev system, any injective selection of $N$ rows yields a nonsingular
$N \times N$ submatrix. -/
theorem IsChebyshevSystem.det_ne_zero {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ}
    (hV : IsChebyshevSystem V) {idx : Fin N → Fin M} (hidx : Function.Injective idx) :
    (V.submatrix idx id).det ≠ 0 := by
  let S : Finset (Fin M) := Finset.univ.image idx
  have hS : S.card = N := by
    rw [Finset.card_image_of_injective _ hidx, Finset.card_fin]
  have hrange : ∀ i : Fin N, idx i ∈ Set.range (S.orderEmbOfFin hS) := fun i ↦ by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem idx (Finset.mem_univ i)
  let f : Fin N → Fin N := fun i ↦ (hrange i).choose
  have hf_eq : ∀ i : Fin N, S.orderEmbOfFin hS (f i) = idx i := fun i ↦ (hrange i).choose_spec
  have hf_inj : Function.Injective f := fun i j hij ↦ hidx (by rw [← hf_eq i, ← hf_eq j, hij])
  let e : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hsub : V.submatrix idx id = (V.submatrix (S.orderEmbOfFin hS) id).submatrix e id := by
    ext i j
    simp [e, hf_eq]
  rw [hsub, Matrix.det_permute, mul_ne_zero_iff]
  refine ⟨?_, hV S hS⟩
  have hunit : IsUnit ((Equiv.Perm.sign e : ℤ) : ℝ) :=
    (Units.isUnit (Equiv.Perm.sign e)).map (Int.castRingHom ℝ)
  exact hunit.ne_zero

/-- For a Chebyshev system, any injective selection of $K \geq N$ rows yields a submatrix of
full column rank $N$ and linearly independent columns (`contents.tex:360`). -/
theorem IsChebyshevSystem.rank_submatrix_eq {M N K : ℕ} {V : Matrix (Fin M) (Fin N) ℝ}
    (hV : IsChebyshevSystem V) {idx : Fin K → Fin M} (hidx : Function.Injective idx)
    (hNK : N ≤ K) :
    (V.submatrix idx id).rank = N ∧ LinearIndependent ℝ (V.submatrix idx id).transpose.row := by
  let emb : Fin N → Fin K := Fin.castLE hNK
  have hemb : Function.Injective emb := Fin.castLE_injective hNK
  have hdet : (V.submatrix (idx ∘ emb) id).det ≠ 0 := hV.det_ne_zero (hidx.comp hemb)
  have hsub_rank : (V.submatrix (idx ∘ emb) id).rank = N := by
    have hunit : IsUnit (V.submatrix (idx ∘ emb) id) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hli : LinearIndependent ℝ (V.submatrix (idx ∘ emb) id).row :=
      Matrix.linearIndependent_rows_of_isUnit hunit
    simpa using hli.rank_matrix
  have hle : N ≤ (V.submatrix idx id).rank := by
    simpa [hsub_rank, Matrix.submatrix_submatrix] using
      Matrix.rank_submatrix_le (V.submatrix idx id) emb id
  have hrank : (V.submatrix idx id).rank = N :=
    le_antisymm (V.submatrix idx id).rank_le_width hle
  refine ⟨hrank, ?_⟩
  have hker : LinearMap.ker (V.submatrix idx id).mulVecLin = ⊥ := by
    have hdim := LinearMap.finrank_range_add_finrank_ker (V.submatrix idx id).mulVecLin
    have hrange_eq : Module.finrank ℝ (LinearMap.range (V.submatrix idx id).mulVecLin) = N := by
      simpa [Matrix.rank] using hrank
    have hdom : Module.finrank ℝ (Fin N → ℝ) = N := by simp
    have hker0 : Module.finrank ℝ (LinearMap.ker (V.submatrix idx id).mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker0
  have hinj : Function.Injective (V.submatrix idx id).transpose.vecMul := by
    intro u₁ u₂ hu
    change u₁ ᵥ* (V.submatrix idx id)ᵀ = u₂ ᵥ* (V.submatrix idx id)ᵀ at hu
    rw [Matrix.vecMul_transpose, Matrix.vecMul_transpose] at hu
    exact LinearMap.ker_eq_bot.mp hker (by simpa [Matrix.mulVecLin_apply] using hu)
  exact Matrix.vecMul_injective_iff.mp hinj

/-- Any $(N + 1) \times N$ matrix of rank $N$ has a 1-dimensional cokernel
$\ker(\mathbf{A}^T)$ (`contents.tex:360-361`, `appendix.tex:2, 108`). -/
theorem finrank_ker_transpose_eq_one_of_rank_eq {N : ℕ} {A : Matrix (Fin (N + 1)) (Fin N) ℝ}
    (hrank : A.rank = N) :
    Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) = 1 := by
  have hdim := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  have hrange : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = N := by
    calc Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin)
        = Aᵀ.rank := rfl
      _ = A.rank := Matrix.rank_transpose A
      _ = N := hrank
  have hdom : Module.finrank ℝ (Fin (N + 1) → ℝ) = N + 1 := by simp
  omega

/-- Any two cokernel vectors of a rank-$N$ matrix $\mathbf{A} \in \mathbb{R}^{(N+1) \times N}$,
with the first nonzero, are scalar multiples of one another (`contents.tex:361`,
`appendix.tex:2, 108`). -/
theorem exists_smul_eq_of_rank_eq {N : ℕ} {A : Matrix (Fin (N + 1)) (Fin N) ℝ}
    (hrank : A.rank = N) {n₁ n₂ : Fin (N + 1) → ℝ}
    (hn₁_ne : n₁ ≠ 0) (hn₁ : Aᵀ *ᵥ n₁ = 0) (hn₂ : Aᵀ *ᵥ n₂ = 0) :
    ∃ α : ℝ, n₂ = α • n₁ := by
  have hfin : Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) = 1 :=
    finrank_ker_transpose_eq_one_of_rank_eq hrank
  have hm₁ : n₁ ∈ LinearMap.ker Aᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hn₁
  have hm₂ : n₂ ∈ LinearMap.ker Aᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hn₂
  have hne_sub : (⟨n₁, hm₁⟩ : LinearMap.ker Aᵀ.mulVecLin) ≠ 0 := by
    intro h; exact hn₁_ne (congrArg Subtype.val h)
  have hspan : Submodule.span ℝ {(⟨n₁, hm₁⟩ : LinearMap.ker Aᵀ.mulVecLin)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hne_sub, hfin])
  have hmem : (⟨n₂, hm₂⟩ : LinearMap.ker Aᵀ.mulVecLin) ∈
      Submodule.span ℝ {(⟨n₁, hm₁⟩ : LinearMap.ker Aᵀ.mulVecLin)} := by
    rw [hspan]; exact Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
  exact ⟨α, (congrArg Subtype.val hα).symm⟩

/-- If removing row `q` from $\mathbf{A} \in \mathbb{R}^{(N+1) \times N}$ leaves a nonsingular
$N \times N$ matrix, then every nonzero cokernel vector $\mathbf{n} \in \ker(\mathbf{A}^T)$
satisfies $n_q \neq 0$ (`appendix.tex:54, 108`). -/
theorem ker_transpose_entry_ne_zero_of_submatrix_det_ne_zero {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin N) ℝ} {n : Fin (N + 1) → ℝ}
    (hn_ne : n ≠ 0) (hn : Aᵀ *ᵥ n = 0) {q : Fin (N + 1)}
    (hdet : (A.submatrix q.succAbove id).det ≠ 0) :
    n q ≠ 0 := by
  intro hnq
  have hsub_mul : (A.submatrix q.succAbove id)ᵀ *ᵥ (n ∘ q.succAbove) = 0 := by
    ext j
    have hj := congrFun hn j
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_succAbove _ q] at hj
    simpa [Matrix.mulVec, dotProduct, hnq] using hj
  have hunit : IsUnit (A.submatrix q.succAbove id) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hli : LinearIndependent ℝ (A.submatrix q.succAbove id).row :=
    Matrix.linearIndependent_rows_of_isUnit hunit
  have hsub_zero : n ∘ q.succAbove = 0 := by
    rw [Matrix.mulVec_transpose] at hsub_mul
    exact Matrix.vecMul_injective_iff.mpr hli (by simpa using hsub_mul)
  apply hn_ne
  ext i
  by_cases hi : i = q
  · subst hi; exact hnq
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
    exact congrFun hsub_zero r

/-- For a Chebyshev system, any injective $(N + 1)$-row submatrix has 1-dimensional cokernel
(`contents.tex:360-361`). -/
theorem IsChebyshevSystem.finrank_ker_transpose_eq_one {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ}
    (hV : IsChebyshevSystem V) {idx : Fin (N + 1) → Fin M} (hidx : Function.Injective idx) :
    Module.finrank ℝ (LinearMap.ker (V.submatrix idx id)ᵀ.mulVecLin) = 1 :=
  finrank_ker_transpose_eq_one_of_rank_eq (hV.rank_submatrix_eq hidx (Nat.le_succ N)).1

/-- For a Chebyshev system, any two nonzero cokernel vectors of an injective $(N + 1)$-row
submatrix differ by a nonzero scalar (`contents.tex:361`). -/
theorem IsChebyshevSystem.ker_transpose_unique {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ}
    (hV : IsChebyshevSystem V) {idx : Fin (N + 1) → Fin M} (hidx : Function.Injective idx)
    {n₁ n₂ : Fin (N + 1) → ℝ} (hn₁_ne : n₁ ≠ 0) (hn₂_ne : n₂ ≠ 0)
    (hn₁ : (V.submatrix idx id)ᵀ *ᵥ n₁ = 0) (hn₂ : (V.submatrix idx id)ᵀ *ᵥ n₂ = 0) :
    ∃ α : ℝ, α ≠ 0 ∧ n₂ = α • n₁ := by
  obtain ⟨α, rfl⟩ := exists_smul_eq_of_rank_eq (hV.rank_submatrix_eq hidx (Nat.le_succ N)).1
    hn₁_ne hn₁ hn₂
  refine ⟨α, ?_, rfl⟩
  intro hα
  exact hn₂_ne (by simp [hα])

/-- For a Chebyshev system, every entry of a nonzero cokernel vector of an injective
$(N + 1)$-row submatrix is strictly nonzero (`appendix.tex:27, 54`). -/
theorem IsChebyshevSystem.ker_transpose_entry_ne_zero {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ}
    (hV : IsChebyshevSystem V) {idx : Fin (N + 1) → Fin M} (hidx : Function.Injective idx)
    {n : Fin (N + 1) → ℝ} (hn_ne : n ≠ 0) (hn : (V.submatrix idx id)ᵀ *ᵥ n = 0)
    (q : Fin (N + 1)) :
    n q ≠ 0 := by
  have hdet : ((V.submatrix idx id).submatrix q.succAbove id).det ≠ 0 := by
    simpa [Matrix.submatrix_submatrix] using
      hV.det_ne_zero (hidx.comp (Fin.succAbove_right_injective))
  exact ker_transpose_entry_ne_zero_of_submatrix_det_ne_zero hn_ne hn hdet

end ChebyshevAndCokernel

/-! ### 2. Permutation and Scaling Invariance of `minNormSigSelect` -/

section MinNormInvariance

/-- Under a unique minimizer of $w_k / \lvert n_k \rvert$, `selectPruneStep minNormSigSelect`
produces the exact same embedded weight update $c \cdot \mathrm{zeroExtendSubvec}(\mathrm{idx},
\mathbf{n})$ under arbitrary row permutations of the active index tuple and arbitrary nonzero
scaling of the cokernel vector (`contents.tex:361-362`). -/
theorem selectPruneStep_minNormSigSelect_perm_scale_invariant {M N K : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) {idx₁ idx₂ : Fin K → Fin M}
    (hidx₁ : Function.Injective idx₁) (hidx₂ : Function.Injective idx₂)
    (hrange : Set.range idx₁ = Set.range idx₂) {w : Fin M → ℝ}
    (hw : ∀ i : Fin K, 0 ≤ w (idx₁ i))
    {n₁ n₂ : Fin K → ℝ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    {α : ℝ} (hα : α ≠ 0)
    (hscale : zeroExtendSubvec idx₂ n₂ = α • zeroExtendSubvec idx₁ n₁)
    {m₀ : Fin K} (hm₀ : n₁ m₀ ≠ 0)
    (hlt : ∀ k : Fin K, n₁ k ≠ 0 → k ≠ m₀ → w (idx₁ m₀) / |n₁ m₀| < w (idx₁ k) / |n₁ k|) :
    let c₁ := selectPruneStep minNormSigSelect (V.submatrix idx₁ id) (w ∘ idx₁) n₁ hn₁
    let c₂ := selectPruneStep minNormSigSelect (V.submatrix idx₂ id) (w ∘ idx₂) n₂ hn₂
    c₁ • zeroExtendSubvec idx₁ n₁ = c₂ • zeroExtendSubvec idx₂ n₂ ∧
      (w - c₁ • zeroExtendSubvec idx₁ n₁) (idx₁ m₀) = 0 ∧
      ∀ k : Fin K, k ≠ m₀ → 0 < w (idx₁ k) →
        0 < (w - c₁ • zeroExtendSubvec idx₁ n₁) (idx₁ k) := by
  have hex : ∀ j : Fin K, ∃ i : Fin K, idx₁ i = idx₂ j := fun j ↦ by
    have hj : idx₂ j ∈ Set.range idx₁ := hrange.symm ▸ ⟨j, rfl⟩
    exact hj
  let f : Fin K → Fin K := fun j ↦ (hex j).choose
  have hf_eq : ∀ j : Fin K, idx₁ (f j) = idx₂ j := fun j ↦ (hex j).choose_spec
  have hf_inj : Function.Injective f := fun a b hab ↦ hidx₂ (by rw [← hf_eq a, ← hf_eq b, hab])
  let e : Equiv.Perm (Fin K) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have he_eq : ∀ j : Fin K, idx₁ (e j) = idx₂ j := hf_eq
  have hn₂_eq : ∀ j : Fin K, n₂ j = α * n₁ (e j) := fun j ↦ by
    have hj := congrFun hscale (idx₂ j)
    rw [zeroExtendSubvec_apply_idx hidx₂ n₂ j, Pi.smul_apply, smul_eq_mul, ← he_eq j,
      zeroExtendSubvec_apply_idx hidx₁ n₁ (e j)] at hj
    exact hj
  have h1 := selectPruneStep_minNormSigSelect_eq_of_lt (V.submatrix idx₁ id) (w := w ∘ idx₁) hw hn₁
    (mem_posKernelIndices_union_negKernelIndices.mpr hm₀)
    (fun k hk hne ↦ hlt k (mem_posKernelIndices_union_negKernelIndices.mp hk) hne)
  let j₀ : Fin K := e.symm m₀
  have hj₀_idx : idx₂ j₀ = idx₁ m₀ := by rw [← he_eq j₀]; simp [j₀]
  have hj₀_n : n₂ j₀ = α * n₁ m₀ := by rw [hn₂_eq j₀]; simp [j₀]
  have hj₀_ne : n₂ j₀ ≠ 0 := by rw [hj₀_n]; exact mul_ne_zero hα hm₀
  have hw₂ : ∀ j : Fin K, 0 ≤ w (idx₂ j) := fun j ↦ by rw [← he_eq j]; exact hw (e j)
  have hlt₂ : ∀ j ∈ posKernelIndices n₂ ∪ negKernelIndices n₂, j ≠ j₀ →
      (w ∘ idx₂) j₀ / |n₂ j₀| < (w ∘ idx₂) j / |n₂ j| := by
    intro j hj hjne
    have hnj_ne : n₂ j ≠ 0 := mem_posKernelIndices_union_negKernelIndices.mp hj
    have hn₁_ej : n₁ (e j) ≠ 0 := fun h0 ↦ hnj_ne (by rw [hn₂_eq j, h0, mul_zero])
    have hej_ne : e j ≠ m₀ := fun h ↦ hjne (by rw [← e.symm_apply_apply j, h])
    have hbase := hlt (e j) hn₁_ej hej_ne
    have hdiv : ∀ (a b : ℝ), a / (|α| * b) = (a / b) / |α| := fun a b ↦ by
      rw [mul_comm, div_mul_eq_div_div]
    simp only [Function.comp_apply, hj₀_idx, hj₀_n, ← he_eq j, hn₂_eq j, abs_mul, hdiv]
    exact div_lt_div_of_pos_right hbase (abs_pos.mpr hα)
  have h2 := selectPruneStep_minNormSigSelect_eq_of_lt (V.submatrix idx₂ id) (w := w ∘ idx₂) hw₂ hn₂
    (mem_posKernelIndices_union_negKernelIndices.mpr hj₀_ne) hlt₂
  refine ⟨?_, ?_, ?_⟩
  · rw [h1.1, h2.1, hscale, smul_smul]
    congr 1
    simp only [Function.comp_apply, hj₀_idx, hj₀_n]
    field_simp [hα, hm₀]
  · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zeroExtendSubvec_apply_idx hidx₁]
    exact h1.2.1
  · intro k hkne hwk
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zeroExtendSubvec_apply_idx hidx₁]
    exact h1.2.2 k hkne hwk

end MinNormInvariance

/-! ### 3. Streaming Carathéodory-Steinitz Pruning (`alg:scsp`) -/

section StreamingCSP

/-- State of the streaming Carathéodory-Steinitz pruning algorithm (`\label{alg:scsp}`,
`contents.tex:203-218`), storing the active row list, current weight vector, and remaining
stream of candidate indices. -/
@[ext]
structure SCSPState (M : ℕ) : Type where
  /-- Ordered list of currently active row indices in `[M]`. -/
  active : List (Fin M)
  /-- Current quadrature weight vector indexed by `[M]`. -/
  wCurr : Fin M → ℝ
  /-- Remaining unvisited stream of candidate row indices in `[M]`. -/
  stream : List (Fin M)

/-- Initial state of `scspAlgorithm` (`contents.tex:209`): take the first $\min(N+k, M)$ indices
of the ordering $\Sigma$ as the initial active set and the remainder as the stream. -/
def scspInit {M : ℕ} (N k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : SCSPState M :=
  ⟨(List.ofFn perm).take (min (N + k) M), w, (List.ofFn perm).drop (min (N + k) M)⟩

/-- Definitional unfolding of `scspInit`. -/
theorem scspInit_def {M : ℕ} (N k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    scspInit N k perm w =
      ⟨(List.ofFn perm).take (min (N + k) M), w, (List.ofFn perm).drop (min (N + k) M)⟩ := by
  rfl

@[simp]
theorem scspInit_active {M : ℕ} (N k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    (scspInit N k perm w).active = (List.ofFn perm).take (min (N + k) M) := by
  rfl

@[simp]
theorem scspInit_wCurr {M : ℕ} (N k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    (scspInit N k perm w).wCurr = w := by
  rfl

@[simp]
theorem scspInit_stream {M : ℕ} (N k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    (scspInit N k perm w).stream = (List.ofFn perm).drop (min (N + k) M) := by
  rfl

private lemma zeroExtendSubvec_reindex {K₁ K₂ M : ℕ} (e : Fin K₁ ≃ Fin K₂)
    (idx : Fin K₂ → Fin M) (n : Fin K₂ → ℝ) :
    zeroExtendSubvec (idx ∘ e) (n ∘ e) = zeroExtendSubvec idx n := by
  ext m
  simp only [zeroExtendSubvec_apply, Function.comp_apply]
  exact Equiv.sum_comp e (fun t ↦ if idx t = m then n t else 0)

private lemma exists_zero_of_selectPruneStep {M N K : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {idx : Fin K → Fin M} (hidx : Function.Injective idx)
    (w : Fin M → ℝ) (n : Fin K → ℝ) (hn : n ≠ 0) :
    ∃ j : Fin K,
      (w - selectPruneStep sigSelect (V.submatrix idx id) (w ∘ idx) n hn •
        zeroExtendSubvec idx n) (idx j) = 0 := by
  rcases selectPruneStep_eq_pos_or_neg sigSelect (V.submatrix idx id) (w ∘ idx) n hn with
      ⟨hpos, hc⟩ | ⟨hneg, hc⟩
  · obtain ⟨j, hj, hj_eq⟩ := exists_mem_posKernelIndices_eq_cspStepPos (w ∘ idx) n hpos
    refine ⟨j, ?_⟩
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zeroExtendSubvec_apply_idx hidx, hc, hj_eq,
      Function.comp_apply, div_mul_cancel₀ _ (mem_posKernelIndices.mp hj).ne', sub_self]
  · obtain ⟨j, hj, hj_eq⟩ := exists_mem_negKernelIndices_eq_cspStepNeg (w ∘ idx) n hneg
    refine ⟨j, ?_⟩
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zeroExtendSubvec_apply_idx hidx, hc, hj_eq,
      Function.comp_apply, div_mul_cancel₀ _ (mem_negKernelIndices.mp hj).ne, sub_self]

private lemma list_filter_ne_eq_eraseIdx {α : Type*} {l : List α} (_hl : l.Nodup)
    (p : α → Bool) {m₀ : Fin l.length} (hp0 : p (l.get m₀) = false)
    (hp1 : ∀ j : Fin l.length, j ≠ m₀ → p (l.get j) = true) :
    l.filter p = l.eraseIdx (m₀ : ℕ) := by
  have hsplit : l = l.take m₀ ++ l[m₀.val] :: l.drop (m₀.val + 1) := by
    have hdrop := List.drop_eq_getElem_cons m₀.isLt
    rw [← hdrop, List.take_append_drop]
  have htake : (l.take m₀).filter p = l.take m₀ := by
    rw [List.filter_eq_self]
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hi_lt : i < l.length := lt_of_lt_of_le hi (by simp)
    have hlt_m : i < m₀.val := lt_of_lt_of_le hi (List.length_take_le ..)
    have hne : (⟨i, hi_lt⟩ : Fin l.length) ≠ m₀ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    simpa [List.getElem_take] using hp1 ⟨i, hi_lt⟩ hne
  have hdrop : (l.drop (m₀.val + 1)).filter p = l.drop (m₀.val + 1) := by
    rw [List.filter_eq_self]
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hi_lt : m₀.val + 1 + i < l.length := by rw [List.length_drop] at hi; omega
    have hne : (⟨m₀.val + 1 + i, hi_lt⟩ : Fin l.length) ≠ m₀ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    simpa [List.getElem_drop] using hp1 ⟨m₀.val + 1 + i, hi_lt⟩ hne
  have hhead : p l[m₀.val] = false := by simpa [List.get_eq_getElem] using hp0
  conv_lhs =>
    rw [hsplit, List.filter_append, List.filter_cons, hhead]
    simp only [Bool.false_eq_true, ↓reduceIte, htake, hdrop]
  exact (List.eraseIdx_eq_take_drop_succ l m₀.val).symm

/-- Single while-loop iteration of `scspAlgorithm` (`contents.tex:210-216`): when
$N < \lvert S \rvert$, computes a unit cokernel vector via `exists_isFullQRFactorization` and
`qrCokernelVec`, prunes zeroed indices, and pops $\min(\lvert P \rvert, \lvert \Sigma \rvert)$
indices from the stream. -/
noncomputable def scspStep {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (st : SCSPState M) : SCSPState M := by
  classical
  exact if hN : N < st.active.length then
    let idx := st.active.get
    let hex := exists_isFullQRFactorization (V.submatrix idx id)
    let n := qrCokernelVec hex.choose ⟨N, hN⟩
    have hn_ne : n ≠ 0 :=
      (qrCokernelVec_mem_ker_transpose hex.choose_spec.choose_spec (q := ⟨N, hN⟩) le_rfl).2.2
    let c := selectPruneStep sigSelect (V.submatrix idx id) (st.wCurr ∘ idx) n hn_ne
    let wNew := st.wCurr - c • zeroExtendSubvec idx n
    let kept := st.active.filter (fun m ↦ wNew m ≠ 0)
    let r := min (st.active.length - kept.length) st.stream.length
    ⟨kept ++ st.stream.take r, wNew, st.stream.drop r⟩
  else st

/-- When `st.active.length ≤ N`, `scspStep` acts as the identity. -/
theorem scspStep_of_not_lt {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {st : SCSPState M} (hle : st.active.length ≤ N) :
    scspStep V sigSelect st = st := by
  classical
  simp [scspStep, not_lt.mpr hle]

/-- Entries not in `st.active` have unchanged weight under `scspStep`. -/
theorem scspStep_wCurr_of_notMem {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {st : SCSPState M} {m : Fin M} (hm : m ∉ st.active) :
    (scspStep V sigSelect st).wCurr m = st.wCurr m := by
  classical
  by_cases hN : N < st.active.length
  · have hm_range : m ∉ Set.range st.active.get := by
      rintro ⟨i, rfl⟩
      exact hm (List.get_mem st.active i)
    simp only [scspStep, hN, ↓reduceDIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [zeroExtendSubvec_apply_of_notMem_range hm_range, mul_zero, sub_zero]
  · rw [scspStep_of_not_lt V sigSelect (not_lt.mp hN)]

/-- Step-indexed iterate of `scspAlgorithm`, freezing once `stream = []` and
`active.length ≤ N` (`contents.tex:210-216`). -/
noncomputable def scspStateAt {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : ℕ → SCSPState M
  | 0 => scspInit N k perm w
  | j + 1 =>
    let st := scspStateAt V sigSelect k perm w j
    if !st.stream.isEmpty ∨ N < st.active.length then scspStep V sigSelect st else st

@[simp]
theorem scspStateAt_zero {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    scspStateAt V sigSelect k perm w 0 = scspInit N k perm w := by
  rfl

/-- One-step recurrence of `scspStateAt`. -/
theorem scspStateAt_succ {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) (j : ℕ) :
    scspStateAt V sigSelect k perm w (j + 1) =
      let st := scspStateAt V sigSelect k perm w j
      if !st.stream.isEmpty ∨ N < st.active.length then scspStep V sigSelect st else st := by
  rfl

/-- Once `stream = []` and `active.length ≤ N`, `scspStateAt` freezes. -/
theorem scspStateAt_succ_of_done {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) {j : ℕ}
    (hstream : (scspStateAt V sigSelect k perm w j).stream = [])
    (hlen : (scspStateAt V sigSelect k perm w j).active.length ≤ N) :
    scspStateAt V sigSelect k perm w (j + 1) = scspStateAt V sigSelect k perm w j := by
  rw [scspStateAt_succ]
  dsimp only
  simp [hstream, not_lt.mpr hlen]

/-- While `!stream.isEmpty ∨ N < active.length`, `scspStateAt` advances by `scspStep`. -/
theorem scspStateAt_succ_of_step {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) {j : ℕ}
    (hstep : !(scspStateAt V sigSelect k perm w j).stream.isEmpty ∨
      N < (scspStateAt V sigSelect k perm w j).active.length) :
    scspStateAt V sigSelect k perm w (j + 1) =
      scspStep V sigSelect (scspStateAt V sigSelect k perm w j) := by
  rw [scspStateAt_succ]
  dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd hstep h

/-- Freezing persists for any number of extra steps once `scspStateAt` is done. -/
theorem scspStateAt_add_of_done {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) {j : ℕ}
    (hstream : (scspStateAt V sigSelect k perm w j).stream = [])
    (hlen : (scspStateAt V sigSelect k perm w j).active.length ≤ N) (t : ℕ) :
    scspStateAt V sigSelect k perm w (j + t) = scspStateAt V sigSelect k perm w j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, scspStateAt_succ_of_done _ _ _ _ _
      (by simpa [ih] using hstream) (by simpa [ih] using hlen), ih]

private noncomputable def scspRun {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (st : SCSPState M) : SCSPState M × ℕ :=
  if _ : !st.stream.isEmpty ∨ N < st.active.length then
    let next := scspStep V sigSelect st
    if _ : next.active.length + next.stream.length < st.active.length + st.stream.length then
      let recRes := scspRun V sigSelect next
      (recRes.1, recRes.2 + 1)
    else (st, 0)
  else (st, 0)
termination_by st.active.length + st.stream.length

/-- Streaming Carathéodory-Steinitz pruning (`\label{alg:scsp}`, `contents.tex:203-218`),
returning the pruned support `Finset` and nonnegative weight function on `Fin M`. -/
noncomputable def scspAlgorithm {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (_ : 1 ≤ k) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    Finset (Fin M) × (Fin M → ℝ) :=
  let res := (scspRun V sigSelect (scspInit N k perm w)).1
  (res.active.toFinset, fun m ↦ if m ∈ res.active then res.wCurr m else 0)

/-- Number of while-loop iterations executed by `scspAlgorithm` (`contents.tex:210, 220`). -/
noncomputable def scspAlgorithmSteps {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (_ : 1 ≤ k) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : ℕ :=
  (scspRun V sigSelect (scspInit N k perm w)).2

/-- Loop invariant for `scspAlgorithm` (`contents.tex:207-216`): distinct active and streamed
indices, fixed active window size `N + k` while the stream is nonempty, strict positivity on
active indices, original weights on the stream, and moment preservation across active plus
streamed weights. -/
def SCSPInvariant {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ) (w : Fin M → ℝ)
    (st : SCSPState M) : Prop :=
  st.active.Nodup ∧
  (st.active ++ st.stream).Nodup ∧
  (!st.stream.isEmpty → st.active.length = N + k) ∧
  st.active.length ≤ N + k ∧
  (∀ m ∈ st.active, 0 < st.wCurr m) ∧
  (∀ m ∈ st.stream, st.wCurr m = w m) ∧
  Vᵀ *ᵥ (fun m ↦ if m ∈ st.active ∨ m ∈ st.stream then st.wCurr m else 0) = Vᵀ *ᵥ w

/-- Definitional unfolding of `SCSPInvariant`. -/
theorem scspInvariant_def {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ) (w : Fin M → ℝ)
    (st : SCSPState M) :
    SCSPInvariant V k w st ↔
      st.active.Nodup ∧ (st.active ++ st.stream).Nodup ∧
      (!st.stream.isEmpty → st.active.length = N + k) ∧ st.active.length ≤ N + k ∧
      (∀ m ∈ st.active, 0 < st.wCurr m) ∧ (∀ m ∈ st.stream, st.wCurr m = w m) ∧
      Vᵀ *ᵥ (fun m ↦ if m ∈ st.active ∨ m ∈ st.stream then st.wCurr m else 0) = Vᵀ *ᵥ w := by
  rfl

@[simp, grind =]
theorem scspInvariant_iff {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ} {k : ℕ} {w : Fin M → ℝ}
    {st : SCSPState M} :
    SCSPInvariant V k w st ↔
      st.active.Nodup ∧ (st.active ++ st.stream).Nodup ∧
      (!st.stream.isEmpty → st.active.length = N + k) ∧ st.active.length ≤ N + k ∧
      (∀ m ∈ st.active, 0 < st.wCurr m) ∧ (∀ m ∈ st.stream, st.wCurr m = w m) ∧
      Vᵀ *ᵥ (fun m ↦ if m ∈ st.active ∨ m ∈ st.stream then st.wCurr m else 0) = Vᵀ *ᵥ w := by
  rfl

/-- `scspInit` satisfies `SCSPInvariant` when $\mathbf{w} > \mathbf{0}$. -/
theorem scspInit_invariant {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ)
    (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    SCSPInvariant V k w (scspInit N k perm w) := by
  have hperm : (List.ofFn perm).Nodup := List.nodup_ofFn.mpr perm.injective
  have htake_drop :
      ((List.ofFn perm).take (min (N + k) M) ++
        (List.ofFn perm).drop (min (N + k) M)).Nodup := by
    simpa [List.take_append_drop] using hperm
  refine ⟨htake_drop.of_append_left, htake_drop, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    have hdrop_pos : 0 < ((List.ofFn perm).drop (min (N + k) M)).length :=
      List.length_pos_iff_ne_nil.mpr (by simpa using hne)
    rw [List.length_drop, List.length_ofFn] at hdrop_pos
    rw [scspInit_active, List.length_take, List.length_ofFn]
    omega
  · rw [scspInit_active, List.length_take, List.length_ofFn]
    omega
  · intro m _; exact hw m
  · intro m _; rfl
  · congr 1
    ext m
    have hm : m ∈ (List.ofFn perm).take (min (N + k) M) ∨
        m ∈ (List.ofFn perm).drop (min (N + k) M) := by
      rw [← List.mem_append, List.take_append_drop, List.mem_ofFn]
      exact ⟨perm.symm m, perm.apply_symm_apply m⟩
    simp [hm]

private lemma scspStep_invariant_aux {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) {st : SCSPState M}
    (hinv : SCSPInvariant V k w st) (hstep : !st.stream.isEmpty ∨ N < st.active.length) :
    let next := scspStep V sigSelect st
    SCSPInvariant V k w next ∧
      next.active.length + next.stream.length < st.active.length + st.stream.length := by
  classical
  rcases hinv with ⟨hnodup, happ, hwin, hle, hpos, hstr, hmom⟩
  have hN : N < st.active.length := by
    rcases hstep with hne | hlt
    · rw [hwin hne]; omega
    · exact hlt
  let idx := st.active.get
  let hex := exists_isFullQRFactorization (V.submatrix idx id)
  let n := qrCokernelVec hex.choose ⟨N, hN⟩
  have hn_spec :=
    qrCokernelVec_mem_ker_transpose hex.choose_spec.choose_spec (q := ⟨N, hN⟩) le_rfl
  have hn_ker : (V.submatrix idx id)ᵀ *ᵥ n = 0 := hn_spec.1
  have hn_ne : n ≠ 0 := hn_spec.2.2
  let c := selectPruneStep sigSelect (V.submatrix idx id) (st.wCurr ∘ idx) n hn_ne
  let wNew := st.wCurr - c • zeroExtendSubvec idx n
  let kept := st.active.filter (fun m ↦ wNew m ≠ 0)
  let r := min (st.active.length - kept.length) st.stream.length
  have hidx : Function.Injective idx := List.nodup_iff_injective_get.mp hnodup
  have hw_idx : ∀ i, 0 ≤ (st.wCurr ∘ idx) i := fun i ↦ (hpos (idx i) (List.get_mem _ i)).le
  obtain ⟨_, hnn_idx, i0, _, hi0_zero⟩ :=
    selectPruneStep_spec sigSelect (V.submatrix idx id) hw_idx hn_ker hn_ne
  have hi0_wNew : wNew (idx i0) = 0 := by
    dsimp only [wNew, c]
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zeroExtendSubvec_apply_idx hidx]
    exact hi0_zero
  have hnext_eq : scspStep V sigSelect st = ⟨kept ++ st.stream.take r, wNew, st.stream.drop r⟩ := by
    simp [scspStep, hN, idx, n, c, wNew, kept, r]
  have hdisj : st.active.Disjoint st.stream := List.disjoint_of_nodup_append happ
  have hwNew_stream : ∀ m ∈ st.stream, wNew m = st.wCurr m := fun m hm ↦ by
    have hm_not : m ∉ Set.range idx := by
      rintro ⟨i, rfl⟩
      exact hdisj (List.get_mem _ i) hm
    dsimp only [wNew]
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zeroExtendSubvec_apply_of_notMem_range hm_not,
      mul_zero, sub_zero]
  have hsub_app : (kept ++ st.stream.take r) ++ st.stream.drop r = kept ++ st.stream := by
    rw [List.append_assoc, List.take_append_drop]
  have happ' : ((kept ++ st.stream.take r) ++ st.stream.drop r).Nodup := by
    rw [hsub_app]
    exact happ.sublist (List.filter_sublist.append (List.Sublist.refl st.stream))
  have hnodup' : (kept ++ st.stream.take r).Nodup := happ'.of_append_left
  have hkept_le : kept.length ≤ st.active.length := List.filter_sublist.length_le
  have hkept_lt : kept.length < st.active.length := by
    rw [List.length_filter_lt_length_iff_exists]
    exact ⟨idx i0, List.get_mem _ i0, by simp [hi0_wNew]⟩
  have hwin' : !(st.stream.drop r).isEmpty → (kept ++ st.stream.take r).length = N + k := by
    intro hne'
    have hdrop_pos : 0 < (st.stream.drop r).length :=
      List.length_pos_iff_ne_nil.mpr (by simpa using hne')
    rw [List.length_drop] at hdrop_pos
    have hr_lt : r < st.stream.length := by omega
    have hr_eq : r = st.active.length - kept.length := by
      dsimp [r] at hr_lt ⊢
      omega
    have hst_ne : !st.stream.isEmpty := by
      have hne_nil : st.stream ≠ [] :=
        List.ne_nil_of_length_pos (lt_of_le_of_lt (Nat.zero_le r) hr_lt)
      simp [hne_nil]
    rw [List.length_append, List.length_take, min_eq_left hr_lt.le, hr_eq, hwin hst_ne]
    omega
  have hle' : (kept ++ st.stream.take r).length ≤ N + k := by
    rw [List.length_append, List.length_take]
    dsimp [r]
    omega
  have hpos' : ∀ m ∈ kept ++ st.stream.take r, 0 < wNew m := by
    intro m hm
    rcases List.mem_append.mp hm with hm_k | hm_s
    · obtain ⟨hm_a, hne0⟩ := List.mem_filter.mp hm_k
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm_a
      have hnn_i : 0 ≤ wNew (idx i) := by
        dsimp only [wNew, c]
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zeroExtendSubvec_apply_idx hidx]
        exact hnn_idx i
      exact lt_of_le_of_ne hnn_i (Ne.symm (by simpa using hne0))
    · have hm_st := List.mem_of_mem_take hm_s
      rw [hwNew_stream m hm_st, hstr m hm_st]
      exact hw m
  have hstr' : ∀ m ∈ st.stream.drop r, wNew m = w m := fun m hm ↦ by
    have hm_st := List.mem_of_mem_drop hm
    rw [hwNew_stream m hm_st, hstr m hm_st]
  have hmom' :
      Vᵀ *ᵥ (fun m ↦ if m ∈ kept ++ st.stream.take r ∨ m ∈ st.stream.drop r then wNew m else 0) =
        Vᵀ *ᵥ w := by
    have hu_eq :
        (fun m ↦ if m ∈ kept ++ st.stream.take r ∨ m ∈ st.stream.drop r then wNew m else 0) =
        (fun m ↦ if m ∈ st.active ∨ m ∈ st.stream then st.wCurr m else 0) -
          c • zeroExtendSubvec idx n := by
      ext m
      have hm_take_drop : m ∈ st.stream.take r ∨ m ∈ st.stream.drop r ↔ m ∈ st.stream := by
        rw [← List.mem_append, List.take_append_drop]
      by_cases hm_a : m ∈ st.active
      · have hm_not_s : m ∉ st.stream := fun hs ↦ hdisj hm_a hs
        by_cases hw0 : wNew m = 0
        · have hm_k : m ∉ kept := fun hk_m ↦ absurd hw0 (by simpa using (List.mem_filter.mp hk_m).2)
          have hm_not_rhs : ¬(m ∈ st.stream.take r ∨ m ∈ st.stream.drop r) :=
            fun h ↦ hm_not_s (hm_take_drop.mp h)
          simp only [List.mem_append, hm_k, false_or, hm_not_rhs, ↓reduceIte, hm_a, true_or,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          exact hw0.symm
        · have hm_k : m ∈ kept := List.mem_filter.mpr ⟨hm_a, by simpa using hw0⟩
          simp only [List.mem_append, hm_k, true_or, ↓reduceIte, hm_a, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul]
          rfl
      · have hm_not_k : m ∉ kept := fun hk_m ↦ hm_a (List.mem_filter.mp hk_m).1
        have hm_not_range : m ∉ Set.range idx := by
          rintro ⟨i, rfl⟩
          exact hm_a (List.get_mem _ i)
        by_cases hm_s : m ∈ st.stream
        · have hm_rhs : m ∈ st.stream.take r ∨ m ∈ st.stream.drop r := hm_take_drop.mpr hm_s
          simp only [List.mem_append, hm_not_k, false_or, hm_rhs, ↓reduceIte, hm_a, hm_s, or_true,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          dsimp only [wNew]
          rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            zeroExtendSubvec_apply_of_notMem_range hm_not_range, mul_zero, sub_zero]
        · have hm_not_rhs : ¬(m ∈ st.stream.take r ∨ m ∈ st.stream.drop r) :=
            fun h ↦ hm_s (hm_take_drop.mp h)
          simp only [List.mem_append, hm_not_k, false_or, hm_not_rhs, ↓reduceIte, hm_a, hm_s,
            or_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [zeroExtendSubvec_apply_of_notMem_range hm_not_range, mul_zero, sub_zero]
    rw [hu_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hmom, transpose_mulVec_zeroExtendSubvec,
      hn_ker, smul_zero, sub_zero]
  have hdec : (kept ++ st.stream.take r).length + (st.stream.drop r).length <
      st.active.length + st.stream.length := by
    rw [List.length_append, List.length_take, List.length_drop]
    have hr_le : r ≤ st.stream.length := min_le_right _ _
    omega
  rw [hnext_eq]
  exact ⟨⟨hnodup', happ', hwin', hle', hpos', hstr', hmom'⟩, hdec⟩

/-- Step invariance and strict progress for `scspStep`. -/
theorem scspStep_invariant {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) {st : SCSPState M}
    (hinv : SCSPInvariant V k w st) (hstep : !st.stream.isEmpty ∨ N < st.active.length) :
    SCSPInvariant V k w (scspStep V sigSelect st) ∧
      (scspStep V sigSelect st).active.length + (scspStep V sigSelect st).stream.length <
        st.active.length + st.stream.length :=
  scspStep_invariant_aux V sigSelect hk hw hinv hstep

/-- Loop invariant along all iterates `scspStateAt V sigSelect k perm w j`
(`contents.tex:207-216`). -/
theorem scspLoop_invariant {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (j : ℕ) :
    SCSPInvariant V k w (scspStateAt V sigSelect k perm w j) := by
  induction j with
  | zero => simpa using scspInit_invariant V k perm hw
  | succ j ih =>
    rw [scspStateAt_succ]
    dsimp only
    split_ifs with hstep
    · exact (scspStep_invariant V sigSelect hk hw ih hstep).1
    · exact ih

private lemma scspRun_spec_aux {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    ∀ (st : SCSPState M), SCSPInvariant V k w st →
      let out := scspRun V sigSelect st
      let iter := fun s : SCSPState M ↦
        if !s.stream.isEmpty ∨ N < s.active.length then scspStep V sigSelect s else s
      out.1 = iter^[out.2] st ∧
        (∀ t < out.2, !(iter^[t] st).stream.isEmpty ∨ N < (iter^[t] st).active.length) ∧
        out.1.stream = [] ∧ out.1.active.length ≤ N ∧ SCSPInvariant V k w out.1 ∧
        out.2 ≤ st.active.length + st.stream.length - N := by
  intro st
  induction hm : st.active.length + st.stream.length
      using Nat.strong_induction_on generalizing st with
  | _ m ih =>
    intro hinv
    rw [scspRun.eq_def]
    split_ifs with hstep
    · dsimp only
      split_ifs with hdec
      · obtain ⟨hinv', hdec'⟩ := scspStep_invariant V sigSelect hk hw hinv hstep
        have hlt : (scspStep V sigSelect st).active.length +
            (scspStep V sigSelect st).stream.length < m := hm ▸ hdec'
        obtain ⟨heq_it, hpre, hst0, hlen0, hinv0, hsteps0⟩ :=
          ih _ hlt (scspStep V sigSelect st) rfl hinv'
        have hN_st : N < st.active.length := by
          rcases hstep with hne | hlt_N
          · rw [hinv.2.2.1 hne]; omega
          · exact hlt_N
        have hstep_sum : N + 1 ≤ st.active.length + st.stream.length := by omega
        have hstep' : ¬st.stream = [] ∨ N < st.active.length := by
          simpa [Bool.not_eq_true, List.isEmpty_iff] using hstep
        refine ⟨?_, ?_, hst0, hlen0, hinv0, by omega⟩
        · simpa [Function.iterate_succ_apply, hstep'] using heq_it
        · intro t ht
          cases t with
          | zero => simpa using hstep
          | succ t =>
            simpa [Function.iterate_succ_apply, hstep'] using
              hpre t (Nat.lt_of_succ_lt_succ ht)
      · exfalso
        exact hdec (scspStep_invariant V sigSelect hk hw hinv hstep).2
    · have hnot : ¬!st.stream.isEmpty ∧ ¬N < st.active.length := not_or.mp hstep
      have hstr0 : st.stream = [] := by
        simpa [Bool.not_eq_true, List.isEmpty_iff] using hnot.1
      exact ⟨rfl, fun _ ht ↦ absurd ht (Nat.not_lt_zero _), hstr0, not_lt.mp hnot.2,
        hinv, Nat.zero_le _⟩

private lemma scspStateAt_eq_iterate {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) (t : ℕ) :
    scspStateAt V sigSelect k perm w t =
      (fun s : SCSPState M ↦
        if !s.stream.isEmpty ∨ N < s.active.length then scspStep V sigSelect s else s)^[t]
        (scspInit N k perm w) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [scspStateAt_succ, Function.iterate_succ_apply', ← ih]

/-- Connection between `scspAlgorithm` and `scspStateAt` at `scspAlgorithmSteps`. -/
theorem scspAlgorithm_eq_scspStateAt {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    let T := scspAlgorithmSteps V sigSelect hk perm w
    let st := scspStateAt V sigSelect k perm w T
    scspAlgorithm V sigSelect hk perm w =
      (st.active.toFinset, fun m ↦ if m ∈ st.active then st.wCurr m else 0) ∧
      (∀ t < T, !(scspStateAt V sigSelect k perm w t).stream.isEmpty ∨
        N < (scspStateAt V sigSelect k perm w t).active.length) ∧
      st.stream = [] ∧ st.active.length ≤ N := by
  obtain ⟨heq_it, hpre, hstr0, hlen0, _, _⟩ :=
    scspRun_spec_aux V sigSelect hk hw (scspInit N k perm w) (scspInit_invariant V k perm hw)
  have hst_eq : (scspRun V sigSelect (scspInit N k perm w)).1 =
      scspStateAt V sigSelect k perm w (scspAlgorithmSteps V sigSelect hk perm w) := by
    rw [heq_it, ← scspStateAt_eq_iterate]
    rfl
  refine ⟨?_, fun t ht ↦ ?_, ?_, ?_⟩
  · simp [scspAlgorithm, hst_eq]
  · simpa [scspStateAt_eq_iterate] using hpre t ht
  · simpa [hst_eq] using hstr0
  · simpa [hst_eq] using hlen0

/-- Whenever `scspStateAt` is done at step `T`, `scspAlgorithmSteps ≤ T` and `scspStateAt ... T`
equals `scspStateAt ... (scspAlgorithmSteps ...)`; if `T` is the first done time, `T` equals
`scspAlgorithmSteps`. -/
theorem scspAlgorithmSteps_le_of_done {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    {T : ℕ} (hstr : (scspStateAt V sigSelect k perm w T).stream = [])
    (hlen : (scspStateAt V sigSelect k perm w T).active.length ≤ N) :
    scspAlgorithmSteps V sigSelect hk perm w ≤ T ∧
      scspStateAt V sigSelect k perm w T =
        scspStateAt V sigSelect k perm w (scspAlgorithmSteps V sigSelect hk perm w) := by
  obtain ⟨_, hpre, hstr0, hlen0⟩ := scspAlgorithm_eq_scspStateAt V sigSelect hk perm hw
  have hle : scspAlgorithmSteps V sigSelect hk perm w ≤ T := by
    by_contra hlt
    have hstep := hpre T (Nat.lt_of_not_ge hlt)
    simp [hstr, not_lt.mpr hlen] at hstep
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨hle, ?_⟩
  rw [hd, scspStateAt_add_of_done V sigSelect k perm w hstr0 hlen0 d]

/-- Exact characterization of `scspAlgorithmSteps` as the first index where `scspStateAt`
terminates. -/
theorem scspAlgorithmSteps_eq_of_done {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    {T : ℕ} (hpre : ∀ t < T, !(scspStateAt V sigSelect k perm w t).stream.isEmpty ∨
      N < (scspStateAt V sigSelect k perm w t).active.length)
    (hstr : (scspStateAt V sigSelect k perm w T).stream = [])
    (hlen : (scspStateAt V sigSelect k perm w T).active.length ≤ N) :
    scspAlgorithmSteps V sigSelect hk perm w = T := by
  obtain ⟨hle, _⟩ := scspAlgorithmSteps_le_of_done V sigSelect hk perm hw hstr hlen
  refine le_antisymm hle ?_
  by_contra hlt
  have hstep := hpre _ (Nat.lt_of_not_ge hlt)
  obtain ⟨_, _, hstr0, hlen0⟩ := scspAlgorithm_eq_scspStateAt V sigSelect hk perm hw
  simp [hstr0, not_lt.mpr hlen0] at hstep

/-- Main correctness and $M - N$ iteration bound of `scspAlgorithm` (`\label{alg:scsp}`,
`contents.tex:207-220`): for $\mathbf{w} > \mathbf{0}$ and $k \geq 1$, `scspAlgorithm` terminates
in at most $M - N$ steps and outputs $(S, \mathbf{w}_{\mathrm{out}})$ with $\lvert S \rvert \leq
N$, strict positivity on $S$, zeros off $S$, and $\mathbf{V}^T \mathbf{w}_{\mathrm{out}} =
\mathbf{V}^T \mathbf{w}$. -/
theorem scspAlgorithm_spec {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    let res := scspAlgorithm V sigSelect hk perm w
    res.1.card ≤ N ∧ (∀ s ∈ res.1, 0 < res.2 s) ∧ (∀ s ∉ res.1, res.2 s = 0) ∧
      Vᵀ *ᵥ res.2 = Vᵀ *ᵥ w ∧ scspAlgorithmSteps V sigSelect hk perm w ≤ M - N := by
  obtain ⟨heq_it, _, hstr0, hlen0, hinv0, hsteps⟩ :=
    scspRun_spec_aux V sigSelect hk hw (scspInit N k perm w) (scspInit_invariant V k perm hw)
  have hlen_init :
      (scspInit N k perm w).active.length + (scspInit N k perm w).stream.length = M := by
    rw [scspInit_active, scspInit_stream, ← List.length_append, List.take_append_drop,
      List.length_ofFn]
  have hsteps' : scspAlgorithmSteps V sigSelect hk perm w ≤ M - N := by
    simpa [scspAlgorithmSteps, hlen_init] using hsteps
  rcases hinv0 with ⟨_, _, _, _, hpos0, _, hmom0⟩
  set out := (scspRun V sigSelect (scspInit N k perm w)).1
  have hcard : out.active.toFinset.card ≤ N := (List.toFinset_card_le out.active).trans hlen0
  have hmom_out :
      Vᵀ *ᵥ (fun m ↦ if m ∈ out.active then out.wCurr m else 0) = Vᵀ *ᵥ w := by
    simpa [hstr0] using hmom0
  refine ⟨hcard, ?_, ?_, hmom_out, hsteps'⟩
  · intro s hs
    have hs' : s ∈ out.active := List.mem_toFinset.mp hs
    change 0 < if s ∈ out.active then out.wCurr s else 0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs' h]
    exact hpos0 s hs'
  · intro s hs
    have hs' : s ∉ out.active := fun h ↦ hs (List.mem_toFinset.mpr h)
    change (if s ∈ out.active then out.wCurr s else 0) = 0
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hs'

/-- Explicit one-step formula for `scspStep` with `minNormSigSelect` under rank-$N$ active
submatrix and a unique minimizer, permitting nonnegative weights at the pruned index. -/
theorem scspStep_eq_of_unique_of_nonneg {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    {st : SCSPState M} (hnodup : st.active.Nodup) (hlen : st.active.length = N + 1)
    (hrank : (V.submatrix (st.active.get ∘ Fin.cast hlen.symm) id).rank = N)
    {n₀ : Fin (N + 1) → ℝ} (hn₀_ne : n₀ ≠ 0)
    (hn₀_ker : (V.submatrix (st.active.get ∘ Fin.cast hlen.symm) id)ᵀ *ᵥ n₀ = 0)
    {m₀ : Fin (N + 1)} (hm₀_ne : n₀ m₀ ≠ 0)
    (hw_nn : ∀ i : Fin (N + 1), 0 ≤ st.wCurr (st.active.get (i.cast hlen.symm)))
    (hw_pos : ∀ j : Fin (N + 1), j ≠ m₀ → 0 < st.wCurr (st.active.get (j.cast hlen.symm)))
    (hlt : ∀ j : Fin (N + 1), j ≠ m₀ → n₀ j ≠ 0 →
      st.wCurr (st.active.get (m₀.cast hlen.symm)) / |n₀ m₀| <
        st.wCurr (st.active.get (j.cast hlen.symm)) / |n₀ j|) :
    let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
    let wNew := st.wCurr - (st.wCurr (idx m₀) / n₀ m₀) • zeroExtendSubvec idx n₀
    let next := scspStep V minNormSigSelect st
    next.wCurr = wNew ∧
      st.active.filter (fun m ↦ wNew m ≠ 0) = st.active.eraseIdx (m₀ : ℕ) ∧
      next.active = st.active.eraseIdx (m₀ : ℕ) ++ st.stream.take (min 1 st.stream.length) ∧
      next.stream = st.stream.drop (min 1 st.stream.length) ∧
      next.wCurr (idx m₀) = 0 ∧
      (∀ j : Fin (N + 1), j ≠ m₀ → 0 < next.wCurr (idx j)) := by
  classical
  have hN : N < st.active.length := by omega
  let idx_raw : Fin st.active.length → Fin M := st.active.get
  let idx : Fin (N + 1) → Fin M := idx_raw ∘ Fin.cast hlen.symm
  let e : Fin (N + 1) ≃ Fin st.active.length := finCongr hlen.symm
  have he_cast : ∀ i : Fin (N + 1), e i = i.cast hlen.symm := fun _ ↦ rfl
  have he_symm_cast : ∀ i : Fin st.active.length, (e.symm i).cast hlen.symm = i := fun i ↦ by
    rw [← he_cast (e.symm i), e.apply_symm_apply]
  let hex := exists_isFullQRFactorization (V.submatrix idx_raw id)
  let n_raw := qrCokernelVec hex.choose ⟨N, hN⟩
  have hn_spec :=
    qrCokernelVec_mem_ker_transpose hex.choose_spec.choose_spec (q := ⟨N, hN⟩) le_rfl
  have hn_ker_raw : (V.submatrix idx_raw id)ᵀ *ᵥ n_raw = 0 := hn_spec.1
  have hn_ne_raw : n_raw ≠ 0 := hn_spec.2.2
  let n₁ : Fin (N + 1) → ℝ := n_raw ∘ e
  have hn₁_ne : n₁ ≠ 0 := fun h ↦ hn_ne_raw (by
    ext i; have hi := congrFun h (e.symm i); simpa [n₁] using hi)
  have hidx_raw : Function.Injective idx_raw := List.nodup_iff_injective_get.mp hnodup
  have hidx_e : idx = idx_raw ∘ ⇑e := funext fun i ↦ congrArg idx_raw (he_cast i).symm
  have hn₁_ker : (V.submatrix idx id)ᵀ *ᵥ n₁ = 0 := by
    rw [← transpose_mulVec_zeroExtendSubvec, hidx_e, zeroExtendSubvec_reindex,
      transpose_mulVec_zeroExtendSubvec, hn_ker_raw]
  obtain ⟨α, hα_eq⟩ := exists_smul_eq_of_rank_eq hrank hn₀_ne hn₀_ker hn₁_ker
  have hα_ne : α ≠ 0 := fun hα ↦ hn₁_ne (by simp [hα_eq, hα])
  have hn_raw_eq : ∀ i : Fin (N + 1), n_raw (e i) = α * n₀ i := fun i ↦ by
    simpa [n₁, Pi.smul_apply, smul_eq_mul] using congrFun hα_eq i
  let m_raw : Fin st.active.length := e m₀
  have hm_n : n_raw m_raw = α * n₀ m₀ := hn_raw_eq m₀
  have hm_raw_ne : n_raw m_raw ≠ 0 := by
    rw [hm_n]
    exact mul_ne_zero hα_ne hm₀_ne
  have hm_idx : idx_raw m_raw = idx m₀ := congrArg idx_raw (he_cast m₀)
  have hw_nn_raw : ∀ i : Fin st.active.length, 0 ≤ (st.wCurr ∘ idx_raw) i := fun i ↦ by
    simpa only [Function.comp_apply, idx_raw, he_symm_cast] using hw_nn (e.symm i)
  have hlt_raw : ∀ k ∈ posKernelIndices n_raw ∪ negKernelIndices n_raw, k ≠ m_raw →
      (st.wCurr ∘ idx_raw) m_raw / |n_raw m_raw| < (st.wCurr ∘ idx_raw) k / |n_raw k| := by
    intro k hk hkne
    let j := e.symm k
    have hj_ne : j ≠ m₀ := fun h ↦ hkne (by
      dsimp [j] at h; dsimp only [m_raw]; rw [← h, e.apply_symm_apply])
    have hnk_ne : n_raw k ≠ 0 := mem_posKernelIndices_union_negKernelIndices.mp hk
    have hnj_eq : n_raw k = α * n₀ j := by
      rw [← e.apply_symm_apply k]; exact hn_raw_eq (e.symm k)
    have hnj_ne : n₀ j ≠ 0 := fun h0 ↦ hnk_ne (by rw [hnj_eq, h0, mul_zero])
    have hbase : st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx j) / |n₀ j| :=
      hlt j hj_ne hnj_ne
    have hdiv : ∀ a b : ℝ, a / (|α| * b) = (a / b) / |α| := fun a b ↦ by
      rw [mul_comm, div_mul_eq_div_div]
    have hk_eq : idx_raw k = idx j := by
      dsimp [idx, j]; rw [← he_cast (e.symm k), e.apply_symm_apply]
    simp only [Function.comp_apply, hm_idx, hk_eq, hm_n, hnj_eq, abs_mul, hdiv]
    exact div_lt_div_of_pos_right hbase (abs_pos.mpr hα_ne)
  have hsel := selectPruneStep_minNormSigSelect_eq_of_lt (V.submatrix idx_raw id)
    hw_nn_raw hn_ne_raw (mem_posKernelIndices_union_negKernelIndices.mpr hm_raw_ne) hlt_raw
  let c_raw := selectPruneStep minNormSigSelect (V.submatrix idx_raw id)
    (st.wCurr ∘ idx_raw) n_raw hn_ne_raw
  have hwNew_eq :
      st.wCurr - c_raw • zeroExtendSubvec idx_raw n_raw =
        st.wCurr - (st.wCurr (idx m₀) / n₀ m₀) • zeroExtendSubvec idx n₀ := by
    have hz_eq : zeroExtendSubvec idx_raw n_raw = α • zeroExtendSubvec idx n₀ := by
      rw [hidx_e, ← zeroExtendSubvec_reindex e idx_raw n_raw]
      ext m
      simp only [zeroExtendSubvec_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hn_raw_eq s]
      split_ifs <;> simp
    have hc_eq : c_raw = st.wCurr (idx m₀) / (α * n₀ m₀) := by
      change selectPruneStep minNormSigSelect (V.submatrix idx_raw id)
          (st.wCurr ∘ idx_raw) n_raw hn_ne_raw = _
      rw [hsel.1, Function.comp_apply, hm_idx, hm_n]
    rw [hz_eq, smul_smul, hc_eq]
    congr 2
    field_simp [hα_ne, hm₀_ne]
  have hw_idx_zero : (st.wCurr - (st.wCurr (idx m₀) / n₀ m₀) • zeroExtendSubvec idx n₀)
      (idx m₀) = 0 := by
    rw [← hwNew_eq, ← hm_idx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      zeroExtendSubvec_apply_idx hidx_raw]
    exact hsel.2.1
  have hw_idx_pos : ∀ j : Fin (N + 1), j ≠ m₀ →
      0 < (st.wCurr - (st.wCurr (idx m₀) / n₀ m₀) • zeroExtendSubvec idx n₀) (idx j) := by
    intro j hj
    have hej_idx : idx_raw (e j) = idx j := congrArg idx_raw (he_cast j)
    have hj_raw : e j ≠ m_raw := fun h ↦ hj (e.injective h)
    rw [← hwNew_eq, ← hej_idx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      zeroExtendSubvec_apply_idx hidx_raw]
    exact hsel.2.2 (e j) hj_raw (hw_pos j hj)
  have hkept_eq :
      st.active.filter (fun m ↦
        (st.wCurr - (st.wCurr (idx m₀) / n₀ m₀) • zeroExtendSubvec idx n₀) m ≠ 0) =
        st.active.eraseIdx (m₀ : ℕ) := by
    refine list_filter_ne_eq_eraseIdx hnodup _ (m₀ := m₀.cast hlen.symm) ?_ (fun j hj ↦ ?_)
    · exact decide_eq_false (not_not.mpr hw_idx_zero)
    · have hj' : j.cast hlen ≠ m₀ := fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
      exact decide_eq_true (hw_idx_pos (j.cast hlen) hj').ne'
  have hkept_len : (st.active.eraseIdx (m₀ : ℕ)).length = N := by
    rw [List.length_eraseIdx, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), hlen]
    omega
  have hr_eq : st.active.length - (st.active.eraseIdx (m₀ : ℕ)).length = 1 := by
    rw [hlen, hkept_len]; omega
  have hnext_eq :
      scspStep V minNormSigSelect st =
        ⟨st.active.eraseIdx (m₀ : ℕ) ++ st.stream.take (min 1 st.stream.length),
          st.wCurr - (st.wCurr (idx m₀) / n₀ m₀) • zeroExtendSubvec idx n₀,
          st.stream.drop (min 1 st.stream.length)⟩ := by
    have hraw :
        scspStep V minNormSigSelect st =
          ⟨st.active.filter (fun m ↦
            (st.wCurr - c_raw • zeroExtendSubvec idx_raw n_raw) m ≠ 0) ++
              st.stream.take (min (st.active.length -
                (st.active.filter (fun m ↦
                  (st.wCurr - c_raw • zeroExtendSubvec idx_raw n_raw) m ≠ 0)).length)
                st.stream.length),
            st.wCurr - c_raw • zeroExtendSubvec idx_raw n_raw,
            st.stream.drop (min (st.active.length -
              (st.active.filter (fun m ↦
                (st.wCurr - c_raw • zeroExtendSubvec idx_raw n_raw) m ≠ 0)).length)
              st.stream.length)⟩ := by
      simp [scspStep, hN, idx_raw, n_raw, c_raw]
    rw [hraw, hwNew_eq, hkept_eq, hr_eq]
  refine ⟨?_, hkept_eq, ?_, ?_, ?_, ?_⟩
  · rw [hnext_eq]
  · rw [hnext_eq]
  · rw [hnext_eq]
  · rw [hnext_eq]; exact hw_idx_zero
  · intro j hj; rw [hnext_eq]; exact hw_idx_pos j hj

/-- One-step uniqueness formula for `scspStep` with `minNormSigSelect` when $k = 1$,
$\mathrm{rank}(\mathbf{V}_{S\ast}) = N$, $\mathbf{w}_S > \mathbf{0}$, and the minimum-ratio
selection has a unique minimizer `m₀` (`contents.tex:356-364`, `appendix.tex:14-18`). -/
theorem scspStep_eq_of_unique {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    {st : SCSPState M} (hnodup : st.active.Nodup) (hlen : st.active.length = N + 1)
    (hrank : (V.submatrix (st.active.get ∘ Fin.cast hlen.symm) id).rank = N)
    (hw : ∀ i : Fin (N + 1), 0 < st.wCurr (st.active.get (i.cast hlen.symm)))
    {n₀ : Fin (N + 1) → ℝ} (hn₀_ne : n₀ ≠ 0)
    (hn₀_ker : (V.submatrix (st.active.get ∘ Fin.cast hlen.symm) id)ᵀ *ᵥ n₀ = 0)
    {m₀ : Fin (N + 1)} (hm₀_ne : n₀ m₀ ≠ 0)
    (hlt : ∀ j : Fin (N + 1), j ≠ m₀ → n₀ j ≠ 0 →
      st.wCurr (st.active.get (m₀.cast hlen.symm)) / |n₀ m₀| <
        st.wCurr (st.active.get (j.cast hlen.symm)) / |n₀ j|) :
    let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
    let wNew := st.wCurr - (st.wCurr (idx m₀) / n₀ m₀) • zeroExtendSubvec idx n₀
    let next := scspStep V minNormSigSelect st
    next.wCurr = wNew ∧
      st.active.filter (fun m ↦ wNew m ≠ 0) = st.active.eraseIdx (m₀ : ℕ) ∧
      next.active = st.active.eraseIdx (m₀ : ℕ) ++ st.stream.take (min 1 st.stream.length) ∧
      next.stream = st.stream.drop (min 1 st.stream.length) ∧
      next.wCurr (idx m₀) = 0 ∧
      (∀ j : Fin (N + 1), j ≠ m₀ → 0 < next.wCurr (idx j)) :=
  scspStep_eq_of_unique_of_nonneg V hnodup hlen hrank hn₀_ne hn₀_ker hm₀_ne
    (fun i ↦ (hw i).le) (fun j _ ↦ hw j) hlt

/-- Exact `M - N` step count and iteration trace for `scspAlgorithm` (`k = 1`,
`minNormSigSelect`) under step-wise rank-`N` active submatrices and unique minimizers
(`appendix.tex:1-13`). -/
theorem scspAlgorithm_exact_steps_of_unique {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (hunique : ∀ j : ℕ, j < M - N →
      let st := scspStateAt V minNormSigSelect 1 perm w j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        (V.submatrix idx id).rank = N ∧
          ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
            (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
            ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
              st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i|) :
    scspAlgorithmSteps V minNormSigSelect (le_refl 1) perm w = M - N ∧
      scspAlgorithm V minNormSigSelect (le_refl 1) perm w =
        (let st := scspStateAt V minNormSigSelect 1 perm w (M - N)
        (st.active.toFinset, fun m ↦ if m ∈ st.active then st.wCurr m else 0)) ∧
      (∀ j : ℕ, j < M - N →
        (scspStateAt V minNormSigSelect 1 perm w j).active.length = N + 1 ∧
        (scspStateAt V minNormSigSelect 1 perm w j).stream = (List.ofFn perm).drop (N + 1 + j)) ∧
      (scspStateAt V minNormSigSelect 1 perm w (M - N)).stream = [] ∧
      (scspStateAt V minNormSigSelect 1 perm w (M - N)).active.length = min N M := by
  have htrace : ∀ j : ℕ, j ≤ M - N →
      (j < M - N →
        (scspStateAt V minNormSigSelect 1 perm w j).active.length = N + 1 ∧
        (scspStateAt V minNormSigSelect 1 perm w j).stream =
          (List.ofFn perm).drop (N + 1 + j)) ∧
      (j = M - N →
        (scspStateAt V minNormSigSelect 1 perm w j).stream = [] ∧
        (scspStateAt V minNormSigSelect 1 perm w j).active.length = min N M) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · have hNM : N + 1 ≤ M := by omega
        simp [scspStateAt_zero, List.length_take, List.length_ofFn, min_eq_left hNM]
      · have hMN : M ≤ N := by omega
        have hmin : min (N + 1) M = M := min_eq_right (Nat.le_trans hMN (Nat.le_succ N))
        simp [scspStateAt_zero, hmin, List.length_ofFn, List.length_take, min_eq_right hMN]
    | succ j ih =>
      have hj_lt : j < M - N := by omega
      obtain ⟨hlen_j, hstr_j⟩ := (ih hj_lt.le).1 hj_lt
      have hinv_j := scspLoop_invariant V minNormSigSelect (le_refl 1) perm hw j
      rcases hinv_j with ⟨hnodup_j, _, _, _, hpos_j, _, _⟩
      obtain ⟨hrank_j, n₀, m₀, hn₀_ne, hn₀_ker, hm₀_ne, hlt_j⟩ := hunique j hj_lt hlen_j
      have hstep_j := scspStep_eq_of_unique V hnodup_j hlen_j hrank_j
        (fun i ↦ hpos_j _ (List.get_mem _ _)) hn₀_ne hn₀_ker hm₀_ne hlt_j
      have hsucc : scspStateAt V minNormSigSelect 1 perm w (j + 1) =
          scspStep V minNormSigSelect (scspStateAt V minNormSigSelect 1 perm w j) :=
        scspStateAt_succ_of_step _ _ _ _ _ (Or.inr (by omega))
      have herase_len :
          ((scspStateAt V minNormSigSelect 1 perm w j).active.eraseIdx (m₀ : ℕ)).length = N := by
        rw [List.length_eraseIdx, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), hlen_j]
        omega
      refine ⟨fun hlt_s ↦ ?_, fun heq_s ↦ ?_⟩
      · have hdrop_len : 1 ≤ ((List.ofFn perm).drop (N + 1 + j)).length := by
          rw [List.length_drop, List.length_ofFn]; omega
        rw [hsucc, hstep_j.2.2.1, hstep_j.2.2.2.1, hstr_j, List.drop_drop]
        refine ⟨?_, by congr 1; omega⟩
        rw [List.length_append, herase_len, List.length_take]
        omega
      · have hdrop_nil : (List.ofFn perm).drop (N + 1 + j) = [] := by
          rw [List.drop_eq_nil_iff, List.length_ofFn]; omega
        rw [hsucc, hstep_j.2.2.1, hstep_j.2.2.2.1, hstr_j, hdrop_nil]
        refine ⟨rfl, ?_⟩
        rw [List.length_append, herase_len, List.length_take, List.length_nil, min_zero,
          add_zero, min_eq_left (by omega)]
  obtain ⟨_, hdone⟩ := htrace (M - N) le_rfl
  obtain ⟨hstr_done, hlen_done⟩ := hdone rfl
  have hsteps_eq : scspAlgorithmSteps V minNormSigSelect (le_refl 1) perm w = M - N := by
    refine scspAlgorithmSteps_eq_of_done V minNormSigSelect (le_refl 1) perm hw ?_ hstr_done
      (hlen_done ▸ min_le_left N M)
    intro t ht
    exact Or.inr (by rw [(htrace t ht.le).1 ht |>.1]; exact Nat.lt_succ_self N)
  obtain ⟨halg_eq, _⟩ := scspAlgorithm_eq_scspStateAt V minNormSigSelect (le_refl 1) perm hw
  rw [hsteps_eq] at halg_eq
  exact ⟨hsteps_eq, halg_eq, fun j hj ↦ (htrace j hj.le).1 hj, hstr_done, hlen_done⟩

/-- Chebyshev specialization of `scspAlgorithm_exact_steps_of_unique` (`contents.tex:356-364`,
`appendix.tex:1-13`). -/
theorem scspAlgorithm_exact_steps_of_chebyshev {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ}
    (hV : IsChebyshevSystem V) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (hunique : ∀ j : ℕ, j < M - N →
      let st := scspStateAt V minNormSigSelect 1 perm w j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i|) :
    scspAlgorithmSteps V minNormSigSelect (le_refl 1) perm w = M - N ∧
      scspAlgorithm V minNormSigSelect (le_refl 1) perm w =
        (let st := scspStateAt V minNormSigSelect 1 perm w (M - N)
        (st.active.toFinset, fun m ↦ if m ∈ st.active then st.wCurr m else 0)) := by
  have h := scspAlgorithm_exact_steps_of_unique V perm hw (fun j hj hlen ↦ by
    have hnodup := (scspLoop_invariant V minNormSigSelect (le_refl 1) perm hw j).1
    have hidx : Function.Injective
        ((scspStateAt V minNormSigSelect 1 perm w j).active.get ∘ Fin.cast hlen.symm) :=
      (List.nodup_iff_injective_get.mp hnodup).comp (Fin.cast_injective _)
    exact ⟨(hV.rank_submatrix_eq hidx (Nat.le_succ N)).1, hunique j hj hlen⟩)
  exact ⟨h.1, h.2.1⟩

section V3LoopGuardEquivalence

/-- Under `SCSPInvariant` with $k \geq 1$, the termination guard
`!st.stream.isEmpty ∨ N < st.active.length` is equivalent to the v3 `\While{$|S| > N$}` loop
guard (`contents.tex:209`). -/
theorem scspLoopCond_iff_active_length_gt {M N k : ℕ} {V : Matrix (Fin M) (Fin N) ℝ}
    {w : Fin M → ℝ} {st : SCSPState M} (hk : 1 ≤ k) (hinv : SCSPInvariant V k w st) :
    (!st.stream.isEmpty ∨ N < st.active.length) ↔ N < st.active.length := by
  refine ⟨fun h ↦ h.elim (fun hne ↦ ?_) id, Or.inr⟩
  rw [hinv.2.2.1 hne]
  omega

/-- Pure cardinality-guard iterate for v3 `alg:scsp` (`\While{$|S| > N$}`,
`contents.tex:209`), advancing whenever `N < st.active.length`. -/
noncomputable def scspV3StateAt {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : ℕ → SCSPState M
  | 0 => scspInit N k perm w
  | j + 1 =>
    let st := scspV3StateAt V sigSelect k perm w j
    if N < st.active.length then scspStep V sigSelect st else st

@[simp]
theorem scspV3StateAt_zero {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    scspV3StateAt V sigSelect k perm w 0 = scspInit N k perm w := by
  rfl

/-- One-step recurrence of `scspV3StateAt`. -/
theorem scspV3StateAt_succ {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) (j : ℕ) :
    scspV3StateAt V sigSelect k perm w (j + 1) =
      let st := scspV3StateAt V sigSelect k perm w j
      if N < st.active.length then scspStep V sigSelect st else st := by
  rfl

/-- Step-for-step equivalence between `scspV3StateAt` (guarded solely by `N < |S|`) and
`scspStateAt` for `k ≥ 1` and positive weights (`contents.tex:209`). -/
theorem scspV3StateAt_eq_scspStateAt {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (j : ℕ) :
    scspV3StateAt V sigSelect k perm w j = scspStateAt V sigSelect k perm w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [scspV3StateAt_succ, scspStateAt_succ, ih]
    dsimp only
    have hcond := scspLoopCond_iff_active_length_gt hk
      (scspLoop_invariant V sigSelect hk perm hw j)
    by_cases hN : N < (scspStateAt V sigSelect k perm w j).active.length
    · simp only [hN, or_true, ↓reduceIte]
    · have hstop : ¬(!(scspStateAt V sigSelect k perm w j).stream.isEmpty ∨
          N < (scspStateAt V sigSelect k perm w j).active.length) := mt hcond.mp hN
      rw [ite_eq_right hN, ite_eq_right hstop]

/-- Pure cardinality-guard recursive driver for v3 `alg:scsp` (`\While{$|S| > N$}`,
`contents.tex:209`). -/
noncomputable def scspV3Run {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (st : SCSPState M) : SCSPState M × ℕ :=
  if _ : N < st.active.length then
    let next := scspStep V sigSelect st
    if _ : next.active.length + next.stream.length < st.active.length + st.stream.length then
      let recRes := scspV3Run V sigSelect next
      (recRes.1, recRes.2 + 1)
    else (st, 0)
  else (st, 0)
termination_by st.active.length + st.stream.length

/-- Streaming Carathéodory-Steinitz pruning using strictly the v3 `\While{$|S| > N$}` loop
guard (`contents.tex:209`). -/
noncomputable def scspV3Algorithm {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (_ : 1 ≤ k) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    Finset (Fin M) × (Fin M → ℝ) :=
  let res := (scspV3Run V sigSelect (scspInit N k perm w)).1
  (res.active.toFinset, fun m ↦ if m ∈ res.active then res.wCurr m else 0)

/-- Number of while-loop iterations executed by `scspV3Algorithm` (`contents.tex:209`). -/
noncomputable def scspV3AlgorithmSteps {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (_ : 1 ≤ k) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : ℕ :=
  (scspV3Run V sigSelect (scspInit N k perm w)).2

private lemma scspV3Run_eq_scspRun {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    ∀ (st : SCSPState M), SCSPInvariant V k w st →
      scspV3Run V sigSelect st = scspRun V sigSelect st := by
  intro st
  induction hm : st.active.length + st.stream.length
      using Nat.strong_induction_on generalizing st with
  | _ m ih =>
    intro hinv
    rw [scspV3Run.eq_def, scspRun.eq_def]
    have hcond := scspLoopCond_iff_active_length_gt hk hinv
    by_cases hN : N < st.active.length
    · have hstep : !st.stream.isEmpty ∨ N < st.active.length := hcond.mpr hN
      obtain ⟨hinv', hdec'⟩ := scspStep_invariant V sigSelect hk hw hinv hstep
      have hlt : (scspStep V sigSelect st).active.length +
          (scspStep V sigSelect st).stream.length < m := hm ▸ hdec'
      have hrec := ih _ hlt (scspStep V sigSelect st) rfl hinv'
      simp only [hN, or_true, ↓reduceDIte, hdec', hrec]
    · have hstop : ¬(!st.stream.isEmpty ∨ N < st.active.length) := mt hcond.mp hN
      rw [dite_eq_right hN, dite_eq_right hstop]

/-- Exact equivalence between `scspV3Algorithm` and `scspAlgorithm` (`contents.tex:209`). -/
theorem scspV3Algorithm_eq_scspAlgorithm {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    scspV3Algorithm V sigSelect hk perm w = scspAlgorithm V sigSelect hk perm w := by
  have hrun := scspV3Run_eq_scspRun V sigSelect hk hw _ (scspInit_invariant V k perm hw)
  simp only [scspV3Algorithm, scspAlgorithm, hrun]

/-- Exact iteration-count equivalence between `scspV3AlgorithmSteps` and
`scspAlgorithmSteps` (`contents.tex:209`). -/
theorem scspV3AlgorithmSteps_eq_scspAlgorithmSteps {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    scspV3AlgorithmSteps V sigSelect hk perm w = scspAlgorithmSteps V sigSelect hk perm w :=
  congrArg Prod.snd (scspV3Run_eq_scspRun V sigSelect hk hw _ (scspInit_invariant V k perm hw))

/-- Terminal-state connection between `scspV3Algorithm` and `scspV3StateAt` (`contents.tex:209`). -/
theorem scspV3Algorithm_eq_scspStateAt {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    let T := scspV3AlgorithmSteps V sigSelect hk perm w
    let st := scspV3StateAt V sigSelect k perm w T
    scspV3Algorithm V sigSelect hk perm w =
      (st.active.toFinset, fun m ↦ if m ∈ st.active then st.wCurr m else 0) ∧
      (∀ t < T, N < (scspV3StateAt V sigSelect k perm w t).active.length) ∧
      st.stream = [] ∧ st.active.length ≤ N := by
  have halg := scspV3Algorithm_eq_scspAlgorithm V sigSelect hk perm hw
  have hsteps := scspV3AlgorithmSteps_eq_scspAlgorithmSteps V sigSelect hk perm hw
  obtain ⟨h1, h2, h3, h4⟩ := scspAlgorithm_eq_scspStateAt V sigSelect hk perm hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [halg, hsteps, scspV3StateAt_eq_scspStateAt V sigSelect hk perm hw] using h1
  · intro t ht
    rw [hsteps] at ht
    rw [scspV3StateAt_eq_scspStateAt V sigSelect hk perm hw t]
    exact (scspLoopCond_iff_active_length_gt hk
      (scspLoop_invariant V sigSelect hk perm hw t)).mp (h2 t ht)
  · simpa [hsteps, scspV3StateAt_eq_scspStateAt V sigSelect hk perm hw] using h3
  · simpa [hsteps, scspV3StateAt_eq_scspStateAt V sigSelect hk perm hw] using h4

/-- Correctness and $M - N$ iteration bound of `scspV3Algorithm` (`contents.tex:209`). -/
theorem scspV3Algorithm_spec {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    let res := scspV3Algorithm V sigSelect hk perm w
    res.1.card ≤ N ∧ (∀ s ∈ res.1, 0 < res.2 s) ∧ (∀ s ∉ res.1, res.2 s = 0) ∧
      Vᵀ *ᵥ res.2 = Vᵀ *ᵥ w ∧ scspV3AlgorithmSteps V sigSelect hk perm w ≤ M - N := by
  rw [scspV3Algorithm_eq_scspAlgorithm V sigSelect hk perm hw,
    scspV3AlgorithmSteps_eq_scspAlgorithmSteps V sigSelect hk perm hw]
  exact scspAlgorithm_spec V sigSelect hk perm hw

end V3LoopGuardEquivalence

end StreamingCSP

end Papers.arxiv_2510_14916

