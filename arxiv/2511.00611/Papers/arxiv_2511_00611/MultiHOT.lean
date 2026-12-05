module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia, "From
   Generality to Specificity: Prior-Driven Optimal Sparse Transformation in Compressed Sensing",
   arXiv:2511.00611, https://arxiv.org/abs/2511.00611. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00611.SingleHOT

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Multi-Reference Householder Optimal Transformation (Construction, Theorem 5, Remark 9, Theorem 6)

Formalizes the sequential multi-reference Householder construction, `(POST1)` feasibility and rank
bounds (Theorem 5, `scifile.tex:578-628`, together with `counterexample_theorem5_global_optimality`
documenting Erratum 1), mutually orthogonal references (Remark 9, `scifile.tex:630-632`), and
multi-reference generalization bounds (Theorem 6, `scifile.tex:644-730`) from `arXiv:2511.00611`
under standard Lean axioms.

## Formalization Notes

- Theorem 5 (`scifile.tex:579`) asserts that `multiHotMatrix` is a global optimal solution of
  `(POST1)`. `counterexample_theorem5_global_optimality` refutes this (`N = 3, K = 2`, `Dprior = I`
  is feasible of rank `0` while every sequential construction has positive rank discrepancy).
-/

namespace Papers.arxiv_2511_00611

open scoped Matrix ComplexOrder
open Matrix

public section

variable {𝕜 : Type*} [RCLike 𝕜] {N K : ℕ}

/-! ### Private Euclidean and support helpers -/

private lemma toEuclideanLin_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin n) (Fin p) 𝕜) (x : EuclideanSpace 𝕜 (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one (x : EuclideanSpace 𝕜 (Fin N)) :
    (1 : Matrix (Fin N) (Fin N) 𝕜).toEuclideanLin x = x := by
  ext i; simp

private lemma inner_stdBasis_left (j : Fin N) (x : EuclideanSpace 𝕜 (Fin N)) :
    @inner 𝕜 _ _ (stdBasis j) x = x.ofLp j := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp [RCLike.inner_apply]
  · intro i _ hij; simp [RCLike.inner_apply, hij]
  · simp

private lemma inner_stdBasis_right (x : EuclideanSpace 𝕜 (Fin N)) (j : Fin N) :
    @inner 𝕜 _ _ x (stdBasis j) = star (x.ofLp j) := by
  rw [← inner_conj_symm, inner_stdBasis_left, RCLike.star_def]

private lemma vecSupp_smul_subset (c : 𝕜) (a : EuclideanSpace 𝕜 (Fin N)) :
    vecSupp (c • a) ⊆ vecSupp a := fun i hi ↦ by
  rw [mem_vecSupp] at hi ⊢; exact fun h0 ↦ hi (by simp [h0])

private lemma vecSupp_stdBasis_subset (j : Fin N) : vecSupp (stdBasis (𝕜 := 𝕜) j) ⊆ {j} :=
  fun i hi ↦ by
    rw [mem_vecSupp, stdBasis_apply] at hi; rw [Finset.mem_singleton]
    by_contra hij; simp [hij] at hi

private lemma prevIndexSet_mono {js : Fin K → Fin N} {a b : ℕ} (hab : a ≤ b) :
    prevIndexSet js a ⊆ prevIndexSet js b := fun _ hx ↦ by
  rcases mem_prevIndexSet.mp hx with ⟨m, hm, rfl⟩
  exact mem_prevIndexSet.mpr ⟨m, lt_of_lt_of_le hm hab, rfl⟩

private lemma norm_sq_frobenius_eq_re_trace (A : Matrix (Fin N) (Fin N) 𝕜) :
    (@Norm.norm _ (Matrix.frobeniusNormedAddCommGroup.toNorm) A) ^ 2 =
      RCLike.re (Aᴴ * A).trace := by
  rw [← frobenius_norm_sq_eq_trace_conjTranspose_mul, RCLike.ofReal_re]

private lemma frobenius_norm_nonneg (A : Matrix (Fin N) (Fin N) 𝕜) :
    0 ≤ @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup.toNorm) A := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin N) (n := Fin N) (α := 𝕜)
  exact norm_nonneg A

/-! ### 1. Sequential Multi-HOT Construction and Invariants -/

/-- Each sequential Householder factor `multiHotFactor Dprior rs js alphas k` is unitary. -/
theorem multiHotFactor_mem_unitaryGroup (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    (k : Fin K) : multiHotFactor Dprior rs js alphas k ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
  rw [multiHotFactor_def]; exact Matrix.householder_mem_unitaryGroup _

/-- Each sequential Householder factor `multiHotFactor Dprior rs js alphas k` is Hermitian. -/
theorem isHermitian_multiHotFactor (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    (k : Fin K) : (multiHotFactor Dprior rs js alphas k).IsHermitian := by
  rw [multiHotFactor_def]; exact Matrix.isHermitian_householder _

/-- Every cumulative sequential state `multiHotState Dprior rs js alphas n` is unitary. -/
theorem multiHotState_mem_unitaryGroup (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    (n : ℕ) : multiHotState Dprior rs js alphas n ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
  induction n with
  | zero => rw [multiHotState_zero]; exact Submonoid.one_mem _
  | succ n ih =>
    by_cases hn : n < K
    · rw [multiHotState_succ Dprior rs js alphas ⟨n, hn⟩]
      exact Submonoid.mul_mem _ (multiHotFactor_mem_unitaryGroup Dprior rs js alphas ⟨n, hn⟩) ih
    · rw [multiHotState_succ_of_ge Dprior rs js alphas (Nat.le_of_not_lt hn)]; exact ih

/-- If `Dprior` is unitary, then `multiHotMatrix Dprior rs js alphas` is unitary. -/
theorem multiHotMatrix_mem_unitaryGroup {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (rs : Fin K → EuclideanSpace 𝕜 (Fin N))
    (js : Fin K → Fin N) (alphas : Fin K → 𝕜) :
    multiHotMatrix Dprior rs js alphas ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
  rw [multiHotMatrix_def]
  exact Submonoid.mul_mem _ hD
    (conjTranspose_mem_unitaryGroup (multiHotState_mem_unitaryGroup Dprior rs js alphas K))

private lemma canonicalMultiHotAlphasAux_prefix (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) :
    ∀ n m : ℕ, ∀ hm : m ≤ n, ∀ (i : ℕ) (hi : i < m),
      (canonicalMultiHotAlphasAux Dprior rs js n).1 ⟨i, lt_of_lt_of_le hi hm⟩ =
        (canonicalMultiHotAlphasAux Dprior rs js m).1 ⟨i, hi⟩
  | 0, _, hm, i, hi => by omega
  | n + 1, m, hm, i, hi => by
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · have ih := canonicalMultiHotAlphasAux_prefix Dprior rs js n m (Nat.le_of_lt_succ hlt) i hi
      have hi_lt : i < n := lt_of_lt_of_le hi (Nat.le_of_lt_succ hlt)
      by_cases hn : n < K
      · rw [canonicalMultiHotAlphasAux_succ_of_lt Dprior rs js hn]; simpa [Fin.snoc, hi_lt] using ih
      · rw [canonicalMultiHotAlphasAux_succ_of_ge Dprior rs js (Nat.le_of_not_lt hn)]
        simpa [Fin.snoc, hi_lt] using ih

private lemma canonicalMultiHotAlphasAux_snd_eq (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) :
    ∀ n : ℕ, n ≤ K →
      (canonicalMultiHotAlphasAux Dprior rs js n).2 =
        multiHotState Dprior rs js (canonicalMultiHotAlphas Dprior rs js) n
  | 0, _ => by rw [canonicalMultiHotAlphasAux_zero, multiHotState_zero]
  | n + 1, hnK => by
    have hn : n < K := Nat.lt_of_succ_le hnK
    have ih := canonicalMultiHotAlphasAux_snd_eq Dprior rs js n hn.le
    have hα : (canonicalMultiHotAlphasAux Dprior rs js (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩ =
        canonicalMultiHotAlphas Dprior rs js ⟨n, hn⟩ := by
      rw [canonicalMultiHotAlphas_def]
      exact (canonicalMultiHotAlphasAux_prefix Dprior rs js K (n + 1) hnK n
        (Nat.lt_succ_self n)).symm
    have hα_val : Matrix.householderPhase
          (((multiHotState Dprior rs js (canonicalMultiHotAlphas Dprior rs js) n).toEuclideanLin
            (Dpriorᴴ.toEuclideanLin (rs ⟨n, hn⟩))).ofLp (js ⟨n, hn⟩)) *
        (‖restrictVec (remIndexSet js n)
          ((multiHotState Dprior rs js (canonicalMultiHotAlphas Dprior rs js) n).toEuclideanLin
            (Dpriorᴴ.toEuclideanLin (rs ⟨n, hn⟩)))‖ : 𝕜) =
        canonicalMultiHotAlphas Dprior rs js ⟨n, hn⟩ := by
      have hsucc := congrArg Prod.fst (canonicalMultiHotAlphasAux_succ_of_lt Dprior rs js hn)
      dsimp only at hsucc
      have h1 := congrFun hsucc ⟨n, Nat.lt_succ_self n⟩
      simpa [ih, Fin.snoc] using h1.symm.trans hα
    have hsnd := congrArg Prod.snd (canonicalMultiHotAlphasAux_succ_of_lt Dprior rs js hn)
    dsimp only at hsnd
    rw [hsnd, ih, hα_val, multiHotState_succ Dprior rs js _ ⟨n, hn⟩, multiHotFactor_def,
      multiHotVec_def]

/-- Evaluation formula for `canonicalMultiHotAlphas Dprior rs js k` at each step `k`. -/
theorem canonicalMultiHotAlphas_apply (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (k : Fin K) :
    let z := (multiHotState Dprior rs js (canonicalMultiHotAlphas Dprior rs js) k.1).toEuclideanLin
      (Dpriorᴴ.toEuclideanLin (rs k))
    canonicalMultiHotAlphas Dprior rs js k =
      Matrix.householderPhase (z.ofLp (js k)) * (‖restrictVec (remIndexSet js k.1) z‖ : 𝕜) := by
  have hpre :=
    canonicalMultiHotAlphasAux_prefix Dprior rs js K (k.1 + 1) k.2 k.1 (Nat.lt_succ_self k.1)
  have hsucc := congrArg Prod.fst (canonicalMultiHotAlphasAux_succ_of_lt Dprior rs js k.2)
  dsimp only at hsucc
  have h1 := congrFun hsucc ⟨k.1, Nat.lt_succ_self k.1⟩
  rw [canonicalMultiHotAlphas_def]
  rw [show k = ⟨k.1, lt_of_lt_of_le (Nat.lt_succ_self k.1) k.2⟩ from rfl, hpre, h1]
  simp [canonicalMultiHotAlphasAux_snd_eq Dprior rs js k.1 k.2.le, Fin.snoc,
    canonicalMultiHotAlphas_def]

/-- The canonical sequential phase choice `canonicalMultiHotAlphas` satisfies
`ValidMultiHotAlphas`. -/
theorem validMultiHotAlphas_canonical (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) :
    ValidMultiHotAlphas Dprior rs js (canonicalMultiHotAlphas Dprior rs js) := by
  rw [validMultiHotAlphas_iff]
  intro k; dsimp only
  set z := (multiHotState Dprior rs js (canonicalMultiHotAlphas Dprior rs js) k.1).toEuclideanLin
    (Dpriorᴴ.toEuclideanLin (rs k))
  rw [canonicalMultiHotAlphas_apply Dprior rs js k]; constructor
  · rw [norm_mul, Matrix.norm_householderPhase, one_mul, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  · have hmul : Matrix.householderPhase (z.ofLp (js k)) *
        (‖restrictVec (remIndexSet js k.1) z‖ : 𝕜) * star (z.ofLp (js k)) =
        ((‖z.ofLp (js k)‖ * ‖restrictVec (remIndexSet js k.1) z‖ : ℝ) : 𝕜) := by
      rw [mul_assoc, mul_comm (‖restrictVec (remIndexSet js k.1) z‖ : 𝕜), ← mul_assoc,
        mul_comm _ (star (z.ofLp (js k))), Matrix.star_mul_householderPhase]; push_cast; rfl
    rw [hmul, RCLike.ofReal_im]

/-- Every factor `multiHotFactor ... k` fixes any vector supported inside `prevIndexSet js k.1`.
-/
theorem multiHotFactor_preserves_of_vecSupp_subset (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    (k : Fin K) {v : EuclideanSpace 𝕜 (Fin N)} (hv : vecSupp v ⊆ prevIndexSet js k.1) :
    (multiHotFactor Dprior rs js alphas k).toEuclideanLin v = v := by
  rw [multiHotFactor_def]
  refine Matrix.householder_toEuclideanLin_of_inner_eq_zero (𝕜 := 𝕜) ?_
  have hsub : vecSupp (multiHotVec Dprior rs js alphas k) ⊆ (prevIndexSet js k.1)ᶜ := by
    rw [multiHotVec_def]
    intro i hi
    have hi' := vecSupp_restrictVec_subset (remIndexSet js k.1) _ hi
    exact Finset.mem_compl.mpr fun hp ↦ (mem_remIndexSet.mp hi')
      (mem_prevIndexSet.mp hp).choose (mem_prevIndexSet.mp hp).choose_spec.1
      (mem_prevIndexSet.mp hp).choose_spec.2
  rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ prevIndexSet js k.1
  · have hni : i ∉ vecSupp (multiHotVec Dprior rs js alphas k) :=
      fun h ↦ Finset.mem_compl.mp (hsub h) hi
    rw [mem_vecSupp, not_not] at hni; simp [RCLike.inner_apply, hni]
  · have hni : i ∉ vecSupp v := fun h ↦ hi (hv h)
    rw [mem_vecSupp, not_not] at hni; simp [RCLike.inner_apply, hni]

/-- For `m.1 < k.1`, `multiHotFactor Dprior rs js alphas k` fixes `stdBasis (js m)`. -/
theorem multiHotFactor_preserves_prev (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    {k m : Fin K} (hmk : m.1 < k.1) :
    (multiHotFactor Dprior rs js alphas k).toEuclideanLin (stdBasis (js m)) = stdBasis (js m) :=
  multiHotFactor_preserves_of_vecSupp_subset Dprior rs js alphas k
    ((vecSupp_stdBasis_subset (𝕜 := 𝕜) (js m)).trans fun _ hx ↦ by
      rw [Finset.mem_singleton] at hx; subst hx; exact mem_prevIndexSet.mpr ⟨m, hmk, rfl⟩)

private lemma householder_step_rem (zRem : EuclideanSpace 𝕜 (Fin N)) (k0 : Fin N) (α : 𝕜)
    (hα_norm : ‖α‖ = ‖zRem‖) (hα_im : RCLike.im (α * star (zRem.ofLp k0)) = 0) :
    (Matrix.householder (zRem - α • stdBasis k0)).toEuclideanLin zRem = α • stdBasis k0 := by
  set e : EuclideanSpace 𝕜 (Fin N) := stdBasis k0
  set u := zRem - α • e; set m := zRem + α • e
  have h_conj : @inner 𝕜 _ _ zRem (α • e) = @inner 𝕜 _ _ (α • e) zRem := by
    rw [inner_smul_right, inner_smul_left, inner_stdBasis_right, inner_stdBasis_left,
      ← RCLike.star_def]
    have h1 : star α * zRem.ofLp k0 = star (α * star (zRem.ofLp k0)) := by
      rw [star_mul, star_star, mul_comm]
    apply RCLike.ext
    · rw [h1, RCLike.star_def, RCLike.conj_re]
    · rw [hα_im, h1, RCLike.star_def, RCLike.conj_im, ← RCLike.star_def, hα_im, neg_zero]
  have he : ‖e‖ = 1 := norm_stdBasis k0
  have h_orth : @inner 𝕜 _ _ u m = 0 := by
    simp only [u, m, inner_sub_left, inner_add_right, inner_self_eq_norm_sq_to_K, norm_smul, he,
      mul_one, hα_norm, h_conj]; ring
  have h_step : (2 : 𝕜) • ((Matrix.householder u).toEuclideanLin zRem) = (2 : 𝕜) • (α • e) := by
    calc (2 : 𝕜) • ((Matrix.householder u).toEuclideanLin zRem)
        = (Matrix.householder u).toEuclideanLin (m + u) := by
          rw [← map_smul]; congr 1; simp only [m, u]; module
      _ = m - u := by
          rw [map_add, Matrix.householder_toEuclideanLin_of_inner_eq_zero h_orth,
            Matrix.householder_toEuclideanLin_self, sub_eq_add_neg]
      _ = (2 : 𝕜) • (α • e) := by simp only [m, u]; module
  exact smul_right_injective (EuclideanSpace 𝕜 (Fin N)) (two_ne_zero : (2 : 𝕜) ≠ 0) h_step

/-- Action of `multiHotState` step `k + 1` on `Dpriorᴴ r_k`: decomposes into the unchanged
prefix on `prevIndexSet js k` plus `alphas k • stdBasis (js k)`. -/
theorem multiHotState_step_target {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} {js : Fin K → Fin N} {alphas : Fin K → 𝕜}
    (hjs : Function.Injective js) (hα : ValidMultiHotAlphas Dprior rs js alphas) (k : Fin K) :
    (multiHotState Dprior rs js alphas (k.1 + 1)).toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs k)) =
      restrictVec (prevIndexSet js k.1)
        ((multiHotState Dprior rs js alphas k.1).toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs k))) +
        alphas k • stdBasis (js k) := by
  rw [validMultiHotAlphas_iff] at hα
  set z := (multiHotState Dprior rs js alphas k.1).toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs k))
  set zPrev := restrictVec (prevIndexSet js k.1) z
  set zRem := restrictVec (remIndexSet js k.1) z
  have hk_mem : js k ∈ remIndexSet js k.1 := by
    rw [mem_remIndexSet]; exact fun m hm hEq ↦ Nat.ne_of_lt hm (congrArg Fin.val (hjs hEq))
  have hu_eq : multiHotVec Dprior rs js alphas k = zRem - alphas k • stdBasis (js k) := by
    rw [multiHotVec_def]
    ext i; by_cases hi : i ∈ remIndexSet js k.1 <;> by_cases hij : i = js k
    · subst hij; simp [zRem, hi, z]
    · simp [zRem, hi, hij, z]
    · exact absurd (hij ▸ hk_mem) hi
    · simp [zRem, hi, hij]
  have hF_prev : (multiHotFactor Dprior rs js alphas k).toEuclideanLin zPrev = zPrev :=
    multiHotFactor_preserves_of_vecSupp_subset Dprior rs js alphas k
      (vecSupp_restrictVec_subset _ z)
  have hzRem_at : zRem.ofLp (js k) = z.ofLp (js k) := by simp [zRem, hk_mem]
  have hF_rem :
      (multiHotFactor Dprior rs js alphas k).toEuclideanLin zRem = alphas k • stdBasis (js k) := by
    rw [multiHotFactor_def, hu_eq]; refine householder_step_rem zRem (js k) (alphas k) (hα k).1 ?_
    rw [hzRem_at]; exact (hα k).2
  have hz_split : zPrev + zRem = z := by
    ext i; by_cases hi : i ∈ prevIndexSet js k.1
    · have hni : i ∉ remIndexSet js k.1 := by
        rw [mem_remIndexSet]; push Not; exact mem_prevIndexSet.mp hi
      simp [zPrev, zRem, hi, hni]
    · have hri : i ∈ remIndexSet js k.1 := by
        rw [mem_remIndexSet]; exact fun m hm hEq ↦ hi (mem_prevIndexSet.mpr ⟨m, hm, hEq⟩)
      simp [zPrev, zRem, hi, hri]
  rw [multiHotState_succ Dprior rs js alphas k, toEuclideanLin_mul]
  calc (multiHotFactor Dprior rs js alphas k).toEuclideanLin z
      = (multiHotFactor Dprior rs js alphas k).toEuclideanLin (zPrev + zRem) := by rw [hz_split]
    _ = zPrev + alphas k • stdBasis (js k) := by rw [map_add, hF_prev, hF_rem]

/-- At step `m > k.1`, `Q_m Dpriorᴴ r_k` is supported inside `prevIndexSet js (k.1 + 1)`. -/
theorem multiHotState_vecSupp_subset {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} {js : Fin K → Fin N} {alphas : Fin K → 𝕜}
    (hjs : Function.Injective js) (hα : ValidMultiHotAlphas Dprior rs js alphas) (k : Fin K) :
    ∀ m : ℕ, k.1 < m →
      vecSupp ((multiHotState Dprior rs js alphas m).toEuclideanLin
        (Dpriorᴴ.toEuclideanLin (rs k))) ⊆ prevIndexSet js (k.1 + 1)
  | 0, hm => by omega
  | m + 1, hm => by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with hEq | hlt
    · rw [← hEq, multiHotState_step_target hjs hα k]
      intro i hi; rw [mem_vecSupp] at hi
      by_cases hi1 : i ∈ prevIndexSet js k.1
      · exact prevIndexSet_mono (Nat.le_succ k.1) hi1
      · have hij : i = js k := by by_contra hne; apply hi; simp [hi1, hne]
        subst hij; exact mem_prevIndexSet.mpr ⟨k, Nat.lt_succ_self k.1, rfl⟩
    · have ih := multiHotState_vecSupp_subset hjs hα k m hlt
      by_cases hmK : m < K
      · rw [multiHotState_succ Dprior rs js alphas ⟨m, hmK⟩, toEuclideanLin_mul,
          multiHotFactor_preserves_of_vecSupp_subset Dprior rs js alphas ⟨m, hmK⟩
            (ih.trans (prevIndexSet_mono hlt))]; exact ih
      · rw [multiHotState_succ_of_ge Dprior rs js alphas (Nat.le_of_not_lt hmK)]; exact ih

/-- At the final step `K`, `(multiHotMatrix Dprior rs js alphas)ᴴ (rs i)` is supported inside
`prevIndexSet js (i.1 + 1)`. -/
theorem multiHotMatrix_vecSupp_subset {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} {js : Fin K → Fin N} {alphas : Fin K → 𝕜}
    (hjs : Function.Injective js) (hα : ValidMultiHotAlphas Dprior rs js alphas) (i : Fin K) :
    vecSupp ((multiHotMatrix Dprior rs js alphas)ᴴ.toEuclideanLin (rs i)) ⊆
      prevIndexSet js (i.1 + 1) := by
  rw [multiHotMatrix_def, conjTranspose_mul, conjTranspose_conjTranspose, toEuclideanLin_mul]
  exact multiHotState_vecSupp_subset hjs hα i K i.2

/-- At the final step `K`, `(multiHotMatrix Dprior rs js alphas)ᴴ (rs i)` has `l0Norm ≤ i.1 + 1`.
-/
theorem multiHotMatrix_l0Norm_le {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} {js : Fin K → Fin N} {alphas : Fin K → 𝕜}
    (hjs : Function.Injective js) (hα : ValidMultiHotAlphas Dprior rs js alphas) (i : Fin K) :
    l0Norm ((multiHotMatrix Dprior rs js alphas)ᴴ.toEuclideanLin (rs i)) ≤ i.1 + 1 := by
  rw [l0Norm_eq_card_vecSupp]
  exact (Finset.card_le_card (multiHotMatrix_vecSupp_subset hjs hα i)).trans
    (prevIndexSet_card_le js (i.1 + 1))

private lemma rank_multiHotState_sub_le (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜) :
    ∀ n : ℕ, (Dprior * (multiHotState Dprior rs js alphas n)ᴴ - Dprior).rank ≤ n
  | 0 => by rw [multiHotState_zero, conjTranspose_one, Matrix.mul_one, sub_self, Matrix.rank_zero]
  | n + 1 => by
    have ih := rank_multiHotState_sub_le Dprior rs js alphas n
    by_cases hn : n < K
    · rw [multiHotState_succ Dprior rs js alphas ⟨n, hn⟩, conjTranspose_mul,
        (isHermitian_multiHotFactor Dprior rs js alphas ⟨n, hn⟩).eq, multiHotFactor_def]
      set Q := multiHotState Dprior rs js alphas n
      set u := multiHotVec Dprior rs js alphas ⟨n, hn⟩
      by_cases hu : u = 0
      · rw [hu, Matrix.householder_zero, Matrix.mul_one]; exact ih.trans (Nat.le_succ n)
      · rw [Matrix.householder_of_ne_zero hu, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub,
          sub_right_comm, ← Matrix.mul_assoc, sub_eq_add_neg]
        have hvec : -(Dprior * Qᴴ * ((2 / ‖u‖ ^ 2 : ℝ) • Matrix.vecMulVec u.ofLp (star u.ofLp))) =
            Matrix.vecMulVec (-(((2 / ‖u‖ ^ 2 : ℝ) : 𝕜) • ((Dprior * Qᴴ) *ᵥ u.ofLp)))
              (star u.ofLp) := by
          ext i j
          simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
            Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, RCLike.real_smul_eq_coe_mul,
            smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc, neg_mul]
          rw [Finset.sum_comm]; exact congrArg Neg.neg
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
        rw [hvec]
        exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add ih (Matrix.rank_vecMulVec_le _ _))
    · rw [multiHotState_succ_of_ge Dprior rs js alphas (Nat.le_of_not_lt hn)]
      exact ih.trans (Nat.le_succ n)

/-- The sequential multi-HOT transform is at most a rank-`K` modification of `Dprior`. -/
theorem rank_multiHotMatrix_sub_le (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜) :
    (multiHotMatrix Dprior rs js alphas - Dprior).rank ≤ K := by
  rw [multiHotMatrix_def]; exact rank_multiHotState_sub_le Dprior rs js alphas K

/-! ### 2. Theorem 5, Erratum 1, and Remark 9 -/

/-- Explicit sequential multi-HOT construction: `multiHotMatrix` is feasible for `MultiPostFeasible`
and has rank distance at most `K` from `Dprior`. -/
theorem theorem_multiHot_feasible_and_rank_le {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) {js : Fin K → Fin N} {alphas : Fin K → 𝕜}
    (hjs : Function.Injective js) (hα : ValidMultiHotAlphas Dprior rs js alphas) :
    MultiPostFeasible rs (multiHotMatrix Dprior rs js alphas) ∧
      (multiHotMatrix Dprior rs js alphas - Dprior).rank ≤ K :=
  ⟨(multiPostFeasible_iff).mpr
      ⟨fun i ↦ multiHotMatrix_l0Norm_le hjs hα i, multiHotMatrix_mem_unitaryGroup hD rs js alphas⟩,
    rank_multiHotMatrix_sub_le Dprior rs js alphas⟩

/-- Existence of a `MultiPostFeasible` unitary matrix within rank `K` of `Dprior` when `K ≤ N`. -/
theorem theorem_multiPost_opt_rank_le {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (hKN : K ≤ N)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) :
    ∃ Dpost : Matrix (Fin N) (Fin N) 𝕜, MultiPostFeasible rs Dpost ∧ (Dpost - Dprior).rank ≤ K :=
  let js : Fin K → Fin N := Fin.castLE hKN
  ⟨multiHotMatrix Dprior rs js (canonicalMultiHotAlphas Dprior rs js),
    theorem_multiHot_feasible_and_rank_le hD rs (Fin.castLE_injective hKN)
      (validMultiHotAlphas_canonical Dprior rs js)⟩

/-- Any global rank-minimizing solution `Dstar` of `MultiPostFeasible` has rank distance at most
`K` from `Dprior` when `K ≤ N`. -/
theorem theorem_multiPost_global_opt_rank_le {Dprior Dstar : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (hKN : K ≤ N)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N))
    (hOpt : ∀ D : Matrix (Fin N) (Fin N) 𝕜,
      MultiPostFeasible rs D → (Dstar - Dprior).rank ≤ (D - Dprior).rank) :
    (Dstar - Dprior).rank ≤ K := by
  obtain ⟨Dpost, hFeas, hRank⟩ := theorem_multiPost_opt_rank_le hD hKN rs
  exact (hOpt Dpost hFeas).trans hRank

/-- Counterexample refuting the global-optimality claim for `multiHotMatrix`: `Dprior = 1` is
`MultiPostFeasible` with rank `0`, yet every sequential HOT matrix has positive rank discrepancy. -/
theorem counterexample_theorem5_global_optimality :
    let Dprior : Matrix (Fin 3) (Fin 3) ℂ := 1
    let rs : Fin 2 → EuclideanSpace ℂ (Fin 3) := ![stdBasis 0, stdBasis 1 + stdBasis 2]
    Dprior ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ LinearIndependent ℂ rs ∧
      MultiPostFeasible rs Dprior ∧ (Dprior - Dprior).rank = 0 ∧
      ∀ (js : Fin 2 → Fin 3) (alphas : Fin 2 → ℂ), Function.Injective js →
        ValidMultiHotAlphas Dprior rs js alphas →
        0 < (multiHotMatrix Dprior rs js alphas - Dprior).rank := by
  classical
  let Dprior : Matrix (Fin 3) (Fin 3) ℂ := 1
  let rs : Fin 2 → EuclideanSpace ℂ (Fin 3) := ![stdBasis 0, stdBasis 1 + stdBasis 2]
  refine ⟨Submonoid.one_mem _, ?_, ?_, by simp, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 : (∑ j : Fin 2, c j • rs j).ofLp 0 = 0 := by rw [hc]; rfl
    have h1 : (∑ j : Fin 2, c j • rs j).ofLp 1 = 0 := by rw [hc]; rfl
    simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, rs, Matrix.cons_val_zero, Matrix.cons_val_one, stdBasis_apply] at h0 h1
    norm_num at h0 h1; fin_cases i <;> assumption
  · rw [multiPostFeasible_iff]; refine ⟨fun i ↦ ?_, Submonoid.one_mem _⟩
    rw [conjTranspose_one, toEuclideanLin_one, l0Norm_eq_card_vecSupp]
    fin_cases i
    · exact (Finset.card_le_card (vecSupp_stdBasis_subset (𝕜 := ℂ) (0 : Fin 3))).trans (by simp)
    · have hsub : vecSupp (rs 1) ⊆ {1, 2} := fun j hj ↦ by
        rw [mem_vecSupp] at hj; fin_cases j <;> simp_all [rs, stdBasis_apply]
      exact (Finset.card_le_card hsub).trans (by decide)
  · intro js alphas hjs hα; by_contra hnot
    have hrange0 : LinearMap.range (multiHotMatrix Dprior rs js alphas - Dprior).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hnot))
    have heq : multiHotMatrix Dprior rs js alphas = Dprior := sub_eq_zero.mp (by
      ext i j
      have hin : (multiHotMatrix Dprior rs js alphas - Dprior).mulVec (Pi.single j 1) ∈
          LinearMap.range (multiHotMatrix Dprior rs js alphas - Dprior).mulVecLin := ⟨_, rfl⟩
      rw [hrange0, Submodule.mem_bot] at hin; simpa [Matrix.mulVec_single] using congrFun hin i)
    have hsupp : ∀ i k, (rs i).ofLp k ≠ 0 → k ∈ prevIndexSet js (i.1 + 1) := fun i k hk ↦
      multiHotMatrix_vecSupp_subset hjs hα i (by
        rw [heq, conjTranspose_one, toEuclideanLin_one, mem_vecSupp]; exact hk)
    have hjs0 : js 0 = 0 := by
      rcases mem_prevIndexSet.mp (hsupp 0 0 (by simp [rs])) with ⟨m, hm, hm0⟩
      rwa [show m = 0 from Fin.ext (Nat.lt_one_iff.mp hm)] at hm0
    rcases mem_prevIndexSet.mp (hsupp 1 1 (by simp [rs])) with ⟨m1, -, hm1⟩
    rcases mem_prevIndexSet.mp (hsupp 1 2 (by simp [rs])) with ⟨m2, -, hm2⟩
    fin_cases m1 <;> fin_cases m2 <;> dsimp at hm1 hm2
    · rw [hjs0] at hm1; exact absurd hm1 (by decide)
    · rw [hjs0] at hm1; exact absurd hm1 (by decide)
    · rw [hjs0] at hm2; exact absurd hm2 (by decide)
    · rw [hm1] at hm2; exact absurd hm2 (by decide)

private lemma multiHotState_step_orth {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)}
    (hrs : ∀ i : Fin K, rs i ≠ 0)
    (horth : ∀ a b : Fin K, a ≠ b → @inner 𝕜 _ _ (rs a) (rs b) = 0)
    {js : Fin K → Fin N} (hjs : Function.Injective js)
    {alphas : Fin K → 𝕜} (hα : ValidMultiHotAlphas Dprior rs js alphas) :
    ∀ (m : ℕ) (k : Fin K), k.1 < m → m ≤ K →
      (multiHotState Dprior rs js alphas m).toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs k)) =
        alphas k • stdBasis (js k) := by
  intro m
  induction m with
  | zero => intro k hk _; omega
  | succ m ih =>
    intro k hk hmK
    have hm_lt : m < K := Nat.lt_of_succ_le hmK
    have hm_le : m ≤ K := hm_lt.le
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with hEq | hlt
    · have hk_eq : k = ⟨m, hm_lt⟩ := Fin.ext hEq
      subst hk_eq
      have htarget := multiHotState_step_target hjs hα ⟨m, hm_lt⟩
      have hprev_zero : restrictVec (prevIndexSet js m)
          ((multiHotState Dprior rs js alphas m).toEuclideanLin
            (Dpriorᴴ.toEuclideanLin (rs ⟨m, hm_lt⟩))) = 0 := by
        set z := (multiHotState Dprior rs js alphas m).toEuclideanLin
          (Dpriorᴴ.toEuclideanLin (rs ⟨m, hm_lt⟩))
        ext i
        rw [restrictVec_apply, PiLp.zero_apply]
        split_ifs with hi
        · rcases mem_prevIndexSet.mp hi with ⟨m', hm', rfl⟩
          have hQm_unit := multiHotState_mem_unitaryGroup Dprior rs js alphas m
          have hih := ih m' hm' hm_le
          have h_inner_zero :
              @inner 𝕜 _ _
                ((multiHotState Dprior rs js alphas m).toEuclideanLin
                  (Dpriorᴴ.toEuclideanLin (rs m'))) z = 0 := by
            dsimp only [z]
            rw [inner_toEuclideanLin_of_mem_unitaryGroup hQm_unit,
              inner_toEuclideanLin_of_mem_unitaryGroup (conjTranspose_mem_unitaryGroup hD)]
            exact horth m' ⟨m, hm_lt⟩ fun heq ↦ Nat.ne_of_lt hm' (congrArg Fin.val heq)
          rw [hih, inner_smul_left, inner_stdBasis_left] at h_inner_zero
          have hαm : alphas m' ≠ 0 := by
            intro hα0
            have h_zero : (multiHotState Dprior rs js alphas m).toEuclideanLin
                (Dpriorᴴ.toEuclideanLin (rs m')) = 0 := by
              rw [hih, hα0, zero_smul]
            have hnorm0 : ‖rs m'‖ = 0 := by
              rw [← norm_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hD (rs m'),
                ← norm_toEuclideanLin_of_mem_unitaryGroup hQm_unit, h_zero, norm_zero]
            exact hrs m' (norm_eq_zero.mp hnorm0)
          exact (mul_eq_zero.mp h_inner_zero).resolve_left (star_ne_zero.mpr hαm)
        · rfl
      rw [htarget, hprev_zero, zero_add]
    · have ihk := ih k hlt hm_le
      rw [multiHotState_succ Dprior rs js alphas ⟨m, hm_lt⟩, toEuclideanLin_mul, ihk]
      refine multiHotFactor_preserves_of_vecSupp_subset Dprior rs js alphas ⟨m, hm_lt⟩ ?_
      refine (vecSupp_smul_subset _ _).trans ((vecSupp_stdBasis_subset (𝕜 := 𝕜) _).trans ?_)
      intro x hx; rw [Finset.mem_singleton] at hx; subst hx
      exact mem_prevIndexSet.mpr ⟨k, hlt, rfl⟩

/-- When the nonzero reference vectors `rs` are mutually orthogonal, `(multiHotMatrix ... )ᴴ r_i`
aligns with a single coordinate direction `alphas i • stdBasis (js i)`. -/
theorem remark9_orthogonal_refs_aligned {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)}
    (hrs : ∀ i : Fin K, rs i ≠ 0)
    (horth : ∀ a b : Fin K, a ≠ b → @inner 𝕜 _ _ (rs a) (rs b) = 0)
    {js : Fin K → Fin N} (hjs : Function.Injective js)
    {alphas : Fin K → 𝕜} (hα : ValidMultiHotAlphas Dprior rs js alphas) (i : Fin K) :
    (multiHotMatrix Dprior rs js alphas)ᴴ.toEuclideanLin (rs i) =
      alphas i • stdBasis (js i) := by
  rw [multiHotMatrix_def, conjTranspose_mul, conjTranspose_conjTranspose, toEuclideanLin_mul]
  exact multiHotState_step_orth hD hrs horth hjs hα K i i.2 le_rfl

/-- When the nonzero reference vectors `rs` are mutually orthogonal, `(multiHotMatrix ... )ᴴ r_i`
achieves optimal sparsity `‖D_postᴴ r_i‖₀ = 1` for every `i` (and `≤ 1` even if `r_i = 0`). -/
theorem remark9_orthogonal_refs_l0Norm_eq_one {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)}
    (hrs : ∀ i : Fin K, rs i ≠ 0)
    (horth : ∀ a b : Fin K, a ≠ b → @inner 𝕜 _ _ (rs a) (rs b) = 0)
    {js : Fin K → Fin N} (hjs : Function.Injective js)
    {alphas : Fin K → 𝕜} (hα : ValidMultiHotAlphas Dprior rs js alphas) (i : Fin K) :
    l0Norm ((multiHotMatrix Dprior rs js alphas)ᴴ.toEuclideanLin (rs i)) = 1 := by
  classical
  have halign := remark9_orthogonal_refs_aligned hD hrs horth hjs hα i
  have hDpost := multiHotMatrix_mem_unitaryGroup hD rs js alphas
  have hαi : alphas i ≠ 0 := by
    intro h0
    have hz : (multiHotMatrix Dprior rs js alphas)ᴴ.toEuclideanLin (rs i) = 0 := by
      rw [halign, h0, zero_smul]
    have hnorm0 : ‖rs i‖ = 0 := by
      rw [← norm_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hDpost (rs i), hz, norm_zero]
    exact hrs i (norm_eq_zero.mp hnorm0)
  have hsupp : vecSupp ((multiHotMatrix Dprior rs js alphas)ᴴ.toEuclideanLin (rs i)) = {js i} := by
    ext k; rw [mem_vecSupp, Finset.mem_singleton, halign, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, stdBasis_apply]
    by_cases hk : k = js i <;> simp [hk, hαi]
  rw [l0Norm_eq_card_vecSupp, hsupp, Finset.card_singleton]

/-! ### 3. Theorem 6 -/

/-- Trace lower bound for the cumulative Householder product: `N - 2n ≤ Re(tr(Q_n))`. -/
theorem re_trace_multiHotState_ge (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜) :
    ∀ n : ℕ, n ≤ K →
      (N : ℝ) - 2 * (n : ℝ) ≤ RCLike.re (multiHotState Dprior rs js alphas n).trace
  | 0, _ => by rw [multiHotState_zero, Matrix.trace_one, Fintype.card_fin]; simp
  | n + 1, hnK => by
    have hn : n < K := Nat.lt_of_succ_le hnK
    have ih := re_trace_multiHotState_ge Dprior rs js alphas n hn.le
    rw [multiHotState_succ Dprior rs js alphas ⟨n, hn⟩, multiHotFactor_def]
    set Q := multiHotState Dprior rs js alphas n
    set u := multiHotVec Dprior rs js alphas ⟨n, hn⟩
    by_cases hu0 : u = 0
    · rw [hu0, Matrix.householder_zero, Matrix.one_mul]; push_cast; linarith
    · rw [Matrix.householder_of_ne_zero hu0, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, map_sub, RCLike.real_smul_eq_coe_mul,
        RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
      have htr : (Matrix.vecMulVec u.ofLp (star u.ofLp) * Q).trace =
          @inner 𝕜 _ _ u (Q.toEuclideanLin u) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin, toLpLin_apply,
          Matrix.mulVec, dotProduct, RCLike.star_def, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hre_bound : RCLike.re (@inner 𝕜 _ _ u (Q.toEuclideanLin u)) ≤ ‖u‖ ^ 2 :=
        ((le_abs_self _).trans (RCLike.abs_re_le_norm _)).trans ((norm_inner_le_norm _ _).trans_eq
          (by rw [norm_toEuclideanLin_of_mem_unitaryGroup
            (multiHotState_mem_unitaryGroup Dprior rs js alphas n), sq]))
      have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      have hdiv :
          2 / ‖u‖ ^ 2 * RCLike.re (Matrix.vecMulVec u.ofLp (star u.ofLp) * Q).trace ≤ 2 := by
        rw [htr]
        calc 2 / ‖u‖ ^ 2 * RCLike.re (@inner 𝕜 _ _ u (Q.toEuclideanLin u))
            ≤ 2 / ‖u‖ ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left hre_bound (by positivity)
          _ = 2 := by field_simp
      push_cast; linarith

/-- Relative Frobenius error bound for multi-reference HOT: `ℰ(D_post, D_prior) ≤ 2 √K / √N`. -/
theorem theorem_generalization1_relativeError (hN : 0 < N)
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜) :
    relativeError (multiHotMatrix Dprior rs js alphas) Dprior ≤ 2 * Real.sqrt K / Real.sqrt N := by
  let Q := multiHotState Dprior rs js alphas K
  let Dpost := multiHotMatrix Dprior rs js alphas
  have hD_gram : Dpriorᴴ * Dprior = 1 := unitary_conjTranspose_mul_self hD
  have hQQ : Q * Qᴴ = 1 :=
    unitary_mul_conjTranspose_self (multiHotState_mem_unitaryGroup Dprior rs js alphas K)
  have hDiff : (Dpost - Dprior)ᴴ * (Dpost - Dprior) = 1 - Q - Qᴴ + 1 := by
    calc (Dpost - Dprior)ᴴ * (Dpost - Dprior)
        = (Q * Dpriorᴴ - Dpriorᴴ) * (Dprior * Qᴴ - Dprior) := by
          dsimp [Dpost]
          rw [conjTranspose_sub, multiHotMatrix_def, conjTranspose_mul, conjTranspose_conjTranspose]
      _ = Q * (Dpriorᴴ * Dprior) * Qᴴ - Q * (Dpriorᴴ * Dprior) -
            (Dpriorᴴ * Dprior) * Qᴴ + Dpriorᴴ * Dprior := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = 1 - Q - Qᴴ + 1 := by simp [hD_gram, hQQ]
  have hF_diff_sq :
      (@Norm.norm _ (Matrix.frobeniusNormedAddCommGroup.toNorm) (Dpost - Dprior)) ^ 2 ≤ 4 * K := by
    rw [norm_sq_frobenius_eq_re_trace, hDiff]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_conjTranspose, map_add, map_sub, RCLike.natCast_re, RCLike.star_def,
      RCLike.conj_re]
    linarith [re_trace_multiHotState_ge Dprior rs js alphas K le_rfl]
  have hF_diff :
      @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup.toNorm) (Dpost - Dprior) ≤
        2 * Real.sqrt K := by
    have h4 : Real.sqrt (4 * (K : ℝ)) = 2 * Real.sqrt K := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [(Real.sqrt_sq (frobenius_norm_nonneg (Dpost - Dprior))).symm.trans_le
      (Real.sqrt_le_sqrt hF_diff_sq)]
  have hF_prior :
      @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup.toNorm) Dprior = Real.sqrt N :=
    frobenius_norm_of_mem_unitaryGroup hD
  rw [relativeError_def, hF_prior]
  exact div_le_div_of_nonneg_right hF_diff (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).le

/-- Domain correlation lower bound for multi-reference HOT: `1 - 2K / N ≤ ρ(D_post, D_prior)`. -/
theorem theorem_generalization1_correlation (hN : 0 < N)
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜) :
    1 - 2 * (K : ℝ) / (N : ℝ) ≤ domainCorrelation (multiHotMatrix Dprior rs js alphas) Dprior := by
  let Q := multiHotState Dprior rs js alphas K
  let Dpost := multiHotMatrix Dprior rs js alphas
  have hDpost_unit := multiHotMatrix_mem_unitaryGroup hD rs js alphas
  have hD_gram : Dpriorᴴ * Dprior = 1 := unitary_conjTranspose_mul_self hD
  have hDpost_Dprior : Dpostᴴ * Dprior = Q := by
    rw [show Dpost = Dprior * Qᴴ from multiHotMatrix_def Dprior rs js alphas,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hD_gram, Matrix.mul_one]
  have hcol_post : ∀ j : Fin N, ‖colVec Dpost j‖ = 1 := norm_colVec_of_mem_unitaryGroup hDpost_unit
  have hcol_prior : ∀ j : Fin N, ‖colVec Dprior j‖ = 1 := norm_colVec_of_mem_unitaryGroup hD
  have hcol_inner : ∀ j : Fin N, @inner 𝕜 _ _ (colVec Dpost j) (colVec Dprior j) = Q j j :=
    fun j ↦ by rw [inner_colVec_eq, hDpost_Dprior]
  have htr_norm : (N : ℝ) - 2 * (K : ℝ) ≤ ‖Q.trace‖ :=
    (re_trace_multiHotState_ge Dprior rs js alphas K le_rfl).trans
      ((le_abs_self _).trans (RCLike.abs_re_le_norm _))
  have hnorm_sum : ‖Q.trace‖ ≤ ∑ j : Fin N, ‖Q j j‖ := by
    simpa [Matrix.trace, Matrix.diag] using
      norm_sum_le (Finset.univ : Finset (Fin N)) (fun j ↦ Q j j)
  rw [domainCorrelation_def, show (∑ j : Fin N, ‖@inner 𝕜 _ _ (colVec Dpost j) (colVec Dprior j)‖ /
      (‖colVec Dpost j‖ * ‖colVec Dprior j‖)) = ∑ j : Fin N, ‖Q j j‖ from
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hcol_post j, hcol_prior j, mul_one, div_one, hcol_inner j]]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle := mul_le_mul_of_nonneg_left (htr_norm.trans hnorm_sum) (by positivity : 0 ≤ 1 / (N : ℝ))
  have hleft : (1 / (N : ℝ)) * ((N : ℝ) - 2 * (K : ℝ)) = 1 - 2 * (K : ℝ) / (N : ℝ) := by field_simp
  linarith

/-- Combined relative error and domain correlation guarantees for multi-reference HOT:
`ℰ(D_post, D_prior) ≤ 2 √K / √N` and `1 - 2K / N ≤ ρ(D_post, D_prior)`. -/
theorem theorem_generalization1 (hN : 0 < N)
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜) :
    relativeError (multiHotMatrix Dprior rs js alphas) Dprior ≤ 2 * Real.sqrt K / Real.sqrt N ∧
      1 - 2 * (K : ℝ) / (N : ℝ) ≤ domainCorrelation (multiHotMatrix Dprior rs js alphas) Dprior :=
  ⟨theorem_generalization1_relativeError hN hD rs js alphas,
    theorem_generalization1_correlation hN hD rs js alphas⟩

end

end Papers.arxiv_2511_00611
