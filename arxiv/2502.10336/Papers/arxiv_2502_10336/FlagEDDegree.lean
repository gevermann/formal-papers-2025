/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Ke Ye, "Euclidean
   Distance Degree in Manifold Optimization", arXiv:2502.10336,
   https://arxiv.org/abs/2502.10336v1, DOI: https://doi.org/10.1137/25m1735032. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Papers.arxiv_2502_10336.FlagNormalSpace

/-!
# Euclidean Distance Degree of the Flag Manifold (Section 3)

This module formalizes the stationary-point count and Euclidean distance degree results of Section 3
of Lai, Lim, and Ye, *Euclidean distance degree in manifold optimization* (`arXiv:2502.10336`):
* **Proposition 3.1** (`flag_real_stationary_points`, `flag_real_stationary_points_card`):
  closed-form parametrization and multinomial count `(n; k_1, k_2 - k_1, …, n - k_p)` of real
  stationary points;
* **Theorem 3.3** (`flag_complex_stationary_points`, `flag_hasZariskiGenericEDDegree`,
  `flag_edDegree`): exact complex stationary points via Gantmacher's canonical form (Lemma 3.2) and
  `ED(Flag_{b_1,…,b_{p+1}}(k_1,…,k_p, n)) = (n; k_1, k_2 - k_1, …, n - k_p)`;
* **Corollary 3.4** (`flag_stationary_points_real`): all complex stationary points for generic `A`
  are real.

Corollary 3.5 (`flag_nearest_point`) and the higher power-trace counterexample
(`flag_two_equation_counterexample`) live in `Papers.arxiv_2502_10336.FlagNearestPoint`.

## Main declarations

* `permMatrix`, `permMatrix_mem_orthogonalGroup`, `permMatrix_mul_diagonal_mul_transpose`.
* `flag_real_stationary_points`, `flag_real_stationary_points_card` (Proposition 3.1).
* `flag_complex_stationary_points`, `flag_hasZariskiGenericEDDegree`, `flag_edDegree`
  (Theorem 3.3).
* `flag_stationary_points_real` (Corollary 3.4).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.10336`):
* Section `\label{sec:Fl}`, Proposition `\label{prop:real stationary points}`
  (`flag_real_stationary_points`, `flag_real_stationary_points_card`),
  Theorem `\label{thm:EDdegree}` (`flag_complex_stationary_points`, `flag_edDegree`), and
  Corollary `\label{cor:flag}` (`flag_stationary_points_real`).

## Formalization notes

* Section 2 `(i)` and Theorem 3.3 omit the higher
  trace equations `tr(X^r) = ∑_{j=0}^p (k_{j+1} - k_j) b_{j+1}^r` for `2 ≤ r ≤ p`. See
  `Papers/arxiv_2502_10336/README.md` (`## Formalization Notes`) and
  `flag_two_equation_counterexample` in `Papers.arxiv_2502_10336.FlagNearestPoint`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_10336


/-! ### 2. Proposition 3.1: Real stationary points and multinomial count -/

section RealStationaryPoints

/-- Permutation matrix `P_τ` (`(P_τ)_{ij} = 1` if `τ j = i` else `0`). -/
def permMatrix {n : ℕ} (R : Type*) [Zero R] [One R] (τ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if τ j = i then 1 else 0

/-- Entrywise evaluation of `permMatrix`. -/
theorem permMatrix_apply {n : ℕ} (R : Type*) [Zero R] [One R] (τ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    permMatrix R τ i j = if τ j = i then 1 else 0 :=
  rfl

theorem permMatrix_mem_orthogonalGroup {n : ℕ} {R : Type*} [CommRing R]
    (τ : Equiv.Perm (Fin n)) :
    permMatrix R τ ∈ Matrix.orthogonalGroup (Fin n) R := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  simp only [permMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (τ.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
  · intro x _ hx
    have hne : τ x ≠ i := fun h ↦ hx (τ.injective (h.trans (τ.apply_symm_apply i).symm))
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem permMatrix_mul_diagonal_mul_transpose {n : ℕ} {R : Type*} [CommRing R]
    (τ : Equiv.Perm (Fin n)) (d : Fin n → R) :
    permMatrix R τ * Matrix.diagonal d * (permMatrix R τ)ᵀ =
      Matrix.diagonal (fun i ↦ d (τ.symm i)) := by
  ext i j
  simp only [permMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single (τ.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro x _ hx
    have hne : τ x ≠ i := fun h ↦ hx (τ.injective (h.trans (τ.apply_symm_apply i).symm))
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem orthogonalGroup_transpose_mem {n : ℕ} {R : Type*} [CommRing R]
    {Q : Matrix (Fin n) (Fin n) R} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) R) :
    Qᵀ ∈ Matrix.orthogonalGroup (Fin n) R := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin n) R).mp hQ

/-- Helper: if `A = Matrix.diagonal a` with `a : Fin n → K` injective (`char(K) = 0`) and
`W ∈ O_n(K)` satisfies that `Wᵀ * A * W` is block-diagonal with respect to `flagBlockIndex`,
then there is `τ : Equiv.Perm (Fin n)` such that `W * D * Wᵀ = P_τ * D * P_τᵀ`. -/
theorem orthogonal_conj_eq_perm_of_diag_block {p n : ℕ} {K : Type*} [Field K] [CharZero K]
    [Algebra ℝ K]
    {k : Fin (p + 2) → ℕ} (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : Function.Injective b)
    {a : Fin n → K} (ha : Function.Injective a)
    {W : Matrix (Fin n) (Fin n) K} (hW : W ∈ Matrix.orthogonalGroup (Fin n) K)
    (hblock : ∀ u v : Fin n, flagBlockIndex hk0 hkn hk_mono u ≠ flagBlockIndex hk0 hkn hk_mono v →
      (Wᵀ * Matrix.diagonal a * W) u v = 0) :
    ∃ τ : Equiv.Perm (Fin n),
      W * (flagDiagMatrix hk0 hkn hk_mono b).map (algebraMap ℝ K) * Wᵀ =
        permMatrix K τ * (flagDiagMatrix hk0 hkn hk_mono b).map (algebraMap ℝ K) *
          (permMatrix K τ)ᵀ := by
  classical
  set D : Matrix (Fin n) (Fin n) K := (flagDiagMatrix hk0 hkn hk_mono b).map (algebraMap ℝ K)
  let idx : Fin n → Fin (p + 1) := flagBlockIndex hk0 hkn hk_mono
  have hWtW : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) K).mp hW
  have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) K).mp hW
  let B : Matrix (Fin n) (Fin n) K := Wᵀ * Matrix.diagonal a * W
  have hcomm_BD : B * D = D * B := by
    ext u v
    simp only [D, flagDiagMatrix_def, flagDiagVec_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single v, Finset.sum_eq_single u]
    · simp only [↓reduceIte]
      by_cases huv : idx u = idx v
      · simp only [idx] at huv
        rw [huv, mul_comm]
      · have hB0 : B u v = 0 := hblock u v huv
        rw [hB0, zero_mul, mul_zero]
    · intro w _ hwu; simp [hwu.symm]
    · intro hm; exact absurd (Finset.mem_univ u) hm
    · intro w _ hwv; simp [hwv]
    · intro hm; exact absurd (Finset.mem_univ v) hm
  have hcomm_AD : Matrix.diagonal a * (W * D * Wᵀ) = (W * D * Wᵀ) * Matrix.diagonal a := by
    calc Matrix.diagonal a * (W * D * Wᵀ)
        = (W * Wᵀ) * Matrix.diagonal a * (W * D * Wᵀ) := by rw [hWWt, Matrix.one_mul]
      _ = W * (B * D) * Wᵀ := by simp only [B, Matrix.mul_assoc]
      _ = W * (D * B) * Wᵀ := by rw [hcomm_BD]
      _ = (W * D * Wᵀ) * Matrix.diagonal a * (W * Wᵀ) := by simp only [B, Matrix.mul_assoc]
      _ = (W * D * Wᵀ) * Matrix.diagonal a := by rw [hWWt, Matrix.mul_one]
  have hWDWt_diag : ∀ i j : Fin n, i ≠ j → (W * D * Wᵀ) i j = 0 := by
    intro i j hij
    set M := W * D * Wᵀ
    have h1 := congrFun (congrFun hcomm_AD i) j
    change (Matrix.diagonal a * M) i j = (M * Matrix.diagonal a) i j at h1
    simp only [Matrix.mul_apply, Matrix.diagonal_apply] at h1
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j] at h1
    · simp only [↓reduceIte] at h1
      have hdiff : (a i - a j) * M i j = 0 := by linear_combination h1
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.2 (ha.ne hij))
    · intro w _ hwj; simp [hwj]
    · intro hm; exact absurd (Finset.mem_univ j) hm
    · intro w _ hwi; simp [hwi.symm]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  let d : Fin n → K := fun i ↦ (W * D * Wᵀ) i i
  have hWDWt_eq : W * D * Wᵀ = Matrix.diagonal d := by
    ext i j
    simp only [Matrix.diagonal_apply, d]
    split_ifs with hij
    · subst hij; rfl
    · exact hWDWt_diag i j hij
  have hroot_d : ∀ i : Fin n, ∏ j : Fin (p + 1), (d i - algebraMap ℝ K (b j)) = 0 := by
    intro i
    have hD_ann : finOrderedProd (fun j : Fin (p + 1) ↦
        D - algebraMap ℝ K (b j) • (1 : Matrix (Fin n) (Fin n) K)) = 0 := by
      have hmap := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ K))
        (prod_flagDiagMatrix_sub_eq_zero hk0 hkn hk_mono b)
      have hfin_map : ∀ {m : ℕ} (f : Fin m → Matrix (Fin n) (Fin n) ℝ),
          (finOrderedProd f).map (algebraMap ℝ K) =
            finOrderedProd (fun r ↦ (f r).map (algebraMap ℝ K)) := by
        intro m
        induction m with
        | zero => intro f; ext u v; simp [finOrderedProd_def, Matrix.one_apply, apply_ite]
        | succ m ihm =>
          intro f
          have hih := ihm (fun r : Fin m ↦ f r.succ)
          rw [finOrderedProd_def, finOrderedProd_def] at hih
          rw [finOrderedProd_def, finOrderedProd_def, List.finRange_succ, List.map_cons,
            List.prod_cons, List.map_map, Function.comp_def, List.map_cons, List.prod_cons,
            List.map_map, Function.comp_def, Matrix.map_mul, hih]
      rw [hfin_map] at hmap
      have hcongr : (fun j : Fin (p + 1) ↦
          D - algebraMap ℝ K (b j) • (1 : Matrix (Fin n) (Fin n) K)) =
          (fun j : Fin (p + 1) ↦
            (flagDiagMatrix hk0 hkn hk_mono b - b j • (1 : Matrix (Fin n) (Fin n) ℝ)).map
              (algebraMap ℝ K)) := by
        ext j u v
        simp only [D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
          smul_eq_mul, map_sub, map_mul]
        split_ifs <;> simp
      rw [hcongr, hmap]
      ext u v; simp
    have hconj_ann : finOrderedProd (fun j : Fin (p + 1) ↦
        Matrix.diagonal d - algebraMap ℝ K (b j) • (1 : Matrix (Fin n) (Fin n) K)) = 0 := by
      have hconj : finOrderedProd (fun j : Fin (p + 1) ↦
          W * D * Wᵀ - algebraMap ℝ K (b j) • (1 : Matrix (Fin n) (Fin n) K)) =
          W * finOrderedProd (fun j : Fin (p + 1) ↦
            D - algebraMap ℝ K (b j) • (1 : Matrix (Fin n) (Fin n) K)) * Wᵀ := by
        have hfin_c : ∀ {m : ℕ} (f : Fin m → ℝ),
            finOrderedProd (fun r : Fin m ↦
              W * D * Wᵀ - algebraMap ℝ K (f r) • (1 : Matrix (Fin n) (Fin n) K)) =
              W * finOrderedProd (fun r : Fin m ↦
                D - algebraMap ℝ K (f r) • (1 : Matrix (Fin n) (Fin n) K)) * Wᵀ := by
          intro m f
          induction m with
          | zero => simp [finOrderedProd_def, hWWt]
          | succ m ihm =>
            have hih := ihm (fun r : Fin m ↦ f r.succ)
            rw [finOrderedProd_def, finOrderedProd_def] at hih
            rw [finOrderedProd_def, finOrderedProd_def, List.finRange_succ, List.map_cons,
              List.prod_cons, List.map_map, Function.comp_def, List.map_cons, List.prod_cons,
              List.map_map, Function.comp_def, hih]
            have h0 : W * D * Wᵀ - algebraMap ℝ K (f 0) • (1 : Matrix (Fin n) (Fin n) K) =
                W * (D - algebraMap ℝ K (f 0) • (1 : Matrix (Fin n) (Fin n) K)) * Wᵀ := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                hWWt]
            rw [h0]
            calc (W * (D - algebraMap ℝ K (f 0) • 1) * Wᵀ) *
                  (W * (List.map (fun r ↦ D - algebraMap ℝ K (f r.succ) • 1)
                    (List.finRange m)).prod * Wᵀ)
                = W * (D - algebraMap ℝ K (f 0) • 1) * (Wᵀ * W) *
                    (List.map (fun r ↦ D - algebraMap ℝ K (f r.succ) • 1)
                      (List.finRange m)).prod * Wᵀ := by simp only [Matrix.mul_assoc]
              _ = W * ((D - algebraMap ℝ K (f 0) • 1) *
                    (List.map (fun r ↦ D - algebraMap ℝ K (f r.succ) • 1)
                      (List.finRange m)).prod) * Wᵀ := by
                  rw [hWtW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        exact hfin_c b
      rw [← hWDWt_eq, hconj, hD_ann, Matrix.mul_zero, Matrix.zero_mul]
    have hdiag_j : ∀ j : Fin (p + 1),
        Matrix.diagonal d - algebraMap ℝ K (b j) • (1 : Matrix (Fin n) (Fin n) K) =
          Matrix.diagonal (fun u ↦ d u - algebraMap ℝ K (b j)) := by
      intro j
      ext u v
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> ring
    simp_rw [hdiag_j] at hconj_ann
    rw [finOrderedProd_diagonal] at hconj_ann
    have hii := congrFun (congrFun hconj_ann i) i
    simpa [Matrix.diagonal_apply] using hii
  have htrace_d : ∀ r ∈ Finset.Icc 1 p,
      ∑ i : Fin n, d i ^ r =
        ∑ j : Fin (p + 1),
          ((k j.succ - k j.castSucc : ℕ) : K) * (algebraMap ℝ K (b j)) ^ r := by
    intro r _
    clear ‹r ∈ Finset.Icc 1 p›
    have hpow : (Matrix.diagonal d) ^ r = W * (D ^ r) * Wᵀ := by
      rw [← hWDWt_eq]
      induction r with
      | zero => simp [hWWt]
      | succ s ihs =>
        rw [pow_succ, pow_succ, ihs]
        calc (W * D ^ s * Wᵀ) * (W * D * Wᵀ)
            = W * D ^ s * (Wᵀ * W) * D * Wᵀ := by simp only [Matrix.mul_assoc]
          _ = W * (D ^ s * D) * Wᵀ := by rw [hWtW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hD_pow : D ^ r = ((flagDiagMatrix hk0 hkn hk_mono b) ^ r).map (algebraMap ℝ K) := by
      refine Nat.rec ?_ (fun s ihs ↦ ?_) r
      · ext u v; simp [Matrix.one_apply, apply_ite]
      · rw [pow_succ, pow_succ, ihs, Matrix.map_mul]
    have htr := congrArg Matrix.trace hpow
    rw [Matrix.diagonal_pow, Matrix.trace_diagonal, Matrix.trace_mul_cycle, hWtW,
      Matrix.one_mul, hD_pow] at htr
    have htr_map : (((flagDiagMatrix hk0 hkn hk_mono b) ^ r).map (algebraMap ℝ K)).trace =
        (algebraMap ℝ K) (((flagDiagMatrix hk0 hkn hk_mono b) ^ r).trace) := by
      simp [Matrix.trace, Matrix.diag_apply]
    rw [htr_map, trace_flagDiagMatrix_pow hk0 hkn hk_mono b r, map_sum] at htr
    simpa [map_mul, map_natCast, map_pow] using htr
  obtain ⟨σ, hσ⟩ := exists_perm_diagonal_eq_flagDiagVec hk0 hkn hk_mono hb hroot_d htrace_d
  refine ⟨σ.symm, ?_⟩
  have hD_diag : D =
      Matrix.diagonal (fun i : Fin n ↦ algebraMap ℝ K (flagDiagVec hk0 hkn hk_mono b i)) := by
    ext u v
    by_cases huv : u = v <;> simp [D, flagDiagMatrix_def, huv]
  rw [hWDWt_eq, hD_diag, permMatrix_mul_diagonal_mul_transpose]
  ext u v
  simp only [Matrix.diagonal_apply, Equiv.symm_symm]
  split_ifs with huv
  · subst huv
    exact hσ u
  · rfl

/-- **Proposition 3.1 (Part 1) of `arXiv:2502.10336`**: Let `A ∈ Sym^2(ℝ^n)` have distinct
eigenvalues with orthogonal eigenvalue decomposition `A = Q * diag(a) * Qᵀ` (`Q ∈ O_n(ℝ)`). Then
`X ∈ (flagVariety k b).realLocus` is a stationary point of `δ_A` if and only if
`X = Q * P_τ * D * P_τᵀ * Qᵀ` for some permutation `τ ∈ Perm (Fin n)`. -/
theorem flag_real_stationary_points {p n : ℕ}
    {k : Fin (p + 2) → ℕ} (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : Function.Injective b)
    {A : Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {a : Fin n → ℝ} (ha : Function.Injective a)
    (hA_decomp : A = Q * Matrix.diagonal a * Qᵀ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ realStationaryPoints (flagVariety k b) A ↔
      ∃ τ : Equiv.Perm (Fin n),
        X = Q * permMatrix ℝ τ * flagDiagMatrix hk0 hkn hk_mono b *
          (permMatrix ℝ τ)ᵀ * Qᵀ := by
  set D : Matrix (Fin n) (Fin n) ℝ := flagDiagMatrix hk0 hkn hk_mono b
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hA_symm : A.IsSymm := by
    rw [hA_decomp, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  constructor
  · rintro ⟨hX_locus, hX_stat⟩
    rw [flagVariety_realLocus_eq_orbit hk0 hkn hk_mono hb] at hX_locus
    obtain ⟨V, hV, rfl⟩ := hX_locus
    have hV_map : V * D.map (algebraMap ℝ ℝ) * Vᵀ = V * D * Vᵀ := rfl
    rw [← hV_map] at hX_stat
    have hblock := (flag_isStationaryPoint_iff hk0 hkn hk_mono hb hA_symm hV).1 hX_stat
    let W : Matrix (Fin n) (Fin n) ℝ := Qᵀ * V
    have hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      Submonoid.mul_mem _ (orthogonalGroup_transpose_mem hQ) hV
    have hblockW : ∀ u v : Fin n,
        flagBlockIndex hk0 hkn hk_mono u ≠ flagBlockIndex hk0 hkn hk_mono v →
          (Wᵀ * Matrix.diagonal a * W) u v = 0 := by
      intro u v huv
      have hconj : Wᵀ * Matrix.diagonal a * W = Vᵀ * A * V := by
        rw [hA_decomp]
        dsimp only [W]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
      rw [hconj]
      exact hblock u v huv
    obtain ⟨τ, hτ⟩ := orthogonal_conj_eq_perm_of_diag_block hk0 hkn hk_mono hb ha hW hblockW
    have hWD : W * D * Wᵀ = permMatrix ℝ τ * D * (permMatrix ℝ τ)ᵀ := by
      simpa [Matrix.map_id] using hτ
    refine ⟨τ, ?_⟩
    calc V * D * Vᵀ
        = (Q * Qᵀ) * (V * D * Vᵀ) * (Q * Qᵀ) := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (W * D * Wᵀ) * Qᵀ := by
          dsimp only [W]
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = Q * permMatrix ℝ τ * D * (permMatrix ℝ τ)ᵀ * Qᵀ := by
          rw [hWD]
          simp only [Matrix.mul_assoc]
  · rintro ⟨τ, rfl⟩
    let V : Matrix (Fin n) (Fin n) ℝ := Q * permMatrix ℝ τ
    have hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      Submonoid.mul_mem _ hQ (permMatrix_mem_orthogonalGroup τ)
    have hX_eq : Q * permMatrix ℝ τ * D * (permMatrix ℝ τ)ᵀ * Qᵀ = V * D * Vᵀ := by
      dsimp only [V]
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [flagVariety_realLocus_eq_orbit hk0 hkn hk_mono hb]
      exact ⟨V, hV, hX_eq⟩
    · rw [hX_eq]
      have hV_map : V * D * Vᵀ = V * D.map (algebraMap ℝ ℝ) * Vᵀ := rfl
      rw [hV_map, flag_isStationaryPoint_iff hk0 hkn hk_mono hb hA_symm hV]
      intro u v huv
      have hconj : Vᵀ * A * V =
          (permMatrix ℝ τ)ᵀ * Matrix.diagonal a * permMatrix ℝ τ := by
        dsimp only [V]
        rw [hA_decomp, Matrix.transpose_mul]
        calc (permMatrix ℝ τ)ᵀ * Qᵀ * (Q * Matrix.diagonal a * Qᵀ) * (Q * permMatrix ℝ τ)
            = (permMatrix ℝ τ)ᵀ * (Qᵀ * Q) * Matrix.diagonal a * (Qᵀ * Q) * permMatrix ℝ τ := by
              simp only [Matrix.mul_assoc]
          _ = (permMatrix ℝ τ)ᵀ * Matrix.diagonal a * permMatrix ℝ τ := by
              rw [hQtQ, Matrix.mul_one, Matrix.mul_one]
      rw [hconj]
      have hdiag_perm : (permMatrix ℝ τ)ᵀ * Matrix.diagonal a * permMatrix ℝ τ =
          Matrix.diagonal (fun i ↦ a (τ i)) := by
        have hP_inv : (permMatrix ℝ τ)ᵀ = permMatrix ℝ τ.symm := by
          ext i j
          simp only [permMatrix, Matrix.transpose_apply, Matrix.of_apply]
          by_cases h1 : τ i = j
          · simp [h1, τ.symm_apply_eq.mpr h1.symm]
          · have h2 : τ.symm j ≠ i := fun h ↦ h1 (τ.symm_apply_eq.mp h).symm
            simp [h1, h2]
        have hP_eq : permMatrix ℝ τ = (permMatrix ℝ τ.symm)ᵀ := by
          calc permMatrix ℝ τ = ((permMatrix ℝ τ)ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
            _ = (permMatrix ℝ τ.symm)ᵀ := congrArg Matrix.transpose hP_inv
        calc (permMatrix ℝ τ)ᵀ * Matrix.diagonal a * permMatrix ℝ τ
            = permMatrix ℝ τ.symm * Matrix.diagonal a * (permMatrix ℝ τ.symm)ᵀ := by
                conv_lhs => rw [hP_inv, hP_eq]
          _ = Matrix.diagonal (fun i ↦ a (τ i)) := by
                rw [permMatrix_mul_diagonal_mul_transpose]; simp
      rw [hdiag_perm, Matrix.diagonal_apply, ite_eq_right (fun h ↦ huv (congrArg _ h))]

/-- **Proposition 3.1 (Part 2) of `arXiv:2502.10336`**: The number of distinct stationary points
of `δ_A` on `Flag_{b_1,…,b_{p+1}}(k_1,…,k_p, n)` for `A ∈ Sym^2(ℝ^n)` with distinct eigenvalues
is the multinomial coefficient `(n; k_1, k_2 - k_1, …, n - k_p)`. -/
theorem flag_real_stationary_points_card {p n : ℕ}
    {k : Fin (p + 2) → ℕ} (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : Function.Injective b)
    {A : Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {a : Fin n → ℝ} (ha : Function.Injective a)
    (hA_decomp : A = Q * Matrix.diagonal a * Qᵀ) :
    (realStationaryPoints (flagVariety k b) A).Finite ∧
      (realStationaryPoints (flagVariety k b) A).ncard =
        Nat.multinomial Finset.univ (fun j : Fin (p + 1) ↦ k j.succ - k j.castSucc) := by
  classical
  set D : Matrix (Fin n) (Fin n) ℝ := flagDiagMatrix hk0 hkn hk_mono b
  let idx : Fin n → Fin (p + 1) := flagBlockIndex hk0 hkn hk_mono
  let φ : Equiv.Perm (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun τ ↦ Q * permMatrix ℝ τ * D * (permMatrix ℝ τ)ᵀ * Qᵀ
  have hset : realStationaryPoints (flagVariety k b) A = Set.range φ := by
    ext X
    exact (flag_real_stationary_points hk0 hkn hk_mono hb hQ ha hA_decomp X).trans
      ⟨fun ⟨τ, h⟩ ↦ ⟨τ, h.symm⟩, fun ⟨τ, h⟩ ↦ ⟨τ, h.symm⟩⟩
  rw [hset, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hφ_eq : ∀ τ₁ τ₂ : Equiv.Perm (Fin n),
      φ τ₁ = φ τ₂ ↔ ∀ i : Fin n, idx (τ₁.symm i) = idx (τ₂.symm i) := by
    intro τ₁ τ₂
    have hconj : φ τ₁ = φ τ₂ ↔
        permMatrix ℝ τ₁ * D * (permMatrix ℝ τ₁)ᵀ =
          permMatrix ℝ τ₂ * D * (permMatrix ℝ τ₂)ᵀ := by
      constructor
      · intro h
        have h' := congrArg (fun M ↦ Qᵀ * M * Q) h
        dsimp only [φ] at h'
        calc permMatrix ℝ τ₁ * D * (permMatrix ℝ τ₁)ᵀ
            = (Qᵀ * Q) * (permMatrix ℝ τ₁ * D * (permMatrix ℝ τ₁)ᵀ) * (Qᵀ * Q) := by
              rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
          _ = Qᵀ * (Q * permMatrix ℝ τ₁ * D * (permMatrix ℝ τ₁)ᵀ * Qᵀ) * Q := by
              simp only [Matrix.mul_assoc]
          _ = Qᵀ * (Q * permMatrix ℝ τ₂ * D * (permMatrix ℝ τ₂)ᵀ * Qᵀ) * Q := h'
          _ = (Qᵀ * Q) * (permMatrix ℝ τ₂ * D * (permMatrix ℝ τ₂)ᵀ) * (Qᵀ * Q) := by
              simp only [Matrix.mul_assoc]
          _ = permMatrix ℝ τ₂ * D * (permMatrix ℝ τ₂)ᵀ := by
              rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
      · intro h
        dsimp only [φ]
        calc Q * permMatrix ℝ τ₁ * D * (permMatrix ℝ τ₁)ᵀ * Qᵀ
            = Q * (permMatrix ℝ τ₁ * D * (permMatrix ℝ τ₁)ᵀ) * Qᵀ := by
              simp only [Matrix.mul_assoc]
          _ = Q * (permMatrix ℝ τ₂ * D * (permMatrix ℝ τ₂)ᵀ) * Qᵀ := by rw [h]
          _ = Q * permMatrix ℝ τ₂ * D * (permMatrix ℝ τ₂)ᵀ * Qᵀ := by
              simp only [Matrix.mul_assoc]
    rw [hconj]
    dsimp only [D]
    rw [flagDiagMatrix_def, permMatrix_mul_diagonal_mul_transpose,
      permMatrix_mul_diagonal_mul_transpose]
    constructor
    · intro h i
      have hii := congrFun (congrFun h i) i
      simp only [Matrix.diagonal_apply, ↓reduceIte, flagDiagVec_apply] at hii
      exact hb hii
    · intro h
      ext i j
      simp only [Matrix.diagonal_apply, flagDiagVec_apply, idx] at h ⊢
      split_ifs with hij
      · subst hij; rw [h i]
      · rfl
  let w : Fin (p + 1) → ℕ := fun j ↦ k j.succ - k j.castSucc
  have hfiber_card : ∀ y ∈ Finset.univ.image φ,
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ φ τ = y).card =
        ∏ j : Fin (p + 1), Nat.factorial (w j) := by
    intro y hy
    obtain ⟨τ₀, _, rfl⟩ := Finset.mem_image.1 hy
    have hbij : Nonempty ((∀ j : Fin (p + 1), Equiv.Perm {i : Fin n // idx i = j}) ≃
        {τ : Equiv.Perm (Fin n) // φ τ = φ τ₀}) := by
      refine ⟨{
        toFun := fun ρ ↦ ⟨((Equiv.sigmaFiberEquiv idx).symm.trans
          ((Equiv.sigmaCongrRight ρ).trans (Equiv.sigmaFiberEquiv idx))).trans τ₀, by
            rw [hφ_eq]
            intro i
            exact ((ρ (idx (τ₀.symm i))).symm ⟨τ₀.symm i, rfl⟩).2⟩
        invFun := fun τ ↦ fun j ↦ {
          toFun := fun x ↦ ⟨τ₀.symm (τ.1 x.1), by
            have h := (hφ_eq τ.1 τ₀).1 τ.2 (τ.1 x.1)
            rw [Equiv.symm_apply_apply] at h
            exact h.symm.trans x.2⟩
          invFun := fun y ↦ ⟨τ.1.symm (τ₀ y.1), by
            have h := (hφ_eq τ.1 τ₀).1 τ.2 (τ₀ y.1)
            rw [Equiv.symm_apply_apply] at h
            exact h.trans y.2⟩
          left_inv := fun x ↦ by ext; simp
          right_inv := fun y ↦ by ext; simp
        }
        left_inv := fun ρ ↦ by
          ext j ⟨i, hi⟩
          subst hi
          simp only [Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.sigmaFiberEquiv_apply,
            Equiv.sigmaCongrRight_apply, Equiv.symm_apply_apply]
          rfl
        right_inv := fun τ ↦ by ext i; simp
      }⟩
    obtain ⟨e⟩ := hbij
    have hcard_sub : Fintype.card {τ : Equiv.Perm (Fin n) // φ τ = φ τ₀} =
        (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ φ τ = φ τ₀).card :=
      Fintype.card_subtype _
    rw [← hcard_sub, ← Fintype.card_congr e, Fintype.card_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_perm, Fintype.card_subtype]
    exact congrArg Nat.factorial (card_flagBlockIndex_eq hk0 hkn hk_mono j)
  have htot := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ.image φ)
    (f := φ) (fun τ _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ τ))
  rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin] at htot
  have hmult := Nat.multinomial_spec Finset.univ w
  have hsum_w : ∑ j : Fin (p + 1), w j = n := by
    dsimp only [w]
    rw [sum_flagBlock_widths hk_mono, hk0, hkn, Nat.sub_zero]
  rw [hsum_w] at hmult
  have hprod_pos : 0 < ∏ j : Fin (p + 1), Nat.factorial (w j) :=
    Finset.prod_pos fun j _ ↦ Nat.factorial_pos (w j)
  exact Nat.eq_of_mul_eq_mul_right hprod_pos (htot.symm.trans (hmult.symm.trans (mul_comm _ _)))

end RealStationaryPoints

/-! ### 3. Theorem 3.3 & Corollary 3.4 -/

section ComplexEDDegree

private theorem ringHom_map_matrix_discr {n : ℕ} {R S : Type*}
    [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    φ M.discr = (M.map φ).discr := by
  have hdeg_map : (Polynomial.map φ M.charpoly).natDegree = M.charpoly.natDegree := by
    rw [← Matrix.charpoly_map, Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]
  rw [Matrix.discr, Matrix.discr, Matrix.charpoly_map]
  generalize M.charpoly = P at hdeg_map ⊢
  simp only [Polynomial.discr, map_mul, map_pow, map_neg, map_one, hdeg_map, RingHom.map_det]
  congr 1
  have hdet_eq : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (A : Matrix (Fin m₁) (Fin m₁) S)
      (B : Matrix (Fin m₂) (Fin m₂) S),
      (∀ i j : Fin m₁, A i j = B ⟨i.1, hm ▸ i.2⟩ ⟨j.1, hm ▸ j.2⟩) → A.det = B.det := by
    intro m₁ m₂ hm A B hAB
    subst hm
    congr 1
    exact Matrix.ext hAB
  refine hdet_eq (by omega) _ _ fun i j ↦ ?_
  simp only [RingHom.mapMatrix_apply, Polynomial.sylvesterDeriv, Polynomial.sylvester,
    Matrix.map_apply, Fin.addCases]
  split_ifs with hdeg0 hdeg0' hdeg0'
  · simp
  · exact absurd (hdeg_map.trans hdeg0) hdeg0'
  · exact absurd (hdeg_map.symm.trans hdeg0') hdeg0
  · simp only [Matrix.updateRow_apply, Matrix.of_apply, Set.mem_Icc, Fin.ext_iff, Fin.val_castLT,
      Fin.val_subNat, Fin.val_cast, Polynomial.coeff_map, Polynomial.coeff_derivative, hdeg_map]
    split_ifs <;> simp

/-- **Theorem 3.3 (Part 1) & Corollary 3.4 of `arXiv:2502.10336`**: For any
`A : Matrix (Fin n) (Fin n) ℝ` whose symmetric part `S = (2 : ℝ)⁻¹ • (A + Aᵀ)` has distinct
eigenvalues (`S = Q * diag(a) * Qᵀ` with `Q ∈ O_n(ℝ)`), every complex stationary point
`X ∈ complexStationaryPoints (flagVariety k b) A` is the complexification of one of the
`(n; k_1, k_2 - k_1, …, n - k_p)` real stationary points `Q * P_τ * D * P_τᵀ * Qᵀ`
(`τ ∈ Perm (Fin n)`). -/
theorem flag_complex_stationary_points {p n : ℕ}
    {k : Fin (p + 2) → ℕ} (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : Function.Injective b)
    {A : Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {a : Fin n → ℝ} (ha : Function.Injective a)
    (hS_decomp : (2 : ℝ)⁻¹ • (A + Aᵀ) = Q * Matrix.diagonal a * Qᵀ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ complexStationaryPoints (flagVariety k b) A ↔
      ∃ τ : Equiv.Perm (Fin n),
        X = (Q * permMatrix ℝ τ * flagDiagMatrix hk0 hkn hk_mono b *
          (permMatrix ℝ τ)ᵀ * Qᵀ).map (algebraMap ℝ ℂ) := by
  set D : Matrix (Fin n) (Fin n) ℝ := flagDiagMatrix hk0 hkn hk_mono b
  set Dℂ : Matrix (Fin n) (Fin n) ℂ := D.map (algebraMap ℝ ℂ)
  set S : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (A + Aᵀ)
  set W_skew : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (A - Aᵀ)
  let idx : Fin n → Fin (p + 1) := flagBlockIndex hk0 hkn hk_mono
  have hQℂ : Q.map (algebraMap ℝ ℂ) ∈ Matrix.orthogonalGroup (Fin n) ℂ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ ℂ))
      ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ)
    rw [Matrix.map_mul, Matrix.transpose_map] at hm
    rw [hm]; ext u v; simp [Matrix.one_apply, apply_ite]
  have hS_symmℂ : (S.map (algebraMap ℝ ℂ)).IsSymm := by
    ext u v
    simp only [S, Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, add_comm]
  have hA_split : A.map (algebraMap ℝ ℂ) =
      S.map (algebraMap ℝ ℂ) + W_skew.map (algebraMap ℝ ℂ) := by
    ext u v
    simp only [S, W_skew, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, ← map_add]
    congr 1; ring
  have hSℂ_decomp : S.map (algebraMap ℝ ℂ) =
      Q.map (algebraMap ℝ ℂ) * Matrix.diagonal (fun i ↦ algebraMap ℝ ℂ (a i)) *
        (Q.map (algebraMap ℝ ℂ))ᵀ := by
    have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ ℂ)) hS_decomp
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at hm
    rw [hm]; congr 1; congr 1; ext u v
    simp only [Matrix.diagonal_apply, Matrix.map_apply]; split_ifs <;> simp
  have haℂ : Function.Injective (fun i ↦ algebraMap ℝ ℂ (a i)) :=
    (algebraMap ℝ ℂ).injective.comp ha
  constructor
  · rintro ⟨hX_locus, hX_stat⟩
    rw [flagVariety_complexLocus_iff hk0 hkn hk_mono hb] at hX_locus
    obtain ⟨V, hV, rfl⟩ := hX_locus
    have hV_skew : W_skew.map (algebraMap ℝ ℂ) ∈ normalSpace (flagVariety k b) (V * Dℂ * Vᵀ) := by
      rw [flagNormalSpace_iff hk0 hkn hk_mono hb hV]
      refine ⟨Vᵀ * (W_skew.map (algebraMap ℝ ℂ)) * V, 0, ?_, by simp, by simp, by simp⟩
      have hW_skew : (W_skew.map (algebraMap ℝ ℂ))ᵀ = -(W_skew.map (algebraMap ℝ ℂ)) := by
        ext u v
        simp only [W_skew, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply,
          Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← map_neg]
        congr 1; ring
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW_skew,
        Matrix.neg_mul, Matrix.mul_neg]
      simp only [Matrix.mul_assoc]
    have hstat_S : IsStationaryPoint (flagVariety k b) (S.map (algebraMap ℝ ℂ)) (V * Dℂ * Vᵀ) := by
      rw [IsStationaryPoint_def] at hX_stat ⊢
      have hdiff : V * Dℂ * Vᵀ - S.map (algebraMap ℝ ℂ) =
          (V * Dℂ * Vᵀ - A.map (algebraMap ℝ ℂ)) + W_skew.map (algebraMap ℝ ℂ) := by
        rw [hA_split]; abel
      rw [hdiff]; exact Submodule.add_mem _ hX_stat hV_skew
    have hblock := (flag_isStationaryPoint_iff hk0 hkn hk_mono hb hS_symmℂ hV).1 hstat_S
    let U : Matrix (Fin n) (Fin n) ℂ := (Q.map (algebraMap ℝ ℂ))ᵀ * V
    have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℂ :=
      Submonoid.mul_mem _ (orthogonalGroup_transpose_mem hQℂ) hV
    have hQℂ_t' : Q.map (algebraMap ℝ ℂ) * (Q.map (algebraMap ℝ ℂ))ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mp hQℂ
    have hblockU : ∀ u v : Fin n, idx u ≠ idx v →
        (Uᵀ * Matrix.diagonal (fun i ↦ algebraMap ℝ ℂ (a i)) * U) u v = 0 := by
      intro u v huv
      have hconj : Uᵀ * Matrix.diagonal (fun i ↦ algebraMap ℝ ℂ (a i)) * U =
          Vᵀ * S.map (algebraMap ℝ ℂ) * V := by
        rw [hSℂ_decomp]
        dsimp only [U]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
      rw [hconj]
      exact hblock u v huv
    obtain ⟨τ, hτ⟩ := orthogonal_conj_eq_perm_of_diag_block hk0 hkn hk_mono hb haℂ hU hblockU
    refine ⟨τ, ?_⟩
    have hmap_perm : (Q * permMatrix ℝ τ * D * (permMatrix ℝ τ)ᵀ * Qᵀ).map (algebraMap ℝ ℂ) =
        Q.map (algebraMap ℝ ℂ) * (permMatrix ℂ τ * Dℂ * (permMatrix ℂ τ)ᵀ) *
          (Q.map (algebraMap ℝ ℂ))ᵀ := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
        Matrix.transpose_map]
      have hP_map : (permMatrix ℝ τ).map (algebraMap ℝ ℂ) = permMatrix ℂ τ := by
        ext u v; simp [permMatrix, apply_ite]
      rw [hP_map]
      simp only [Dℂ, Matrix.mul_assoc]
    rw [hmap_perm, ← hτ]
    calc V * Dℂ * Vᵀ
        = (Q.map (algebraMap ℝ ℂ) * (Q.map (algebraMap ℝ ℂ))ᵀ) * (V * Dℂ * Vᵀ) *
            (Q.map (algebraMap ℝ ℂ) * (Q.map (algebraMap ℝ ℂ))ᵀ) := by
          rw [hQℂ_t', Matrix.one_mul, Matrix.mul_one]
      _ = Q.map (algebraMap ℝ ℂ) * (U * Dℂ * Uᵀ) * (Q.map (algebraMap ℝ ℂ))ᵀ := by
          dsimp only [U]
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
  · rintro ⟨τ, rfl⟩
    have hreal := (flag_real_stationary_points hk0 hkn hk_mono hb hQ ha hS_decomp
      (Q * permMatrix ℝ τ * D * (permMatrix ℝ τ)ᵀ * Qᵀ)).2 ⟨τ, rfl⟩
    obtain ⟨hX_real, hX_stat_S⟩ := hreal
    let X₀ : Matrix (Fin n) (Fin n) ℝ := Q * permMatrix ℝ τ * D * (permMatrix ℝ τ)ᵀ * Qᵀ
    have hXℂ_locus : X₀.map (algebraMap ℝ ℂ) ∈ (flagVariety k b).complexLocus := by
      intro f hf
      have h := hX_real f hf
      rw [MvPolynomial.eval_map]
      have h_eq : ∀ g : MvPolynomial (Fin n × Fin n) ℝ,
          MvPolynomial.eval₂ (algebraMap ℝ ℂ)
            (fun q : Fin n × Fin n ↦ (X₀.map (algebraMap ℝ ℂ)) q.1 q.2) g =
          (algebraMap ℝ ℂ) (MvPolynomial.eval (fun q : Fin n × Fin n ↦ X₀ q.1 q.2) g) := by
        intro g
        induction g using MvPolynomial.induction_on' with
        | add g₁ g₂ ih₁ ih₂ => simp only [map_add, MvPolynomial.eval₂_add, ih₁, ih₂]
        | monomial d c =>
          simp [MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial, Matrix.map_apply]
      rw [h_eq f, h, map_zero]
    let V : Matrix (Fin n) (Fin n) ℂ := (Q * permMatrix ℝ τ).map (algebraMap ℝ ℂ)
    have hV : V ∈ Matrix.orthogonalGroup (Fin n) ℂ := by
      have hVℝ : Q * permMatrix ℝ τ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
        Submonoid.mul_mem _ hQ (permMatrix_mem_orthogonalGroup τ)
      rw [Matrix.mem_orthogonalGroup_iff]
      have hVVt := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hVℝ
      have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ ℂ)) hVVt
      rw [Matrix.map_mul, Matrix.transpose_map] at hm
      rw [hm]; ext u v; simp [Matrix.one_apply, apply_ite]
    have hXℂ_eq : X₀.map (algebraMap ℝ ℂ) = V * Dℂ * Vᵀ := by
      dsimp only [X₀, V, Dℂ]
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
        Matrix.transpose_map, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    refine ⟨hXℂ_locus, ?_⟩
    rw [hXℂ_eq]
    have hS_statℂ : IsStationaryPoint (flagVariety k b) (S.map (algebraMap ℝ ℂ)) (V * Dℂ * Vᵀ) := by
      rw [flag_isStationaryPoint_iff hk0 hkn hk_mono hb hS_symmℂ hV]
      intro u v huv
      have hreal_stat : ((Q * permMatrix ℝ τ)ᵀ * S * (Q * permMatrix ℝ τ)) u v = 0 :=
        (flag_isStationaryPoint_iff hk0 hkn hk_mono hb
          (by rw [hS_decomp, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc])
          (Submonoid.mul_mem _ hQ (permMatrix_mem_orthogonalGroup τ))).1 (by
            have h1 :
                (Q * permMatrix ℝ τ) * D.map (algebraMap ℝ ℝ) * (Q * permMatrix ℝ τ)ᵀ = X₀ := by
              dsimp only [X₀]
              rw [Matrix.transpose_mul]
              have hD_id : D.map (algebraMap ℝ ℝ) = D := rfl
              rw [hD_id]; simp only [Matrix.mul_assoc]
            rw [h1]
            exact hX_stat_S) u v huv
      have hm :
          (((Q * permMatrix ℝ τ)ᵀ * S * (Q * permMatrix ℝ τ)).map (algebraMap ℝ ℂ)) u v = 0 := by
        simp only [Matrix.map_apply, hreal_stat, map_zero]
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at hm
      exact hm
    have hV_skew : W_skew.map (algebraMap ℝ ℂ) ∈ normalSpace (flagVariety k b) (V * Dℂ * Vᵀ) := by
      rw [flagNormalSpace_iff hk0 hkn hk_mono hb hV]
      refine ⟨Vᵀ * (W_skew.map (algebraMap ℝ ℂ)) * V, 0, ?_, by simp, by simp, by simp⟩
      have hW_skew : (W_skew.map (algebraMap ℝ ℂ))ᵀ = -(W_skew.map (algebraMap ℝ ℂ)) := by
        ext u v
        simp only [W_skew, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply,
          Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← map_neg]
        congr 1; ring
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW_skew,
        Matrix.neg_mul, Matrix.mul_neg]
      simp only [Matrix.mul_assoc]
    rw [IsStationaryPoint_def] at hS_statℂ ⊢
    have hdiff : V * Dℂ * Vᵀ - A.map (algebraMap ℝ ℂ) =
        (V * Dℂ * Vᵀ - S.map (algebraMap ℝ ℂ)) - W_skew.map (algebraMap ℝ ℂ) := by
      rw [hA_split]; abel
    rw [hdiff]
    exact Submodule.sub_mem _ hS_statℂ hV_skew

/-- **Corollary 3.4 of `arXiv:2502.10336`**: For a generic `A ∈ ℝ^{n × n}` (such that
`(A + Aᵀ)/2` has distinct eigenvalues), every complex stationary point of
`δ_A : Flag_{b_1,…,b_{p+1}}(k_1,…,k_p, n)^ℂ → ℂ` is real (contained in the image of
`(flagVariety k b).realLocus`). -/
theorem flag_stationary_points_real {p n : ℕ}
    {k : Fin (p + 2) → ℕ} (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : Function.Injective b)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hsep : ((2 : ℝ)⁻¹ • (A + Aᵀ)).charpoly.Separable) :
    complexStationaryPoints (flagVariety k b) A ⊆
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ ℂ)) ''
        (flagVariety k b).realLocus := by
  set S : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (A + Aᵀ)
  have hS_symm : S.IsSymm := by
    ext i j
    simp only [S, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      add_comm]
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS_symm
  let Q : Matrix (Fin n) (Fin n) ℝ := (hS_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    have hstar : star Q = Qᵀ := rfl
    rw [← hstar]; exact Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
  have hS_decomp : S = Q * Matrix.diagonal hS_herm.eigenvalues * Qᵀ := by
    have hspec := hS_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hspec; exact hspec
  have ha : Function.Injective hS_herm.eigenvalues := by
    rw [hS_herm.charpoly_eq, Polynomial.separable_prod_X_sub_C_iff] at hsep; simpa using hsep
  intro X hX
  rw [flag_complex_stationary_points hk0 hkn hk_mono hb hQ ha hS_decomp] at hX
  obtain ⟨τ, rfl⟩ := hX
  refine ⟨Q * permMatrix ℝ τ * flagDiagMatrix hk0 hkn hk_mono b * (permMatrix ℝ τ)ᵀ * Qᵀ, ?_, rfl⟩
  rw [flagVariety_realLocus_eq_orbit hk0 hkn hk_mono hb]
  refine ⟨Q * permMatrix ℝ τ, Submonoid.mul_mem _ hQ (permMatrix_mem_orthogonalGroup τ), ?_⟩
  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Zariski-generic ED degree witness for `flagVariety k b` (`HasZariskiGenericEDDegree`). -/
theorem flag_hasZariskiGenericEDDegree {p n : ℕ}
    {k : Fin (p + 2) → ℕ} (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : Function.Injective b) :
    HasZariskiGenericEDDegree (flagVariety (n := n) k b)
      (Nat.multinomial Finset.univ (fun j : Fin (p + 1) ↦ k j.succ - k j.castSucc)) := by
  classical
  let M_gen : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (i, j) + MvPolynomial.X (j, i)
  refine ⟨M_gen.discr, ?_, ?_⟩
  · intro hg0
    let A₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i : Fin n ↦ (i.1 : ℝ))
    have hev_M : M_gen.map (MvPolynomial.eval (fun q : Fin n × Fin n ↦ A₀ q.1 q.2)) =
        Matrix.diagonal (fun i : Fin n ↦ 2 * (i.1 : ℝ)) := by
      ext i j
      simp only [M_gen, A₀, Matrix.map_apply, Matrix.of_apply, map_add, MvPolynomial.eval_X,
        Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij, Ne.symm hij]
    have hdiscr_ev : MvPolynomial.eval (fun q : Fin n × Fin n ↦ A₀ q.1 q.2) M_gen.discr =
        (Matrix.diagonal (fun i : Fin n ↦ 2 * (i.1 : ℝ))).discr := by
      rw [ringHom_map_matrix_discr, hev_M]
    rw [hg0, map_zero] at hdiscr_ev
    have hsep : (Matrix.diagonal (fun i : Fin n ↦ 2 * (i.1 : ℝ))).charpoly.Separable := by
      rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
      intro i j hij
      exact Fin.ext (Nat.cast_injective
        (mul_left_cancel₀ (two_ne_zero (α := ℝ)) (by simpa using hij)))
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have hchar1 : (Matrix.diagonal (fun i : Fin 0 ↦ 2 * (i.1 : ℝ))).charpoly = 1 := by
        rw [Matrix.charpoly_diagonal, Finset.univ_eq_empty, Finset.prod_empty]
      rw [Matrix.discr, hchar1] at hdiscr_ev
      simp [Polynomial.discr, Polynomial.sylvesterDeriv] at hdiscr_ev
    · have hdeg : 0 < (Matrix.diagonal (fun i : Fin n ↦ 2 * (i.1 : ℝ))).charpoly.degree := by
        rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic _).ne_zero,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact Nat.cast_pos.2 hnpos
      have hres := Polynomial.resultant_deriv hdeg
      have hcop : IsUnit (Polynomial.resultant
          (Matrix.diagonal (fun i : Fin n ↦ 2 * (i.1 : ℝ))).charpoly
          (Matrix.diagonal (fun i : Fin n ↦ 2 * (i.1 : ℝ))).charpoly.derivative) :=
        (Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).2 hsep
      rw [Matrix.discr] at hdiscr_ev
      rw [Polynomial.natDegree_derivative, hres, ← hdiscr_ev, mul_zero, isUnit_zero_iff] at hcop
      exact zero_ne_one hcop
  · intro A hA_ne
    have hdiscrA : (A + Aᵀ).discr ≠ 0 := by
      have hev_M : M_gen.map (MvPolynomial.eval (fun q : Fin n × Fin n ↦ A q.1 q.2)) = A + Aᵀ := by
        ext i j; simp [M_gen]
      have hdiscr_ev : MvPolynomial.eval (fun q : Fin n × Fin n ↦ A q.1 q.2) M_gen.discr =
          (A + Aᵀ).discr := by
        rw [ringHom_map_matrix_discr, hev_M]
      rwa [← hdiscr_ev]
    have hsep_sum : (A + Aᵀ).charpoly.Separable := by
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · subst hn0
        have hzero : A + Aᵀ = Matrix.diagonal (fun _ : Fin 0 ↦ (0 : ℝ)) := by
          ext i; exact Fin.elim0 i
        rw [hzero, Matrix.charpoly_diagonal, Finset.univ_eq_empty, Finset.prod_empty]
        exact Polynomial.separable_one
      · have hdeg : 0 < (A + Aᵀ).charpoly.degree := by
          rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic _).ne_zero,
            Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          exact Nat.cast_pos.2 hnpos
        have hres := Polynomial.resultant_deriv hdeg
        have hlc : (A + Aᵀ).charpoly.leadingCoeff = 1 := Matrix.charpoly_monic _
        have hunit :
            IsUnit (Polynomial.resultant (A + Aᵀ).charpoly (A + Aᵀ).charpoly.derivative) := by
          rw [Polynomial.natDegree_derivative, hres, hlc, mul_one]
          exact IsUnit.mul (IsUnit.pow _ isUnit_neg_one) (Ne.isUnit hdiscrA)
        exact (Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).1 hunit
    set S : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (A + Aᵀ)
    have hS_symm : S.IsSymm := by
      ext i j; simp [S, add_comm]
    have hS_herm : S.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS_symm
    let Q : Matrix (Fin n) (Fin n) ℝ := (hS_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      have hstar : star Q = Qᵀ := rfl
      rw [← hstar]
      exact Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
    have hS_decomp : S = Q * Matrix.diagonal hS_herm.eigenvalues * Qᵀ := by
      have hspec := hS_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hspec
      exact hspec
    have ha : Function.Injective hS_herm.eigenvalues := by
      have hsum_eq : A + Aᵀ = 2 • S := by
        ext u v; simp [S]
      have hchar_eq : (A + Aᵀ).charpoly =
          ∏ j : Fin n, (Polynomial.X - Polynomial.C (2 * hS_herm.eigenvalues j)) := by
        conv_lhs => rw [hsum_eq, hS_decomp]
        have hconj : 2 • (Q * Matrix.diagonal hS_herm.eigenvalues * Qᵀ) =
            Q * Matrix.diagonal (fun j ↦ 2 * hS_herm.eigenvalues j) * Qᵀ := by
          ext u v
          rw [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
          split_ifs <;> ring
        rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
          (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ, Matrix.one_mul,
          Matrix.charpoly_diagonal]
      rw [hchar_eq, Polynomial.separable_prod_X_sub_C_iff] at hsep_sum
      intro i j hij
      exact hsep_sum (congrArg (fun x : ℝ ↦ 2 * x) hij)
    let mapℂ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℂ :=
      fun M ↦ M.map (algebraMap ℝ ℂ)
    have hmap_inj : Function.Injective mapℂ := by
      intro M₁ M₂ h
      ext u v
      exact (algebraMap ℝ ℂ).injective (congrFun (congrFun h u) v)
    have himg : complexStationaryPoints (flagVariety k b) A =
        mapℂ '' realStationaryPoints (flagVariety k b) S := by
      ext X
      rw [flag_complex_stationary_points hk0 hkn hk_mono hb hQ ha hS_decomp]
      simp only [Set.mem_image, flag_real_stationary_points hk0 hkn hk_mono hb hQ ha hS_decomp]
      constructor
      · rintro ⟨τ, rfl⟩
        exact ⟨_, ⟨τ, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
        exact ⟨τ, rfl⟩
    obtain ⟨hfin, hcard⟩ := flag_real_stationary_points_card hk0 hkn hk_mono hb hQ ha hS_decomp
    rw [himg]
    exact ⟨hfin.image mapℂ, (Set.ncard_image_of_injective _ hmap_inj).trans hcard⟩

/-- **Theorem 3.3 (Part 2) of `arXiv:2502.10336`**:
`ED(Flag_{b_1,…,b_{p+1}}(k_1,…,k_p, n)) = (n; k_1, k_2 - k_1, …, n - k_p)`. -/
theorem flag_edDegree {p n : ℕ}
    {k : Fin (p + 2) → ℕ} (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : Function.Injective b) :
    edDegree (flagVariety (n := n) k b) =
      Nat.multinomial Finset.univ (fun j : Fin (p + 1) ↦ k j.succ - k j.castSucc) :=
  edDegree_eq_of_hasZariskiGenericEDDegree (flag_hasZariskiGenericEDDegree hk0 hkn hk_mono hb)

end ComplexEDDegree

end Papers.arxiv_2502_10336
