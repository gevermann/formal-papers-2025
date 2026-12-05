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

public import Papers.arxiv_2502_10336.FlagEDDegree

import Mathlib.Order.Fin.Basic

/-!
# Nearest Point on the Flag Manifold and Trace-Equation Necessity (Section 3)

This module formalizes Corollary 3.5 and the higher power-trace necessity counterexample from
Section 2 `(i)` / Section 3 of Lai, Lim, and Ye, *Euclidean distance degree in manifold
optimization* (`arXiv:2502.10336`):
* **Corollary 3.5 (`flag_nearest_point`)**: unique global minimizer
  `Q * diag(b_1 I_{k_1}, …, b_{p+1} I_{n - k_p}) * Qᵀ` of `‖A - X‖²` on
  `Flag_{b_1,…,b_{p+1}}(k_1,…,k_p, n)` when `a_1 > ⋯ > a_n` and `b_1 > ⋯ > b_{p+1}`.
* **Higher trace-equation counterexample (`flag_two_equation_counterexample`)**: explicit `p = 2`,
  `n = 4` witness demonstrating that `∏_{j=0}^p (X - b_{j+1} I_n) = 0` and `tr(X) = ∑ m_j b_j`
  alone do not cut out the orthogonal orbit without the higher power traces `2 ≤ r ≤ p`.
* **Non-degenerate witness (`flag_nondegenerate_witness`)**: concrete `p = 2`, `n = 4`
  joint-hypothesis instantiation of `flag_real_stationary_points_card` and `flag_nearest_point`.

## Main declarations

* `flag_nearest_point` (Corollary 3.5).
* `flag_two_equation_counterexample`.
* `flag_nondegenerate_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.10336`):
* Section `\label{sec:man}`, item `\label{it:iso}` (`flag_two_equation_counterexample`).
* Section `\label{sec:Fl}`, Corollary `\label{cor:bestflag}` (`flag_nearest_point`).

## Formalization notes

* Section 2 `(i)` and Theorem 3.3 omit the higher
  trace equations `tr(X^r) = ∑_{j=0}^p (k_{j+1} - k_j) b_{j+1}^r` for `2 ≤ r ≤ p`
  (`flag_two_equation_counterexample`). See `Papers/arxiv_2502_10336/README.md`
  (`## Formalization Notes`).
* Corollary 3.5 writes `b_1 > ⋯ > b_p` where `b_1 > ⋯ > b_{p+1}` is
  intended; `flag_nearest_point` assumes `StrictAnti b` on `Fin (p + 1)`.
  See `Papers/arxiv_2502_10336/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_10336

private theorem orthogonalGroup_transpose_mem {n : ℕ} {R : Type*} [CommRing R]
    {Q : Matrix (Fin n) (Fin n) R} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) R) :
    Qᵀ ∈ Matrix.orthogonalGroup (Fin n) R := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin n) R).mp hQ

/-! ### 1. Corollary 3.5: Unique nearest point on the flag manifold -/

section FlagNearestPoint
/-- **Corollary 3.5 of `arXiv:2502.10336` (Nearest point on a flag manifold)**:
Let `A ∈ Sym^2(ℝ^n)` have eigenvalue decomposition `A = Q * diag(a_1,…,a_n) * Qᵀ` (`Q ∈ O_n(ℝ)`)
with `a_1 > ⋯ > a_n` (`StrictAnti a`) and `b_1 > ⋯ > b_{p+1}` (`StrictAnti b`). Then
`X_* = Q * diag(b_1 I_{k_1}, …, b_{p+1} I_{n - k_p}) * Qᵀ` is the unique global minimizer of
`‖A - X‖²` (`frobeniusSq (A - X)`) over `X ∈ (flagVariety k b).realLocus`. -/
theorem flag_nearest_point {p n : ℕ}
    {k : Fin (p + 2) → ℕ} (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : StrictAnti b)
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {a : Fin n → ℝ} (ha : StrictAnti a)
    (hA_decomp : A = Q * Matrix.diagonal a * Qᵀ) :
    let X₀ := Q * flagDiagMatrix hk0 hkn hk_mono b * Qᵀ
    X₀ ∈ (flagVariety k b).realLocus ∧
      ∀ X ∈ (flagVariety k b).realLocus,
        frobeniusSq (A - X₀) ≤ frobeniusSq (A - X) ∧
          (frobeniusSq (A - X₀) = frobeniusSq (A - X) → X = X₀) := by
  classical
  set D : Matrix (Fin n) (Fin n) ℝ := flagDiagMatrix hk0 hkn hk_mono b
  let d : Fin n → ℝ := flagDiagVec hk0 hkn hk_mono b
  have hd_anti : Antitone d := by
    intro i₁ i₂ hi
    dsimp only [d]
    rw [flagDiagVec_apply, flagDiagVec_apply]
    exact hb.antitone (flagBlockIndex_monotone hk0 hkn hk_mono hi)
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  refine ⟨?_, ?_⟩
  · rw [flagVariety_realLocus_eq_orbit hk0 hkn hk_mono hb.injective]
    exact ⟨Q, hQ, rfl⟩
  · intro X hX
    rw [flagVariety_realLocus_eq_orbit hk0 hkn hk_mono hb.injective] at hX
    obtain ⟨V, hV, rfl⟩ := hX
    let W : Matrix (Fin n) (Fin n) ℝ := Qᵀ * V
    have hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      Submonoid.mul_mem _ (orthogonalGroup_transpose_mem hQ) hV
    have hWtW : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hW
    have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hW
    have hrow_sum : ∀ i : Fin n, ∑ u : Fin n, W i u ^ 2 = 1 := by
      intro i
      have hii := congrFun (congrFun hWWt i) i
      simpa [Matrix.mul_apply, sq] using hii
    have hcol_sum : ∀ u : Fin n, ∑ i : Fin n, W i u ^ 2 = 1 := by
      intro u
      have huu := congrFun (congrFun hWtW u) u
      simpa [Matrix.mul_apply, sq] using huu
    have hdist_X : frobeniusSq (A - V * D * Vᵀ) =
        frobeniusSq D - 2 * (∑ i : Fin n, ∑ u : Fin n, a i * d u * W i u ^ 2) +
          frobeniusSq (Matrix.diagonal a) := by
      have hconj : A - V * D * Vᵀ = Q * (Matrix.diagonal a - W * D * Wᵀ) * Qᵀ := by
        rw [hA_decomp]
        dsimp only [W]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        calc Q * Matrix.diagonal a * Qᵀ - V * D * Vᵀ
            = Q * Matrix.diagonal a * Qᵀ - (Q * Qᵀ) * (V * D * Vᵀ) * (Q * Qᵀ) := by
              rw [hQQt, Matrix.one_mul, Matrix.mul_one]
          _ = Q * (Matrix.diagonal a - Qᵀ * V * D * (Vᵀ * Q)) * Qᵀ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
              simp only [Matrix.mul_assoc]
      have hinner : frobeniusInner (W * D * Wᵀ) (Matrix.diagonal a) =
          ∑ i : Fin n, ∑ u : Fin n, a i * d u * W i u ^ 2 := by
        simp only [frobeniusInner_def, D, flagDiagMatrix_def, Matrix.mul_apply,
          Matrix.diagonal_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_eq_single u]
          · simp only [↓reduceIte, d]; ring
          · intro w _ hw; simp [hw]
          · intro hm; exact absurd (Finset.mem_univ u) hm
        · intro j _ hj; simp [hj.symm]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hconj, frobeniusSq_orthogonal_conj hQ hQ, frobeniusSq_sub,
        frobeniusSq_orthogonal_conj hW hW, frobeniusInner_comm, hinner]
      ring
    have hdist_X₀ : frobeniusSq (A - Q * D * Qᵀ) =
        frobeniusSq D - 2 * (∑ i : Fin n, a i * d i) + frobeniusSq (Matrix.diagonal a) := by
      have hconj : A - Q * D * Qᵀ = Q * (Matrix.diagonal a - D) * Qᵀ := by
        rw [hA_decomp, Matrix.mul_sub, Matrix.sub_mul]
      have hinner : frobeniusInner D (Matrix.diagonal a) = ∑ i : Fin n, a i * d i := by
        simp only [frobeniusInner_def, D, flagDiagMatrix_def, Matrix.diagonal_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, d]; ring
        · intro w _ hw; simp [hw.symm]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hconj, frobeniusSq_orthogonal_conj hQ hQ, frobeniusSq_sub, frobeniusInner_comm, hinner]
      ring
    have habel : ∀ (x : Fin n → ℝ),
        (∀ i : Fin n, x i = x ⟨n - 1, Nat.sub_lt (Fin.pos i) zero_lt_one⟩ +
          ∑ r : Fin (n - 1), (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) *
            if i.1 ≤ r.1 then (1 : ℝ) else 0) := by
      intro x i
      have hn_pos : 0 < n := Fin.pos i
      let y : ℕ → ℝ := fun m ↦ if hm : m < n then x ⟨m, hm⟩ else 0
      have hy_eq : ∀ (m : ℕ) (hm : m < n), y m = x ⟨m, hm⟩ := fun m hm ↦ by simp [y, hm]
      have hteles : ∑ r : Fin (n - 1), (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) *
          (if i.1 ≤ r.1 then (1 : ℝ) else 0) =
          ∑ r ∈ Finset.Ico i.1 (n - 1), (y r - y (r + 1)) := by
        have hIco : Finset.Ico i.1 (n - 1) =
            (Finset.range (n - 1)).filter (fun r ↦ i.1 ≤ r) := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
        rw [hIco, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hy_eq r.1 (by omega), hy_eq (r.1 + 1) (by omega)]
        split_ifs <;> ring
      rw [hteles]
      have hsum_Ico : ∀ m : ℕ, i.1 ≤ m → m ≤ n - 1 →
          y m + ∑ r ∈ Finset.Ico i.1 m, (y r - y (r + 1)) = x i := by
        intro m him hmn
        induction m with
        | zero =>
          have hi0 : i = ⟨0, hn_pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero him)
          subst hi0; simp [hy_eq 0 hn_pos]
        | succ m ihm =>
          rcases eq_or_lt_of_le him with h_eq | hlt
          · have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext h_eq
            rw [hi_eq, Finset.Ico_self, Finset.sum_empty, add_zero, hy_eq (m + 1) (by omega)]
          · rw [Finset.sum_Ico_succ_top (by omega)]
            have hlin := ihm (by omega) (by omega)
            linarith
      have hfinal := (hsum_Ico (n - 1) (Nat.le_sub_one_of_lt i.2) (le_refl _)).symm
      rwa [hy_eq (n - 1) (Nat.sub_lt hn_pos zero_lt_one)] at hfinal
    have hdiff_inner : (∑ i : Fin n, a i * d i) -
        (∑ i : Fin n, ∑ u : Fin n, a i * d u * W i u ^ 2) =
        ∑ r : Fin (n - 1), ∑ s : Fin (n - 1),
          (a ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩) *
          (d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩) *
          (((min r.1 s.1 + 1 : ℕ) : ℝ) -
            ∑ i : Fin n, ∑ u : Fin n,
              if i.1 ≤ r.1 ∧ u.1 ≤ s.1 then W i u ^ 2 else 0) := by
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · subst hn0; simp
      · let last : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
        have hLHS : (∑ i : Fin n, a i * d i) -
            (∑ i : Fin n, ∑ u : Fin n, a i * d u * W i u ^ 2) =
            ∑ i : Fin n, ∑ u : Fin n,
              (a i - a last) * (d u - d last) * ((if i = u then (1 : ℝ) else 0) - W i u ^ 2) := by
          have h1 : ∑ i : Fin n, ∑ u : Fin n,
              (a i - a last) * (d u - d last) * (if i = u then (1 : ℝ) else 0) =
              ∑ i : Fin n, (a i - a last) * (d i - d last) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro u _ hu; simp [hu.symm]
            · intro hm; exact absurd (Finset.mem_univ i) hm
          have h2 : ∑ i : Fin n, ∑ u : Fin n,
              (a i - a last) * (d u - d last) * W i u ^ 2 =
              (∑ i : Fin n, ∑ u : Fin n, a i * d u * W i u ^ 2) -
              (∑ i : Fin n, a i) * d last - a last * (∑ u : Fin n, d u) +
              (n : ℝ) * a last * d last := by
            have hexp : ∀ i u : Fin n,
                (a i - a last) * (d u - d last) * W i u ^ 2 =
                a i * d u * W i u ^ 2 - (a i * d last) * W i u ^ 2 -
                  (a last * d u) * W i u ^ 2 + (a last * d last) * W i u ^ 2 := fun i u ↦ by ring
            simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            have hs1 : ∑ i : Fin n, ∑ u : Fin n, (a i * d last) * W i u ^ 2 =
                (∑ i : Fin n, a i) * d last := by
              simp_rw [← Finset.mul_sum, hrow_sum, mul_one, Finset.sum_mul]
            have hs2 : ∑ i : Fin n, ∑ u : Fin n, (a last * d u) * W i u ^ 2 =
                a last * (∑ u : Fin n, d u) := by
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, hcol_sum, mul_one]
              rw [← Finset.mul_sum]
            have hs3 : ∑ i : Fin n, ∑ u : Fin n, (a last * d last) * W i u ^ 2 =
                (n : ℝ) * a last * d last := by
              have hinner_sum : ∀ i : Fin n,
                  ∑ u : Fin n, (a last * d last) * W i u ^ 2 = a last * d last :=
                fun i ↦ by rw [← Finset.mul_sum, hrow_sum i, mul_one]
              simp_rw [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              ring
            rw [hs1, hs2, hs3]
          have h3 : ∑ i : Fin n, (a i - a last) * (d i - d last) =
              (∑ i : Fin n, a i * d i) - (∑ i : Fin n, a i) * d last -
              a last * (∑ u : Fin n, d u) + (n : ℝ) * a last * d last := by
            have hexp : ∀ i : Fin n, (a i - a last) * (d i - d last) =
                a i * d i - a i * d last - a last * d i + a last * d last := fun i ↦ by ring
            simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
              ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp_rw [mul_sub ((a _ - a last) * (d _ - d last)), Finset.sum_sub_distrib]
          rw [h1, h2, h3]; ring
        rw [hLHS]
        have ha_sub : ∀ i : Fin n, a i - a last =
            ∑ r : Fin (n - 1), (a ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩) *
              if i.1 ≤ r.1 then (1 : ℝ) else 0 := fun i ↦ sub_eq_of_eq_add' (habel a i)
        have hd_sub : ∀ u : Fin n, d u - d last =
            ∑ s : Fin (n - 1), (d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩) *
              if u.1 ≤ s.1 then (1 : ℝ) else 0 := fun u ↦ sub_eq_of_eq_add' (habel d u)
        simp_rw [ha_sub, hd_sub]
        have hswap : ∀ i u : Fin n,
            (∑ r : Fin (n - 1), (a ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩) *
              if i.1 ≤ r.1 then (1 : ℝ) else 0) *
            (∑ s : Fin (n - 1), (d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩) *
              if u.1 ≤ s.1 then (1 : ℝ) else 0) *
            ((if i = u then (1 : ℝ) else 0) - W i u ^ 2) =
            ∑ r : Fin (n - 1), ∑ s : Fin (n - 1),
              (a ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩) *
              (d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩) *
              ((if i = u ∧ i.1 ≤ r.1 ∧ u.1 ≤ s.1 then (1 : ℝ) else 0) -
                (if i.1 ≤ r.1 ∧ u.1 ≤ s.1 then W i u ^ 2 else 0)) := by
          intro i u
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hiu : i = u
          · subst hiu
            by_cases hir : i.1 ≤ r.1 <;> by_cases hus : i.1 ≤ s.1 <;> simp [hir, hus]
          · by_cases hir : i.1 ≤ r.1 <;> by_cases hus : u.1 ≤ s.1 <;> simp [hir, hus, hiu]
        simp_rw [hswap]
        have h4sum : ∑ i : Fin n, ∑ u : Fin n, ∑ r : Fin (n - 1), ∑ s : Fin (n - 1),
            (a ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩) *
            (d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩) *
            ((if i = u ∧ i.1 ≤ r.1 ∧ u.1 ≤ s.1 then (1 : ℝ) else 0) -
              (if i.1 ≤ r.1 ∧ u.1 ≤ s.1 then W i u ^ 2 else 0)) =
            ∑ r : Fin (n - 1), ∑ s : Fin (n - 1), ∑ i : Fin n, ∑ u : Fin n,
              (a ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩) *
              (d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩) *
              ((if i = u ∧ i.1 ≤ r.1 ∧ u.1 ≤ s.1 then (1 : ℝ) else 0) -
                (if i.1 ≤ r.1 ∧ u.1 ≤ s.1 then W i u ^ 2 else 0)) := by
          calc _ = ∑ p : Fin n × Fin n, ∑ q : Fin (n - 1) × Fin (n - 1),
                (a ⟨q.1.1, by omega⟩ - a ⟨q.1.1 + 1, by omega⟩) *
                (d ⟨q.2.1, by omega⟩ - d ⟨q.2.1 + 1, by omega⟩) *
                ((if p.1 = p.2 ∧ p.1.1 ≤ q.1.1 ∧ p.2.1 ≤ q.2.1 then (1 : ℝ) else 0) -
                  (if p.1.1 ≤ q.1.1 ∧ p.2.1 ≤ q.2.1 then W p.1 p.2 ^ 2 else 0)) := by
                  simp_rw [Fintype.sum_prod_type]
            _ = ∑ q : Fin (n - 1) × Fin (n - 1), ∑ p : Fin n × Fin n, _ := Finset.sum_comm
            _ = _ := by simp_rw [Fintype.sum_prod_type]
        rw [h4sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        have hfactor : ∑ i : Fin n, ∑ u : Fin n,
            (a ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩) *
            (d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩) *
            ((if i = u ∧ i.1 ≤ r.1 ∧ u.1 ≤ s.1 then (1 : ℝ) else 0) -
              (if i.1 ≤ r.1 ∧ u.1 ≤ s.1 then W i u ^ 2 else 0)) =
            (a ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩) *
            (d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩) *
            (∑ i : Fin n, ∑ u : Fin n,
              ((if i = u ∧ i.1 ≤ r.1 ∧ u.1 ≤ s.1 then (1 : ℝ) else 0) -
                (if i.1 ≤ r.1 ∧ u.1 ≤ s.1 then W i u ^ 2 else 0))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum]
        rw [hfactor]
        congr 1
        simp_rw [Finset.sum_sub_distrib]
        congr 1
        have hdiag_cnt : ∑ i : Fin n, ∑ u : Fin n,
            (if i = u ∧ i.1 ≤ r.1 ∧ u.1 ≤ s.1 then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun i : Fin n ↦ i.1 ≤ min r.1 s.1).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · by_cases hm : i.1 ≤ min r.1 s.1
            · have h1 : i.1 ≤ r.1 := le_trans hm (Nat.min_le_left _ _)
              have h2 : i.1 ≤ s.1 := le_trans hm (Nat.min_le_right _ _)
              simp [hm, h1, h2]
            · have hnot : ¬(i.1 ≤ r.1 ∧ i.1 ≤ s.1) := fun h ↦ hm (Nat.le_min.2 h)
              simp [hm, hnot]
          · intro u _ hu; simp [hu.symm]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [hdiag_cnt]
        congr 1
        have hcard_min : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ min r.1 s.1).card =
            min r.1 s.1 + 1 := by
          have hlt : min r.1 s.1 + 1 ≤ n := by have := r.2; omega
          rw [← Fintype.card_fin (min r.1 s.1 + 1)]
          refine Finset.card_bij
            (t := (Finset.univ : Finset (Fin (min r.1 s.1 + 1))))
            (fun i hi ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun m _ ↦ ⟨⟨m.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
              Nat.lt_succ_iff.1 m.2⟩, by ext; rfl⟩)
        exact hcard_min
    have hbound : ∀ r s : Fin (n - 1),
        ∑ i : Fin n, ∑ u : Fin n, (if i.1 ≤ r.1 ∧ u.1 ≤ s.1 then W i u ^ 2 else 0) ≤
          ((min r.1 s.1 + 1 : ℕ) : ℝ) := by
      intro r s
      have hle_r : ∑ i : Fin n, ∑ u : Fin n,
          (if i.1 ≤ r.1 ∧ u.1 ≤ s.1 then W i u ^ 2 else 0) ≤ ((r.1 + 1 : ℕ) : ℝ) := by
        calc _ ≤ ∑ i : Fin n, ∑ u : Fin n, (if i.1 ≤ r.1 then W i u ^ 2 else 0) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
              split_ifs with h1 h2
              · exact le_refl _
              · exact absurd h1.1 h2
              · exact sq_nonneg _
              · exact le_refl _
          _ = ∑ i : Fin n, (if i.1 ≤ r.1 then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs with hi
              · exact hrow_sum i
              · simp
          _ = ((Finset.univ.filter fun i : Fin n ↦ i.1 ≤ r.1).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
          _ = ((r.1 + 1 : ℕ) : ℝ) := by
              congr 1; rw [← Fintype.card_fin (r.1 + 1)]
              refine Finset.card_bij
                (t := (Finset.univ : Finset (Fin (r.1 + 1))))
                (fun i hi ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.mem_filter.1 hi).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
                (fun m _ ↦ ⟨⟨m.1, by have := r.2; omega⟩,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 m.2⟩, by ext; rfl⟩)
      have hle_s : ∑ i : Fin n, ∑ u : Fin n,
          (if i.1 ≤ r.1 ∧ u.1 ≤ s.1 then W i u ^ 2 else 0) ≤ ((s.1 + 1 : ℕ) : ℝ) := by
        calc _ ≤ ∑ i : Fin n, ∑ u : Fin n, (if u.1 ≤ s.1 then W i u ^ 2 else 0) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
              split_ifs with h1 h2
              · exact le_refl _
              · exact absurd h1.2 h2
              · exact sq_nonneg _
              · exact le_refl _
          _ = ∑ u : Fin n, ∑ i : Fin n, (if u.1 ≤ s.1 then W i u ^ 2 else 0) := Finset.sum_comm
          _ = ∑ u : Fin n, (if u.1 ≤ s.1 then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              split_ifs with hu
              · exact hcol_sum u
              · simp
          _ = ((Finset.univ.filter fun u : Fin n ↦ u.1 ≤ s.1).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
          _ = ((s.1 + 1 : ℕ) : ℝ) := by
              congr 1; rw [← Fintype.card_fin (s.1 + 1)]
              refine Finset.card_bij
                (t := (Finset.univ : Finset (Fin (s.1 + 1))))
                (fun u hu ↦ ⟨u.1, Nat.lt_succ_of_le (Finset.mem_filter.1 hu).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun u₁ _ u₂ _ h ↦ Fin.ext (Fin.mk.inj h))
                (fun m _ ↦ ⟨⟨m.1, by have := s.2; omega⟩,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 m.2⟩, by ext; rfl⟩)
      rcases le_total r.1 s.1 with hrs | hsr
      · rwa [Nat.min_eq_left hrs]
      · rwa [Nat.min_eq_right hsr]
    have hterm_nonneg : ∀ r s : Fin (n - 1),
        0 ≤ (a ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩) *
          (d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩) *
          (((min r.1 s.1 + 1 : ℕ) : ℝ) -
            ∑ i : Fin n, ∑ u : Fin n, if i.1 ≤ r.1 ∧ u.1 ≤ s.1 then W i u ^ 2 else 0) := by
      intro r s
      have ha_pos : 0 < a ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩ :=
        sub_pos.2 (ha (Fin.mk_lt_mk.2 (Nat.lt_succ_self r.1)))
      have hd_nonneg : 0 ≤ d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩ :=
        sub_nonneg.2 (hd_anti (Fin.mk_le_mk.2 (Nat.le_succ s.1)))
      exact mul_nonneg (mul_nonneg (le_of_lt ha_pos) hd_nonneg) (sub_nonneg.2 (hbound r s))
    have hnonneg : 0 ≤ (∑ i : Fin n, a i * d i) -
        (∑ i : Fin n, ∑ u : Fin n, a i * d u * W i u ^ 2) := by
      rw [hdiff_inner]
      exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ hterm_nonneg r s
    refine ⟨by rw [hdist_X₀, hdist_X]; linarith, ?_⟩
    intro heq
    rw [hdist_X₀, hdist_X] at heq
    have hzero_sum : (∑ i : Fin n, a i * d i) -
        (∑ i : Fin n, ∑ u : Fin n, a i * d u * W i u ^ 2) = 0 := by linarith
    rw [hdiff_inner] at hzero_sum
    have hterm_zero : ∀ r s : Fin (n - 1),
        (a ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩) *
        (d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩) *
        (((min r.1 s.1 + 1 : ℕ) : ℝ) -
          ∑ i : Fin n, ∑ u : Fin n, if i.1 ≤ r.1 ∧ u.1 ≤ s.1 then W i u ^ 2 else 0) = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ hterm_nonneg r s)).1 hzero_sum
      intro r s
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ ↦ hterm_nonneg r s')).1
        (hall r (Finset.mem_univ r)) s (Finset.mem_univ s)
    have hcard_le : ∀ s : Fin (n - 1),
        (Finset.univ.filter fun a' : Fin n ↦ a'.1 ≤ s.1).card = s.1 + 1 := by
      intro s
      rw [← Fintype.card_fin (s.1 + 1)]
      refine Finset.card_bij
        (t := (Finset.univ : Finset (Fin (s.1 + 1))))
        (fun a' ha' ↦ ⟨a'.1, Nat.lt_succ_of_le (Finset.mem_filter.1 ha').2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun m _ ↦ ⟨⟨m.1, by have := s.2; omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 m.2⟩, by ext; rfl⟩)
    -- Whenever `d s > d (s + 1)`, taking `r = s` forces `W i u = 0` for `(i ≤ s ↔ ¬ u ≤ s)`.
    have hW_block : ∀ i u : Fin n, d i ≠ d u → W i u = 0 := by
      intro i u hdiu
      suffices hsq : W i u ^ 2 = 0 by exact sq_eq_zero_iff.1 hsq
      rcases lt_or_gt_of_ne (fun h : i.1 = u.1 ↦ hdiu (congrArg d (Fin.ext h))) with hlt | hgt
      · have hex_s : ∃ s : Fin (n - 1), i.1 ≤ s.1 ∧ s.1 < u.1 ∧
            d ⟨s.1, by omega⟩ ≠ d ⟨s.1 + 1, by omega⟩ := by
          by_contra hall
          push Not at hall
          have hchain : ∀ m : ℕ, (hm : m < n) → i.1 ≤ m → m ≤ u.1 → d i = d ⟨m, hm⟩ := by
            intro m hm him hmu
            induction m with
            | zero => exact congrArg d (Fin.ext (Nat.eq_zero_of_le_zero him))
            | succ m ihm =>
              rcases eq_or_lt_of_le him with h_eq | hlt'
              · exact congrArg d (Fin.ext h_eq)
              · have hstep := hall ⟨m, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                dsimp only at hstep
                exact (ihm (by omega) (by omega) (by omega)).trans hstep
          exact hdiu (hchain u.1 u.2 (le_of_lt hlt) (le_refl _))
        obtain ⟨s, his, hsu, hds⟩ := hex_s
        have htz := hterm_zero s s
        have ha_ne : a ⟨s.1, by omega⟩ - a ⟨s.1 + 1, by omega⟩ ≠ 0 :=
          sub_ne_zero.2 (ne_of_gt (ha (Fin.mk_lt_mk.2 (Nat.lt_succ_self s.1))))
        have hd_ne : d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩ ≠ 0 := sub_ne_zero.2 hds
        have hbox : ∑ a' : Fin n, ∑ c' : Fin n,
            (if a'.1 ≤ s.1 ∧ c'.1 ≤ s.1 then W a' c' ^ 2 else 0) = ((s.1 + 1 : ℕ) : ℝ) := by
          have hz := (mul_eq_zero.1 htz).resolve_left (mul_ne_zero ha_ne hd_ne)
          simp only [min_self] at hz; linarith
        have hrow_s : ∑ a' : Fin n, (if a'.1 ≤ s.1 then ∑ c' : Fin n, W a' c' ^ 2 else 0) =
            ((s.1 + 1 : ℕ) : ℝ) := by
          have hs_sum : ∑ a' : Fin n, (if a'.1 ≤ s.1 then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun a' : Fin n ↦ a'.1 ≤ s.1).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun a' _ ↦ by split_ifs <;> simp
          rw [← hcard_le s, ← hs_sum]
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          split_ifs with ha'
          · exact hrow_sum a'
          · rfl
        have htail_zero : ∑ a' : Fin n, ∑ c' : Fin n,
            (if a'.1 ≤ s.1 ∧ ¬c'.1 ≤ s.1 then W a' c' ^ 2 else 0) = 0 := by
          have hsplit : ∀ a' c' : Fin n,
              (if a'.1 ≤ s.1 then W a' c' ^ 2 else 0) =
              (if a'.1 ≤ s.1 ∧ c'.1 ≤ s.1 then W a' c' ^ 2 else 0) +
              (if a'.1 ≤ s.1 ∧ ¬c'.1 ≤ s.1 then W a' c' ^ 2 else 0) := by
            intro a' c'
            by_cases h1 : a'.1 ≤ s.1 <;> by_cases h2 : c'.1 ≤ s.1 <;> simp [h1, h2]
          have h1 : ∑ a' : Fin n, ∑ c' : Fin n, (if a'.1 ≤ s.1 then W a' c' ^ 2 else 0) =
              ((s.1 + 1 : ℕ) : ℝ) := by
            rw [← hrow_s]; refine Finset.sum_congr rfl fun a' _ ↦ ?_; split_ifs <;> simp
          simp_rw [hsplit, Finset.sum_add_distrib] at h1; linarith
        have hnonneg_tail : ∀ a' ∈ (Finset.univ : Finset (Fin n)),
            0 ≤ ∑ c' : Fin n, (if a'.1 ≤ s.1 ∧ ¬c'.1 ≤ s.1 then W a' c' ^ 2 else 0) :=
          fun a' _ ↦ Finset.sum_nonneg fun c' _ ↦ by split_ifs <;> positivity
        have hi_row := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_tail).1 htail_zero i
          (Finset.mem_univ i)
        have hiu_entry := (Finset.sum_eq_zero_iff_of_nonneg
          (fun c' _ ↦ by split_ifs <;> positivity)).1 hi_row u (Finset.mem_univ u)
        simpa [his, show ¬u.1 ≤ s.1 by omega] using hiu_entry
      · have hex_s : ∃ s : Fin (n - 1), u.1 ≤ s.1 ∧ s.1 < i.1 ∧
            d ⟨s.1, by omega⟩ ≠ d ⟨s.1 + 1, by omega⟩ := by
          by_contra hall
          push Not at hall
          have hchain : ∀ m : ℕ, (hm : m < n) → u.1 ≤ m → m ≤ i.1 → d u = d ⟨m, hm⟩ := by
            intro m hm hum hmi
            induction m with
            | zero => exact congrArg d (Fin.ext (Nat.eq_zero_of_le_zero hum))
            | succ m ihm =>
              rcases eq_or_lt_of_le hum with h_eq | hlt'
              · exact congrArg d (Fin.ext h_eq)
              · have hstep := hall ⟨m, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                dsimp only at hstep
                exact (ihm (by omega) (by omega) (by omega)).trans hstep
          exact hdiu (hchain i.1 i.2 (le_of_lt hgt) (le_refl _)).symm
        obtain ⟨s, hus, hsi, hds⟩ := hex_s
        have htz := hterm_zero s s
        have ha_ne : a ⟨s.1, by omega⟩ - a ⟨s.1 + 1, by omega⟩ ≠ 0 :=
          sub_ne_zero.2 (ne_of_gt (ha (Fin.mk_lt_mk.2 (Nat.lt_succ_self s.1))))
        have hd_ne : d ⟨s.1, by omega⟩ - d ⟨s.1 + 1, by omega⟩ ≠ 0 := sub_ne_zero.2 hds
        have hbox : ∑ a' : Fin n, ∑ c' : Fin n,
            (if a'.1 ≤ s.1 ∧ c'.1 ≤ s.1 then W a' c' ^ 2 else 0) = ((s.1 + 1 : ℕ) : ℝ) := by
          have hz := (mul_eq_zero.1 htz).resolve_left (mul_ne_zero ha_ne hd_ne)
          simp only [min_self] at hz; linarith
        have hcol_s : ∑ c' : Fin n, (if c'.1 ≤ s.1 then ∑ a' : Fin n, W a' c' ^ 2 else 0) =
            ((s.1 + 1 : ℕ) : ℝ) := by
          have hs_sum : ∑ c' : Fin n, (if c'.1 ≤ s.1 then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun c' : Fin n ↦ c'.1 ≤ s.1).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun c' _ ↦ by split_ifs <;> simp
          rw [← hcard_le s, ← hs_sum]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          split_ifs with hc'
          · exact hcol_sum c'
          · rfl
        have htail_zero : ∑ a' : Fin n, ∑ c' : Fin n,
            (if ¬a'.1 ≤ s.1 ∧ c'.1 ≤ s.1 then W a' c' ^ 2 else 0) = 0 := by
          have hsplit : ∀ a' c' : Fin n,
              (if c'.1 ≤ s.1 then W a' c' ^ 2 else 0) =
              (if a'.1 ≤ s.1 ∧ c'.1 ≤ s.1 then W a' c' ^ 2 else 0) +
              (if ¬a'.1 ≤ s.1 ∧ c'.1 ≤ s.1 then W a' c' ^ 2 else 0) := by
            intro a' c'
            by_cases h1 : a'.1 ≤ s.1 <;> by_cases h2 : c'.1 ≤ s.1 <;> simp [h1, h2]
          have h1 : ∑ a' : Fin n, ∑ c' : Fin n, (if c'.1 ≤ s.1 then W a' c' ^ 2 else 0) =
              ((s.1 + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_comm, ← hcol_s]
            refine Finset.sum_congr rfl fun c' _ ↦ ?_; split_ifs <;> simp
          simp_rw [hsplit, Finset.sum_add_distrib] at h1; linarith
        have hnonneg_tail : ∀ a' ∈ (Finset.univ : Finset (Fin n)),
            0 ≤ ∑ c' : Fin n, (if ¬a'.1 ≤ s.1 ∧ c'.1 ≤ s.1 then W a' c' ^ 2 else 0) :=
          fun a' _ ↦ Finset.sum_nonneg fun c' _ ↦ by split_ifs <;> positivity
        have hi_row := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_tail).1 htail_zero i
          (Finset.mem_univ i)
        have hiu_entry := (Finset.sum_eq_zero_iff_of_nonneg
          (fun c' _ ↦ by split_ifs <;> positivity)).1 hi_row u (Finset.mem_univ u)
        simpa [hus, show ¬i.1 ≤ s.1 by omega] using hiu_entry
    have hWD_comm : W * D = D * W := by
      ext i u
      simp only [Matrix.mul_apply, D, flagDiagMatrix_def, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single u, Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        by_cases hdu : d i = d u
        · dsimp only [d] at hdu; rw [hdu]; ring
        · simp [hW_block i u hdu]
      · intro w _ hwi; simp [hwi.symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
      · intro w _ hwu; simp [hwu]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    have hWDWt : W * D * Wᵀ = D := by
      rw [hWD_comm, Matrix.mul_assoc, hWWt, Matrix.mul_one]
    calc V * D * Vᵀ
        = (Q * Qᵀ) * (V * D * Vᵀ) * (Q * Qᵀ) := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (W * D * Wᵀ) * Qᵀ := by
          dsimp only [W]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = Q * D * Qᵀ := by rw [hWDWt]

end FlagNearestPoint

/-! ### 4. Counterexample showing necessity of higher trace equations (`2 ≤ r ≤ p`) -/

section HigherTraceNecessity

/-- **Counterexample for `p = 2` without higher trace equations**:
For `p = 2`, `n = 4`, `(k_1, k_2) = (1, 2)`, and `(b_1, b_2, b_3) = (0, 1, 2)`, the matrix
`X₀ = diag(1, 1, 1, 2)` is real symmetric, satisfies `(X₀ - 0·I)(X₀ - 1·I)(X₀ - 2·I) = 0`, and
satisfies the linear trace equation `tr(X₀) = 5 = 1·0 + 1·1 + 2·2`, yet `X₀` does NOT belong to
the isospectral flag manifold `Flag_{0,1,2}(1, 2, 4)` (whose elements have `tr(X^2) = 9`, whereas
`tr(X₀^2) = 7`), and consequently fails `X₀ ∈ (flagVariety k b).realLocus`. -/
theorem flag_two_equation_counterexample :
    let k : Fin 4 → ℕ := ![0, 1, 2, 4]
    let b : Fin 3 → ℝ := ![0, 1, 2]
    let X₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 1, 2]
    X₀.IsSymm ∧
      finOrderedProd (fun j : Fin 3 ↦ X₀ - b j • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 0 ∧
      X₀.trace = ∑ j : Fin 3, ((k j.succ - k j.castSucc : ℕ) : ℝ) * b j ∧
      (X₀ ^ 2).trace ≠ ∑ j : Fin 3, ((k j.succ - k j.castSucc : ℕ) : ℝ) * b j ^ 2 ∧
      X₀ ∉ (flagVariety k b).realLocus := by
  intro k b X₀
  refine ⟨Matrix.isSymm_diagonal _, ?_, ?_, ?_, ?_⟩
  · rw [finOrderedProd_def, List.finRange_succ, List.finRange_succ, List.finRange_succ,
      List.finRange_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₀, b, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]
  · simp [X₀, k, b, Matrix.trace_diagonal, Fin.sum_univ_four, Fin.sum_univ_three]
    norm_num
  · simp only [X₀, k, b, Matrix.diagonal_pow, Matrix.trace_diagonal, Fin.sum_univ_four,
      Fin.sum_univ_three]
    norm_num
  · intro hmem
    have htr2 := hmem (flagTracePoly k b 2)
      (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨2, by simp, rfl⟩)))
    rw [flagTracePoly_def, map_sub, MvPolynomial.eval_C, sub_eq_zero] at htr2
    simp only [Matrix.trace, Matrix.diag_apply, pow_two, Matrix.mul_apply, Matrix.of_apply,
      X₀, k, b, Matrix.diagonal_apply, Fin.sum_univ_four] at htr2
    rw [Fin.sum_univ_three] at htr2
    norm_num at htr2

end HigherTraceNecessity

/-! ### 5. Non-degenerate joint-hypothesis witness (`p = 2`, `n = 4`) -/

section NonDegenerateWitness

/-- Non-degenerate joint-hypothesis witness (`p = 2`, `n = 4`, `(k_1, k_2) = (1, 2)`,
`b = (3, 2, 1)`, `A = diag(5, 4, 2, 1)`, `Q = I_4`) instantiating both
`flag_real_stationary_points_card` (yielding `(4; 1, 1, 2) = 12` real stationary points) and
`flag_nearest_point` (showing that `X₀ = diag(3, 2, 1, 1)` is the unique global minimizer of
`‖A - X‖²` on `(flagVariety k b).realLocus`). -/
theorem flag_nondegenerate_witness :
    let k : Fin 4 → ℕ := ![0, 1, 2, 4]
    let b : Fin 3 → ℝ := ![3, 2, 1]
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![5, 4, 2, 1]
    let X₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![3, 2, 1, 1]
    (realStationaryPoints (flagVariety k b) A).Finite ∧
      (realStationaryPoints (flagVariety k b) A).ncard = 12 ∧
      X₀ ∈ (flagVariety k b).realLocus ∧
      ∀ X ∈ (flagVariety k b).realLocus,
        frobeniusSq (A - X₀) ≤ frobeniusSq (A - X) ∧
          (frobeniusSq (A - X₀) = frobeniusSq (A - X) → X = X₀) := by
  intro k b A X₀
  let a : Fin 4 → ℝ := ![5, 4, 2, 1]
  have hk0 : k 0 = 0 := rfl
  have hkn : k (Fin.last 3) = 4 := rfl
  have hk_mono : Monotone k :=
    Fin.monotone_iff_le_succ.2 fun i ↦ by
      fin_cases i
      · change (0 : ℕ) ≤ 1; decide
      · change (1 : ℕ) ≤ 2; decide
      · change (2 : ℕ) ≤ 4; decide
  have hb : StrictAnti b :=
    Fin.strictAnti_iff_succ_lt.2 fun i ↦ by
      fin_cases i
      · change (2 : ℝ) < 3; norm_num
      · change (1 : ℝ) < 2; norm_num
  have ha : StrictAnti a :=
    Fin.strictAnti_iff_succ_lt.2 fun i ↦ by
      fin_cases i
      · change (4 : ℝ) < 5; norm_num
      · change (2 : ℝ) < 4; norm_num
      · change (1 : ℝ) < 2; norm_num
  have hQ : (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
    OneMemClass.one_mem _
  have hA_decomp : A = (1 : Matrix (Fin 4) (Fin 4) ℝ) * Matrix.diagonal a *
      (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ := by
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hmult : Nat.multinomial Finset.univ (fun j : Fin 3 ↦ k j.succ - k j.castSucc) = 12 := by
    let w : Fin 3 → ℕ := fun j ↦ k j.succ - k j.castSucc
    have hspec := Nat.multinomial_spec Finset.univ w
    have hsum : ∑ j : Fin 3, w j = 4 := by
      rw [Fin.sum_univ_three]
      change (1 - 0) + (2 - 1) + (4 - 2) = 4
      decide
    have hprod : ∏ j : Fin 3, Nat.factorial (w j) = 2 := by
      rw [Fin.prod_univ_three]
      change Nat.factorial (1 - 0) * Nat.factorial (2 - 1) * Nat.factorial (4 - 2) = 2
      decide
    rw [hsum, hprod] at hspec
    have h4 : Nat.factorial 4 = 24 := by decide
    rw [h4] at hspec
    change Nat.multinomial Finset.univ w = 12
    omega
  have hX₀ : (1 : Matrix (Fin 4) (Fin 4) ℝ) * flagDiagMatrix hk0 hkn hk_mono b *
      (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ = X₀ := by
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, flagDiagMatrix_def]
    dsimp only [X₀]
    congr 1
    funext i
    rw [flagDiagVec_apply]
    fin_cases i
    · exact congrArg b ((flagBlockIndex_eq_iff hk0 hkn hk_mono 0 0).2
        (by change 0 ≤ 0 ∧ 0 < 1; decide))
    · exact congrArg b ((flagBlockIndex_eq_iff hk0 hkn hk_mono 1 1).2
        (by change 1 ≤ 1 ∧ 1 < 2; decide))
    · exact congrArg b ((flagBlockIndex_eq_iff hk0 hkn hk_mono 2 2).2
        (by change 2 ≤ 2 ∧ 2 < 4; decide))
    · exact congrArg b ((flagBlockIndex_eq_iff hk0 hkn hk_mono 3 2).2
        (by change 2 ≤ 3 ∧ 3 < 4; decide))
  have hcard := flag_real_stationary_points_card hk0 hkn hk_mono hb.injective hQ ha.injective
    hA_decomp
  have hnear := flag_nearest_point hk0 hkn hk_mono hb hQ ha hA_decomp
  dsimp only at hnear
  rw [hX₀] at hnear
  exact ⟨hcard.1, hcard.2.trans hmult, hnear.1, hnear.2⟩

end NonDegenerateWitness

end Papers.arxiv_2502_10336
