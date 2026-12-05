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

public import Papers.arxiv_2502_10336.EuclideanDistance
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Isospectral Model of the Flag Manifold (Section 2 `(i)`)

Formalization of the isospectral flag variety `Flag_{b_1,…,b_{p+1}}(k_1,…,k_p, n)` from
Section 2 `(i)` of Lai, Lim, and Ye, *Euclidean distance degree in manifold optimization*
(`arXiv:2502.10336`), together with the Vandermonde trace-sum machinery used in Section 3:

1. **Flag block structure and diagonal model (`flagBlockIndex`, `flagDiagVec`,
   `flagDiagMatrix`)**: for step dimensions `0 = k_0 ≤ k_1 ≤ ⋯ ≤ k_p ≤ k_{p+1} = n` and distinct
   eigenvalues `b_1, …, b_{p+1} ∈ ℝ`, the canonical block-diagonal matrix
   `D = diag(b_1 I_{k_1}, b_2 I_{k_2 - k_1}, …, b_{p+1} I_{n - k_p})`, its fiber cardinalities,
   characteristic polynomial, annihilating polynomial, and higher power traces.
2. **Isospectral model (`flagOrbit`, `flagVariety`)**: equivalence between the real orthogonal
   orbit `{V D Vᵀ : V ∈ O_n(ℝ)}` and the real affine variety defined by symmetry,
   `∏_{j=0}^p (X - b_{j+1} I_n) = 0`, and the trace equations
   `tr(X^r) = ∑_{j=0}^p (k_{j+1} - k_j) b_{j+1}^r` for `1 ≤ r ≤ p` (as well as the analogous
   characterization of the complex locus over `O_n(ℂ)`).

Algebraic normal spaces, stationary points, the multinomial ED degree, and the nearest-point
theorem are formalized in `FlagNormalSpace`, `FlagEDDegree`, and `FlagNearestPoint`.

## Main declarations

* `flagBlockIndex`, `flagDiagVec`, `flagDiagMatrix`, `flagOrbit`, `flagVariety`.
* `flagVariety_realLocus_eq_orbit`, `flagVariety_complexLocus_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.10336`):
* Section `\label{sec:man}`, item `\label{it:iso}` (`flagOrbit`, `flagVariety`,
  `flagVariety_realLocus_eq_orbit`, `flagVariety_complexLocus_iff`).

## Formalization notes

* Equation `\label{it:iso}` and Theorem 3.3 omit the higher trace
  equations `tr(X^r) = ∑_{j=0}^p (k_{j+1} - k_j) b_{j+1}^r` for `2 ≤ r ≤ p`, which are needed when
  `p ≥ 2` to fix the eigenvalue multiplicities; `flagVariety` includes `r ∈ Finset.Icc 1 p` (which
  reduces to `tr(X)` alone when `p = 1`). See `Papers/arxiv_2502_10336/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix Polynomial BigOperators

namespace Papers.arxiv_2502_10336

/-! ### 1. Ordered finite products and flag block partition -/

section FlagDiagonal

/-- Ordered product `f 0 * f 1 * ⋯ * f (m - 1)` in any monoid (used for noncommutative matrix
annihilating polynomials `∏_{j=0}^p (X - b_{j+1} I_n)`). -/
def finOrderedProd {m : ℕ} {α : Type*} [Monoid α] (f : Fin m → α) : α :=
  ((List.finRange m).map f).prod

/-- Definitional expansion of `finOrderedProd`. -/
theorem finOrderedProd_def {m : ℕ} {α : Type*} [Monoid α] (f : Fin m → α) :
    finOrderedProd f = ((List.finRange m).map f).prod :=
  rfl

theorem finOrderedProd_diagonal {m n : ℕ} {R : Type*} [CommSemiring R]
    (f : Fin m → Fin n → R) :
    finOrderedProd (fun j ↦ Matrix.diagonal (f j)) =
      Matrix.diagonal (fun i ↦ ∏ j : Fin m, f j i) := by
  unfold finOrderedProd
  induction m with
  | zero =>
    ext a c
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
      ih (fun j : Fin m ↦ f j.succ), Matrix.diagonal_mul_diagonal]
    simp_rw [Fin.prod_univ_succ]

/-- Telescoping sum of flag block widths `∑_{j=0}^p (k_{j+1} - k_j) = k_{p+1} - k_0`. -/
theorem sum_flagBlock_widths {p : ℕ} {k : Fin (p + 2) → ℕ} (hk_mono : Monotone k) :
    ∑ j : Fin (p + 1), (k j.succ - k j.castSucc) = k (Fin.last (p + 1)) - k 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_castSucc]
    have hle1 : k 0 ≤ k (Fin.last (p + 1)).castSucc := hk_mono (Fin.zero_le _)
    have hle2 : k (Fin.last (p + 1)).castSucc ≤ k (Fin.last (p + 2)) :=
      hk_mono (Fin.castSucc_le_succ _)
    have hsub := ih (k := fun m ↦ k m.castSucc)
      (fun a b hab ↦ hk_mono (Fin.castSucc_le_castSucc_iff.2 hab))
    change (∑ x : Fin (p + 1), (k x.castSucc.succ - k x.castSucc.castSucc)) +
      (k (Fin.last (p + 2)) - k (Fin.last (p + 1)).castSucc) =
      k (Fin.last (p + 2)) - k 0
    simp_rw [← Fin.castSucc_succ] at hsub ⊢
    rw [hsub, Fin.castSucc_zero]
    omega

/-- Existence of a block index `j : Fin (p + 1)` with `k j.castSucc ≤ i.1 < k j.succ` for any
monotone step sequence `0 = k 0 ≤ k 1 ≤ ⋯ ≤ k (p + 1) = n`. -/
theorem exists_flagBlockIndex {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k) (i : Fin n) :
    ∃ j : Fin (p + 1), k j.castSucc ≤ i.1 ∧ i.1 < k j.succ := by
  induction p generalizing n with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · rw [Fin.castSucc_zero, hk0]
      exact Nat.zero_le _
    · change i.1 < k (Fin.last 1)
      rw [hkn]
      exact i.2
  | succ p ih =>
    by_cases hlt : i.1 < k (Fin.last (p + 1)).castSucc
    · obtain ⟨j, hj1, hj2⟩ :=
        ih (n := k (Fin.last (p + 1)).castSucc) (k := fun r ↦ k r.castSucc)
          hk0 rfl (fun a b hab ↦ hk_mono (Fin.castSucc_le_castSucc_iff.2 hab)) ⟨i.1, hlt⟩
      exact ⟨j.castSucc, hj1, hj2⟩
    · refine ⟨Fin.last (p + 1), Nat.not_lt.1 hlt, ?_⟩
      rw [Fin.succ_last, hkn]
      exact i.2

/-- Uniqueness of the flag block index `j : Fin (p + 1)` containing `i : Fin n`. -/
theorem flagBlockIndex_unique {p n : ℕ} {k : Fin (p + 2) → ℕ} (hk_mono : Monotone k)
    {i : Fin n} {j₁ j₂ : Fin (p + 1)}
    (h₁a : k j₁.castSucc ≤ i.1) (h₁b : i.1 < k j₁.succ)
    (h₂a : k j₂.castSucc ≤ i.1) (h₂b : i.1 < k j₂.succ) :
    j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k j₁.succ ≤ k j₂.castSucc := hk_mono (Fin.succ_le_castSucc_iff.2 hlt)
    omega
  · have hle : k j₂.succ ≤ k j₁.castSucc := hk_mono (Fin.succ_le_castSucc_iff.2 hgt)
    omega

/-- The unique block index `j : Fin (p + 1)` such that `k j.castSucc ≤ i.1 < k j.succ`. -/
noncomputable def flagBlockIndex {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k) (i : Fin n) :
    Fin (p + 1) :=
  Classical.choose (exists_flagBlockIndex hk0 hkn hk_mono i)

theorem flagBlockIndex_spec {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k) (i : Fin n) :
    k (flagBlockIndex hk0 hkn hk_mono i).castSucc ≤ i.1 ∧
      i.1 < k (flagBlockIndex hk0 hkn hk_mono i).succ :=
  Classical.choose_spec (exists_flagBlockIndex hk0 hkn hk_mono i)

theorem flagBlockIndex_eq_iff {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    (i : Fin n) (j : Fin (p + 1)) :
    flagBlockIndex hk0 hkn hk_mono i = j ↔ k j.castSucc ≤ i.1 ∧ i.1 < k j.succ := by
  constructor
  · rintro rfl
    exact flagBlockIndex_spec hk0 hkn hk_mono i
  · rintro ⟨ha, hb⟩
    exact flagBlockIndex_unique hk_mono (flagBlockIndex_spec hk0 hkn hk_mono i).1
      (flagBlockIndex_spec hk0 hkn hk_mono i).2 ha hb

/-- Monotonicity of `flagBlockIndex` in the coordinate `i : Fin n`. -/
theorem flagBlockIndex_monotone {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k) :
    Monotone (flagBlockIndex hk0 hkn hk_mono) := by
  intro i₁ i₂ hi
  by_contra hlt
  push Not at hlt
  have h1 := (flagBlockIndex_spec hk0 hkn hk_mono i₁).1
  have h2 := (flagBlockIndex_spec hk0 hkn hk_mono i₂).2
  have hle : k (flagBlockIndex hk0 hkn hk_mono i₂).succ ≤
      k (flagBlockIndex hk0 hkn hk_mono i₁).castSucc :=
    hk_mono (Fin.succ_le_castSucc_iff.2 hlt)
  have hi' : i₁.1 ≤ i₂.1 := hi
  omega

/-- The number of coordinates `i : Fin n` in block `j : Fin (p + 1)` equals
`k j.succ - k j.castSucc`. -/
theorem card_flagBlockIndex_eq {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k) (j : Fin (p + 1)) :
    (Finset.univ.filter fun i : Fin n ↦ flagBlockIndex hk0 hkn hk_mono i = j).card =
      k j.succ - k j.castSucc := by
  have hupper : k j.succ ≤ n := hkn ▸ hk_mono (Fin.le_last _)
  have hlower : k j.castSucc ≤ k j.succ := hk_mono (Fin.castSucc_le_succ _)
  rw [← Fintype.card_fin (k j.succ - k j.castSucc)]
  refine Finset.card_bij
    (t := (Finset.univ : Finset (Fin (k j.succ - k j.castSucc))))
    (fun i hi ↦ ⟨i.1 - k j.castSucc, by
      have hspec := (flagBlockIndex_eq_iff hk0 hkn hk_mono i j).1 (Finset.mem_filter.1 hi).2
      omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h_eq ↦ by
      have h1 := (flagBlockIndex_eq_iff hk0 hkn hk_mono i₁ j).1 (Finset.mem_filter.1 hi₁).2
      have h2 := (flagBlockIndex_eq_iff hk0 hkn hk_mono i₂ j).1 (Finset.mem_filter.1 hi₂).2
      have hval : i₁.1 - k j.castSucc = i₂.1 - k j.castSucc := congrArg Fin.val h_eq
      exact Fin.ext (by omega))
    (fun r _ ↦ by
      have hr : r.1 < k j.succ - k j.castSucc := r.2
      refine ⟨⟨k j.castSucc + r.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [flagBlockIndex_eq_iff]
        dsimp only
        exact ⟨Nat.le_add_right _ _, by omega⟩
      · ext
        simp)

/-- Diagonal eigenvalue vector `diag(b_1 I_{k_1}, …, b_{p+1} I_{n - k_p})` on `Fin n`. -/
noncomputable def flagDiagVec {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    (b : Fin (p + 1) → ℝ) (i : Fin n) : ℝ :=
  b (flagBlockIndex hk0 hkn hk_mono i)

/-- Entrywise evaluation of `flagDiagVec`. -/
theorem flagDiagVec_apply {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    (b : Fin (p + 1) → ℝ) (i : Fin n) :
    flagDiagVec hk0 hkn hk_mono b i = b (flagBlockIndex hk0 hkn hk_mono i) :=
  rfl

/-- Canonical diagonal matrix `D = diag(b_1 I_{k_1}, …, b_{p+1} I_{n - k_p})` in `Sym^2(ℝ^n)`. -/
noncomputable def flagDiagMatrix {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    (b : Fin (p + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (flagDiagVec hk0 hkn hk_mono b)

/-- Definitional expansion of `flagDiagMatrix`. -/
theorem flagDiagMatrix_def {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    (b : Fin (p + 1) → ℝ) :
    flagDiagMatrix hk0 hkn hk_mono b = Matrix.diagonal (flagDiagVec hk0 hkn hk_mono b) :=
  rfl

theorem flagDiagMatrix_isSymm {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    (b : Fin (p + 1) → ℝ) :
    (flagDiagMatrix hk0 hkn hk_mono b).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Power trace identity `tr(D^r) = ∑_{j=0}^p (k_{j+1} - k_j) b_{j+1}^r`. -/
theorem trace_flagDiagMatrix_pow {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    (b : Fin (p + 1) → ℝ) (r : ℕ) :
    ((flagDiagMatrix hk0 hkn hk_mono b) ^ r).trace =
      ∑ j : Fin (p + 1), ((k j.succ - k j.castSucc : ℕ) : ℝ) * b j ^ r := by
  rw [flagDiagMatrix, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [Pi.pow_apply, flagDiagVec]
  rw [← Finset.sum_fiberwise_of_maps_to (g := flagBlockIndex hk0 hkn hk_mono)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : ∑ i ∈ Finset.univ.filter (fun x ↦ flagBlockIndex hk0 hkn hk_mono x = j),
      b (flagBlockIndex hk0 hkn hk_mono i) ^ r =
      ∑ _i ∈ Finset.univ.filter (fun x ↦ flagBlockIndex hk0 hkn hk_mono x = j), b j ^ r := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.1 hi).2]
  rw [hcongr, Finset.sum_const, card_flagBlockIndex_eq hk0 hkn hk_mono j, nsmul_eq_mul]

/-- Annihilating polynomial `∏_{j=0}^p (D - b_{j+1} I_n) = 0`. -/
theorem prod_flagDiagMatrix_sub_eq_zero {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    (b : Fin (p + 1) → ℝ) :
    finOrderedProd (fun j : Fin (p + 1) ↦
      flagDiagMatrix hk0 hkn hk_mono b - b j • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
  have hdiag : ∀ j : Fin (p + 1),
      flagDiagMatrix hk0 hkn hk_mono b - b j • (1 : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun i ↦ flagDiagVec hk0 hkn hk_mono b i - b j) := by
    intro j
    ext a c
    simp only [flagDiagMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hdiag]
  rw [finOrderedProd_diagonal]
  ext a c
  simp only [Matrix.diagonal_apply, Matrix.zero_apply]
  split_ifs with hac
  · subst hac
    exact Finset.prod_eq_zero (Finset.mem_univ (flagBlockIndex hk0 hkn hk_mono a)) (sub_self _)
  · rfl

end FlagDiagonal

/-! ### 2. Isospectral model of the flag manifold (Section 2 `(i)`) -/

section IsospectralModel

/-- Parametric `O_n(ℝ)`-orbit presentation of the isospectral flag manifold
`Flag_{b_1,…,b_{p+1}}(k_1,…,k_p, n)` from Section 2 `(i)` of `arXiv:2502.10336`. -/
def flagOrbit {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    (b : Fin (p + 1) → ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∃ V ∈ Matrix.orthogonalGroup (Fin n) ℝ,
    X = V * flagDiagMatrix hk0 hkn hk_mono b * Vᵀ}

/-- Definitional expansion of `flagOrbit`. -/
theorem flagOrbit_def {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    (b : Fin (p + 1) → ℝ) :
    flagOrbit hk0 hkn hk_mono b =
      {X | ∃ V ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        X = V * flagDiagMatrix hk0 hkn hk_mono b * Vᵀ} :=
  rfl

/-- Polynomial matrix `∏_{j=0}^p (X - C(b j))` over `MvPolynomial (Fin n × Fin n) ℝ`. -/
noncomputable def flagAnnihilatingMatrix {p n : ℕ} (b : Fin (p + 1) → ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ) :=
  finOrderedProd fun j : Fin (p + 1) ↦
    (Matrix.of (fun r c ↦ MvPolynomial.X (r, c)) :
        Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) -
      (MvPolynomial.C (b j) : MvPolynomial (Fin n × Fin n) ℝ) •
        (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ))

/-- Definitional expansion of `flagAnnihilatingMatrix`. -/
theorem flagAnnihilatingMatrix_def {p n : ℕ} (b : Fin (p + 1) → ℝ) :
    flagAnnihilatingMatrix (n := n) b =
      finOrderedProd fun j : Fin (p + 1) ↦
        (Matrix.of (fun r c ↦ MvPolynomial.X (r, c)) :
            Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) -
          (MvPolynomial.C (b j) : MvPolynomial (Fin n × Fin n) ℝ) •
            (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) :=
  rfl

/-- Trace polynomial `tr(X^r) - ∑_{j=0}^p (k_{j+1} - k_j) b_{j+1}^r`. -/
noncomputable def flagTracePoly {p n : ℕ} (k : Fin (p + 2) → ℕ)
    (b : Fin (p + 1) → ℝ) (r : ℕ) : MvPolynomial (Fin n × Fin n) ℝ :=
  ((Matrix.of (fun a c : Fin n ↦ MvPolynomial.X (a, c))) ^ r).trace -
    MvPolynomial.C (∑ j : Fin (p + 1), ((k j.succ - k j.castSucc : ℕ) : ℝ) * b j ^ r)

/-- Definitional expansion of `flagTracePoly`. -/
theorem flagTracePoly_def {p n : ℕ} (k : Fin (p + 2) → ℕ)
    (b : Fin (p + 1) → ℝ) (r : ℕ) :
    flagTracePoly (n := n) k b r =
      ((Matrix.of (fun a c : Fin n ↦ MvPolynomial.X (a, c))) ^ r).trace -
        MvPolynomial.C (∑ j : Fin (p + 1), ((k j.succ - k j.castSucc : ℕ) : ℝ) * b j ^ r) :=
  rfl

/-- Real affine variety presentation of `Flag_{b_1,…,b_{p+1}}(k_1,…,k_p, n)` in `ℝ^{n × n}`:
cut out by symmetry `X_{ij} - X_{ji} = 0`, the annihilating matrix equation
`∏_{j=0}^p (X - b_{j+1} I_n) = 0`, and the trace equations
`tr(X^r) = ∑_{j=0}^p (k_{j+1} - k_j) b_{j+1}^r` for `1 ≤ r ≤ p`. -/
noncomputable def flagVariety {p n : ℕ} (k : Fin (p + 2) → ℕ) (b : Fin (p + 1) → ℝ) :
    RealMatrixVariety (Fin n) (Fin n) where
  polys :=
    ((Finset.univ ×ˢ Finset.univ).image fun idx : Fin n × Fin n ↦
        MvPolynomial.X idx - MvPolynomial.X (idx.2, idx.1)) ∪
    (((Finset.univ ×ˢ Finset.univ).image fun idx : Fin n × Fin n ↦
        flagAnnihilatingMatrix b idx.1 idx.2) ∪
      ((Finset.Icc 1 p).image fun r ↦ flagTracePoly k b r))

/-- Definitional expansion of `flagVariety`. -/
theorem flagVariety_def {p n : ℕ} (k : Fin (p + 2) → ℕ) (b : Fin (p + 1) → ℝ) :
    (flagVariety (n := n) k b).polys =
      ((Finset.univ ×ˢ Finset.univ).image fun idx : Fin n × Fin n ↦
          MvPolynomial.X idx - MvPolynomial.X (idx.2, idx.1)) ∪
      (((Finset.univ ×ˢ Finset.univ).image fun idx : Fin n × Fin n ↦
          flagAnnihilatingMatrix b idx.1 idx.2) ∪
        ((Finset.Icc 1 p).image fun r ↦ flagTracePoly k b r)) :=
  rfl

/-- Vandermonde multiplicity uniqueness: if `b : Fin (p + 1) → K` is injective over a field `K`
and two vectors `u v : Fin (p + 1) → K` have equal power sums
`∑ j, u j * b j ^ r = ∑ j, v j * b j ^ r` for all `0 ≤ r ≤ p`, then `u = v`. -/
theorem eq_of_vandermonde_power_sums {p : ℕ} {K : Type*} [Field K]
    {b : Fin (p + 1) → K} (hb : Function.Injective b)
    {u v : Fin (p + 1) → K}
    (hsum : ∀ r : Fin (p + 1), ∑ j : Fin (p + 1), u j * b j ^ (r : ℕ) =
      ∑ j : Fin (p + 1), v j * b j ^ (r : ℕ)) :
    u = v := by
  let V : Matrix (Fin (p + 1)) (Fin (p + 1)) K := Matrix.vandermonde b
  have hdet : Vᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.2 fun i _ ↦ Finset.prod_ne_zero_iff.2 fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.2 (hb.ne (ne_of_gt hj))
  have hmul : Vᵀ.mulVec u = Vᵀ.mulVec v := by
    ext r
    simpa [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using hsum r
  have hunit : IsUnit Vᵀ.det := Ne.isUnit hdet
  calc u = (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) K).mulVec u := (Matrix.one_mulVec u).symm
    _ = (Vᵀ⁻¹ * Vᵀ).mulVec u := by rw [Matrix.nonsing_inv_mul Vᵀ hunit]
    _ = Vᵀ⁻¹.mulVec (Vᵀ.mulVec u) := by rw [Matrix.mulVec_mulVec]
    _ = Vᵀ⁻¹.mulVec (Vᵀ.mulVec v) := by rw [hmul]
    _ = (Vᵀ⁻¹ * Vᵀ).mulVec v := by rw [← Matrix.mulVec_mulVec]
    _ = (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) K).mulVec v := by
        rw [Matrix.nonsing_inv_mul Vᵀ hunit]
    _ = v := Matrix.one_mulVec v

/-- Helper: given any diagonal matrix `Matrix.diagonal d` over a field `K` whose diagonal entries
satisfy `∏ j, (d i - algebraMap ℝ K (b j)) = 0` and whose power sums match
`∑ j, (k j.succ - k j.castSucc) * (algebraMap ℝ K (b j)) ^ r` for `1 ≤ r ≤ p` with `b` injective,
there is a permutation `σ : Equiv.Perm (Fin n)` such that
`d i = algebraMap ℝ K (flagDiagVec ... (σ i))`. -/
theorem exists_perm_diagonal_eq_flagDiagVec {p n : ℕ} {K : Type*} [Field K] [CharZero K]
    [Algebra ℝ K]
    {k : Fin (p + 2) → ℕ} (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : Function.Injective b)
    {d : Fin n → K}
    (hroot : ∀ i : Fin n, ∏ j : Fin (p + 1), (d i - algebraMap ℝ K (b j)) = 0)
    (htrace : ∀ r ∈ Finset.Icc 1 p,
      ∑ i : Fin n, d i ^ r =
        ∑ j : Fin (p + 1), ((k j.succ - k j.castSucc : ℕ) : K) * (algebraMap ℝ K (b j)) ^ r) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      d i = algebraMap ℝ K (flagDiagVec hk0 hkn hk_mono b (σ i)) := by
  classical
  have hbK : Function.Injective (fun j ↦ algebraMap ℝ K (b j)) :=
    (algebraMap ℝ K).injective.comp hb
  have hmem : ∀ i : Fin n, ∃ j : Fin (p + 1), d i = algebraMap ℝ K (b j) := by
    intro i
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.1 (hroot i)
    exact ⟨j, sub_eq_zero.1 hj⟩
  let idx : Fin n → Fin (p + 1) := fun i ↦ Classical.choose (hmem i)
  have hidx : ∀ i : Fin n, d i = algebraMap ℝ K (b (idx i)) :=
    fun i ↦ Classical.choose_spec (hmem i)
  have hpow_idx : ∀ r : ℕ,
      ∑ i : Fin n, d i ^ r =
        ∑ j : Fin (p + 1),
          ((Finset.univ.filter fun i : Fin n ↦ idx i = j).card : K) *
            (algebraMap ℝ K (b j)) ^ r := by
    intro r
    simp_rw [hidx]
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : ∑ i ∈ Finset.univ.filter (fun x ↦ idx x = j), (algebraMap ℝ K (b (idx i))) ^ r =
        ∑ _i ∈ Finset.univ.filter (fun x ↦ idx x = j), (algebraMap ℝ K (b j)) ^ r := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.1 hi).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : ∀ j : Fin (p + 1),
      ((Finset.univ.filter fun i : Fin n ↦ idx i = j).card : K) =
        ((k j.succ - k j.castSucc : ℕ) : K) := by
    have hvec := eq_of_vandermonde_power_sums hbK
      (u := fun j ↦ ((Finset.univ.filter fun i : Fin n ↦ idx i = j).card : K))
      (v := fun j ↦ ((k j.succ - k j.castSucc : ℕ) : K)) ?_
    · exact congrFun hvec
    · intro r
      rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
      · simp only [hr0, pow_zero, mul_one]
        have hsum1 : ∑ j : Fin (p + 1),
            ((Finset.univ.filter fun i : Fin n ↦ idx i = j).card : K) = (n : K) := by
          norm_cast
          rw [← Finset.card_biUnion]
          · have huniv :
                Finset.univ.biUnion (fun j ↦ Finset.univ.filter fun i : Fin n ↦ idx i = j) =
                Finset.univ := by
              ext i; simp
            rw [huniv, Finset.card_univ, Fintype.card_fin]
          · intro j₁ _ j₂ _ hne
            exact Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
        have hsum2 : ∑ j : Fin (p + 1), ((k j.succ - k j.castSucc : ℕ) : K) = (n : K) := by
          norm_cast
          rw [sum_flagBlock_widths hk_mono, hk0, hkn, Nat.sub_zero]
        exact hsum1.trans hsum2.symm
      · have hr_mem : r.1 ∈ Finset.Icc 1 p :=
          Finset.mem_Icc.2 ⟨hrpos, Nat.lt_succ_iff.1 r.2⟩
        rw [← hpow_idx r.1, htrace r.1 hr_mem]
  have hcard_nat : ∀ j : Fin (p + 1),
      (Finset.univ.filter fun i : Fin n ↦ idx i = j).card =
        (Finset.univ.filter fun i : Fin n ↦ flagBlockIndex hk0 hkn hk_mono i = j).card := by
    intro j
    rw [card_flagBlockIndex_eq hk0 hkn hk_mono j]
    exact Nat.cast_injective (hcard_eq j)
  have hex_fiber : ∀ j : Fin (p + 1),
      Nonempty ({i : Fin n // idx i = j} ≃
        {i : Fin n // flagBlockIndex hk0 hkn hk_mono i = j}) := by
    intro j
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simp only [Fintype.card_subtype]
    exact hcard_nat j
  let eFiber : ∀ j : Fin (p + 1),
      {i : Fin n // idx i = j} ≃ {i : Fin n // flagBlockIndex hk0 hkn hk_mono i = j} :=
    fun j ↦ Classical.choice (hex_fiber j)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv idx).symm.trans
      ((Equiv.sigmaCongrRight eFiber).trans
        (Equiv.sigmaFiberEquiv (flagBlockIndex hk0 hkn hk_mono)))
  refine ⟨σ, fun i ↦ ?_⟩
  have hblock : flagBlockIndex hk0 hkn hk_mono (σ i) = idx i :=
    ((eFiber (idx i)) ⟨i, rfl⟩).2
  dsimp only [flagDiagVec]
  rw [hidx i, hblock]

/-! ### 3. Exact real and complex loci of `flagVariety` (Section 2 `(i)`) -/

private theorem finOrderedProd_map_ringHom {m n : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (f : Fin m → Matrix (Fin n) (Fin n) R) :
    (finOrderedProd f).map φ = finOrderedProd (fun j ↦ (f j).map φ) := by
  unfold finOrderedProd
  induction m with
  | zero =>
    ext a c
    simp [Matrix.one_apply]
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
      List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
      Matrix.map_mul, ih (fun j : Fin m ↦ f j.succ)]

private theorem matrix_pow_map_ringHom {n : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) (r : ℕ) :
    (M ^ r).map φ = (M.map φ) ^ r := by
  induction r with
  | zero =>
    ext a c
    simp [Matrix.one_apply]
  | succ r ih =>
    rw [pow_succ, pow_succ, Matrix.map_mul, ih]

private theorem finOrderedProd_conj_orthogonal {m n : ℕ} {K : Type*} [CommRing K]
    {V : Matrix (Fin n) (Fin n) K} (hV : V ∈ Matrix.orthogonalGroup (Fin n) K)
    (f : Fin m → Matrix (Fin n) (Fin n) K) :
    finOrderedProd (fun j ↦ V * f j * Vᵀ) = V * finOrderedProd f * Vᵀ := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) K).mp hV
  unfold finOrderedProd
  induction m with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, List.prod_nil, Matrix.mul_one]
    exact ((Matrix.mem_orthogonalGroup_iff (Fin n) K).mp hV).symm
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
      List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
      ih (fun j : Fin m ↦ f j.succ)]
    calc (V * f 0 * Vᵀ) *
          (V * (List.map (fun j : Fin m ↦ f j.succ) (List.finRange m)).prod * Vᵀ)
        = V * f 0 * (Vᵀ * V) *
            (List.map (fun j : Fin m ↦ f j.succ) (List.finRange m)).prod * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * f 0 * (List.map (fun j : Fin m ↦ f j.succ) (List.finRange m)).prod * Vᵀ := by
          rw [hVtV, Matrix.mul_one]
      _ = V * (f 0 * (List.map (fun j : Fin m ↦ f j.succ) (List.finRange m)).prod) * Vᵀ := by
          simp only [Matrix.mul_assoc]

private theorem eval_flagAnnihilatingMatrix {p n : ℕ} {K : Type*} [Field K] [Algebra ℝ K]
    (b : Fin (p + 1) → ℝ) (X : Matrix (Fin n) (Fin n) K) :
    (flagAnnihilatingMatrix b).map
        (fun q ↦ MvPolynomial.eval (fun idx : Fin n × Fin n ↦ X idx.1 idx.2)
          (MvPolynomial.map (algebraMap ℝ K) q)) =
      finOrderedProd fun j : Fin (p + 1) ↦
        X - algebraMap ℝ K (b j) • (1 : Matrix (Fin n) (Fin n) K) := by
  let φ : MvPolynomial (Fin n × Fin n) ℝ →+* K :=
    (MvPolynomial.eval (fun idx : Fin n × Fin n ↦ X idx.1 idx.2)).comp
      (MvPolynomial.map (algebraMap ℝ K))
  change (flagAnnihilatingMatrix b).map φ = _
  unfold flagAnnihilatingMatrix
  rw [finOrderedProd_map_ringHom]
  congr 1
  ext j a c
  simp only [φ, RingHom.comp_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sub, MvPolynomial.eval_map,
    MvPolynomial.eval₂_X]
  split_ifs with hac
  · subst hac
    simp
  · simp

private theorem eval_flagTracePoly {p n : ℕ} {K : Type*} [Field K] [Algebra ℝ K]
    (k : Fin (p + 2) → ℕ) (b : Fin (p + 1) → ℝ) (r : ℕ) (X : Matrix (Fin n) (Fin n) K) :
    MvPolynomial.eval (fun q : Fin n × Fin n ↦ X q.1 q.2)
        (MvPolynomial.map (algebraMap ℝ K) (flagTracePoly k b r)) =
      (X ^ r).trace -
        ∑ j : Fin (p + 1),
          ((k j.succ - k j.castSucc : ℕ) : K) * (algebraMap ℝ K (b j)) ^ r := by
  let φ : MvPolynomial (Fin n × Fin n) ℝ →+* K :=
    (MvPolynomial.eval (fun q : Fin n × Fin n ↦ X q.1 q.2)).comp
      (MvPolynomial.map (algebraMap ℝ K))
  change φ (flagTracePoly k b r) = _
  unfold flagTracePoly
  rw [map_sub]
  congr 1
  · rw [Matrix.trace, map_sum]
    have hpow := matrix_pow_map_ringHom φ
      (Matrix.of fun a c : Fin n ↦ MvPolynomial.X (a, c)) r
    have hX : (Matrix.of fun a c : Fin n ↦ MvPolynomial.X (a, c)).map φ = X := by
      ext a c
      simp [φ]
    rw [hX] at hpow
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun (congrFun hpow i) i
    simpa [Matrix.diag_apply] using hi
  · simp [φ]

/-- Exact characterization of the complex locus `(flagVariety k b).complexLocus` (and real locus
when `K = ℝ`): for injective `b : Fin (p + 1) → ℝ`, `X ∈ (flagVariety k b).complexLocus` if and
only if `X = V * (flagDiagMatrix ...).map (algebraMap ℝ ℂ) * Vᵀ` for some `V ∈ O_n(ℂ)`. -/
theorem flagVariety_complexLocus_iff {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : Function.Injective b)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ (flagVariety k b).complexLocus ↔
      ∃ V ∈ Matrix.orthogonalGroup (Fin n) ℂ,
        X = V * (flagDiagMatrix hk0 hkn hk_mono b).map (algebraMap ℝ ℂ) * Vᵀ := by
  set D : Matrix (Fin n) (Fin n) ℝ := flagDiagMatrix hk0 hkn hk_mono b
  set Dℂ : Matrix (Fin n) (Fin n) ℂ := D.map (algebraMap ℝ ℂ)
  constructor
  · intro hX
    have hsymm : X.IsSymm := by
      ext i j
      have hp := hX (MvPolynomial.X (i, j) - MvPolynomial.X (j, i))
        (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
      simp only [map_sub, MvPolynomial.eval_map, MvPolynomial.eval₂_X, sub_eq_zero] at hp
      exact hp.symm
    have hann : finOrderedProd (fun j : Fin (p + 1) ↦
        X - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
      rw [← eval_flagAnnihilatingMatrix b X]
      ext i j
      have hp := hX (flagAnnihilatingMatrix b i j)
        (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)))
      simpa using hp
    have htr : ∀ r ∈ Finset.Icc 1 p,
        (X ^ r).trace =
          ∑ j : Fin (p + 1), ((k j.succ - k j.castSucc : ℕ) : ℂ) * (algebraMap ℝ ℂ (b j)) ^ r := by
      intro r hr
      have hp := hX (flagTracePoly k b r)
        (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨r, hr, rfl⟩)))
      rw [eval_flagTracePoly] at hp
      exact sub_eq_zero.1 hp
    obtain ⟨m, r, hsum, μ, Q, hr_pos, hcan, _⟩ := gantmacher_canonical_form hsymm
    have hQ : (Q : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.orthogonalGroup (Fin n) ℂ := Q.2
    have hQtQ : (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℂ).mp hQ
    let B := Matrix.sigmaBlockDiag r hsum (fun α ↦ Matrix.gantmacherBlock (r α) (μ α))
    have hannB : finOrderedProd (fun j : Fin (p + 1) ↦
        B - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
      have hconj : finOrderedProd (fun j : Fin (p + 1) ↦
          X - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
          (Q : Matrix (Fin n) (Fin n) ℂ) *
            finOrderedProd (fun j : Fin (p + 1) ↦
              B - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
            (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
        rw [← finOrderedProd_conj_orthogonal hQ]
        congr 1
        ext j
        rw [hcan, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mp hQ]
      rw [hconj] at hann
      calc finOrderedProd (fun j : Fin (p + 1) ↦
            B - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ))
          = ((Q : Matrix (Fin n) (Fin n) ℂ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℂ)) *
              finOrderedProd (fun j : Fin (p + 1) ↦
                B - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
              ((Q : Matrix (Fin n) (Fin n) ℂ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℂ)) := by
            rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
        _ = (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ *
              ((Q : Matrix (Fin n) (Fin n) ℂ) *
                finOrderedProd (fun j : Fin (p + 1) ↦
                  B - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
                (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ) *
              (Q : Matrix (Fin n) (Fin n) ℂ) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hann, Matrix.mul_zero, Matrix.zero_mul]
    have hfin_sigma : ∀ (s : ℕ) (M : Fin s → ∀ α : Fin m, Matrix (Fin (r α)) (Fin (r α)) ℂ),
        finOrderedProd (fun l : Fin s ↦ Matrix.sigmaBlockDiag r hsum (M l)) =
          Matrix.sigmaBlockDiag r hsum (fun α ↦ finOrderedProd (fun l : Fin s ↦ M l α)) := by
      intro s
      induction s with
      | zero =>
        intro M
        simp only [finOrderedProd, List.finRange_zero, List.map_nil, List.prod_nil]
        exact (Matrix.sigmaBlockDiag_one r hsum).symm
      | succ s ihs =>
        intro M
        rw [finOrderedProd, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
          Function.comp_def]
        change Matrix.sigmaBlockDiag r hsum (M 0) *
            finOrderedProd (fun l : Fin s ↦ Matrix.sigmaBlockDiag r hsum (M l.succ)) = _
        rw [ihs (fun l : Fin s ↦ M l.succ), ← Matrix.sigmaBlockDiag_mul]
        congr 1
        ext α
        simp only [finOrderedProd, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
          Function.comp_def]
    have hdiagB : ∃ d : Fin n → ℂ, B = Matrix.diagonal d := by
      have hr1 : ∀ α : Fin m, r α = 1 := by
        intro α
        by_contra hne1
        have hr2 : 2 ≤ r α := by have := hr_pos α; omega
        have hB_sub : ∀ j : Fin (p + 1),
            B - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ) =
              Matrix.sigmaBlockDiag r hsum (fun β ↦
                Matrix.gantmacherBlock (r β) (μ β) -
                  algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin (r β)) (Fin (r β)) ℂ)) := by
          intro j
          rw [← Matrix.sigmaBlockDiag_one r hsum, ← Matrix.sigmaBlockDiag_smul,
            ← Matrix.sigmaBlockDiag_sub]
          rfl
        simp_rw [hB_sub, hfin_sigma] at hannB
        have hblock_ann : finOrderedProd (fun j : Fin (p + 1) ↦
            Matrix.gantmacherBlock (r α) (μ α) -
              algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) = 0 := by
          ext u v
          have h0 := Matrix.sigmaBlockDiag_apply_same r hsum
            (fun β ↦ finOrderedProd (fun j : Fin (p + 1) ↦
              Matrix.gantmacherBlock (r β) (μ β) -
                algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin (r β)) (Fin (r β)) ℂ))) α u v
          rw [hannB, Matrix.zero_apply] at h0
          exact h0.symm
        obtain ⟨U, hU_sim⟩ := Matrix.isSimilar_gantmacherBlock_upperJordanBlock (r α) (μ α)
        have hJ_ann : finOrderedProd (fun j : Fin (p + 1) ↦
            Matrix.upperJordanBlock (r α) (μ α) -
              algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) = 0 := by
          have hconjJ : ∀ (s : ℕ) (g : Fin s → Fin (p + 1)),
              finOrderedProd (fun l : Fin s ↦
                Matrix.upperJordanBlock (r α) (μ α) -
                  algebraMap ℝ ℂ (b (g l)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) =
              (U : Matrix (Fin (r α)) (Fin (r α)) ℂ) *
                finOrderedProd (fun l : Fin s ↦
                  Matrix.gantmacherBlock (r α) (μ α) -
                    algebraMap ℝ ℂ (b (g l)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) *
                (↑U⁻¹ : Matrix (Fin (r α)) (Fin (r α)) ℂ) := by
            intro s
            induction s with
            | zero =>
              intro g
              simp [finOrderedProd]
            | succ s ihs =>
              intro g
              rw [finOrderedProd, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
                Function.comp_def, finOrderedProd, List.finRange_succ, List.map_cons,
                List.prod_cons, List.map_map, Function.comp_def]
              change (Matrix.upperJordanBlock (r α) (μ α) -
                    algebraMap ℝ ℂ (b (g 0)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) *
                  finOrderedProd (fun l : Fin s ↦
                    Matrix.upperJordanBlock (r α) (μ α) -
                      algebraMap ℝ ℂ (b (g l.succ)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) =
                (U : Matrix (Fin (r α)) (Fin (r α)) ℂ) *
                  ((Matrix.gantmacherBlock (r α) (μ α) -
                      algebraMap ℝ ℂ (b (g 0)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) *
                    finOrderedProd (fun l : Fin s ↦
                      Matrix.gantmacherBlock (r α) (μ α) -
                        algebraMap ℝ ℂ (b (g l.succ)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ))) *
                  (↑U⁻¹ : Matrix (Fin (r α)) (Fin (r α)) ℂ)
              rw [ihs (fun l : Fin s ↦ g l.succ)]
              have h0 : Matrix.upperJordanBlock (r α) (μ α) -
                  algebraMap ℝ ℂ (b (g 0)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ) =
                  (U : Matrix (Fin (r α)) (Fin (r α)) ℂ) *
                    (Matrix.gantmacherBlock (r α) (μ α) -
                      algebraMap ℝ ℂ (b (g 0)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) *
                    (↑U⁻¹ : Matrix (Fin (r α)) (Fin (r α)) ℂ) := by
                have hU_inv : (U : Matrix (Fin (r α)) (Fin (r α)) ℂ) *
                    (↑U⁻¹ : Matrix (Fin (r α)) (Fin (r α)) ℂ) = 1 :=
                  Units.mul_inv U
                rw [← hU_sim, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_one, hU_inv]
                rfl
              rw [h0]
              have hU_inv2 : (↑U⁻¹ : Matrix (Fin (r α)) (Fin (r α)) ℂ) *
                  (U : Matrix (Fin (r α)) (Fin (r α)) ℂ) = 1 :=
                Units.inv_mul U
              calc ((U : Matrix (Fin (r α)) (Fin (r α)) ℂ) *
                      (Matrix.gantmacherBlock (r α) (μ α) -
                        algebraMap ℝ ℂ (b (g 0)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) *
                      (↑U⁻¹ : Matrix (Fin (r α)) (Fin (r α)) ℂ)) *
                    ((U : Matrix (Fin (r α)) (Fin (r α)) ℂ) *
                      finOrderedProd (fun l : Fin s ↦
                        Matrix.gantmacherBlock (r α) (μ α) -
                          algebraMap ℝ ℂ (b (g l.succ)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) *
                      (↑U⁻¹ : Matrix (Fin (r α)) (Fin (r α)) ℂ))
                  = (U : Matrix (Fin (r α)) (Fin (r α)) ℂ) *
                      (Matrix.gantmacherBlock (r α) (μ α) -
                        algebraMap ℝ ℂ (b (g 0)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) *
                      ((↑U⁻¹ : Matrix (Fin (r α)) (Fin (r α)) ℂ) *
                        (U : Matrix (Fin (r α)) (Fin (r α)) ℂ)) *
                      (finOrderedProd (fun l : Fin s ↦
                          Matrix.gantmacherBlock (r α) (μ α) -
                            algebraMap ℝ ℂ (b (g l.succ)) •
                              (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) *
                        (↑U⁻¹ : Matrix (Fin (r α)) (Fin (r α)) ℂ)) := by
                    simp only [Matrix.mul_assoc]
                _ = (U : Matrix (Fin (r α)) (Fin (r α)) ℂ) *
                      ((Matrix.gantmacherBlock (r α) (μ α) -
                        algebraMap ℝ ℂ (b (g 0)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) *
                        finOrderedProd (fun l : Fin s ↦
                          Matrix.gantmacherBlock (r α) (μ α) -
                            algebraMap ℝ ℂ (b (g l.succ)) •
                              (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ))) *
                      (↑U⁻¹ : Matrix (Fin (r α)) (Fin (r α)) ℂ) := by
                    rw [hU_inv2, Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
          change finOrderedProd (fun l : Fin (p + 1) ↦
            Matrix.upperJordanBlock (r α) (μ α) -
              algebraMap ℝ ℂ (b l) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) = 0
          rw [hconjJ (p + 1) (fun l ↦ l), hblock_ann, Matrix.mul_zero, Matrix.zero_mul]
        let i0 : Fin (r α) := ⟨0, by omega⟩
        let i1 : Fin (r α) := ⟨1, by omega⟩
        have hupper_prod : ∀ (s : ℕ) (g : Fin s → Fin (p + 1)),
            (∀ u v : Fin (r α), v.1 < u.1 →
              (finOrderedProd (fun l : Fin s ↦
                Matrix.upperJordanBlock (r α) (μ α) -
                  algebraMap ℝ ℂ (b (g l)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ))) u v = 0) ∧
            (finOrderedProd (fun l : Fin s ↦
              Matrix.upperJordanBlock (r α) (μ α) -
                algebraMap ℝ ℂ (b (g l)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ))) i0 i0 =
              ∏ l : Fin s, (μ α - algebraMap ℝ ℂ (b (g l))) ∧
            (finOrderedProd (fun l : Fin s ↦
              Matrix.upperJordanBlock (r α) (μ α) -
                algebraMap ℝ ℂ (b (g l)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ))) i1 i1 =
              ∏ l : Fin s, (μ α - algebraMap ℝ ℂ (b (g l))) ∧
            (finOrderedProd (fun l : Fin s ↦
              Matrix.upperJordanBlock (r α) (μ α) -
                algebraMap ℝ ℂ (b (g l)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ))) i0 i1 =
              ∑ t : Fin s, ∏ l ∈ Finset.univ.erase t, (μ α - algebraMap ℝ ℂ (b (g l))) := by
          intro s
          induction s with
          | zero =>
            intro g
            refine ⟨fun u v hvu ↦ ?_, ?_, ?_, ?_⟩
            · simp [finOrderedProd, show u ≠ v by intro h; subst h; omega]
            · simp [finOrderedProd]
            · simp [finOrderedProd]
            · have h01ne : i0 ≠ i1 := fun h ↦ absurd (congrArg Fin.val h) (by simp [i0, i1])
              simp [finOrderedProd, h01ne]
          | succ s ihs =>
            intro g
            obtain ⟨hut, hd0, hd1, h01⟩ := ihs (fun l : Fin s ↦ g l.succ)
            have hstep : ∀ u v : Fin (r α),
                (Matrix.upperJordanBlock (r α) (μ α) -
                  algebraMap ℝ ℂ (b (g 0)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) u v =
                if u = v then μ α - algebraMap ℝ ℂ (b (g 0))
                else if v.1 = u.1 + 1 then 1 else 0 := by
              intro u v
              simp only [Matrix.sub_apply, Matrix.upperJordanBlock_apply, Matrix.smul_apply,
                Matrix.one_apply, smul_eq_mul]
              split_ifs with h1 h2
              · subst h1; ring
              · simp
              · simp
            have hrec : ∀ u v : Fin (r α),
                (finOrderedProd (fun l : Fin (s + 1) ↦
                  Matrix.upperJordanBlock (r α) (μ α) -
                    algebraMap ℝ ℂ (b (g l)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ))) u v =
                (μ α - algebraMap ℝ ℂ (b (g 0))) *
                  (finOrderedProd (fun l : Fin s ↦
                    Matrix.upperJordanBlock (r α) (μ α) -
                      algebraMap ℝ ℂ (b (g l.succ)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ))) u v +
                if hu : u.1 + 1 < r α then
                  (finOrderedProd (fun l : Fin s ↦
                    Matrix.upperJordanBlock (r α) (μ α) -
                      algebraMap ℝ ℂ (b (g l.succ)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)))
                    ⟨u.1 + 1, hu⟩ v
                else 0 := by
              intro u v
              rw [finOrderedProd, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
                Function.comp_def, Matrix.mul_apply]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
              rw [hstep u u, ite_eq_left rfl]
              congr 1
              by_cases hu : u.1 + 1 < r α
              · rw [dite_eq_left hu]
                let u' : Fin (r α) := ⟨u.1 + 1, hu⟩
                have hu'_mem : u' ∈ Finset.univ.erase u :=
                  Finset.mem_erase.2 ⟨by simp [u', Fin.ext_iff], Finset.mem_univ _⟩
                rw [Finset.sum_eq_single u']
                · rw [hstep u u', ite_eq_right (by simp [u', Fin.ext_iff]), ite_eq_left rfl,
                    one_mul]
                  rfl
                · intro w hw hwne
                  rw [hstep u w, ite_eq_right (Finset.mem_erase.1 hw).1.symm,
                    ite_eq_right (fun hsucc : w.1 = u.1 + 1 ↦ hwne (Fin.ext hsucc)), zero_mul]
                · intro hnot
                  exact absurd hu'_mem hnot
              · rw [dite_eq_right hu]
                refine Finset.sum_eq_zero fun w hw ↦ ?_
                rw [hstep u w, ite_eq_right (Finset.mem_erase.1 hw).1.symm,
                  ite_eq_right (fun hsucc : w.1 = u.1 + 1 ↦ hu (hsucc ▸ w.2)), zero_mul]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro u v hvu
              rw [hrec u v, hut u v hvu, mul_zero, zero_add]
              split_ifs with hu
              · exact hut ⟨u.1 + 1, hu⟩ v (by dsimp; omega)
              · rfl
            · rw [hrec i0 i0, hd0, dite_eq_left (by dsimp [i0]; omega),
                hut ⟨1, by omega⟩ i0 (by dsimp [i0]; omega), add_zero, Fin.prod_univ_succ]
            · rw [hrec i1 i1, hd1]
              split_ifs with hu1
              · rw [hut ⟨i1.1 + 1, hu1⟩ i1 (by dsimp [i1]; omega), add_zero, Fin.prod_univ_succ]
              · rw [add_zero, Fin.prod_univ_succ]
            · rw [hrec i0 i1, h01, dite_eq_left (by dsimp [i0]; omega)]
              have hsucc_eq : (⟨i0.1 + 1, by dsimp [i0]; omega⟩ : Fin (r α)) = i1 := by
                ext; simp [i0, i1]
              rw [hsucc_eq, hd1, Fin.sum_univ_succ, add_comm]
              congr 1
              · have herase0 : Finset.univ.erase (0 : Fin (s + 1)) =
                    Finset.univ.map (Fin.succEmb s) := by
                  ext x
                  refine Fin.cases ?_ ?_ x <;> simp [Finset.mem_erase]
                rw [herase0, Finset.prod_map]
                rfl
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                have h0mem : (0 : Fin (s + 1)) ∈ Finset.univ.erase t.succ :=
                  Finset.mem_erase.2 ⟨(Fin.succ_ne_zero t).symm, Finset.mem_univ _⟩
                rw [← Finset.mul_prod_erase (Finset.univ.erase t.succ) _ h0mem]
                congr 1
                have herase : (Finset.univ.erase t.succ).erase 0 =
                    (Finset.univ.erase t).map (Fin.succEmb s) := by
                  ext x
                  refine Fin.cases ?_ ?_ x <;> simp [Finset.mem_erase, Fin.succ_inj]
                rw [herase, Finset.prod_map]
                rfl
        have h01_zero : finOrderedProd (fun l : Fin (p + 1) ↦
            Matrix.upperJordanBlock (r α) (μ α) -
              algebraMap ℝ ℂ (b (id l)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) i0 i1 = 0 :=
          congrFun (congrFun hJ_ann i0) i1
        rw [(hupper_prod (p + 1) id).2.2.2] at h01_zero
        have h00_zero : finOrderedProd (fun l : Fin (p + 1) ↦
            Matrix.upperJordanBlock (r α) (μ α) -
              algebraMap ℝ ℂ (b (id l)) • (1 : Matrix (Fin (r α)) (Fin (r α)) ℂ)) i0 i0 = 0 :=
          congrFun (congrFun hJ_ann i0) i0
        rw [(hupper_prod (p + 1) id).2.1] at h00_zero
        obtain ⟨t0, _, ht0⟩ := Finset.prod_eq_zero_iff.1 h00_zero
        have hμ : μ α = algebraMap ℝ ℂ (b t0) := sub_eq_zero.1 ht0
        have hbℂ : Function.Injective (fun j ↦ algebraMap ℝ ℂ (b j)) :=
          (algebraMap ℝ ℂ).injective.comp hb
        rw [Finset.sum_eq_single t0] at h01_zero
        · refine Finset.prod_ne_zero_iff.2 (fun l hl ↦ ?_) h01_zero
          rw [hμ]
          exact sub_ne_zero.2 (hbℂ.ne (Finset.ne_of_mem_erase hl).symm)
        · intro t _ hne
          refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ t0⟩) ?_
          dsimp only [id]
          rw [hμ, sub_self]
        · intro hmem
          exact absurd (Finset.mem_univ t0) hmem
      exact ⟨_, Matrix.sigmaBlockDiag_gantmacherBlock_eq_diagonal_of_eq_one hsum μ hr1⟩
    obtain ⟨d, hd⟩ := hdiagB
    have hX_diag : X = (Q : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
      rw [hcan]
      change (Q : Matrix (Fin n) (Fin n) ℂ) * B * (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ = _
      rw [hd]
    have hroot_d : ∀ i : Fin n, ∏ j : Fin (p + 1), (d i - algebraMap ℝ ℂ (b j)) = 0 := by
      intro i
      have hann_diag : finOrderedProd (fun j : Fin (p + 1) ↦
          Matrix.diagonal d - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
        rw [← hd]
        exact hannB
      have hdiag_j : ∀ j : Fin (p + 1),
          Matrix.diagonal d - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ) =
            Matrix.diagonal (fun u ↦ d u - algebraMap ℝ ℂ (b j)) := by
        intro j
        ext u v
        simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        split_ifs <;> ring
      simp_rw [hdiag_j] at hann_diag
      rw [finOrderedProd_diagonal] at hann_diag
      have hii := congrFun (congrFun hann_diag i) i
      simpa [Matrix.diagonal_apply] using hii
    have hpow_X : ∀ s : ℕ, X ^ s = (Q : Matrix (Fin n) (Fin n) ℂ) * (Matrix.diagonal d ^ s) *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
      intro s
      induction s with
      | zero =>
        simp [(Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mp hQ]
      | succ s ihs =>
        rw [pow_succ, pow_succ, ihs, hX_diag]
        have hmid : (Q : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d ^ s *
            (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ *
            ((Q : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
              (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ) =
            (Q : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d ^ s *
              ((Q : Matrix (Fin n) (Fin n) ℂ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℂ)) *
              (Matrix.diagonal d * (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ) := by
          simp only [Matrix.mul_assoc]
        rw [hmid, hQtQ, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    have htrace_d : ∀ r ∈ Finset.Icc 1 p,
        ∑ i : Fin n, d i ^ r =
          ∑ j : Fin (p + 1),
            ((k j.succ - k j.castSucc : ℕ) : ℂ) * (algebraMap ℝ ℂ (b j)) ^ r := by
      intro r hr
      have htr_r := htr r hr
      rw [hpow_X r, Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul, Matrix.diagonal_pow,
        Matrix.trace_diagonal] at htr_r
      simpa using htr_r
    obtain ⟨σ, hσ⟩ := exists_perm_diagonal_eq_flagDiagVec hk0 hkn hk_mono hb hroot_d htrace_d
    let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun u v ↦ if σ u = v then 1 else 0
    have hP : P ∈ Matrix.orthogonalGroup (Fin n) ℂ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext u v
      simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (σ.injective h1).symm h2
      · exact absurd (congrArg σ h3.symm) h1
      · rfl
    have hdiag_perm : Matrix.diagonal d = P * Dℂ * Pᵀ := by
      ext u v
      simp only [P, Dℂ, D, flagDiagMatrix, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      split_ifs with h1 h2 h3
      · subst h1
        simp [hσ u]
      · exact absurd (congrArg σ h1) h2
      · exact absurd (σ.injective h3) h1
      · rfl
    refine ⟨(Q : Matrix (Fin n) (Fin n) ℂ) * P,
      Submonoid.mul_mem _ hQ hP, ?_⟩
    rw [hX_diag, hdiag_perm, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  · rintro ⟨V, hV, rfl⟩
    have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℂ).mp hV
    have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mp hV
    have hD_symm : Dℂ.IsSymm := by
      ext i j
      simp only [Dℂ, D, flagDiagMatrix, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.diagonal_apply]
      split_ifs with h1 h2 h3
      · subst h1; rfl
      · exact absurd h1.symm h2
      · exact absurd h3.symm h1
      · rfl
    have hD_ann : finOrderedProd (fun j : Fin (p + 1) ↦
        Dℂ - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
      have hmap := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ ℂ))
        (prod_flagDiagMatrix_sub_eq_zero hk0 hkn hk_mono b)
      rw [finOrderedProd_map_ringHom] at hmap
      have hcongr : (fun j : Fin (p + 1) ↦
          Dℂ - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
          (fun j : Fin (p + 1) ↦
            (flagDiagMatrix hk0 hkn hk_mono b - b j • (1 : Matrix (Fin n) (Fin n) ℝ)).map
              (algebraMap ℝ ℂ)) := by
        ext j u v
        simp only [Dℂ, D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.map_apply, smul_eq_mul, map_sub, map_mul]
        split_ifs <;> simp
      rw [hcongr, hmap]
      ext u v
      simp
    intro f hf
    rcases Finset.mem_union.1 hf with hf_symm | hf_rest
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.1 hf_symm
      simp only [map_sub, MvPolynomial.eval_map, MvPolynomial.eval₂_X, sub_eq_zero]
      have hsymm : (V * Dℂ * Vᵀ).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hD_symm.eq, Matrix.mul_assoc]
      exact (congrFun (congrFun hsymm j) i)
    · rcases Finset.mem_union.1 hf_rest with hf_ann | hf_tr
      · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.1 hf_ann
        have hzero : (flagAnnihilatingMatrix b).map
            (fun q ↦ MvPolynomial.eval (fun idx : Fin n × Fin n ↦ (V * Dℂ * Vᵀ) idx.1 idx.2)
              (MvPolynomial.map (algebraMap ℝ ℂ) q)) = 0 := by
          rw [eval_flagAnnihilatingMatrix]
          have hconj_eq : (fun j : Fin (p + 1) ↦
              V * (Dℂ - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ)) * Vᵀ) =
              (fun j : Fin (p + 1) ↦
                V * Dℂ * Vᵀ - algebraMap ℝ ℂ (b j) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
            ext j
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              hVVt]
          rw [← hconj_eq, finOrderedProd_conj_orthogonal hV, hD_ann, Matrix.mul_zero,
            Matrix.zero_mul]
        exact congrFun (congrFun hzero i) j
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hf_tr
        change MvPolynomial.eval (fun q : Fin n × Fin n ↦ (V * Dℂ * Vᵀ) q.1 q.2)
            (MvPolynomial.map (algebraMap ℝ ℂ) (flagTracePoly k b r)) = 0
        rw [eval_flagTracePoly, sub_eq_zero]
        have hpow_conj : ∀ s : ℕ, (V * Dℂ * Vᵀ) ^ s = V * (Dℂ ^ s) * Vᵀ := by
          intro s
          induction s with
          | zero => simp [hVVt]
          | succ s ihs =>
            rw [pow_succ, pow_succ, ihs]
            calc (V * Dℂ ^ s * Vᵀ) * (V * Dℂ * Vᵀ)
                = V * Dℂ ^ s * (Vᵀ * V) * Dℂ * Vᵀ := by simp only [Matrix.mul_assoc]
              _ = V * (Dℂ ^ s * Dℂ) * Vᵀ := by
                rw [hVtV, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
        rw [hpow_conj r, Matrix.trace_mul_cycle, hVtV, Matrix.one_mul]
        have htr_D := congrArg (algebraMap ℝ ℂ) (trace_flagDiagMatrix_pow hk0 hkn hk_mono b r)
        have hD_pow_map : Dℂ ^ r = (D ^ r).map (algebraMap ℝ ℂ) :=
          (matrix_pow_map_ringHom (algebraMap ℝ ℂ) D r).symm
        have htr_map : ((D ^ r).map (algebraMap ℝ ℂ)).trace =
            (algebraMap ℝ ℂ) ((D ^ r).trace) := by
          simp [Matrix.trace, Matrix.diag_apply]
        rw [hD_pow_map, htr_map, htr_D, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, map_natCast, map_pow]

/-- Exact characterization of the real locus `(flagVariety k b).realLocus` (Section 2 `(i)` of
`arXiv:2502.10336`): for injective `b : Fin (p + 1) → ℝ`, the real locus of `flagVariety k b`
coincides with the real orthogonal orbit `flagOrbit hk0 hkn hk_mono b`. -/
theorem flagVariety_realLocus_eq_orbit {p n : ℕ} {k : Fin (p + 2) → ℕ}
    (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : Function.Injective b) :
    (flagVariety k b).realLocus = flagOrbit hk0 hkn hk_mono b := by
  set D : Matrix (Fin n) (Fin n) ℝ := flagDiagMatrix hk0 hkn hk_mono b
  ext X
  simp only [Set.mem_ofPred_eq, RealMatrixVariety.realLocus_def, flagOrbit]
  constructor
  · intro hX
    have hsymm : X.IsSymm := by
      ext i j
      have hp := hX (MvPolynomial.X (i, j) - MvPolynomial.X (j, i))
        (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
      simp only [map_sub, MvPolynomial.eval_X, sub_eq_zero] at hp
      exact hp.symm
    have hann : finOrderedProd (fun j : Fin (p + 1) ↦
        X - b j • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
      have hev := eval_flagAnnihilatingMatrix (K := ℝ) b X
      change finOrderedProd (fun j : Fin (p + 1) ↦
          X - algebraMap ℝ ℝ (b j) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0
      rw [← hev]
      ext i j
      have hp := hX (flagAnnihilatingMatrix b i j)
        (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)))
      simpa using hp
    have htr : ∀ r ∈ Finset.Icc 1 p,
        (X ^ r).trace =
          ∑ j : Fin (p + 1), ((k j.succ - k j.castSucc : ℕ) : ℝ) * (b j) ^ r := by
      intro r hr
      have hp := hX (flagTracePoly k b r)
        (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨r, hr, rfl⟩)))
      have hev := eval_flagTracePoly (K := ℝ) k b r X
      simp only [MvPolynomial.eval_map, Algebra.algebraMap_self, MvPolynomial.eval₂_id] at hev
      rw [hev] at hp
      exact sub_eq_zero.1 hp
    have hherm : X.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hsymm
    set d : Fin n → ℝ := hherm.eigenvalues
    let Q : Matrix (Fin n) (Fin n) ℝ := (hherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      have hstar : star Q = Qᵀ := rfl
      rw [← hstar]
      exact Unitary.coe_star_mul_self hherm.eigenvectorUnitary
    have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
    have hX_diag : X = Q * Matrix.diagonal d * Qᵀ := by
      have hspec := hherm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hspec
      exact hspec
    have hroot_d : ∀ i : Fin n, ∏ j : Fin (p + 1), (d i - b j) = 0 := by
      intro i
      have hann_diag : finOrderedProd (fun j : Fin (p + 1) ↦
          Matrix.diagonal d - b j • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
        have hconj : finOrderedProd (fun j : Fin (p + 1) ↦
            X - b j • (1 : Matrix (Fin n) (Fin n) ℝ)) =
            Q * finOrderedProd (fun j : Fin (p + 1) ↦
              Matrix.diagonal d - b j • (1 : Matrix (Fin n) (Fin n) ℝ)) * Qᵀ := by
          rw [← finOrderedProd_conj_orthogonal hQ]
          congr 1
          ext j
          rw [hX_diag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ]
        rw [hconj] at hann
        calc finOrderedProd (fun j : Fin (p + 1) ↦
              Matrix.diagonal d - b j • (1 : Matrix (Fin n) (Fin n) ℝ))
            = (Qᵀ * Q) *
                finOrderedProd (fun j : Fin (p + 1) ↦
                  Matrix.diagonal d - b j • (1 : Matrix (Fin n) (Fin n) ℝ)) *
                (Qᵀ * Q) := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
          _ = Qᵀ * (Q *
                finOrderedProd (fun j : Fin (p + 1) ↦
                  Matrix.diagonal d - b j • (1 : Matrix (Fin n) (Fin n) ℝ)) *
                Qᵀ) * Q := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hann, Matrix.mul_zero, Matrix.zero_mul]
      have hdiag_j : ∀ j : Fin (p + 1),
          Matrix.diagonal d - b j • (1 : Matrix (Fin n) (Fin n) ℝ) =
            Matrix.diagonal (fun u ↦ d u - b j) := by
        intro j
        ext u v
        simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        split_ifs <;> ring
      simp_rw [hdiag_j] at hann_diag
      rw [finOrderedProd_diagonal] at hann_diag
      have hii := congrFun (congrFun hann_diag i) i
      simpa [Matrix.diagonal_apply] using hii
    have hpow_X : ∀ s : ℕ, X ^ s = Q * (Matrix.diagonal d ^ s) * Qᵀ := by
      intro s
      induction s with
      | zero => simp [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ]
      | succ s ihs =>
        rw [pow_succ, pow_succ, ihs, hX_diag]
        have hmid : Q * Matrix.diagonal d ^ s * Qᵀ *
            (Q * Matrix.diagonal d * Qᵀ) =
            Q * Matrix.diagonal d ^ s * (Qᵀ * Q) *
              (Matrix.diagonal d * Qᵀ) := by simp only [Matrix.mul_assoc]
        rw [hmid, hQtQ, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    have htrace_d : ∀ r ∈ Finset.Icc 1 p,
        ∑ i : Fin n, (d i) ^ r =
          ∑ j : Fin (p + 1), ((k j.succ - k j.castSucc : ℕ) : ℝ) * (b j) ^ r := by
      intro r hr
      have htr_r := htr r hr
      rw [hpow_X r, Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul, Matrix.diagonal_pow,
        Matrix.trace_diagonal] at htr_r
      simpa using htr_r
    obtain ⟨σ, hσ⟩ := exists_perm_diagonal_eq_flagDiagVec hk0 hkn hk_mono hb hroot_d htrace_d
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun u v ↦ if σ u = v then 1 else 0
    have hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext u v
      simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (σ.injective h1).symm h2
      · exact absurd (congrArg σ h3.symm) h1
      · rfl
    have hdiag_perm : Matrix.diagonal d = P * D * Pᵀ := by
      ext u v
      simp only [P, D, flagDiagMatrix, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.mul_apply, Matrix.transpose_apply,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      split_ifs with h1
      · subst h1
        simp [hσ u]
      · simp [σ.injective.eq_iff, h1]
    refine ⟨Q * P, Submonoid.mul_mem _ hQ hP, ?_⟩
    rw [hX_diag, hdiag_perm, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  · rintro ⟨V, hV, rfl⟩
    have hVℂ : V.map (algebraMap ℝ ℂ) ∈ Matrix.orthogonalGroup (Fin n) ℂ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
      have hmap := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ ℂ)) hVVt
      rw [Matrix.map_mul, Matrix.transpose_map] at hmap
      rw [hmap]
      ext u v
      simp [Matrix.one_apply, apply_ite]
    have hℂ : (V * D * Vᵀ).map (algebraMap ℝ ℂ) ∈ (flagVariety k b).complexLocus := by
      rw [flagVariety_complexLocus_iff hk0 hkn hk_mono hb]
      refine ⟨V.map (algebraMap ℝ ℂ), hVℂ, ?_⟩
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    intro f hf
    have h := hℂ f hf
    rw [MvPolynomial.eval_map] at h
    have h_eq : ∀ g : MvPolynomial (Fin n × Fin n) ℝ,
        MvPolynomial.eval₂ (algebraMap ℝ ℂ)
          (fun p : Fin n × Fin n ↦ ((V * D * Vᵀ).map (algebraMap ℝ ℂ)) p.1 p.2) g =
        (algebraMap ℝ ℂ) (MvPolynomial.eval (fun p : Fin n × Fin n ↦ (V * D * Vᵀ) p.1 p.2) g) := by
      intro g
      induction g using MvPolynomial.induction_on' with
      | add g₁ g₂ ih₁ ih₂ =>
        simp only [map_add, MvPolynomial.eval₂_add, ih₁, ih₂]
      | monomial d c =>
        simp [MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial, Matrix.map_apply]
    rw [h_eq f] at h
    exact (algebraMap ℝ ℂ).injective (by simpa using h)

end IsospectralModel

end Papers.arxiv_2502_10336
