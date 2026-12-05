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

public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2502_10336.FlagEDDegree

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Papers.arxiv_2502_10336.FlagNearestPoint

/-!
# Euclidean Distance Degree of the Grassmannian and Coordinate-Free Schubert Embedding

Formalization of Section 2 `(ii)` and the Grassmannian / coordinate-free
Schubert foundations of Section 4 of Lai, Lim, and Ye, *Euclidean distance
degree in manifold optimization* (`arXiv:2502.10336`):

1. **Quadratic model of the Grassmannian**:
   `grassmannDiagMatrix`, `grassmannOrbit`, and `grassmannVariety` cutting out
   `Gr_{a,b}(k, n) = {X ∈ Sym^2(ℝ^n) : (X - a I_n)(X - b I_n) = 0, tr(X) = a k + b (n - k)}`,
   identified with the `p = 1` isospectral flag variety (`grassmannVariety_eq_flagVariety`), its
   real orthogonal orbit (`grassmannVariety_realLocus_eq_orbit`), and its complex locus
   (`grassmannVariety_complexLocus_iff`).
2. **Grassmannian ED degree, stationary points, and nearest point (Corollaries 4.1 and 4.2)**:
   `grassmann_hasZariskiGenericEDDegree`, `grassmann_edDegree` (`edDegree = Nat.choose n k`),
   `grassmann_real_stationary_points`, `grassmann_complex_stationary_points`,
   `grassmann_stationary_points_real`, `grassmann_real_stationary_points_card`,
   `grassmann_complex_stationary_points_card`, and `grassmann_nearest_point`.
3. **Schubert varieties between two subspaces (Definition 4.3)**:
   `schubertVariety`, `schubertVarietyPlus`, `schubertVarietyMinus`, and the canonical
   Grassmannian equivalence
   `schubertGrassmannianEquiv : schubertVariety U W ≃ Gr(l - k, ℝ^{m - k})`.
4. **Coordinate-free orthogonal-projection embedding `φ : Gr(l, ℝ^n) ≃ Gr_{a,b}(l, n)`**:
   `orthoProjMatrix`, `grassmannEmbed`, `grassmannEmbed_eq_conj_of_span`, and
   `grassmannEmbedEquiv`.

## Main declarations

* `grassmannDiagMatrix`, `grassmannOrbit`, `grassmannVariety`, `grassmannVariety_eq_flagVariety`,
  `grassmannVariety_realLocus_eq_orbit`, `grassmannVariety_complexLocus_iff`.
* `grassmann_multinomial_eq_choose`, `grassmann_hasZariskiGenericEDDegree`, `grassmann_edDegree`
  (Corollary 4.1).
* `grassmann_real_stationary_points`, `grassmann_complex_stationary_points`,
  `grassmann_stationary_points_real`, `grassmann_real_stationary_points_card`,
  `grassmann_complex_stationary_points_card` (Corollary 4.2), `grassmann_nearest_point`.
* `schubertVariety`, `schubertVarietyPlus`, `schubertVarietyMinus`,
  `schubertGrassmannianEquiv` (Definition 4.3).
* `matrixCol`, `orthoProjMatrix`, `grassmannEmbed`, `grassmannEmbed_eq_conj_of_span`,
  `grassmannEmbedEquiv`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.10336`):
* Section `\label{sec:man}`, item `\label{it:quad}` (`grassmannOrbit`, `grassmannVariety`).
* Section `\label{sec:Gr}`, Corollary `\label{cor:GrEDdeg}` (`grassmann_edDegree`),
  Corollary `\label{cor:GrStationary}` (`grassmann_real_stationary_points`,
  `grassmann_complex_stationary_points`, `grassmann_stationary_points_real`,
  `grassmann_real_stationary_points_card`, `grassmann_complex_stationary_points_card`),
  Definition `\label{def:Schu}` (`schubertVariety`, `schubertGrassmannianEquiv`), and the
  coordinate-free embedding `\varphi` (`grassmannEmbed`, `grassmannEmbedEquiv`).

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial BigOperators InnerProductSpace

namespace Papers.arxiv_2502_10336

/-! ### 1. Quadratic model of the Grassmannian (Section 2 `(ii)`) -/

section GrassmannQuadraticModel

/-- Monotonicity of the two-step dimension vector `![0, k, n]` for `k ≤ n`. -/
theorem grassmannStepMonotone {k n : ℕ} (hk : k ≤ n) :
    Monotone (![0, k, n] : Fin 3 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Canonical diagonal representative `diag(a I_k, b I_{n - k})` of the quadratic model
`Gr_{a,b}(k, n)` from Section 2 `(ii)` of `arXiv:2502.10336`. -/
def grassmannDiagMatrix {k n : ℕ} (_hk : k ≤ n) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.1 < k then a else b

/-- Definitional expansion of `grassmannDiagMatrix`. -/
theorem grassmannDiagMatrix_def {k n : ℕ} (hk : k ≤ n) (a b : ℝ) :
    grassmannDiagMatrix hk a b = Matrix.diagonal fun i : Fin n ↦ if i.1 < k then a else b :=
  rfl

@[simp]
theorem grassmannDiagMatrix_apply {k n : ℕ} (hk : k ≤ n) (a b : ℝ) (i j : Fin n) :
    grassmannDiagMatrix hk a b i j = if i = j then (if i.1 < k then a else b) else 0 := by
  simp [grassmannDiagMatrix, Matrix.diagonal_apply]

theorem grassmannDiagMatrix_isSymm {k n : ℕ} (hk : k ≤ n) (a b : ℝ) :
    (grassmannDiagMatrix hk a b).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Identification of `grassmannDiagMatrix` with the `p = 1` case of `flagDiagMatrix`. -/
theorem grassmannDiagMatrix_eq_flagDiagMatrix {k n : ℕ} (hk : k ≤ n) (a b : ℝ) :
    grassmannDiagMatrix hk a b =
      flagDiagMatrix (k := ![0, k, n]) (by simp) (by simp) (grassmannStepMonotone hk) ![a, b] := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [grassmannDiagMatrix_apply, flagDiagMatrix_def, flagDiagVec_apply,
      Matrix.diagonal_apply, ↓reduceIte]
    split_ifs with hik
    · have hidx : flagBlockIndex (k := ![0, k, n]) (by simp) (by simp)
          (grassmannStepMonotone hk) i = 0 :=
        (flagBlockIndex_eq_iff _ _ _ _ _).2 (by simp [hik])
      rw [hidx]; rfl
    · have hidx : flagBlockIndex (k := ![0, k, n]) (by simp) (by simp)
          (grassmannStepMonotone hk) i = 1 :=
        (flagBlockIndex_eq_iff _ _ _ _ _).2 (by simp [Nat.not_lt.1 hik, i.2])
      rw [hidx]; rfl
  · simp [grassmannDiagMatrix_apply, flagDiagMatrix_def, hij]

/-- Real `O_n(ℝ)`-orbit presentation `{V * diag(a I_k, b I_{n - k}) * Vᵀ : V ∈ O_n(ℝ)}` of
`Gr_{a,b}(k, n)`. -/
def grassmannOrbit {k n : ℕ} (hk : k ≤ n) (a b : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∃ V ∈ Matrix.orthogonalGroup (Fin n) ℝ, X = V * grassmannDiagMatrix hk a b * Vᵀ}

/-- Definitional expansion of `grassmannOrbit`. -/
theorem grassmannOrbit_def {k n : ℕ} (hk : k ≤ n) (a b : ℝ) :
    grassmannOrbit hk a b =
      {X | ∃ V ∈ Matrix.orthogonalGroup (Fin n) ℝ, X = V * grassmannDiagMatrix hk a b * Vᵀ} :=
  rfl

theorem grassmannOrbit_eq_flagOrbit {k n : ℕ} (hk : k ≤ n) (a b : ℝ) :
    grassmannOrbit hk a b =
      flagOrbit (k := ![0, k, n]) (by simp) (by simp) (grassmannStepMonotone hk) ![a, b] := by
  rw [grassmannOrbit_def, flagOrbit_def, grassmannDiagMatrix_eq_flagDiagMatrix hk a b]

/-- Real affine variety presentation of the quadratic model `Gr_{a,b}(k, n)` in `ℝ^{n × n}`,
defined by `Xᵀ = X`, `(X - a I_n)(X - b I_n) = 0`, and `tr(X) = a k + b (n - k)` (Section 2 `(ii)`
of `arXiv:2502.10336`). -/
noncomputable def grassmannVariety {k n : ℕ} (_hk : k ≤ n) (a b : ℝ) :
    RealMatrixVariety (Fin n) (Fin n) where
  polys :=
    ((Finset.univ ×ˢ Finset.univ).image fun idx : Fin n × Fin n ↦
        MvPolynomial.X idx - MvPolynomial.X (idx.2, idx.1)) ∪
    (((Finset.univ ×ˢ Finset.univ).image fun idx : Fin n × Fin n ↦
        (((Matrix.of (fun r c ↦ MvPolynomial.X (r, c)) :
              Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) -
            (MvPolynomial.C a : MvPolynomial (Fin n × Fin n) ℝ) •
              (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ))) *
          ((Matrix.of (fun r c ↦ MvPolynomial.X (r, c)) :
              Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) -
            (MvPolynomial.C b : MvPolynomial (Fin n × Fin n) ℝ) •
              (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)))) idx.1 idx.2) ∪
      ({(Matrix.of (fun r c : Fin n ↦ MvPolynomial.X (r, c))).trace -
          MvPolynomial.C (a * (k : ℝ) + b * ((n - k : ℕ) : ℝ))} :
        Finset (MvPolynomial (Fin n × Fin n) ℝ)))

/-- Definitional expansion of `grassmannVariety`. -/
theorem grassmannVariety_def {k n : ℕ} (hk : k ≤ n) (a b : ℝ) :
    (grassmannVariety hk a b).polys =
      ((Finset.univ ×ˢ Finset.univ).image fun idx : Fin n × Fin n ↦
          MvPolynomial.X idx - MvPolynomial.X (idx.2, idx.1)) ∪
      (((Finset.univ ×ˢ Finset.univ).image fun idx : Fin n × Fin n ↦
          (((Matrix.of (fun r c ↦ MvPolynomial.X (r, c)) :
                Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) -
              (MvPolynomial.C a : MvPolynomial (Fin n × Fin n) ℝ) •
                (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ))) *
            ((Matrix.of (fun r c ↦ MvPolynomial.X (r, c)) :
                Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) -
              (MvPolynomial.C b : MvPolynomial (Fin n × Fin n) ℝ) •
                (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)))) idx.1 idx.2) ∪
        ({(Matrix.of (fun r c : Fin n ↦ MvPolynomial.X (r, c))).trace -
            MvPolynomial.C (a * (k : ℝ) + b * ((n - k : ℕ) : ℝ))} :
          Finset (MvPolynomial (Fin n × Fin n) ℝ))) :=
  rfl

/-- `Gr_{a,b}(k, n)` is the `p = 1` specialization of `Flag_{b_1, b_2}(k_1, n)` with
`(k_0, k_1, k_2) = (0, k, n)` and `(b_1, b_2) = (a, b)`. -/
theorem grassmannVariety_eq_flagVariety {k n : ℕ} (hk : k ≤ n) (a b : ℝ) :
    grassmannVariety hk a b = flagVariety (p := 1) ![0, k, n] ![a, b] := by
  have hann :
      (((Matrix.of (fun r c ↦ MvPolynomial.X (r, c)) :
            Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) -
          (MvPolynomial.C a : MvPolynomial (Fin n × Fin n) ℝ) •
            (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ))) *
        ((Matrix.of (fun r c ↦ MvPolynomial.X (r, c)) :
            Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) -
          (MvPolynomial.C b : MvPolynomial (Fin n × Fin n) ℝ) •
            (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)))) =
        flagAnnihilatingMatrix ![a, b] := by
    simp [flagAnnihilatingMatrix_def, finOrderedProd_def, List.finRange_succ]
  have hpolys :
      (grassmannVariety hk a b).polys = (flagVariety (p := 1) ![0, k, n] ![a, b]).polys := by
    rw [grassmannVariety_def, flagVariety_def]
    simp only [hann]
    congr 1; congr 1
    have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
    rw [hIcc, Finset.image_singleton]
    congr 1
    simp only [flagTracePoly_def, pow_one]
    congr 2
    simp [Fin.sum_univ_two]; ring
  cases h1 : grassmannVariety hk a b
  cases h2 : flagVariety (p := 1) ![0, k, n] ![a, b]
  rw [h1, h2] at hpolys
  simp_all

private theorem grassmannVariety_locus_iff {k n : ℕ} (_hk : k ≤ n) (a b : ℝ)
    {K : Type*} [Field K] [Algebra ℝ K] (X : Matrix (Fin n) (Fin n) K) :
    (∀ f ∈ (grassmannVariety _hk a b).polys,
      MvPolynomial.eval (fun p ↦ X p.1 p.2) (MvPolynomial.map (algebraMap ℝ K) f) = 0) ↔
      X.IsSymm ∧
        (X - algebraMap ℝ K a • (1 : Matrix (Fin n) (Fin n) K)) *
          (X - algebraMap ℝ K b • (1 : Matrix (Fin n) (Fin n) K)) = 0 ∧
        X.trace = algebraMap ℝ K (a * (k : ℝ) + b * ((n - k : ℕ) : ℝ)) := by
  let Xvar : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ) :=
    Matrix.of fun r c ↦ MvPolynomial.X (r, c)
  let Ca : MvPolynomial (Fin n × Fin n) ℝ := MvPolynomial.C a
  let Cb : MvPolynomial (Fin n × Fin n) ℝ := MvPolynomial.C b
  let φ : MvPolynomial (Fin n × Fin n) ℝ →+* K :=
    (MvPolynomial.eval fun p ↦ X p.1 p.2).comp (MvPolynomial.map (algebraMap ℝ K))
  have hquad_map : ((Xvar - Ca • 1) * (Xvar - Cb • 1)).map φ =
      (X - algebraMap ℝ K a • 1) * (X - algebraMap ℝ K b • 1) := by
    ext u v
    simp only [Xvar, Ca, Cb, φ, Matrix.map_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, RingHom.comp_apply,
      map_sum, map_mul, map_sub, MvPolynomial.eval_map, MvPolynomial.eval₂_X]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hur : u = r <;> by_cases hrv : r = v
    · subst hur hrv; simp
    · subst hur; simp [hrv]
    · subst hrv; simp [hur]
    · simp [hur, hrv]
  rw [grassmannVariety_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, and_self, true_and, Prod.exists, Finset.mem_singleton]
  constructor
  · intro hX
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      have hp := hX (MvPolynomial.X (i, j) - MvPolynomial.X (j, i)) (Or.inl ⟨i, j, rfl⟩)
      simp only [map_sub, MvPolynomial.eval_map, MvPolynomial.eval₂_X, sub_eq_zero] at hp
      exact hp.symm
    · ext i j
      have hp := hX _ (Or.inr (Or.inl ⟨i, j, rfl⟩))
      have hentry := congrFun (congrFun hquad_map i) j
      rw [Matrix.map_apply] at hentry
      exact hentry.symm.trans hp
    · have hp := hX _ (Or.inr (Or.inr rfl))
      simp only [map_sub, MvPolynomial.eval_map, MvPolynomial.eval₂_C, sub_eq_zero] at hp
      rw [← hp]; simp [Matrix.trace, Matrix.diag_apply]
  · rintro ⟨hsymm, hquad, htr⟩ f hf
    rcases hf with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | rfl
    · simp only [map_sub, MvPolynomial.eval_map, MvPolynomial.eval₂_X, sub_eq_zero]
      exact congrFun (congrFun hsymm j) i
    · have hentry := congrFun (congrFun hquad_map i) j
      simp only [hquad, Matrix.zero_apply] at hentry
      exact hentry
    · simp only [map_sub, MvPolynomial.eval_map, MvPolynomial.eval₂_C, sub_eq_zero]
      rw [← htr]; simp [Matrix.trace, Matrix.diag_apply]

/-- Polynomial equation characterization of `(grassmannVariety hk a b).realLocus`. -/
theorem grassmannVariety_realLocus_iff {k n : ℕ} (hk : k ≤ n) (a b : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ (grassmannVariety hk a b).realLocus ↔
      X.IsSymm ∧
        (X - a • (1 : Matrix (Fin n) (Fin n) ℝ)) * (X - b • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 ∧
        X.trace = a * (k : ℝ) + b * ((n - k : ℕ) : ℝ) := by
  have h := grassmannVariety_locus_iff (K := ℝ) hk a b X
  simp only [MvPolynomial.eval_map, Algebra.algebraMap_self, MvPolynomial.eval₂_id] at h
  exact h

/-- Polynomial equation characterization of `(grassmannVariety hk a b).complexLocus`. -/
theorem grassmannVariety_complexLocus_eq_iff {k n : ℕ} (hk : k ≤ n) (a b : ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ (grassmannVariety hk a b).complexLocus ↔
      X.IsSymm ∧
        (X - algebraMap ℝ ℂ a • (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (X - algebraMap ℝ ℂ b • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 ∧
        X.trace = algebraMap ℝ ℂ (a * (k : ℝ) + b * ((n - k : ℕ) : ℝ)) :=
  grassmannVariety_locus_iff (K := ℂ) hk a b X

/-- For `a ≠ b`, the real locus of `grassmannVariety hk a b` equals the orthogonal orbit
`grassmannOrbit hk a b` (Section 2 `(ii)` of `arXiv:2502.10336`). -/
theorem grassmannVariety_realLocus_eq_orbit {k n : ℕ} (hk : k ≤ n) {a b : ℝ} (hab : a ≠ b) :
    (grassmannVariety hk a b).realLocus = grassmannOrbit hk a b := by
  have hb : Function.Injective (![a, b] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  rw [grassmannVariety_eq_flagVariety hk a b, grassmannOrbit_eq_flagOrbit hk a b]
  exact flagVariety_realLocus_eq_orbit rfl rfl (grassmannStepMonotone hk) hb

/-- For `a ≠ b`, the complex locus `(grassmannVariety hk a b).complexLocus` consists of the
`O_n(ℂ)`-conjugates of `diag(a I_k, b I_{n - k})`. -/
theorem grassmannVariety_complexLocus_iff {k n : ℕ} (hk : k ≤ n) {a b : ℝ} (hab : a ≠ b)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ (grassmannVariety hk a b).complexLocus ↔
      ∃ V ∈ Matrix.orthogonalGroup (Fin n) ℂ,
        X = V * (grassmannDiagMatrix hk a b).map (algebraMap ℝ ℂ) * Vᵀ := by
  have hb : Function.Injective (![a, b] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  rw [grassmannVariety_eq_flagVariety hk a b, grassmannDiagMatrix_eq_flagDiagMatrix hk a b]
  exact flagVariety_complexLocus_iff rfl rfl (grassmannStepMonotone hk) hb X

end GrassmannQuadraticModel

/-! ### 2. ED degree, stationary points, and nearest point on the Grassmannian
(Corollaries 4.1 & 4.2) -/

section GrassmannEDDegree

/-- The `p = 1` multinomial coefficient `(n; k, n - k)` equals `Nat.choose n k`. -/
theorem grassmann_multinomial_eq_choose {k n : ℕ} (hk : k ≤ n) :
    Nat.multinomial Finset.univ
        (fun j : Fin 2 ↦ (![0, k, n] : Fin 3 → ℕ) j.succ - (![0, k, n] : Fin 3 → ℕ) j.castSucc) =
      Nat.choose n k := by
  let w : Fin 2 → ℕ :=
    fun j ↦ (![0, k, n] : Fin 3 → ℕ) j.succ - (![0, k, n] : Fin 3 → ℕ) j.castSucc
  have hspec := Nat.multinomial_spec Finset.univ w
  have hsum : ∑ j : Fin 2, w j = n := by
    simp [w, Fin.sum_univ_two]
    omega
  have hprod : ∏ j : Fin 2, Nat.factorial (w j) = Nat.factorial k * Nat.factorial (n - k) := by
    simp [w, Fin.prod_univ_two]
  rw [hsum, hprod] at hspec
  have hchoose := Nat.choose_mul_factorial_mul_factorial hk
  have hpos : 0 < Nat.factorial k * Nat.factorial (n - k) :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
  exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)

/-- **Corollary 4.2 (Real stationary points) of `arXiv:2502.10336`**: For `A ∈ Sym^2(ℝ^n)` with
distinct eigenvalues `A = Q * diag(a_1, …, a_n) * Qᵀ` (`Q ∈ O_n(ℝ)`) and `a ≠ b`, the real
stationary points of `δ_A` on `Gr_{a,b}(k, n)` are `Q * P_τ * diag(a I_k, b I_{n-k}) * P_τᵀ * Qᵀ`
(`τ ∈ Perm (Fin n)`). -/
theorem grassmann_real_stationary_points {k n : ℕ} (hk : k ≤ n) {a b : ℝ} (hab : a ≠ b)
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {eig : Fin n → ℝ} (heig : Function.Injective eig)
    (hA_decomp : A = Q * Matrix.diagonal eig * Qᵀ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ realStationaryPoints (grassmannVariety hk a b) A ↔
      ∃ τ : Equiv.Perm (Fin n),
        X = Q * permMatrix ℝ τ * grassmannDiagMatrix hk a b * (permMatrix ℝ τ)ᵀ * Qᵀ := by
  have hb : Function.Injective (![a, b] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  rw [grassmannVariety_eq_flagVariety hk a b, grassmannDiagMatrix_eq_flagDiagMatrix hk a b]
  exact flag_real_stationary_points rfl rfl (grassmannStepMonotone hk) hb hQ heig hA_decomp X

/-- **Corollary 4.2 (Complex stationary points) of `arXiv:2502.10336`**: For
`A : Matrix (Fin n) (Fin n) ℝ` whose symmetric part `(A + Aᵀ)/2` has distinct eigenvalues
`Q * diag(eig) * Qᵀ` (`Q ∈ O_n(ℝ)`) and `a ≠ b`, every complex stationary point of `δ_A` on
`Gr_{a,b}(k, n)^ℂ` is the complexification of one of the `Nat.choose n k` real stationary
points. -/
theorem grassmann_complex_stationary_points {k n : ℕ} (hk : k ≤ n) {a b : ℝ} (hab : a ≠ b)
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {eig : Fin n → ℝ} (heig : Function.Injective eig)
    (hS_decomp : (2 : ℝ)⁻¹ • (A + Aᵀ) = Q * Matrix.diagonal eig * Qᵀ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ complexStationaryPoints (grassmannVariety hk a b) A ↔
      ∃ τ : Equiv.Perm (Fin n),
        X = (Q * permMatrix ℝ τ * grassmannDiagMatrix hk a b *
          (permMatrix ℝ τ)ᵀ * Qᵀ).map (algebraMap ℝ ℂ) := by
  have hb : Function.Injective (![a, b] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  rw [grassmannVariety_eq_flagVariety hk a b, grassmannDiagMatrix_eq_flagDiagMatrix hk a b]
  exact flag_complex_stationary_points rfl rfl (grassmannStepMonotone hk) hb hQ heig hS_decomp X

/-- **Corollary 4.2 (Reality of stationary points) of `arXiv:2502.10336`**: For generic `A`
(such that `(A + Aᵀ)/2` has distinct eigenvalues) and `a ≠ b`, all complex stationary points of
`δ_A : Gr_{a,b}(k, n)^ℂ → ℂ` are contained in `Gr_{a,b}(k, n)`. -/
theorem grassmann_stationary_points_real {k n : ℕ} (hk : k ≤ n) {a b : ℝ} (hab : a ≠ b)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hsep : ((2 : ℝ)⁻¹ • (A + Aᵀ)).charpoly.Separable) :
    complexStationaryPoints (grassmannVariety hk a b) A ⊆
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ ℂ)) ''
        (grassmannVariety hk a b).realLocus := by
  have hb : Function.Injective (![a, b] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  rw [grassmannVariety_eq_flagVariety hk a b]
  exact flag_stationary_points_real rfl rfl (grassmannStepMonotone hk) hb hsep

/-- Zariski-generic ED degree witness for `grassmannVariety hk a b`
(`HasZariskiGenericEDDegree`). -/
theorem grassmann_hasZariskiGenericEDDegree {k n : ℕ} (hk : k ≤ n) {a b : ℝ} (hab : a ≠ b) :
    HasZariskiGenericEDDegree (grassmannVariety hk a b) (Nat.choose n k) := by
  have hb : Function.Injective (![a, b] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  rw [grassmannVariety_eq_flagVariety hk a b, ← grassmann_multinomial_eq_choose hk]
  exact flag_hasZariskiGenericEDDegree rfl rfl (grassmannStepMonotone hk) hb

/-- **Corollary 4.1 of `arXiv:2502.10336`**: `ED(Gr_{a,b}(k, n)) = Nat.choose n k`. -/
theorem grassmann_edDegree {k n : ℕ} (hk : k ≤ n) {a b : ℝ} (hab : a ≠ b) :
    edDegree (grassmannVariety hk a b) = Nat.choose n k :=
  edDegree_eq_of_hasZariskiGenericEDDegree (grassmann_hasZariskiGenericEDDegree hk hab)

/-- **Corollary 4.2 (Real stationary-point count) of `arXiv:2502.10336`**: For `A ∈ Sym^2(ℝ^n)`
with distinct eigenvalues `A = Q * diag(eig) * Qᵀ` (`Q ∈ O_n(ℝ)`) and `a ≠ b`, the set of real
stationary points of `δ_A` on `Gr_{a,b}(k, n)` is finite of cardinality `Nat.choose n k`. -/
theorem grassmann_real_stationary_points_card {k n : ℕ} (hk : k ≤ n) {a b : ℝ} (hab : a ≠ b)
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {eig : Fin n → ℝ} (heig : Function.Injective eig)
    (hA_decomp : A = Q * Matrix.diagonal eig * Qᵀ) :
    (realStationaryPoints (grassmannVariety hk a b) A).Finite ∧
      (realStationaryPoints (grassmannVariety hk a b) A).ncard = Nat.choose n k := by
  have hb : Function.Injective (![a, b] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  rw [grassmannVariety_eq_flagVariety hk a b, ← grassmann_multinomial_eq_choose hk]
  exact flag_real_stationary_points_card rfl rfl (grassmannStepMonotone hk) hb hQ heig hA_decomp

/-- **Corollary 4.2 (Complex stationary-point count) of `arXiv:2502.10336`**: For
`A : Matrix (Fin n) (Fin n) ℝ` whose symmetric part `(A + Aᵀ)/2` has distinct eigenvalues
`Q * diag(eig) * Qᵀ` (`Q ∈ O_n(ℝ)`) and `a ≠ b`, the set of complex stationary points of `δ_A` on
`Gr_{a,b}(k, n)^ℂ` is finite of cardinality `Nat.choose n k`. -/
theorem grassmann_complex_stationary_points_card {k n : ℕ} (hk : k ≤ n) {a b : ℝ} (hab : a ≠ b)
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {eig : Fin n → ℝ} (heig : Function.Injective eig)
    (hS_decomp : (2 : ℝ)⁻¹ • (A + Aᵀ) = Q * Matrix.diagonal eig * Qᵀ) :
    (complexStationaryPoints (grassmannVariety hk a b) A).Finite ∧
      (complexStationaryPoints (grassmannVariety hk a b) A).ncard = Nat.choose n k := by
  let mapℂ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun M ↦ M.map (algebraMap ℝ ℂ)
  have hmap_inj : Function.Injective mapℂ := by
    intro M₁ M₂ h
    ext u v
    exact (algebraMap ℝ ℂ).injective (congrFun (congrFun h u) v)
  have himg : complexStationaryPoints (grassmannVariety hk a b) A =
      mapℂ '' realStationaryPoints (grassmannVariety hk a b) ((2 : ℝ)⁻¹ • (A + Aᵀ)) := by
    ext X
    rw [grassmann_complex_stationary_points hk hab hQ heig hS_decomp]
    simp only [Set.mem_image, grassmann_real_stationary_points hk hab hQ heig hS_decomp]
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨_, ⟨τ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
      exact ⟨τ, rfl⟩
  obtain ⟨hfin, hcard⟩ := grassmann_real_stationary_points_card hk hab hQ heig hS_decomp
  rw [himg]
  exact ⟨hfin.image mapℂ, (Set.ncard_image_of_injective _ hmap_inj).trans hcard⟩

/-- **Nearest point on a Grassmannian (`p = 1` case of Corollary 3.5 / Corollary 4.7 of
`arXiv:2502.10336`)**: For `A ∈ Sym^2(ℝ^n)` with eigenvalue decomposition
`A = Q * diag(eig_1, …, eig_n) * Qᵀ` (`Q ∈ O_n(ℝ)`) having `eig_1 > ⋯ > eig_n` and `a > b`,
`X_* = Q * diag(a I_k, b I_{n - k}) * Qᵀ` is the unique global minimizer of `‖A - X‖²` on
`Gr_{a,b}(k, n)`. -/
theorem grassmann_nearest_point {k n : ℕ} (hk : k ≤ n) {a b : ℝ} (hab : b < a)
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {eig : Fin n → ℝ} (heig : StrictAnti eig)
    (hA_decomp : A = Q * Matrix.diagonal eig * Qᵀ) :
    let X₀ := Q * grassmannDiagMatrix hk a b * Qᵀ
    X₀ ∈ (grassmannVariety hk a b).realLocus ∧
      ∀ X ∈ (grassmannVariety hk a b).realLocus,
        frobeniusSq (A - X₀) ≤ frobeniusSq (A - X) ∧
          (frobeniusSq (A - X₀) = frobeniusSq (A - X) → X = X₀) := by
  have hb : StrictAnti (![a, b] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  rw [grassmannVariety_eq_flagVariety hk a b, grassmannDiagMatrix_eq_flagDiagMatrix hk a b]
  exact flag_nearest_point rfl rfl (grassmannStepMonotone hk) hb hQ heig hA_decomp

end GrassmannEDDegree

/-! ### 3. Schubert varieties between two subspaces (Definition 4.3) -/

section SchubertDefinition

/-- **Definition 4.3 of `arXiv:2502.10336`**: Given
`U ∈ Gr(k, ℝ^n)` and `W ∈ Gr(m, ℝ^n)`, the Schubert variety `Ω(U, W) ⊆ Gr(l, ℝ^n)` of
`l`-dimensional subspaces between `U` and `W`. -/
def schubertVariety {k l m n : ℕ}
    (U : Grassmannian ℝ k (EuclideanSpace ℝ (Fin n)))
    (W : Grassmannian ℝ m (EuclideanSpace ℝ (Fin n))) :
    Set (Grassmannian ℝ l (EuclideanSpace ℝ (Fin n))) :=
  {V | U.submodule ≤ V.submodule ∧ V.submodule ≤ W.submodule}

@[simp, grind =]
theorem mem_schubertVariety_iff {k l m n : ℕ}
    {U : Grassmannian ℝ k (EuclideanSpace ℝ (Fin n))}
    {W : Grassmannian ℝ m (EuclideanSpace ℝ (Fin n))}
    {V : Grassmannian ℝ l (EuclideanSpace ℝ (Fin n))} :
    V ∈ schubertVariety U W ↔ U.submodule ≤ V.submodule ∧ V.submodule ≤ W.submodule :=
  Iff.rfl

/-- Upper Schubert variety `Ω_+(U) = {V ∈ Gr(l, ℝ^n) : U ⊆ V}` (Section 4 of `arXiv:2502.10336`). -/
def schubertVarietyPlus {k l n : ℕ}
    (U : Grassmannian ℝ k (EuclideanSpace ℝ (Fin n))) :
    Set (Grassmannian ℝ l (EuclideanSpace ℝ (Fin n))) :=
  {V | U.submodule ≤ V.submodule}

/-- Lower Schubert variety `Ω_-(W) = {V ∈ Gr(l, ℝ^n) : V ⊆ W}` (Section 4 of `arXiv:2502.10336`). -/
def schubertVarietyMinus {l m n : ℕ}
    (W : Grassmannian ℝ m (EuclideanSpace ℝ (Fin n))) :
    Set (Grassmannian ℝ l (EuclideanSpace ℝ (Fin n))) :=
  {V | V.submodule ≤ W.submodule}

theorem schubertVariety_eq_schubertVarietyPlus {k l n : ℕ}
    (U : Grassmannian ℝ k (EuclideanSpace ℝ (Fin n))) :
    schubertVariety (l := l) U
        (Grassmannian.ofFinrankEq (K := ℝ) (V := EuclideanSpace ℝ (Fin n)) (k := n) (by simp)) =
      schubertVarietyPlus U := by
  ext V; simp [schubertVariety, schubertVarietyPlus]

theorem schubertVariety_eq_schubertVarietyMinus {l m n : ℕ}
    (W : Grassmannian ℝ m (EuclideanSpace ℝ (Fin n))) :
    schubertVariety (l := l) (Grassmannian.defaultZero ℝ (EuclideanSpace ℝ (Fin n))) W =
      schubertVarietyMinus W := by
  ext V; simp [schubertVariety, schubertVarietyMinus]

/-- Canonical Grassmannian equivalence `Ω(U, W) ≃ Gr(l - k, ℝ^{m - k})` from equation
`\label{eq:OmGr}` of `arXiv:2502.10336` for `k ≤ l ≤ m ≤ n` and `U ≤ W`. -/
noncomputable def schubertGrassmannianEquiv {k l m n : ℕ}
    (hkl : k ≤ l) (_hlm : l ≤ m) (_hmn : m ≤ n)
    {U : Grassmannian ℝ k (EuclideanSpace ℝ (Fin n))}
    {W : Grassmannian ℝ m (EuclideanSpace ℝ (Fin n))}
    (hUW : U.submodule ≤ W.submodule) :
    schubertVariety (l := l) U W ≃ Grassmannian ℝ (l - k) (EuclideanSpace ℝ (Fin (m - k))) := by
  let U_in_W : Submodule ℝ W.submodule := U.submodule.comap W.submodule.subtype
  have hU_in_W_finrank : Module.finrank ℝ U_in_W = k :=
    (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hUW)).trans U.finrank_submodule
  have hQ_finrank : Module.finrank ℝ (W.submodule ⧸ U_in_W) = m - k := by
    have hadd := Submodule.finrank_quotient_add_finrank U_in_W
    rw [W.finrank_submodule, hU_in_W_finrank] at hadd
    omega
  let eQ : (W.submodule ⧸ U_in_W) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m - k)) :=
    LinearEquiv.ofFinrankEq (W.submodule ⧸ U_in_W) (EuclideanSpace ℝ (Fin (m - k)))
      (hQ_finrank.trans (by simp))
  let e1 : schubertVariety (l := l) U W ≃ Grassmannian ℝ (l - k) (W.submodule ⧸ U_in_W) :=
    { toFun := fun V ↦
        let V_in_W : Submodule ℝ W.submodule := V.1.submodule.comap W.submodule.subtype
        have hV_finrank : Module.finrank ℝ V_in_W = l :=
          (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe V.2.2)).trans
            V.1.finrank_submodule
        have hUV_W : U_in_W ≤ V_in_W := Submodule.comap_mono V.2.1
        let f₁ : V_in_W →ₗ[ℝ] (W.submodule ⧸ U_in_W) := U_in_W.mkQ.comp V_in_W.subtype
        have hrange1 : LinearMap.range f₁ = V_in_W.map U_in_W.mkQ := by
          rw [LinearMap.range_comp, Submodule.range_subtype]
        have hker1 : LinearMap.ker f₁ = U_in_W.comap V_in_W.subtype := by
          rw [LinearMap.ker_comp, Submodule.ker_mkQ]
        have hT_finrank : Module.finrank ℝ (V_in_W.map U_in_W.mkQ) = l - k := by
          have hadd := LinearMap.finrank_range_add_finrank_ker f₁
          rw [hrange1, hker1, (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hUV_W)),
            hU_in_W_finrank, hV_finrank] at hadd
          omega
        ⟨V_in_W.map U_in_W.mkQ, inferInstance, hT_finrank⟩
      invFun := fun T ↦
        let S_in_W : Submodule ℝ W.submodule := T.submodule.comap U_in_W.mkQ
        have hU_le_S : U_in_W ≤ S_in_W := by
          intro x hx
          change U_in_W.mkQ x ∈ T.submodule
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U_in_W).2 hx]
          exact T.submodule.zero_mem
        let f₂ : S_in_W →ₗ[ℝ] (W.submodule ⧸ U_in_W) := U_in_W.mkQ.comp S_in_W.subtype
        have hrange2 : LinearMap.range f₂ = T.submodule := by
          rw [LinearMap.range_comp, Submodule.range_subtype]
          exact Submodule.map_comap_eq_of_surjective U_in_W.mkQ_surjective T.submodule
        have hker2 : LinearMap.ker f₂ = U_in_W.comap S_in_W.subtype := by
          rw [LinearMap.ker_comp, Submodule.ker_mkQ]
        have hS_finrank : Module.finrank ℝ S_in_W = l := by
          have hadd := LinearMap.finrank_range_add_finrank_ker f₂
          rw [hrange2, hker2, T.finrank_submodule,
            (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hU_le_S)),
            hU_in_W_finrank] at hadd
          omega
        let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := S_in_W.map W.submodule.subtype
        have hS_finrank' : Module.finrank ℝ S = l :=
          (LinearEquiv.finrank_eq (S_in_W.equivMapOfInjective W.submodule.subtype
            W.submodule.injective_subtype)).symm.trans hS_finrank
        ⟨⟨S, inferInstance, hS_finrank'⟩,
          fun u hu ↦ ⟨⟨u, hUW hu⟩, hU_le_S hu, rfl⟩,
          Submodule.map_subtype_le W.submodule S_in_W⟩
      left_inv := fun V ↦ by
        apply Subtype.ext; apply Grassmannian.ext
        change Submodule.map W.submodule.subtype
            (((V.1.submodule.comap W.submodule.subtype).map U_in_W.mkQ).comap U_in_W.mkQ) =
          V.1.submodule
        have h1 : ((V.1.submodule.comap W.submodule.subtype).map U_in_W.mkQ).comap
            U_in_W.mkQ = V.1.submodule.comap W.submodule.subtype := by
          rw [Submodule.comap_map_mkQ,
            sup_of_le_right (Submodule.comap_mono (f := W.submodule.subtype) V.2.1)]
        rw [h1, Submodule.map_comap_eq_of_le]
        rw [Submodule.range_subtype]
        exact V.2.2
      right_inv := fun T ↦ by
        apply Grassmannian.ext
        change Submodule.map U_in_W.mkQ
            (((T.submodule.comap U_in_W.mkQ).map W.submodule.subtype).comap W.submodule.subtype) =
          T.submodule
        rw [Submodule.comap_map_eq_of_injective W.submodule.injective_subtype,
          Submodule.map_comap_eq_of_surjective U_in_W.mkQ_surjective] }
  exact e1.trans (Grassmannian.mapEquiv eQ)

end SchubertDefinition

/-! ### 4. Coordinate-free projection embedding `φ : Gr(l, ℝ^n) ≃ Gr_{a,b}(l, n)` -/

section GrassmannEmbedding

/-- Column `j` of `Q : Matrix (Fin n) (Fin n) ℝ` viewed as an element of
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matrixCol {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ Q i j)

@[simp]
theorem matrixCol_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    matrixCol Q j i = Q i j :=
  rfl

theorem inner_matrixCol_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) :
    ⟪matrixCol Q u, matrixCol Q v⟫_ℝ = (Qᵀ * Q) u v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, matrixCol_apply,
    Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

theorem orthonormal_matrixCol_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Orthonormal ℝ (matrixCol Q) ↔ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [orthonormal_iff_ite, Matrix.mem_orthogonalGroup_iff']
  constructor
  · intro h
    ext i j
    simpa [inner_matrixCol_eq, Matrix.one_apply] using h i j
  · intro h i j
    simpa [inner_matrixCol_eq, Matrix.one_apply] using congrFun (congrFun h i) j

/-- Matrix of the orthogonal projection `P_S` onto a subspace `S ≤ EuclideanSpace ℝ (Fin n)` in
the standard basis `EuclideanSpace.basisFun (Fin n) ℝ`. -/
noncomputable def orthoProjMatrix {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    (S.starProjection (EuclideanSpace.basisFun (Fin n) ℝ j)) i

theorem orthoProjMatrix_apply {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    orthoProjMatrix S i j = (S.starProjection (EuclideanSpace.basisFun (Fin n) ℝ j)) i :=
  rfl

theorem orthoProjMatrix_apply_eq_inner {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    orthoProjMatrix S i j =
      ⟪EuclideanSpace.basisFun (Fin n) ℝ i,
        S.starProjection (EuclideanSpace.basisFun (Fin n) ℝ j)⟫_ℝ := by
  rw [orthoProjMatrix_apply, EuclideanSpace.basisFun_inner]

theorem orthoProjMatrix_mulVec_apply {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : Fin n → ℝ) (i : Fin n) :
    ((orthoProjMatrix S) *ᵥ x) i =
      (S.starProjection ((EuclideanSpace.equiv (Fin n) ℝ).symm x)) i := by
  have hx_expand : (EuclideanSpace.equiv (Fin n) ℝ).symm x =
      ∑ j : Fin n, x j • EuclideanSpace.basisFun (Fin n) ℝ j := by
    ext r
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [hx_expand, map_sum]
  simp only [Matrix.mulVec, dotProduct, orthoProjMatrix_apply, map_smul]
  change ∑ j, (S.starProjection (EuclideanSpace.basisFun (Fin n) ℝ j)).ofLp i * x j =
    (∑ j, x j • S.starProjection (EuclideanSpace.basisFun (Fin n) ℝ j)).ofLp i
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem orthoProjMatrix_isSymm {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : (orthoProjMatrix S).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, orthoProjMatrix_apply_eq_inner, orthoProjMatrix_apply_eq_inner,
    ← Submodule.inner_starProjection_left_eq_right, real_inner_comm]

theorem orthoProjMatrix_mul_self {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    orthoProjMatrix S * orthoProjMatrix S = orthoProjMatrix S := by
  ext i j
  rw [Matrix.mul_apply]
  have hcol : ((orthoProjMatrix S) *ᵥ fun r ↦ orthoProjMatrix S r j) i =
      (S.starProjection ((EuclideanSpace.equiv (Fin n) ℝ).symm
        (fun r ↦ orthoProjMatrix S r j))) i :=
    orthoProjMatrix_mulVec_apply S (fun r ↦ orthoProjMatrix S r j) i
  have hvec : (EuclideanSpace.equiv (Fin n) ℝ).symm (fun r ↦ orthoProjMatrix S r j) =
      S.starProjection (EuclideanSpace.basisFun (Fin n) ℝ j) := by
    ext r; rfl
  have hidem : S.starProjection (S.starProjection (EuclideanSpace.basisFun (Fin n) ℝ j)) =
      S.starProjection (EuclideanSpace.basisFun (Fin n) ℝ j) :=
    S.starProjection_eq_self_iff.2 (S.starProjection_apply_mem _)
  rw [hvec, hidem] at hcol
  simpa only [Matrix.mulVec, dotProduct, orthoProjMatrix_apply] using hcol

theorem conj_orthoProjMatrix_entry {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Q : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) :
    (Qᵀ * orthoProjMatrix S * Q) u v =
      ⟪matrixCol Q u, S.starProjection (matrixCol Q v)⟫_ℝ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply,
    RCLike.conj_to_real, matrixCol_apply]
  have hcol : ∀ i : Fin n,
      ∑ r : Fin n, orthoProjMatrix S i r * Q r v = (S.starProjection (matrixCol Q v)) i := by
    intro i
    exact orthoProjMatrix_mulVec_apply S (fun r ↦ Q r v) i
  calc ∑ r : Fin n, (∑ i : Fin n, Q i u * orthoProjMatrix S i r) * Q r v
      = ∑ i : Fin n, Q i u * ∑ r : Fin n, orthoProjMatrix S i r * Q r v := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ i : Fin n, (S.starProjection (matrixCol Q v)) i * Q i u := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hcol i, mul_comm]

/-- If `Q ∈ O_n(ℝ)` has its first `l` columns spanning `S`, then
`orthoProjMatrix S = Q * diag(1_l, 0_{n - l}) * Qᵀ`. -/
theorem orthoProjMatrix_eq_conj_of_span {l n : ℕ} (hl : l ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hspan : Submodule.span ℝ
      (Set.range fun r : Fin l ↦ matrixCol Q ⟨r.1, lt_of_lt_of_le r.2 hl⟩) = S) :
    orthoProjMatrix S = Q * grassmannDiagMatrix hl 1 0 * Qᵀ := by
  have horth : Orthonormal ℝ (matrixCol Q) := (orthonormal_matrixCol_iff Q).2 hQ
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hconj : Qᵀ * orthoProjMatrix S * Q = grassmannDiagMatrix hl 1 0 := by
    ext u v
    rw [conj_orthoProjMatrix_entry, grassmannDiagMatrix_apply]
    by_cases hv : v.1 < l
    · have hv_mem : matrixCol Q v ∈ S := by
        rw [← hspan]; exact Submodule.subset_span ⟨⟨v.1, hv⟩, rfl⟩
      rw [S.starProjection_eq_self_iff.2 hv_mem, orthonormal_iff_ite.1 horth u v]
      by_cases huv : u = v
      · subst huv; simp [hv]
      · simp [huv]
    · have hv_orth : matrixCol Q v ∈ Sᗮ := by
        rw [← hspan, Submodule.mem_orthogonal]
        intro w hw
        induction hw using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨r, rfl⟩ := hy
          have hne : (⟨r.1, lt_of_lt_of_le r.2 hl⟩ : Fin n) ≠ v := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [orthonormal_iff_ite.1 horth, ite_eq_right]
          intro h; exact absurd h hne
        | zero => simp
        | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
        | smul c x _ ihx => rw [inner_smul_left, ihx, mul_zero]
      rw [S.starProjection_apply_eq_zero_iff.2 hv_orth, inner_zero_right]
      by_cases huv : u = v
      · subst huv; simp [hv]
      · simp [huv]
  calc orthoProjMatrix S
      = (Q * Qᵀ) * orthoProjMatrix S * (Q * Qᵀ) := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Qᵀ * orthoProjMatrix S * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * grassmannDiagMatrix hl 1 0 * Qᵀ := by rw [hconj]

/-- **Coordinate-free quadratic model embedding `φ : Gr(l, ℝ^n) → Gr_{a,b}(l, n)`** from
Section 4 (lines 376–380) of `arXiv:2502.10336`: `φ(V) = a P_V + b (I_n - P_V)`. -/
noncomputable def grassmannEmbed {l n : ℕ} (a b : ℝ)
    (V : Grassmannian ℝ l (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin n) ℝ :=
  a • orthoProjMatrix V.submodule + b • (1 - orthoProjMatrix V.submodule)

/-- Definitional expansion of `grassmannEmbed`. -/
theorem grassmannEmbed_def {l n : ℕ} (a b : ℝ)
    (V : Grassmannian ℝ l (EuclideanSpace ℝ (Fin n))) :
    grassmannEmbed a b V =
      a • orthoProjMatrix V.submodule + b • (1 - orthoProjMatrix V.submodule) :=
  rfl

/-- Matrix formula `φ(V) = Q * diag(a I_l, b I_{n - l}) * Qᵀ` whenever the first `l` columns of
`Q ∈ O_n(ℝ)` span `V` (Section 4, equation at line 378 of `arXiv:2502.10336`). -/
theorem grassmannEmbed_eq_conj_of_span {l n : ℕ} (hl : l ≤ n) (a b : ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {V : Grassmannian ℝ l (EuclideanSpace ℝ (Fin n))}
    (hspan : Submodule.span ℝ
      (Set.range fun r : Fin l ↦ matrixCol Q ⟨r.1, lt_of_lt_of_le r.2 hl⟩) = V.submodule) :
    grassmannEmbed a b V = Q * grassmannDiagMatrix hl a b * Qᵀ := by
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hdiag : a • grassmannDiagMatrix hl 1 0 +
      b • ((1 : Matrix (Fin n) (Fin n) ℝ) - grassmannDiagMatrix hl 1 0) =
      grassmannDiagMatrix hl a b := by
    ext i j
    simp only [grassmannDiagMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [grassmannEmbed, orthoProjMatrix_eq_conj_of_span hl hQ hspan]
  calc a • (Q * grassmannDiagMatrix hl 1 0 * Qᵀ) +
        b • ((1 : Matrix (Fin n) (Fin n) ℝ) - Q * grassmannDiagMatrix hl 1 0 * Qᵀ)
      = a • (Q * grassmannDiagMatrix hl 1 0 * Qᵀ) +
          b • (Q * Qᵀ - Q * grassmannDiagMatrix hl 1 0 * Qᵀ) := by rw [hQQt]
    _ = Q * (a • grassmannDiagMatrix hl 1 0 +
          b • ((1 : Matrix (Fin n) (Fin n) ℝ) - grassmannDiagMatrix hl 1 0)) * Qᵀ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = Q * grassmannDiagMatrix hl a b * Qᵀ := by rw [hdiag]

/-- Every point `V ∈ Gr(l, ℝ^n)` admits an orthogonal matrix `Q ∈ O_n(ℝ)` whose first `l` columns
span `V`. -/
theorem exists_orthogonal_span_grassmann {l n : ℕ} (hl : l ≤ n)
    (V : Grassmannian ℝ l (EuclideanSpace ℝ (Fin n))) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      Submodule.span ℝ
        (Set.range fun r : Fin l ↦ matrixCol Q ⟨r.1, lt_of_lt_of_le r.2 hl⟩) = V.submodule := by
  let b₁ : OrthonormalBasis (Fin l) ℝ V.submodule :=
    (stdOrthonormalBasis ℝ V.submodule).reindex
      (Fintype.equivOfCardEq (by simp [V.finrank_submodule]))
  have hfin_amb : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have horth_finrank : Module.finrank ℝ V.submoduleᗮ = n - l := by
    have hadd := Submodule.finrank_add_finrank_orthogonal V.submodule
    rw [V.finrank_submodule, hfin_amb] at hadd
    omega
  let b₂ : OrthonormalBasis (Fin (n - l)) ℝ V.submoduleᗮ :=
    (stdOrthonormalBasis ℝ V.submoduleᗮ).reindex
      (Fintype.equivOfCardEq (by simp [horth_finrank]))
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    if hi : i.1 < l then (b₁ ⟨i.1, hi⟩ : EuclideanSpace ℝ (Fin n))
    else (b₂ ⟨i.1 - l, by omega⟩ : EuclideanSpace ℝ (Fin n))
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [v]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      split_ifs with hi
      · rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, b₁.orthonormal.1, one_pow]
      · rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, b₂.orthonormal.1, one_pow]
    · simp only [hij, ↓reduceIte]
      have hne_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      split_ifs with hi hj hj2
      · have hne1 : (⟨i.1, hi⟩ : Fin l) ≠ ⟨j.1, hj⟩ :=
          fun h ↦ hne_val (congrArg (Fin.val : Fin l → ℕ) h)
        simpa using b₁.orthonormal.2 hne1
      · have hmem := (b₂ ⟨j.1 - l, by omega⟩).2
        rw [Submodule.mem_orthogonal] at hmem
        exact hmem _ (b₁ ⟨i.1, hi⟩).2
      · have horth_mem := (b₂ ⟨i.1 - l, by omega⟩).2
        rw [Submodule.mem_orthogonal] at horth_mem
        rw [real_inner_comm]
        exact horth_mem _ (b₁ ⟨j.1, hj2⟩).2
      · have hne2 : (⟨i.1 - l, by omega⟩ : Fin (n - l)) ≠ ⟨j.1 - l, by omega⟩ :=
          fun h ↦ hne_val
            (by have := congrArg (Fin.val : Fin (n - l) → ℕ) h; dsimp at this; omega)
        simpa using b₂.orthonormal.2 hne2
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ v j i
  have hQ_col : matrixCol Q = v := by ext j i; rfl
  refine ⟨Q, (orthonormal_matrixCol_iff Q).1 (hQ_col ▸ hv_orth), ?_⟩
  have hrange : (Set.range fun r : Fin l ↦ matrixCol Q ⟨r.1, lt_of_lt_of_le r.2 hl⟩) =
      V.submodule.subtype '' Set.range b₁ := by
    ext x
    simp only [Set.mem_range, Set.mem_image, matrixCol, Q, Matrix.of_apply, v,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨b₁ r, ⟨r, rfl⟩, ?_⟩
      ext i; simp [r.2]
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      refine ⟨r, ?_⟩
      ext i; simp [r.2]
  rw [hrange, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis, b₁.toBasis.span_eq,
    Submodule.map_top, Submodule.range_subtype]

theorem orthoProjMatrix_trace {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (orthoProjMatrix S).trace = (Module.finrank ℝ S : ℝ) := by
  have hl : Module.finrank ℝ S ≤ n := by
    simpa using S.finrank_le
  let V : Grassmannian ℝ (Module.finrank ℝ S) (EuclideanSpace ℝ (Fin n)) := ⟨S, inferInstance, rfl⟩
  obtain ⟨Q, hQ, hspan⟩ := exists_orthogonal_span_grassmann hl V
  change (orthoProjMatrix V.submodule).trace = (Module.finrank ℝ S : ℝ)
  rw [orthoProjMatrix_eq_conj_of_span hl hQ hspan, Matrix.trace_mul_cycle,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ, Matrix.one_mul]
  have hcard :
      (Finset.univ.filter fun x : Fin n ↦ x ∈ Finset.univ ∧ x.1 < Module.finrank ℝ S).card =
        Module.finrank ℝ S := by
    have heq :
        (Finset.univ.filter fun x : Fin n ↦ x ∈ Finset.univ ∧ x.1 < Module.finrank ℝ S).card =
          Fintype.card (Fin (Module.finrank ℝ S)) := by
      refine Finset.card_bij
        (t := (Finset.univ : Finset (Fin (Module.finrank ℝ S))))
        (fun x hx ↦ ⟨x.1, (Finset.mem_filter.1 hx).2.2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ _ x₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (Module.finrank ℝ S) → ℕ) h))
        (fun m _ ↦ ⟨⟨m.1, lt_of_lt_of_le m.2 hl⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_univ _, m.2⟩,
          by ext; rfl⟩)
    exact heq.trans (Fintype.card_fin _)
  simp only [Matrix.trace, Matrix.diag_apply, grassmannDiagMatrix_apply, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  convert hcard using 2
  ext x
  simp

/-- `grassmannEmbed a b` maps `Gr(l, ℝ^n)` into `(grassmannVariety hl a b).realLocus`. -/
theorem grassmannEmbed_mem_realLocus {l n : ℕ} (hl : l ≤ n) {a b : ℝ} (hab : a ≠ b)
    (V : Grassmannian ℝ l (EuclideanSpace ℝ (Fin n))) :
    grassmannEmbed a b V ∈ (grassmannVariety hl a b).realLocus := by
  obtain ⟨Q, hQ, hspan⟩ := exists_orthogonal_span_grassmann hl V
  rw [grassmannEmbed_eq_conj_of_span hl a b hQ hspan, grassmannVariety_realLocus_eq_orbit hl hab]
  exact ⟨Q, hQ, rfl⟩

/-- Injectivity of `grassmannEmbed a b` for `a ≠ b`. -/
theorem grassmannEmbed_injective {l n : ℕ} {a b : ℝ} (hab : a ≠ b) :
    Function.Injective (grassmannEmbed (l := l) (n := n) a b) := by
  intro V₁ V₂ h
  have hab_ne : a - b ≠ 0 := sub_ne_zero.2 hab
  have hproj_eq : orthoProjMatrix V₁.submodule = orthoProjMatrix V₂.submodule := by
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [grassmannEmbed, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul] at hij
    have hdiff : (a - b) *
        (orthoProjMatrix V₁.submodule i j - orthoProjMatrix V₂.submodule i j) = 0 := by
      linear_combination hij
    exact sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_left hab_ne)
  have hstar_eq : V₁.submodule.starProjection = V₂.submodule.starProjection := by
    ext x i
    have h1 := orthoProjMatrix_mulVec_apply V₁.submodule (EuclideanSpace.equiv (Fin n) ℝ x) i
    have h2 := orthoProjMatrix_mulVec_apply V₂.submodule (EuclideanSpace.equiv (Fin n) ℝ x) i
    rw [hproj_eq] at h1
    exact h1.symm.trans h2
  apply Grassmannian.ext
  apply le_antisymm
  · intro x hx
    have hself := V₁.submodule.starProjection_eq_self_iff.2 hx
    rw [hstar_eq, V₂.submodule.starProjection_eq_self_iff] at hself; exact hself
  · intro x hx
    have hself := V₂.submodule.starProjection_eq_self_iff.2 hx
    rw [← hstar_eq, V₁.submodule.starProjection_eq_self_iff] at hself; exact hself

/-- **Canonical isomorphism `φ : Gr(l, ℝ^n) ≃ Gr_{a,b}(l, n)`** from Section 4 (lines 376–380) of
`arXiv:2502.10336` for `a ≠ b` and `l ≤ n`. -/
noncomputable def grassmannEmbedEquiv {l n : ℕ} (hl : l ≤ n) {a b : ℝ} (hab : a ≠ b) :
    Grassmannian ℝ l (EuclideanSpace ℝ (Fin n)) ≃ (grassmannVariety hl a b).realLocus :=
  Equiv.ofBijective (fun V ↦ ⟨grassmannEmbed a b V, grassmannEmbed_mem_realLocus hl hab V⟩)
    ⟨fun _ _ h ↦ grassmannEmbed_injective hab (Subtype.ext_iff.1 h), fun ⟨X, hX⟩ ↦ by
      rw [grassmannVariety_realLocus_eq_orbit hl hab] at hX
      obtain ⟨Q, hQ, rfl⟩ := hX
      have horth : Orthonormal ℝ (matrixCol Q) := (orthonormal_matrixCol_iff Q).2 hQ
      let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
        Submodule.span ℝ (Set.range fun r : Fin l ↦ matrixCol Q ⟨r.1, lt_of_lt_of_le r.2 hl⟩)
      have hli : LinearIndependent ℝ (fun r : Fin l ↦ matrixCol Q ⟨r.1, lt_of_lt_of_le r.2 hl⟩) :=
        horth.linearIndependent.comp _ fun r₁ r₂ h ↦
          Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
      have hfin : Module.finrank ℝ S = l := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      refine ⟨⟨S, inferInstance, hfin⟩, Subtype.ext ?_⟩
      exact grassmannEmbed_eq_conj_of_span hl a b hQ rfl⟩

@[simp]
theorem grassmannEmbedEquiv_apply {l n : ℕ} (hl : l ≤ n) {a b : ℝ} (hab : a ≠ b)
    (V : Grassmannian ℝ l (EuclideanSpace ℝ (Fin n))) :
    (grassmannEmbedEquiv hl hab V : Matrix (Fin n) (Fin n) ℝ) = grassmannEmbed a b V :=
  rfl

end GrassmannEmbedding

end Papers.arxiv_2502_10336
