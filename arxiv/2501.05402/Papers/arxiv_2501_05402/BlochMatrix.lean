module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglai Wang, Bryn Davies, Marc
   Martí-Sabaté, "Edge modes in modulated metamaterials based on the three-gap theorem",
   arXiv:2501.05402 (v1), https://arxiv.org/abs/2501.05402. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05402.SpringChain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Floquet-Bloch Matrix and Infinite Periodic Spectrum

Defines the `N × N` Hermitian Floquet-Bloch matrix `blochMatrix` (`K̃(k)`), infinite-lattice
harmonic difference solutions `IsFreqSolution`, Floquet-Bloch propagating solutions
`IsFloquetSolution`, and the periodic spectral band predicate `IsInPeriodicBand`, establishing
exact equivalences among Floquet solutions, eigenvectors of `K̃(k)`, and the dispersion
determinant (`arXiv:2501.05402v1`, Section 2.1).

## Main declarations

- `blochMatrix`, `blochMatrix_isHermitian`, `blochMatrix_mulVec_apply`, `blochMatrix_zero_det`:
  the `N × N` Hermitian Floquet-Bloch matrix and its zero-frequency mode at `k = 0`.
- `IsFreqSolution`, `IsFloquetSolution`, `IsInPeriodicBand`: infinite recurrence solutions,
  Floquet-Bloch solutions, and `⋃ k, σ(K̃(k))`.
- `exists_isFloquetSolution_iff_mem_spectrum`, `isInPeriodicBand_iff_exists_mulVec`,
  `isInPeriodicBand_iff_det`, `isInPeriodicBand_iff_exists_isFloquetSolution`: equivalences between
  Floquet-Bloch solutions, matrix eigenvalues, and the dispersion determinant.

## Source correspondence

- `main.tex`, Section 2.1 (`\label{infinite_sys_diff}`,
  `\label{dispersion relation}`).
-/

public section

namespace Papers.arxiv_2501_05402

open scoped BigOperators Matrix

section BlochMatrix

/-- The `N × N` complex Floquet-Bloch matrix `K̃(k)` for real wavenumber `k`. -/
noncomputable def blochMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let predIdx (i : Fin N) : Fin N := ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  let succIdx (i : Fin N) : Fin N := ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
  Matrix.of fun i j : Fin N ↦
    (if i = j then (1 / (d i : ℂ) + 1 / (d (predIdx i) : ℂ)) else 0) -
    (if j = succIdx i then (1 / (d i : ℂ)) *
      (if (i : ℕ) + 1 = N then Complex.exp (Complex.I * N * k) else 1) else 0) -
    (if i = succIdx j then (1 / (d j : ℂ)) *
      (if (j : ℕ) + 1 = N then Complex.exp (-Complex.I * N * k) else 1) else 0)

/-- Definitional equation for `blochMatrix`. -/
theorem blochMatrix_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k : ℝ) :
    blochMatrix hN d k =
      let predIdx (i : Fin N) : Fin N := ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
      let succIdx (i : Fin N) : Fin N := ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
      Matrix.of fun i j : Fin N ↦
        (if i = j then (1 / (d i : ℂ) + 1 / (d (predIdx i) : ℂ)) else 0) -
        (if j = succIdx i then (1 / (d i : ℂ)) *
          (if (i : ℕ) + 1 = N then Complex.exp (Complex.I * N * k) else 1) else 0) -
        (if i = succIdx j then (1 / (d j : ℂ)) *
          (if (j : ℕ) + 1 = N then Complex.exp (-Complex.I * N * k) else 1) else 0) := by
  rw [blochMatrix]

/-- Entrywise evaluation of `blochMatrix`. -/
@[simp, grind =]
theorem blochMatrix_apply {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k : ℝ) (i j : Fin N) :
    blochMatrix hN d k i j =
      (if i = j then
        (1 / (d i : ℂ) + 1 / (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ))
      else 0) -
      (if j = ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ then (1 / (d i : ℂ)) *
        (if (i : ℕ) + 1 = N then Complex.exp (Complex.I * N * k) else 1) else 0) -
      (if i = ⟨(j.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ then (1 / (d j : ℂ)) *
        (if (j : ℕ) + 1 = N then Complex.exp (-Complex.I * N * k) else 1) else 0) := by
  rw [blochMatrix_def]
  rfl

/-- `blochMatrix hN d k` is Hermitian for every `k : ℝ`. -/
@[simp]
theorem blochMatrix_isHermitian {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k : ℝ) :
    (blochMatrix hN d k).IsHermitian := by
  ext i j
  have hstar_exp1 :
      starRingEnd ℂ (Complex.exp (Complex.I * N * k)) =
        Complex.exp (-(Complex.I * N * k)) := by
    rw [← Complex.exp_conj]
    simp [mul_comm]
  have hstar_exp2 :
      starRingEnd ℂ (Complex.exp (-(Complex.I * N * k))) =
        Complex.exp (Complex.I * N * k) := by
    rw [← Complex.exp_conj]
    simp [mul_comm]
  rw [Matrix.conjTranspose_apply, blochMatrix_apply, blochMatrix_apply, Complex.star_def]
  simp only [neg_mul]
  simp only [map_sub, map_div₀, map_mul, map_add, map_one, map_zero,
    apply_ite (starRingEnd ℂ), Complex.conj_ofReal, hstar_exp1, hstar_exp2]
  by_cases hij : i = j
  · subst hij
    have hne : i ≠ ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      have hi := i.isLt
      rcases eq_or_ne (i.1 + 1) N with h1 | h1
      · rw [h1, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    simp [hne]
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp only [hij, hji, ↓reduceIte, zero_sub]
    ring

/-- Action of `blochMatrix hN d k` on a complex vector `v : Fin N → ℂ`. -/
theorem blochMatrix_mulVec_apply {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k : ℝ)
    (v : Fin N → ℂ) (i : Fin N) :
    let predIdx : Fin N := ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
    let succIdx : Fin N := ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
    let vNext : ℂ :=
      if (i : ℕ) + 1 = N then Complex.exp (Complex.I * N * k) * v succIdx else v succIdx
    let vPrev : ℂ :=
      if (i : ℕ) = 0 then Complex.exp (-Complex.I * N * k) * v predIdx else v predIdx
    (blochMatrix hN d k *ᵥ v) i =
      (1 / (d i : ℂ) + 1 / (d predIdx : ℂ)) * v i -
        (1 / (d i : ℂ)) * vNext - (1 / (d predIdx : ℂ)) * vPrev := by
  intro predIdx succIdx vNext vPrev
  rw [Matrix.mulVec, dotProduct]
  simp_rw [blochMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  have hdiag : (∑ j : Fin N, (if i = j then
      (1 / (d i : ℂ) + 1 / (d predIdx : ℂ)) else 0) * v j) =
      (1 / (d i : ℂ) + 1 / (d predIdx : ℂ)) * v i := by
    rw [Finset.sum_eq_single i]
    · simp [predIdx]
    · intro j _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hnext : (∑ j : Fin N, (if j = succIdx then (1 / (d i : ℂ)) *
      (if (i : ℕ) + 1 = N then Complex.exp (Complex.I * N * k) else 1) else 0) * v j) =
      (1 / (d i : ℂ)) * vNext := by
    rw [Finset.sum_eq_single succIdx]
    · simp only [succIdx, ite_true, vNext]
      split_ifs <;> ring
    · intro j _ hne; simp [succIdx, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hprev : (∑ j : Fin N, (if i = ⟨(j.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ then
      (1 / (d j : ℂ)) *
        (if (j : ℕ) + 1 = N then Complex.exp (-Complex.I * N * k) else 1) else 0) * v j) =
      (1 / (d predIdx : ℂ)) * vPrev := by
    have hij : ∀ j : Fin N,
        (i = ⟨(j.1 + 1) % N, Nat.mod_lt _ (by omega)⟩) ↔ j = predIdx := by
      intro j
      constructor <;> intro h
      · apply Fin.ext
        have hv := congrArg Fin.val h
        dsimp at hv
        dsimp [predIdx]
        rcases eq_or_ne i.1 0 with hi0 | hi0
        · rw [hi0] at hv
          have hj1 : j.1 + 1 = N := by
            have := j.isLt
            by_contra hne
            rw [Nat.mod_eq_of_lt (by omega)] at hv
            omega
          rw [hi0, zero_add]
          have : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
          omega
        · have hj1 : j.1 + 1 < N := by
            have := j.isLt
            by_contra hge
            have : j.1 + 1 = N := by omega
            rw [this, Nat.mod_self] at hv
            exact hi0 hv
          rw [Nat.mod_eq_of_lt hj1] at hv
          have hmod : (i.1 + N - 1) % N = i.1 - 1 := by
            have := i.isLt
            have h1 : i.1 + N - 1 = (i.1 - 1) + N := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      · subst h
        apply Fin.ext
        dsimp [predIdx]
        rcases eq_or_ne i.1 0 with hi0 | hi0
        · have hmod : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hi0, zero_add, hmod]
          have : N - 1 + 1 = N := by omega
          rw [this, Nat.mod_self]
        · have := i.isLt
          have h1 : i.1 + N - 1 = (i.1 - 1) + N := by omega
          have hmod : (i.1 - 1) % N = i.1 - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, Nat.add_mod_right, hmod]
          have : i.1 - 1 + 1 = i.1 := by omega
          rw [this, Nat.mod_eq_of_lt i.isLt]
    rw [Finset.sum_eq_single predIdx]
    · rw [ite_eq_left ((hij predIdx).mpr rfl)]
      rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
      · have hpred_eq : (predIdx : ℕ) + 1 = N := by
          dsimp [predIdx]
          rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [vPrev, ite_eq_left hi0, ite_eq_left hpred_eq]
        ring
      · have hpred_ne : (predIdx : ℕ) + 1 ≠ N := by
          dsimp [predIdx]
          have := i.isLt
          have h1 : i.1 + N - 1 = (i.1 - 1) + N := by omega
          have hmod : (i.1 - 1) % N = i.1 - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, Nat.add_mod_right, hmod]
          omega
        simp only [vPrev, ite_eq_right hi0, ite_eq_right hpred_ne]
        ring
    · intro j _ hne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hij j).mp h) hne), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hdiag, hnext, hprev]

/-- At `k = 0`, the constant vector `(1, ..., 1)` lies in the kernel of `blochMatrix hN d 0`. -/
theorem blochMatrix_zero_mulVec_ones {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    blochMatrix hN d 0 *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
  ext i
  rw [blochMatrix_mulVec_apply]
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  split_ifs <;> ring

/-- Consequently `det (blochMatrix hN d 0) = 0` (the acoustic zero-frequency mode at `k = 0`). -/
theorem blochMatrix_zero_det {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    (blochMatrix hN d 0).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ ↦ (1 : ℂ), ?_, blochMatrix_zero_mulVec_ones hN d⟩
  intro h0
  have := congrFun h0 ⟨0, by omega⟩
  simp at this

/-- Negation of constant unit determinant for `blochMatrix`: not all `k : ℝ` satisfy
`(blochMatrix hN d k).det = 1`. -/
theorem blochMatrix_det_not_const_one {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    ¬ ∀ k : ℝ, (blochMatrix hN d k).det = 1 := by
  intro h
  have h0 := h 0
  rw [blochMatrix_zero_det] at h0
  exact zero_ne_one h0

/-- Infinite-lattice harmonic difference equation at squared frequency `ωSq : ℝ`. -/
def IsFreqSolution {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) (v : ℤ → ℂ) : Prop :=
  ∀ j : ℤ,
    v (j + 1) =
      (periodicDistZ hN d j : ℂ) *
        (1 / (periodicDistZ hN d j : ℂ) + 1 / (periodicDistZ hN d (j - 1) : ℂ) - ωSq) * v j -
      ((periodicDistZ hN d j : ℂ) / (periodicDistZ hN d (j - 1) : ℂ)) * v (j - 1)

/-- Definitional characterization of `IsFreqSolution`. -/
theorem isFreqSolution_iff {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) (v : ℤ → ℂ) :
    IsFreqSolution hN d ωSq v ↔
      ∀ j : ℤ,
        v (j + 1) =
          (periodicDistZ hN d j : ℂ) *
            (1 / (periodicDistZ hN d j : ℂ) + 1 / (periodicDistZ hN d (j - 1) : ℂ) - ωSq) * v j -
          ((periodicDistZ hN d j : ℂ) / (periodicDistZ hN d (j - 1) : ℂ)) * v (j - 1) := by
  rw [IsFreqSolution]

/-- Floquet-Bloch propagating solution with Floquet exponent `k : ℝ`. -/
def IsFloquetSolution {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq k : ℝ) (v : ℤ → ℂ) : Prop :=
  IsFreqSolution hN d ωSq v ∧ (∃ j : ℤ, v j ≠ 0) ∧
    ∀ j : ℤ, v (j + N) = Complex.exp (Complex.I * N * k) * v j

/-- Definitional characterization of `IsFloquetSolution`. -/
theorem isFloquetSolution_iff {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq k : ℝ) (v : ℤ → ℂ) :
    IsFloquetSolution hN d ωSq k v ↔
      IsFreqSolution hN d ωSq v ∧ (∃ j : ℤ, v j ≠ 0) ∧
        ∀ j : ℤ, v (j + N) = Complex.exp (Complex.I * N * k) * v j := by
  rw [IsFloquetSolution]

/-- `ωSq` lies in the Floquet-Bloch periodic spectrum `⋃ k, σ(K̃(k))`. -/
def IsInPeriodicBand {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) : Prop :=
  ∃ k : ℝ, ωSq ∈ spectrum ℝ (blochMatrix hN d k)

/-- Definitional characterization of `IsInPeriodicBand`. -/
theorem isInPeriodicBand_iff {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) :
    IsInPeriodicBand hN d ωSq ↔ ∃ k : ℝ, ωSq ∈ spectrum ℝ (blochMatrix hN d k) := by
  rw [IsInPeriodicBand]

/-- Equivalence between `ωSq ∈ spectrum ℝ (blochMatrix hN d k)` and existence of a nonzero
eigenvector of `blochMatrix hN d k`. -/
theorem mem_spectrum_blochMatrix_iff_exists_mulVec {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ)
    (k ωSq : ℝ) :
    ωSq ∈ spectrum ℝ (blochMatrix hN d k) ↔
      ∃ v : Fin N → ℂ, v ≠ 0 ∧ blochMatrix hN d k *ᵥ v = (ωSq : ℂ) • v := by
  rw [← spectrum.algebraMap_mem_iff ℂ, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  have hmat :
      algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) (algebraMap ℝ ℂ ωSq) - blochMatrix hN d k =
        Matrix.scalar (Fin N) (ωSq : ℂ) - blochMatrix hN d k := by
    ext i j
    simp [Algebra.algebraMap_eq_smul_one, Matrix.scalar_apply, Matrix.one_apply,
      Matrix.diagonal_apply]
  rw [hmat, ← Matrix.exists_mulVec_eq_zero_iff]
  have hsm : ∀ w : Fin N → ℂ, Matrix.scalar (Fin N) (ωSq : ℂ) *ᵥ w = (ωSq : ℂ) • w := fun w ↦ by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
  constructor <;> rintro ⟨v, hv, hmul⟩ <;> refine ⟨v, hv, ?_⟩
  · ext i
    have hi := congrFun hmul i
    simp only [Matrix.sub_mulVec, hsm, Pi.sub_apply, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact sub_eq_zero.mp hi |>.symm
  · ext i
    have hi := congrFun hmul i
    simp only [Matrix.sub_mulVec, hsm, Pi.sub_apply, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact sub_eq_zero.mpr hi.symm

/-- Equivalence between `ωSq ∈ spectrum ℝ (blochMatrix hN d k)` and the determinant dispersion
equation `det (ω² I_N - K̃(k)) = 0`. -/
theorem mem_spectrum_blochMatrix_iff_det {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k ωSq : ℝ) :
    ωSq ∈ spectrum ℝ (blochMatrix hN d k) ↔
      ((ωSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - blochMatrix hN d k).det = 0 := by
  rw [← spectrum.algebraMap_mem_iff ℂ, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  simp [Algebra.algebraMap_eq_smul_one]

private lemma floquet_shift_formula {N : ℕ} (_hN : 2 ≤ N) (k : ℝ) (v : ℤ → ℂ)
    (hper : ∀ j : ℤ, v (j + N) = Complex.exp (Complex.I * N * k) * v j) (m : ℤ) (r : ℤ) :
    v (r + m * N) = Complex.exp (m * (Complex.I * N * k)) * v r := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : r + ((n : ℤ) + 1) * N = (r + n * N) + N := by ring
    rw [h1, hper, ih, Int.cast_add, Int.cast_one]
    rw [add_mul, one_mul, Complex.exp_add]
    ring
  | pred n ih =>
    have h1 : r + (-(n : ℤ) - 1) * N + N = r + (-(n : ℤ)) * N := by ring
    have h2 := hper (r + (-(n : ℤ) - 1) * N)
    rw [h1, ih] at h2
    have hne : Complex.exp (Complex.I * N * k) ≠ 0 := Complex.exp_ne_zero _
    have hexp : (((-(n : ℤ) - 1 : ℤ) : ℂ) * (Complex.I * N * k)) =
        (((-(n : ℤ) : ℤ) : ℂ) * (Complex.I * N * k)) - (Complex.I * N * k) := by
      push_cast
      ring
    have hmul : Complex.exp (Complex.I * N * k) * v (r + (-(n : ℤ) - 1) * N) =
        Complex.exp (Complex.I * N * k) *
          (Complex.exp (((-(n : ℤ) - 1 : ℤ) : ℂ) * (Complex.I * N * k)) * v r) := by
      rw [← h2, hexp, Complex.exp_sub]
      field_simp [hne]
    exact mul_left_cancel₀ hne hmul

private lemma periodicDistZ_sub_one_fin {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (i : Fin N) :
    periodicDistZ hN d ((i.1 : ℤ) - 1) =
      d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ := by
  rw [periodicDistZ_def]
  congr 1
  apply Fin.ext
  dsimp only
  have hi := i.isLt
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · rw [hi0]
    simp only [Nat.cast_zero]
    have hm : ((0 : ℤ) - 1) % (N : ℤ) = ((N - 1 : ℕ) : ℤ) := by
      have h1 : ((0 : ℤ) - 1) = (N : ℤ) * (-1) + ((N - 1 : ℕ) : ℤ) := by omega
      rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm, Int.toNat_natCast, zero_add, Nat.mod_eq_of_lt (by omega)]
  · have hsub : ((i.1 : ℤ) - 1) = ((i.1 - 1 : ℕ) : ℤ) := by omega
    rw [hsub, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    have hadd : i.1 + N - 1 = (i.1 - 1) + N := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Existence of a Floquet-Bloch solution at `(ωSq, k)` is equivalent to
`ωSq ∈ spectrum ℝ (blochMatrix hN d k)` when `∀ i, 0 < d i`. -/
theorem exists_isFloquetSolution_iff_mem_spectrum {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (k ωSq : ℝ) :
    (∃ v : ℤ → ℂ, IsFloquetSolution hN d ωSq k v) ↔ ωSq ∈ spectrum ℝ (blochMatrix hN d k) := by
  rw [mem_spectrum_blochMatrix_iff_exists_mulVec]
  constructor
  · rintro ⟨v, hfreq, ⟨j₀, hj₀⟩, hper⟩
    let w : Fin N → ℂ := fun i ↦ v i
    have hw_ne : w ≠ 0 := by
      intro h0
      have hj_mod : 0 ≤ j₀ % (N : ℤ) := Int.emod_nonneg j₀ (by omega)
      have hj_lt : j₀ % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos j₀ (by omega)
      let i₀ : Fin N := ⟨(j₀ % (N : ℤ)).toNat, by omega⟩
      have hdecomp : j₀ = (i₀.1 : ℤ) + (j₀ / (N : ℤ)) * N := by
        have hdiv := Int.emod_add_mul_ediv j₀ N
        have hi : (i₀.1 : ℤ) = j₀ % (N : ℤ) := Int.toNat_of_nonneg hj_mod
        linarith
      have hw0 := congrFun h0 i₀
      dsimp [w] at hw0
      rw [hdecomp, floquet_shift_formula hN k v hper (j₀ / N) i₀.1, hw0, mul_zero] at hj₀
      exact hj₀ rfl
    refine ⟨w, hw_ne, ?_⟩
    ext i
    rw [blochMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hfi := hfreq i
    have hdi : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd i).ne'
    have hpred_idx := periodicDistZ_sub_one_fin hN d i
    have hdi_curr : periodicDistZ hN d i = d i := by simp
    rw [hdi_curr, hpred_idx] at hfi
    have hprev_eq : v ((i.1 : ℤ) - 1) =
        if (i : ℕ) = 0 then
          Complex.exp (-Complex.I * N * k) * w ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
        else w ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ := by
      rcases eq_or_ne i.1 0 with hi0 | hi0
      · rw [ite_eq_left hi0]
        have h_eq : (-1 : ℤ) + (N : ℤ) = ((N - 1 : ℕ) : ℤ) := by omega
        have hper0 := hper (-1)
        rw [h_eq] at hper0
        have hfin :
            (⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
              ⟨N - 1, by omega⟩ := by
          apply Fin.ext
          dsimp only
          rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hfin]
        dsimp only [w]
        rw [hi0]
        simp only [Nat.cast_zero, zero_sub]
        have hne : Complex.exp (Complex.I * N * k) ≠ 0 := Complex.exp_ne_zero _
        rw [hper0, show -Complex.I * N * k = -(Complex.I * N * k) by ring,
          Complex.exp_neg, inv_mul_cancel_left₀ hne]
      · rw [ite_eq_right hi0]
        have hi := i.isLt
        have hfin :
            (⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
              ⟨i.1 - 1, by omega⟩ := by
          apply Fin.ext
          dsimp only
          have h1 : i.1 + N - 1 = (i.1 - 1) + N := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hfin]
        dsimp only [w]
        congr 1
        omega
    have hnext_eq : v ((i.1 : ℤ) + 1) =
        if (i : ℕ) + 1 = N then
          Complex.exp (Complex.I * N * k) * w ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
        else w ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
      rcases eq_or_ne (i.1 + 1) N with hi1 | hi1
      · rw [ite_eq_left hi1]
        have hfin :
            (⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ := by
          apply Fin.ext
          dsimp only
          rw [hi1, Nat.mod_self]
        rw [hfin]
        dsimp only [w]
        have hper0 := hper 0
        rw [zero_add] at hper0
        have hcast : ((i.1 : ℤ) + 1) = (N : ℤ) := by omega
        rw [hcast]
        exact hper0
      · rw [ite_eq_right hi1]
        have hi := i.isLt
        have hi1_lt : i.1 + 1 < N := by omega
        have hfin :
            (⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨i.1 + 1, hi1_lt⟩ := by
          apply Fin.ext
          dsimp only
          exact Nat.mod_eq_of_lt hi1_lt
        rw [hfin]
        dsimp only [w]
        congr 1
    rw [← hprev_eq, ← hnext_eq]
    have hdpred : (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hd _).ne'
    have hmul_eq : v ((i.1 : ℤ) + 1) = (d i : ℂ) *
        ((1 / (d i : ℂ) + 1 / (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ) - ωSq) *
            v i -
          (1 / (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ)) * v ((i.1 : ℤ) - 1)) := by
      rw [hfi]; field_simp [hdi, hdpred]
    have hdiv : (1 / (d i : ℂ)) * v ((i.1 : ℤ) + 1) =
        (1 / (d i : ℂ) + 1 / (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ) - ωSq) * v i -
          (1 / (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ)) * v ((i.1 : ℤ) - 1) := by
      rw [hmul_eq]; field_simp [hdi]
    change (1 / (d i : ℂ) + 1 / (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ)) * v i -
      (1 / (d i : ℂ)) * v ((i.1 : ℤ) + 1) -
      (1 / (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ)) * v ((i.1 : ℤ) - 1) =
      ωSq * v i
    linear_combination -hdiv
  · rintro ⟨w, hw_ne, hmul⟩
    let v : ℤ → ℂ := fun j ↦
      let q : ℤ := j / (N : ℤ)
      let r : Fin N := ⟨(j % (N : ℤ)).toNat, by
        have h0 : 0 ≤ j % (N : ℤ) := Int.emod_nonneg j (by omega)
        have hlt : j % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos j (by omega)
        omega⟩
      Complex.exp (q * (Complex.I * N * k)) * w r
    have hv_per : ∀ j : ℤ, v (j + N) = Complex.exp (Complex.I * N * k) * v j := by
      intro j
      dsimp only [v]
      have hmod : (j + N) % (N : ℤ) = j % (N : ℤ) := by simp
      have hdiv : (j + N) / (N : ℤ) = j / (N : ℤ) + 1 := by
        have h1 := Int.emod_add_mul_ediv (j + N) N
        have h2 := Int.emod_add_mul_ediv j N
        rw [hmod] at h1
        exact mul_left_cancel₀ (by omega : (N : ℤ) ≠ 0) (by linarith)
      have hfin :
          (⟨((j + N) % (N : ℤ)).toNat, by
            have h0 : 0 ≤ (j + N) % (N : ℤ) := Int.emod_nonneg _ (by omega)
            have hlt : (j + N) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ (by omega)
            omega⟩ : Fin N) =
            ⟨(j % (N : ℤ)).toNat, by
              have h0 : 0 ≤ j % (N : ℤ) := Int.emod_nonneg _ (by omega)
              have hlt : j % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ (by omega)
              omega⟩ :=
        Fin.ext (by dsimp only; rw [hmod])
      rw [hdiv, hfin]
      push_cast
      rw [add_mul, one_mul, Complex.exp_add]
      ring
    have hv_nat : ∀ i : Fin N, v i = w i := by
      intro i
      dsimp only [v]
      have hdiv : (i.1 : ℤ) / (N : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      have hmod : (i.1 : ℤ) % (N : ℤ) = (i.1 : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      have hfin :
          (⟨((i.1 : ℤ) % (N : ℤ)).toNat, by
            have h0 : 0 ≤ (i.1 : ℤ) % (N : ℤ) := Int.emod_nonneg _ (by omega)
            have hlt : (i.1 : ℤ) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ (by omega)
            omega⟩ : Fin N) = i :=
        Fin.ext (by dsimp only; rw [hmod, Int.toNat_natCast])
      rw [hdiv, hfin]
      simp
    refine ⟨v, ?_, ?_, hv_per⟩
    · intro j
      have hj_decomp : j = ((j % (N : ℤ)) : ℤ) + (j / (N : ℤ)) * N := by
        have := Int.emod_add_mul_ediv j N; linarith
      have h0 : 0 ≤ j % (N : ℤ) := Int.emod_nonneg j (by omega)
      have hlt : j % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos j (by omega)
      let i : Fin N := ⟨(j % (N : ℤ)).toNat, by omega⟩
      have hj_eq : j = (i.1 : ℤ) + (j / (N : ℤ)) * N := by
        have : (i.1 : ℤ) = j % (N : ℤ) := Int.toNat_of_nonneg h0
        linarith
      have hrow := congrFun hmul i
      rw [blochMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
      have hprev_eq : v ((i.1 : ℤ) - 1) =
          if (i : ℕ) = 0 then Complex.exp (-Complex.I * N * k) *
            w ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
          else w ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ := by
        rcases eq_or_ne i.1 0 with hi0 | hi0
        · rw [ite_eq_left hi0]
          have hfin :
              (⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
                ⟨N - 1, by omega⟩ := by
            apply Fin.ext
            dsimp only
            rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hfin, ← hv_nat ⟨N - 1, by omega⟩, hi0]
          have h1 : (-1 : ℤ) + (N : ℤ) = ((N - 1 : ℕ) : ℤ) := by omega
          have hper0 := hv_per (-1)
          rw [h1] at hper0
          have hne : Complex.exp (Complex.I * N * k) ≠ 0 := Complex.exp_ne_zero _
          simp only [Nat.cast_zero, zero_sub]
          rw [hper0, show -Complex.I * N * k = -(Complex.I * N * k) by ring,
            Complex.exp_neg, inv_mul_cancel_left₀ hne]
        · rw [ite_eq_right hi0]
          have hi := i.isLt
          have hfin :
              (⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
                ⟨i.1 - 1, by omega⟩ := by
            apply Fin.ext
            dsimp only
            have h1 : i.1 + N - 1 = (i.1 - 1) + N := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hfin, ← hv_nat ⟨i.1 - 1, by omega⟩]
          congr 1
          dsimp
          omega
      have hnext_eq : v ((i.1 : ℤ) + 1) =
          if (i : ℕ) + 1 = N then
            Complex.exp (Complex.I * N * k) * w ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
          else w ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
        rcases eq_or_ne (i.1 + 1) N with hi1 | hi1
        · rw [ite_eq_left hi1]
          have hfin :
              (⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ := by
            apply Fin.ext
            dsimp only
            rw [hi1, Nat.mod_self]
          rw [hfin, ← hv_nat ⟨0, by omega⟩]
          have h1 : ((i.1 : ℤ) + 1) = (0 : ℤ) + N := by omega
          rw [h1, hv_per 0]
          rfl
        · rw [ite_eq_right hi1]
          have hi := i.isLt
          have hi1_lt : i.1 + 1 < N := by omega
          have hfin :
              (⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨i.1 + 1, hi1_lt⟩ := by
            apply Fin.ext
            dsimp only
            exact Nat.mod_eq_of_lt hi1_lt
          rw [hfin, ← hv_nat ⟨i.1 + 1, hi1_lt⟩]
          congr 1
      rw [← hprev_eq, ← hnext_eq, ← hv_nat i] at hrow
      have hdi : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd i).ne'
      have hdpred : (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hd _).ne'
      have hfi : v ((i.1 : ℤ) + 1) = (d i : ℂ) *
          (1 / (d i : ℂ) + 1 / (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ) - ωSq) *
            v i -
          ((d i : ℂ) / (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ)) *
            v ((i.1 : ℤ) - 1) := by
        have : (1 / (d i : ℂ)) * v ((i.1 : ℤ) + 1) =
            (1 / (d i : ℂ) + 1 / (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ) - ωSq) *
              v i -
            (1 / (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ)) *
              v ((i.1 : ℤ) - 1) := by
          linear_combination -hrow
        have := congrArg (fun x ↦ (d i : ℂ) * x) this
        field_simp [hdi, hdpred] at this ⊢
        linear_combination this
      have hj1 : j + 1 = ((i.1 : ℤ) + 1) + (j / (N : ℤ)) * N := by linarith
      have hj_1 : j - 1 = ((i.1 : ℤ) - 1) + (j / (N : ℤ)) * N := by linarith
      have hdj : periodicDistZ hN d j = d i := by
        rw [periodicDistZ_def]
      have hdj1 : periodicDistZ hN d (j - 1) =
          d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ := by
        rw [← periodicDistZ_sub_one_fin hN d i, periodicDistZ_def, periodicDistZ_def]
        have hper_mod : ((j - 1) % (N : ℤ)) = ((i.1 : ℤ) - 1) % (N : ℤ) := by
          have hsub_mod : (j - 1) = ((i.1 : ℤ) - 1) + (j / (N : ℤ)) * N := hj_1
          rw [hsub_mod, Int.add_mul_emod_self_right]
        congr 1
        apply Fin.ext
        dsimp only
        rw [hper_mod]
      have hvj : v j =
          Complex.exp (((j / (N : ℤ) : ℤ) : ℂ) * (Complex.I * N * k)) * v (i.1 : ℤ) := by
        nth_rw 1 [hj_eq]
        exact floquet_shift_formula hN k v hv_per (j / N) (i.1 : ℤ)
      rw [hdj, hdj1, hj1, hj_1, hvj,
        floquet_shift_formula hN k v hv_per (j / N) ((i.1 : ℤ) + 1),
        floquet_shift_formula hN k v hv_per (j / N) ((i.1 : ℤ) - 1), hfi]
      ring
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
      exact ⟨i, by rw [hv_nat]; exact hi⟩

/-- `ωSq ∈ IsInPeriodicBand` iff `∃ k, ∃ v ≠ 0, blochMatrix hN d k *ᵥ v = (ωSq : ℂ) • v`. -/
theorem isInPeriodicBand_iff_exists_mulVec {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) :
    IsInPeriodicBand hN d ωSq ↔
      ∃ k : ℝ, ∃ v : Fin N → ℂ, v ≠ 0 ∧ blochMatrix hN d k *ᵥ v = (ωSq : ℂ) • v := by
  simp_rw [isInPeriodicBand_iff, mem_spectrum_blochMatrix_iff_exists_mulVec]

/-- `ωSq ∈ IsInPeriodicBand` iff `∃ k, det ((ωSq : ℂ) • 1 - blochMatrix hN d k) = 0`. -/
theorem isInPeriodicBand_iff_det {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) :
    IsInPeriodicBand hN d ωSq ↔
      ∃ k : ℝ, ((ωSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - blochMatrix hN d k).det = 0 := by
  simp_rw [isInPeriodicBand_iff, mem_spectrum_blochMatrix_iff_det]

/-- `ωSq ∈ IsInPeriodicBand` iff there exists a Floquet-Bloch solution at some `k : ℝ`. -/
theorem isInPeriodicBand_iff_exists_isFloquetSolution {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (ωSq : ℝ) :
    IsInPeriodicBand hN d ωSq ↔ ∃ k : ℝ, ∃ v : ℤ → ℂ, IsFloquetSolution hN d ωSq k v := by
  simp_rw [isInPeriodicBand_iff, exists_isFloquetSolution_iff_mem_spectrum hN hd]

end BlochMatrix

end Papers.arxiv_2501_05402
