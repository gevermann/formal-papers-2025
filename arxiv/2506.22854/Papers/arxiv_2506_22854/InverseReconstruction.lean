module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Reconstruction of
   full-space quantum Hamiltonian from its effective, energy-dependent model-space projection",
   arXiv:2506.22854 (v1), https://arxiv.org/abs/2506.22854v1, DOI:
   https://doi.org/10.1016/j.physleta.2025.130816. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Papers.arxiv_2506_22854.TridiagonalResolvent

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Closed-Form `K = 1` Inverse Reconstruction and Small-Dimension Models

This module formalizes the explicit inverse-reconstruction constructions from Sections 5 and 6.1
of Miloslav Znojil, *Reconstruction of full-space quantum Hamiltonian from its effective,
energy-dependent model-space projection* (`arXiv:2506.22854v1`):

1. **The `N = 2, M = 1` model (Section 5.1)**: For `ham2 a b c d = Matrix.of ![![a, b], ![c, d]]`,
   we derive the secular equations at levels `X ≠ Y`, construct the similarity conjugation to the
   three-parameter canonical avatar
   `canonSubmatrix (fun k ↦ if k = 0 then a else d) (fun _ ↦ b * c) 1`, deduce `d = -a` and
   `b * c = X^2 - a^2` for shifted symmetric levels `X + Y = 0`, link the zero locus of
   `tridiagCornerG` to the `2 × 2` secular equation, and characterize real-symmetric realizability
   (`b = c`) via `a^2 ≤ X^2` (and `a^2 < X^2` with `b ≠ 0`).
2. **Closed-form `K = 1` inversion for arbitrary `M` (Section 5.2)**: Clearing denominators in
   `tridiagCornerG` at three energies `E₀, E₁, E₂` yields three quadratic equations
   `k1PolyEq (a 0) (a 1) (ρ 0) (E α) (G α) = 0`, converted via the polynomial parameter equivalence
   `k1ParamEquiv` (`x₁ = -a₀ - a₁`, `y₁ = a₁`, `x₂ = a₀ a₁ - ρ₀` and its exact polynomial inverse
   `k1InverseMap`) into a `3 × 3` linear system `k1LinearMatrix E G`. When
   `det (k1LinearMatrix E G)` is nonzero, reconstruction of `(a₀, a₁, ρ₀)` is unique and realizes
   the sampled corner function whenever `ρ₀ ≠ 0` (which automatically precludes `a₁ = E α`).
3. **The `M = 2, K = 1` model (Section 6.1)**: Linking `effHamM2` to `blockFeshbachEff` of the
   `3 × 3` full Hamiltonian `canonicalDoorwayHam`, we prove the Schur determinant factorization and
   the `A ≠ E` optimality characterization `det (H_{eff}(E) - E) = 0 ↔ G = B * C / (A - E)`.

## Main declarations

* `ham2`, `charpoly_ham2`, `ham2_isospectral_avatar`, `ham2_conj_avatar`,
  `ham2_reconstruct_of_opposite_eigenvalues`, `ham2_symmetric_reconstruct_iff`
* `k1PolyEq`, `k1ForwardMap`, `k1InverseMap`, `k1ParamEquiv`, `k1LinearMatrix`, `k1LinearRhs`,
  `det_k1LinearMatrix`, `k1PolyEq_iff_linear`, `k1_reconstruct_unique`,
  `k1_reconstruct_realizes_cornerG`
* `effHamM2`, `det_effHamM2_sub_smul`, `det_effHamM2_sub_smul_eq_zero_iff`,
  `det_smul_one_sub_ham3_eq`

## Source correspondence

* `plafeshrev.tex` (`arXiv:2506.22854v1`):
  - `\label{notyet}`, `\label{thekey}`:
    `ham2`, `eval_charpoly_ham2_eq_zero_iff`, `ham2_conj_avatar`,
    `ham2_reconstruct_of_opposite_eigenvalues`, `ham2_symmetric_reconstruct_iff`
  - `\label{1spodkit}`, `\label{epi}`:
    `canonSubmatrix_one`, `k1PolyEq`, `tridiagCornerG_k1_eq_iff`, `k1ForwardMap`, `k1InverseMap`,
    `k1ParamEquiv`, `k1LinearMatrix`, `det_k1LinearMatrix`, `k1PolyEq_iff_linear`,
    `k1_reconstruct_unique`, `k1_reconstruct_realizes_cornerG`
  - `\label{ytyet}`, `\label{sumava}`:
    `effHamM2`, `det_effHamM2_sub_smul`, `det_effHamM2_sub_smul_eq_zero_iff`,
    `det_smul_one_sub_ham3_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_22854

open Matrix Polynomial

/-! ### 1. The `N = 2, M = 1` two-level reconstruction (Section 5.1) -/

section TwoByTwo

/-- The general `2 × 2` Hamiltonian matrix `Matrix.of ![![a, b], ![c, d]]`. -/
def ham2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a, b], ![c, d]]

/-- Definitional expansion of `ham2`. -/
theorem ham2_def {R : Type*} (a b c d : R) :
    ham2 a b c d = Matrix.of ![![a, b], ![c, d]] := by rfl

@[simp] theorem ham2_zero_zero {R : Type*} (a b c d : R) : ham2 a b c d 0 0 = a := by rfl
@[simp] theorem ham2_zero_one {R : Type*} (a b c d : R) : ham2 a b c d 0 1 = b := by rfl
@[simp] theorem ham2_one_zero {R : Type*} (a b c d : R) : ham2 a b c d 1 0 = c := by rfl
@[simp] theorem ham2_one_one {R : Type*} (a b c d : R) : ham2 a b c d 1 1 = d := by rfl

/-- The `K = 1` canonical matrix `\mathcal{S}^{(1)}` equals `ham2 (a 0) (ρ 0) 1 (a 1)`. -/
theorem canonSubmatrix_one {R : Type*} [Zero R] [One R] (a ρ : ℕ → R) :
    canonSubmatrix a ρ 1 = ham2 (a 0) (ρ 0) 1 (a 1) := by
  ext i j
  rw [canonSubmatrix_def, extTridiag_def, tridiagonalMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Trace of `ham2 a b c d`. -/
@[simp]
theorem trace_ham2 {R : Type*} [AddCommMonoid R] (a b c d : R) :
    (ham2 a b c d).trace = a + d := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Determinant of `ham2 a b c d`. -/
@[simp]
theorem det_ham2 {R : Type*} [CommRing R] (a b c d : R) :
    (ham2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

/-- Characteristic polynomial of `ham2 a b c d`. -/
theorem charpoly_ham2 {R : Type*} [CommRing R] [Nontrivial R] (a b c d : R) :
    (ham2 a b c d).charpoly = X ^ 2 - C (a + d) * X + C (a * d - b * c) := by
  rw [Matrix.charpoly_fin_two, trace_ham2, det_ham2]

/-- Secular equation: `E` is a root of `(ham2 a b c d).charpoly` if and only
if `E ^ 2 - (a + d) * E + (a * d - b * c) = 0`. -/
theorem eval_charpoly_ham2_eq_zero_iff {R : Type*} [CommRing R] [Nontrivial R]
    (a b c d E : R) :
    (ham2 a b c d).charpoly.eval E = 0 ↔ E ^ 2 - (a + d) * E + (a * d - b * c) = 0 := by
  rw [charpoly_ham2]
  simp [sub_eq_add_neg, add_assoc]

/-- Isospectrality: `ham2 a b c d` and its canonical avatar
`canonSubmatrix (fun k ↦ if k = 0 then a else d) (fun _ ↦ b * c) 1` have the exact
same characteristic polynomial. -/
theorem ham2_isospectral_avatar {R : Type*} [CommRing R] [Nontrivial R] (a b c d : R) :
    (ham2 a b c d).charpoly =
      (canonSubmatrix (fun k ↦ if k = 0 then a else d) (fun _ ↦ b * c) 1).charpoly := by
  rw [canonSubmatrix_one, charpoly_ham2, charpoly_ham2]
  simp

/-- Similarity conjugation: whenever `c ≠ 0` in a field `F`, `diag(1, c)`
is invertible and conjugates `ham2 a b c d` into the canonical `3`-parameter avatar. -/
theorem ham2_conj_avatar {F : Type*} [Field F] (a b c d : F) (hc : c ≠ 0) :
    let Λ : Matrix (Fin 2) (Fin 2) F := diagonal ![1, c]
    IsUnit Λ ∧
      Λ⁻¹ * ham2 a b c d * Λ =
        canonSubmatrix (fun k ↦ if k = 0 then a else d) (fun _ ↦ b * c) 1 := by
  intro Λ
  let Λinv : Matrix (Fin 2) (Fin 2) F := diagonal ![1, c⁻¹]
  have hLR : Λ * Λinv = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; fin_cases i <;> simp [hc]
  have hRL : Λinv * Λ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; fin_cases i <;> simp [hc]
  refine ⟨isUnit_iff_exists.mpr ⟨Λinv, hLR, hRL⟩, ?_⟩
  rw [Matrix.inv_eq_right_inv hLR, canonSubmatrix_one]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [hc]
  field_simp [hc]

/-- Coupling the two secular equations for distinct levels `X ≠ Y` over a domain
uniquely determines the trace `a + d = X + Y` and determinant `a * d - b * c = X * Y`. -/
theorem ham2_eigenvalues_iff {R : Type*} [CommRing R] [IsDomain R] (a b c d X Y : R)
    (hXY : X ≠ Y) :
    ((ham2 a b c d).charpoly.eval X = 0 ∧ (ham2 a b c d).charpoly.eval Y = 0) ↔
      (a + d = X + Y ∧ a * d - b * c = X * Y) := by
  rw [eval_charpoly_ham2_eq_zero_iff, eval_charpoly_ham2_eq_zero_iff]
  constructor
  · rintro ⟨hX, hY⟩
    have hdiff : (X - Y) * (X + Y - (a + d)) = 0 := by linear_combination hX - hY
    have htr : a + d = X + Y := by
      have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hXY)
      exact (sub_eq_zero.mp this).symm
    have hdet : a * d - b * c = X * Y := by linear_combination hX + X * htr
    exact ⟨htr, hdet⟩
  · rintro ⟨htr, hdet⟩
    exact ⟨by linear_combination -X * htr + hdet, by linear_combination -Y * htr + hdet⟩

/-- **Zero-mean `N = 2, M = 1` reconstruction**: when `X + Y = 0` and `X ≠ Y`, the secular
conditions hold iff `d = -a` and `b * c = X ^ 2 - a ^ 2`. -/
theorem ham2_reconstruct_of_opposite_eigenvalues {R : Type*} [CommRing R] [IsDomain R]
    (a b c d X Y : R) (hsum : X + Y = 0) (hXY : X ≠ Y) :
    ((ham2 a b c d).charpoly.eval X = 0 ∧ (ham2 a b c d).charpoly.eval Y = 0) ↔
      (d = -a ∧ b * c = X ^ 2 - a ^ 2) := by
  rw [ham2_eigenvalues_iff a b c d X Y hXY, hsum]
  constructor
  · rintro ⟨htr, hdet⟩
    have hd : d = -a := eq_neg_of_add_eq_zero_right htr
    have hY : Y = -X := eq_neg_of_add_eq_zero_right hsum
    refine ⟨hd, ?_⟩
    rw [hd, hY] at hdet
    linear_combination -hdet
  · rintro ⟨rfl, hbc⟩
    have hY : Y = -X := eq_neg_of_add_eq_zero_right hsum
    rw [hY]
    refine ⟨add_neg_cancel a, ?_⟩
    linear_combination -hbc

/-- **Real-symmetric realizability threshold**: for distinct opposite real levels
`X ≠ 0` (`Y = -X`), a real symmetric Hamiltonian `ham2 a b b (-a)` exists iff `a ^ 2 ≤ X ^ 2`. -/
theorem ham2_symmetric_reconstruct_iff (a X : ℝ) (hX : X ≠ 0) :
    (∃ b : ℝ, (ham2 a b b (-a)).IsSymm ∧
        (ham2 a b b (-a)).charpoly.eval X = 0 ∧
        (ham2 a b b (-a)).charpoly.eval (-X) = 0) ↔
      a ^ 2 ≤ X ^ 2 := by
  have hXY : X ≠ -X := by
    intro h
    have : (2 : ℝ) * X = 0 := by linear_combination h
    exact hX ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  constructor
  · rintro ⟨b, -, h1, h2⟩
    have hrec := (ham2_reconstruct_of_opposite_eigenvalues a b b (-a) X (-X)
      (add_neg_cancel X) hXY).mp ⟨h1, h2⟩
    have hsq : 0 ≤ b * b := mul_self_nonneg b
    linarith [hrec.2]
  · intro hle
    refine ⟨Real.sqrt (X ^ 2 - a ^ 2), ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [ham2_reconstruct_of_opposite_eigenvalues a _ _ (-a) X (-X) (add_neg_cancel X) hXY]
      refine ⟨rfl, ?_⟩
      rw [← sq, Real.sq_sqrt (sub_nonneg.mpr hle)]

/-- Strict small-`a` criterion `a ^ 2 < X ^ 2` corresponding to non-decoupled real-symmetric
off-diagonal entries `b = c ≠ 0`. -/
theorem ham2_symmetric_reconstruct_offDiag_ne_iff (a X : ℝ) (hX : X ≠ 0) :
    (∃ b : ℝ, b ≠ 0 ∧ (ham2 a b b (-a)).IsSymm ∧
        (ham2 a b b (-a)).charpoly.eval X = 0 ∧
        (ham2 a b b (-a)).charpoly.eval (-X) = 0) ↔
      a ^ 2 < X ^ 2 := by
  have hXY : X ≠ -X := by
    intro h
    have : (2 : ℝ) * X = 0 := by linear_combination h
    exact hX ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  constructor
  · rintro ⟨b, hb, -, h1, h2⟩
    have hrec := (ham2_reconstruct_of_opposite_eigenvalues a b b (-a) X (-X)
      (add_neg_cancel X) hXY).mp ⟨h1, h2⟩
    have hpos : 0 < b * b := mul_self_pos.mpr hb
    linarith [hrec.2]
  · intro hlt
    have hpos : 0 < X ^ 2 - a ^ 2 := sub_pos.mpr hlt
    refine ⟨Real.sqrt (X ^ 2 - a ^ 2), Real.sqrt_ne_zero'.mpr hpos, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [ham2_reconstruct_of_opposite_eigenvalues a _ _ (-a) X (-X) (add_neg_cancel X) hXY]
      refine ⟨rfl, ?_⟩
      rw [← sq, Real.sq_sqrt hpos.le]

end TwoByTwo

/-! ### 2. Closed-form `K = 1` inverse reconstruction for arbitrary `M` (Section 5.2) -/

section KOneInverse

/-- For `K = 1`, `trailingDet a ρ 1 1 E = a 1 - E`. -/
theorem trailingDet_k1_one {R : Type*} [CommRing R] (a ρ : ℕ → R) (E : R) :
    trailingDet a ρ 1 1 E = a 1 - E :=
  trailingDet_self a ρ 1 E

/-- For `K = 1`, `trailingDet a ρ 1 0 E = (a 0 - E) * (a 1 - E) - ρ 0`. -/
theorem trailingDet_k1_zero {R : Type*} [CommRing R] (a ρ : ℕ → R) (E : R) :
    trailingDet a ρ 1 0 E = (a 0 - E) * (a 1 - E) - ρ 0 := by
  rw [trailingDet_rec a ρ 1 (Nat.zero_le 1) E, trailingDet_self, trailingDet_succ_self, mul_one]

/-- For `K = 1`, `tridiagCornerG a b c 1 E = a 0 - E - b 0 * c 1 / (a 1 - E)` (note this holds
identically in a field, including `0 / 0 = 0` when `a 1 = E`). -/
theorem tridiagCornerG_k1_eq {F : Type*} [Field F] (a b c : ℕ → F) (E : F) :
    tridiagCornerG a b c 1 E = a 0 - E - b 0 * c 1 / (a 1 - E) := by
  rw [tridiagCornerG_def, cfResolvent_eq a b c 1 E (by omega), cfResolvent_of_le a b c 1 E le_rfl]
  ring

/-- Cleared quadratic polynomial equation for `K = 1`:
`E ^ 2 + G * E - E * (a₀ + a₁) - G * a₁ + a₀ * a₁ - ρ₀`. -/
def k1PolyEq {R : Type*} [CommRing R] (a₀ a₁ ρ₀ E G : R) : R :=
  E ^ 2 + G * E - E * (a₀ + a₁) - G * a₁ + a₀ * a₁ - ρ₀

/-- Definitional expansion of `k1PolyEq`. -/
theorem k1PolyEq_def {R : Type*} [CommRing R] (a₀ a₁ ρ₀ E G : R) :
    k1PolyEq a₀ a₁ ρ₀ E G =
      E ^ 2 + G * E - E * (a₀ + a₁) - G * a₁ + a₀ * a₁ - ρ₀ := by rfl

/-- Evaluating `k1PolyEq` at the pole `a₁ = E` collapses identically to `-ρ₀`: consequently,
any solution with `ρ₀ ≠ 0` automatically avoids the denominator singularity `a₁ = E`. -/
theorem k1PolyEq_eval_at_pole {R : Type*} [CommRing R] (a₀ ρ₀ E G : R) :
    k1PolyEq a₀ E ρ₀ E G = -ρ₀ := by
  rw [k1PolyEq_def]
  ring

/-- Equivalence of `tridiagCornerG a b c 1 E = G` and `k1PolyEq (a 0) (a 1) (b 0 * c 1) E G = 0`
when `a 1 ≠ E`. -/
theorem tridiagCornerG_k1_eq_iff {F : Type*} [Field F] (a b c : ℕ → F) (E G : F)
    (hne : a 1 ≠ E) :
    tridiagCornerG a b c 1 E = G ↔ k1PolyEq (a 0) (a 1) (b 0 * c 1) E G = 0 := by
  have hsub : a 1 - E ≠ 0 := sub_ne_zero.mpr hne
  have hD : ∀ k : ℕ, 1 ≤ k → k ≤ 1 →
      trailingDet a (fun r ↦ b r * c (r + 1)) 1 k E ≠ 0 := by
    intro k hk1 hk2
    have heq : k = 1 := by omega
    rw [heq, trailingDet_k1_one]
    exact hsub
  rw [tridiagCornerG_eq_iff_trailingDet a b c 1 E G hD, trailingDet_k1_zero, trailingDet_k1_one,
    k1PolyEq_def]
  have hid : (a 0 - E) * (a 1 - E) - b 0 * c 1 - G * (a 1 - E) =
      E ^ 2 + G * E - E * (a 0 + a 1) - G * a 1 + a 0 * a 1 - b 0 * c 1 := by ring
  rw [hid]

/-- Link between the `M = 1, K = 1` effective-Hamiltonian root equation `\mathcal{G}(E) = 0` and
the `2 × 2` full-space characteristic polynomial: when `d ≠ E`,
`tridiagCornerG (fun k ↦ if k = 0 then a else d) (fun _ ↦ b) (fun _ ↦ c) 1 E = 0` if and only
if `(ham2 a b c d).charpoly.eval E = 0`. -/
theorem tridiagCornerG_k1_eq_zero_iff_charpoly_ham2 {F : Type*} [Field F] (a b c d E : F)
    (hne : d ≠ E) :
    tridiagCornerG (fun k ↦ if k = 0 then a else d) (fun _ ↦ b) (fun _ ↦ c) 1 E = 0 ↔
      (ham2 a b c d).charpoly.eval E = 0 := by
  rw [tridiagCornerG_k1_eq_iff _ _ _ _ _ hne, eval_charpoly_ham2_eq_zero_iff, k1PolyEq_def]
  simp only [↓reduceIte, Nat.one_ne_zero]
  ring_nf

/-- Change of variables `(a₀, a₁, ρ₀) ↦ (x₁, y₁, x₂)`:
`x₁ = -a₀ - a₁`, `y₁ = a₁`, `x₂ = a₀ * a₁ - ρ₀`. -/
def k1ForwardMap {R : Type*} [CommRing R] (p : R × R × R) : R × R × R :=
  (-p.1 - p.2.1, p.2.1, p.1 * p.2.1 - p.2.2)

/-- Definitional expansion of `k1ForwardMap`. -/
theorem k1ForwardMap_def {R : Type*} [CommRing R] (a₀ a₁ ρ₀ : R) :
    k1ForwardMap (a₀, a₁, ρ₀) = (-a₀ - a₁, a₁, a₀ * a₁ - ρ₀) := by rfl

/-- Exact inverse mapping `(x₁, y₁, x₂) ↦ (a₀, a₁, ρ₀)`:
`a₀ = -x₁ - y₁`, `a₁ = y₁`, `ρ₀ = -x₁ * y₁ - x₂ - y₁ ^ 2`. -/
def k1InverseMap {R : Type*} [CommRing R] (q : R × R × R) : R × R × R :=
  (-q.1 - q.2.1, q.2.1, -q.1 * q.2.1 - q.2.2 - q.2.1 ^ 2)

/-- Definitional expansion of `k1InverseMap`. -/
theorem k1InverseMap_def {R : Type*} [CommRing R] (x₁ y₁ x₂ : R) :
    k1InverseMap (x₁, y₁, x₂) = (-x₁ - y₁, y₁, -x₁ * y₁ - x₂ - y₁ ^ 2) := by rfl

/-- Polynomial bijection `(a₀, a₁, ρ₀) ≃ (x₁, y₁, x₂)` pairing `k1ForwardMap` and
`k1InverseMap`. -/
def k1ParamEquiv (R : Type*) [CommRing R] : (R × R × R) ≃ (R × R × R) where
  toFun := k1ForwardMap
  invFun := k1InverseMap
  left_inv p := by
    rcases p with ⟨a₀, a₁, ρ₀⟩
    rw [k1ForwardMap_def, k1InverseMap_def]
    ext <;> dsimp <;> ring
  right_inv q := by
    rcases q with ⟨x₁, y₁, x₂⟩
    rw [k1InverseMap_def, k1ForwardMap_def]
    ext <;> dsimp <;> ring

@[simp]
theorem k1ParamEquiv_apply {R : Type*} [CommRing R] (p : R × R × R) :
    k1ParamEquiv R p = k1ForwardMap p := by rfl

@[simp]
theorem k1ParamEquiv_symm_apply {R : Type*} [CommRing R] (q : R × R × R) :
    (k1ParamEquiv R).symm q = k1InverseMap q := by rfl

/-- The `3 × 3` linear system matrix acting on `![y₁, x₁, x₂]`, where row `α` is
`[G α, -E α, -1]`. -/
def k1LinearMatrix {R : Type*} [Ring R] (E G : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun α j ↦
    match j with
    | 0 => G α
    | 1 => -E α
    | 2 => -1

/-- Definitional expansion of `k1LinearMatrix`. -/
theorem k1LinearMatrix_def {R : Type*} [Ring R] (E G : Fin 3 → R) :
    k1LinearMatrix E G = Matrix.of fun α j ↦
      match j with
      | 0 => G α
      | 1 => -E α
      | 2 => -1 := by rfl

/-- Entrywise evaluation of `k1LinearMatrix`. -/
@[simp]
theorem k1LinearMatrix_apply {R : Type*} [Ring R] (E G : Fin 3 → R) (α j : Fin 3) :
    k1LinearMatrix E G α j =
      match j with
      | 0 => G α
      | 1 => -E α
      | 2 => -1 := by rfl

/-- Right-hand side vector `E_α ^ 2 + G_α * E_α` of the `K = 1` linear system `k1LinearMatrix`.
-/
def k1LinearRhs {R : Type*} [Ring R] (E G : Fin 3 → R) : Fin 3 → R :=
  fun α ↦ E α ^ 2 + G α * E α

/-- Definitional expansion of `k1LinearRhs`. -/
theorem k1LinearRhs_def {R : Type*} [Ring R] (E G : Fin 3 → R) :
    k1LinearRhs E G = fun α ↦ E α ^ 2 + G α * E α := by rfl

/-- Pointwise evaluation of `k1LinearRhs`. -/
@[simp]
theorem k1LinearRhs_apply {R : Type*} [Ring R] (E G : Fin 3 → R) (α : Fin 3) :
    k1LinearRhs E G α = E α ^ 2 + G α * E α := by rfl

/-- Determinant of `k1LinearMatrix E G`, measuring non-collinearity of the three sample pairs
`(E α, G α)` in the affine plane:
`det (k1LinearMatrix E G) = G 0 * (E 1 - E 2) + G 1 * (E 2 - E 0) + G 2 * (E 0 - E 1)`. -/
theorem det_k1LinearMatrix {R : Type*} [CommRing R] (E G : Fin 3 → R) :
    (k1LinearMatrix E G).det =
      G 0 * (E 1 - E 2) + G 1 * (E 2 - E 0) + G 2 * (E 0 - E 1) := by
  rw [Matrix.det_fin_three]
  simp only [k1LinearMatrix_apply]
  ring

/-- Equivalence between the polynomial triplet `k1PolyEq` and the `3 × 3` linear system
`k1LinearMatrix E G *ᵥ ![y₁, x₁, x₂] = k1LinearRhs E G` under `k1ForwardMap`. -/
theorem k1PolyEq_iff_linear {R : Type*} [CommRing R] (E G : Fin 3 → R) (a₀ a₁ ρ₀ : R) :
    (∀ α : Fin 3, k1PolyEq a₀ a₁ ρ₀ (E α) (G α) = 0) ↔
      let (x₁, y₁, x₂) := k1ForwardMap (a₀, a₁, ρ₀)
      k1LinearMatrix E G *ᵥ ![y₁, x₁, x₂] = k1LinearRhs E G := by
  dsimp only [k1ForwardMap]
  rw [funext_iff]
  refine forall_congr' fun α ↦ ?_
  rw [k1PolyEq_def, k1LinearRhs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [k1LinearMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> linear_combination -h

/-- **Uniqueness and closed-form inversion for `K = 1` at arbitrary `M`**:
if `(k1LinearMatrix E G).det ≠ 0` over a field `F`, there is a unique parameter triple
`(a₀, a₁, ρ₀)` satisfying `k1PolyEq a₀ a₁ ρ₀ (E α) (G α) = 0` for `α = 0, 1, 2`,
given explicitly by `k1InverseMap (v 1, v 0, v 2)` where
`v = (k1LinearMatrix E G)⁻¹ *ᵥ k1LinearRhs E G`. -/
theorem k1_reconstruct_unique {F : Type*} [Field F] (E G : Fin 3 → F)
    (hdet : (k1LinearMatrix E G).det ≠ 0) :
    let v : Fin 3 → F := (k1LinearMatrix E G)⁻¹ *ᵥ k1LinearRhs E G
    let p₀ : F × F × F := k1InverseMap (v 1, v 0, v 2)
    (∀ α : Fin 3, k1PolyEq p₀.1 p₀.2.1 p₀.2.2 (E α) (G α) = 0) ∧
      ∀ a₀ a₁ ρ₀ : F, (∀ α : Fin 3, k1PolyEq a₀ a₁ ρ₀ (E α) (G α) = 0) →
        (a₀, a₁, ρ₀) = p₀ := by
  intro v p₀
  have hunit_det : IsUnit (k1LinearMatrix E G).det := IsUnit.mk0 _ hdet
  have hmul : k1LinearMatrix E G *ᵥ v = k1LinearRhs E G := by
    rw [show v = (k1LinearMatrix E G)⁻¹ *ᵥ k1LinearRhs E G from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit_det, Matrix.one_mulVec]
  have hv_eq : ![v 0, v 1, v 2] = v := by
    ext j; fin_cases j <;> rfl
  have hp₀_fwd : k1ForwardMap p₀ = (v 1, v 0, v 2) := by
    simpa [p₀] using (k1ParamEquiv F).right_inv (v 1, v 0, v 2)
  refine ⟨?_, ?_⟩
  · rw [k1PolyEq_iff_linear, hp₀_fwd]
    simpa [hv_eq] using hmul
  · intro a₀ a₁ ρ₀ hpoly
    have hlin := (k1PolyEq_iff_linear E G a₀ a₁ ρ₀).mp hpoly
    dsimp only [k1ForwardMap] at hlin
    have hsol : (-a₀ - a₁, a₁, a₀ * a₁ - ρ₀) = (v 1, v 0, v 2) := by
      have hvec : ![a₁, -a₀ - a₁, a₀ * a₁ - ρ₀] = v := by
        calc
          ![a₁, -a₀ - a₁, a₀ * a₁ - ρ₀]
            = ((k1LinearMatrix E G)⁻¹ * k1LinearMatrix E G) *ᵥ ![a₁, -a₀ - a₁, a₀ * a₁ - ρ₀] := by
                rw [Matrix.nonsing_inv_mul _ hunit_det, Matrix.one_mulVec]
          _ = (k1LinearMatrix E G)⁻¹ *ᵥ (k1LinearMatrix E G *ᵥ ![a₁, -a₀ - a₁, a₀ * a₁ - ρ₀]) :=
                (Matrix.mulVec_mulVec _ _ _).symm
          _ = v := by rw [hlin]
      have h0 : a₁ = v 0 := congrFun hvec 0
      have h1 : -a₀ - a₁ = v 1 := congrFun hvec 1
      have h2 : a₀ * a₁ - ρ₀ = v 2 := congrFun hvec 2
      simp only [Prod.mk.injEq]
      exact ⟨h1, h0, h2⟩
    calc
      (a₀, a₁, ρ₀) = k1InverseMap (k1ForwardMap (a₀, a₁, ρ₀)) :=
        ((k1ParamEquiv F).left_inv (a₀, a₁, ρ₀)).symm
      _ = k1InverseMap (v 1, v 0, v 2) := by
        rw [k1ForwardMap_def]
        exact congrArg k1InverseMap hsol

/-- **Exact realization by `canonicalDoorwayHam` for arbitrary `M`**:
under `(k1LinearMatrix E G).det ≠ 0`, if the reconstructed off-diagonal coupling product `ρ₀ ≠ 0`
(or merely `a₁ ≠ E α` for `α = 0, 1, 2`), then the reconstructed `M + 1` Hamiltonian reproduces
the target corner function `doorwayCornerG = G α` (and `tridiagCornerG = G α`) at every sample
energy `E α`. -/
theorem k1_reconstruct_realizes_cornerG {M_minus : ℕ} {F : Type*} [Field F]
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) F) (h_col h_row : Fin M_minus → F)
    (E G : Fin 3 → F) (hdet : (k1LinearMatrix E G).det ≠ 0)
    (hne : let v : Fin 3 → F := (k1LinearMatrix E G)⁻¹ *ᵥ k1LinearRhs E G
      (k1InverseMap (v 1, v 0, v 2)).2.2 ≠ 0 ∨
        ∀ α : Fin 3, (k1InverseMap (v 1, v 0, v 2)).2.1 ≠ E α) :
    let v : Fin 3 → F := (k1LinearMatrix E G)⁻¹ *ᵥ k1LinearRhs E G
    let p₀ := k1InverseMap (v 1, v 0, v 2)
    let a : ℕ → F := fun k ↦ if k = 0 then p₀.1 else p₀.2.1
    let ρ : ℕ → F := fun _ ↦ p₀.2.2
    ∀ α : Fin 3,
      doorwayCornerG (doorwayModelBlock A_minus h_col h_row (a 0))
          (doorwayTridiagB ρ M_minus 1) (doorwayTridiagC (fun _ ↦ 1) M_minus 1)
          (outTridiag a ρ (fun _ ↦ 1) 1) (E α) = G α ∧
        tridiagCornerG a ρ (fun _ ↦ 1) 1 (E α) = G α := by
  intro v p₀ a ρ α
  have hpoly := (k1_reconstruct_unique E G hdet).1
  have ha₁ : a 1 ≠ E α := by
    dsimp only [a]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    rcases hne with hρ | ha
    · intro heq
      have hp := hpoly α
      rw [heq, k1PolyEq_eval_at_pole] at hp
      exact hρ (neg_eq_zero.mp hp)
    · exact ha α
  have hG : tridiagCornerG a ρ (fun _ ↦ 1) 1 (E α) = G α := by
    rw [tridiagCornerG_k1_eq_iff a ρ (fun _ ↦ 1) (E α) (G α) ha₁]
    simpa [a, ρ] using hpoly α
  have hcf : ∀ k : Fin 1, cfResolvent a ρ (fun _ ↦ 1) 1 (E α) ((k : ℕ) + 1) ≠ 0 := by
    intro k
    fin_cases k
    rw [cfResolvent_eq a ρ (fun _ ↦ 1) 1 (E α) le_rfl,
      cfResolvent_of_le a ρ (fun _ ↦ 1) 1 (E α) le_rfl]
    simp only [mul_zero, zero_mul, sub_zero, ne_eq, inv_eq_zero]
    exact sub_ne_zero.mpr ha₁
  exact ⟨(doorwayCornerG_eq_tridiagCornerG A_minus h_col h_row a ρ (fun _ ↦ 1) (E α) hcf).trans
    hG, hG⟩

end KOneInverse

/-! ### 3. The `M = 2, K = 1` model and universal `B * C / (A - E)` guess (Section 6.1) -/

section MTwoKOne

/-- The `2 × 2` energy-dependent effective Hamiltonian `H_{eff}^{(2)}(E)`:
`Matrix.of ![![A, B], ![C, g + E]]`. -/
def effHamM2 {R : Type*} [Add R] (A B C g E : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![A, B], ![C, g + E]]

/-- Definitional expansion of `effHamM2`. -/
theorem effHamM2_def {R : Type*} [Add R] (A B C g E : R) :
    effHamM2 A B C g E = Matrix.of ![![A, B], ![C, g + E]] := by rfl

@[simp] theorem effHamM2_zero_zero {R : Type*} [Add R] (A B C g E : R) :
    effHamM2 A B C g E 0 0 = A := by rfl
@[simp] theorem effHamM2_zero_one {R : Type*} [Add R] (A B C g E : R) :
    effHamM2 A B C g E 0 1 = B := by rfl
@[simp] theorem effHamM2_one_zero {R : Type*} [Add R] (A B C g E : R) :
    effHamM2 A B C g E 1 0 = C := by rfl
@[simp] theorem effHamM2_one_one {R : Type*} [Add R] (A B C g E : R) :
    effHamM2 A B C g E 1 1 = g + E := by rfl

/-- Identification of `blockFeshbachEff` of `canonicalDoorwayHam` for `M = 2, K = 1` with
`effHamM2 A B C (tridiagCornerG (fun k ↦ if k = 0 then a₀ else a₁) (fun _ ↦ ρ₀) (fun _ ↦ 1) 1 E) E`
when `a₁ ≠ E`. -/
theorem blockFeshbachEff_ham3_eq_effHamM2 {F : Type*} [Field F] (A B C a₀ a₁ ρ₀ E : F)
    (hne : a₁ ≠ E) :
    let a : ℕ → F := fun k ↦ if k = 0 then a₀ else a₁
    let ρ : ℕ → F := fun _ ↦ ρ₀
    blockFeshbachEff (doorwayModelBlock (Matrix.of ![![A]]) ![B] ![C] a₀)
        (doorwayTridiagB ρ 1 1) (doorwayTridiagC (fun _ ↦ 1) 1 1)
        (outTridiag a ρ (fun _ ↦ 1) 1) E =
      effHamM2 A B C (tridiagCornerG a ρ (fun _ ↦ 1) 1 E) E := by
  intro a ρ
  have hcf : ∀ k : Fin 1,
      cfResolvent a ρ (fun _ ↦ 1) 1 E ((k : ℕ) + 1) ≠ 0 := by
    intro k
    fin_cases k
    rw [cfResolvent_eq a ρ (fun _ ↦ 1) 1 E le_rfl,
      cfResolvent_of_le a ρ (fun _ ↦ 1) 1 E le_rfl]
    simp only [mul_zero, zero_mul, sub_zero, ne_eq, inv_eq_zero, a, Nat.one_ne_zero, ↓reduceIte]
    exact sub_ne_zero.mpr hne
  have hG := doorwayCornerG_eq_tridiagCornerG (Matrix.of ![![A]]) ![B] ![C]
    a ρ (fun _ ↦ 1) E hcf
  have hsub : blockFeshbachEff (doorwayModelBlock (Matrix.of ![![A]]) ![B] ![C] a₀)
        (doorwayTridiagB ρ 1 1) (doorwayTridiagC (fun _ ↦ 1) 1 1)
        (outTridiag a ρ (fun _ ↦ 1) 1) E -
        E • (1 : Matrix (Fin 2) (Fin 2) F) =
      effHamM2 A B C (tridiagCornerG a ρ (fun _ ↦ 1) 1 E) E -
        E • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j
    rw [blockFeshbachEff_sub_smul_apply_of_doorway _ _ _
      (isDoorwayCoupled_doorwayTridiag ρ (fun _ ↦ 1) 1 1)]
    split_ifs with hij
    · rcases hij with ⟨hi, hj⟩
      have hi1 : i = 1 := by simpa [doorwayIdx_def] using hi
      have hj1 : j = 1 := by simpa [doorwayIdx_def] using hj
      subst hi1; subst hj1
      have hG' : doorwayCornerG (doorwayModelBlock (Matrix.of ![![A]]) ![B] ![C] a₀)
          (doorwayTridiagB ρ 1 1) (doorwayTridiagC (fun _ ↦ 1) 1 1)
          (outTridiag a ρ (fun _ ↦ 1) 1) E = tridiagCornerG a ρ (fun _ ↦ 1) 1 E := hG
      rw [hG']
      simp [effHamM2_def]
    · fin_cases i <;> fin_cases j <;> simp_all [doorwayIdx_def, doorwayModelBlock_def]
  exact sub_left_inj.mp hsub

/-- Determinant formula `(effHamM2 A B C g E - E • 1).det = (A - E) * g - B * C`. -/
theorem det_effHamM2_sub_smul {R : Type*} [CommRing R] (A B C g E : R) :
    (effHamM2 A B C g E - E • (1 : Matrix (Fin 2) (Fin 2) R)).det = (A - E) * g - B * C := by
  rw [Matrix.det_fin_two]
  simp [effHamM2_def]

/-- **Optimal universal curve for `M = 2`**: when `A ≠ E`, the secular equation
`(effHamM2 A B C g E - E • 1).det = 0` holds if and only if `g = B * C / (A - E)`. -/
theorem det_effHamM2_sub_smul_eq_zero_iff {F : Type*} [Field F] (A B C g E : F) (hne : A ≠ E) :
    (effHamM2 A B C g E - E • (1 : Matrix (Fin 2) (Fin 2) F)).det = 0 ↔
      g = B * C / (A - E) := by
  rw [det_effHamM2_sub_smul, sub_eq_zero, eq_div_iff (sub_ne_zero.mpr hne), mul_comm]

/-- **Full-space `3 × 3` determinant factorization**: when `a₁ ≠ E`, the characteristic
determinant of `H^{(3)} = canonicalDoorwayHam` factors as
`(E • 1 - H^{(3)}).det = (E - a₁) * ((A - E) * tridiagCornerG a ρ (fun _ ↦ 1) 1 E - B * C)`. -/
theorem det_smul_one_sub_ham3_eq {F : Type*} [Field F] (A B C a₀ a₁ ρ₀ E : F) (hne : a₁ ≠ E) :
    let a : ℕ → F := fun k ↦ if k = 0 then a₀ else a₁
    let ρ : ℕ → F := fun _ ↦ ρ₀
    (E • (1 : Matrix (Fin (1 + 1) ⊕ Fin 1) (Fin (1 + 1) ⊕ Fin 1) F) -
        canonicalDoorwayHam (Matrix.of ![![A]]) ![B] ![C] a ρ 1).det =
      (E - a₁) * ((A - E) * tridiagCornerG a ρ (fun _ ↦ 1) 1 E - B * C) := by
  intro a ρ
  have hsub : IsUnit (E • (1 : Matrix (Fin 1) (Fin 1) F) -
      outTridiag a ρ (fun _ ↦ 1) 1) := by
    rw [isUnit_iff_isUnit_det, Matrix.det_fin_one]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      outTridiag_apply, ↓reduceIte, Fin.val_zero, zero_add, a, Nat.one_ne_zero]
    exact IsUnit.mk0 _ (sub_ne_zero.mpr hne.symm)
  rw [canonicalDoorwayHam_def, doorwayTridiagHam_def, det_smul_one_sub_fromBlocks _ _ _ hsub]
  have hDdet : (E • (1 : Matrix (Fin 1) (Fin 1) F) -
      outTridiag a ρ (fun _ ↦ 1) 1).det = E - a₁ := by
    rw [Matrix.det_fin_one]
    simp [a]
  have hEeff := blockFeshbachEff_ham3_eq_effHamM2 A B C a₀ a₁ ρ₀ E hne
  have hEdet : (E • (1 : Matrix (Fin 2) (Fin 2) F) -
      blockFeshbachEff (doorwayModelBlock (Matrix.of ![![A]]) ![B] ![C] (a 0))
        (doorwayTridiagB ρ 1 1) (doorwayTridiagC (fun _ ↦ 1) 1 1)
        (outTridiag a ρ (fun _ ↦ 1) 1) E).det =
      (A - E) * tridiagCornerG a ρ (fun _ ↦ 1) 1 E - B * C := by
    rw [show a 0 = a₀ from rfl, hEeff]
    have hneg : E • (1 : Matrix (Fin 2) (Fin 2) F) -
        effHamM2 A B C (tridiagCornerG a ρ (fun _ ↦ 1) 1 E) E =
        -(effHamM2 A B C (tridiagCornerG a ρ (fun _ ↦ 1) 1 E) E -
          E • (1 : Matrix (Fin 2) (Fin 2) F)) := (neg_sub _ _).symm
    rw [hneg, Matrix.det_neg, Fintype.card_fin, even_two.neg_one_pow, one_mul,
      det_effHamM2_sub_smul]
  rw [hDdet, hEdet]

end MTwoKOne

end Papers.arxiv_2506_22854
