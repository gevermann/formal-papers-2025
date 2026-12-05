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

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Papers.arxiv_2506_22854.FeshbachReduction

import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Tridiagonal Resolvent Factorization, Rescaling Gauge, and Continued-Fraction Representation

This module formalizes the tridiagonal out-of-model-space resolvent factorization and the
continued-fraction / polynomial-ratio formulation of the Feshbach inverse problem from
Sections 2.2 and 4 of Miloslav Znojil, *Reconstruction of full-space quantum Hamiltonian from
its effective, energy-dependent model-space projection* (`arXiv:2506.22854v1`):

1. **UFL factorization and explicit inversion of `Q(H - E)Q`**: For the `K × K` tridiagonal
   out-of-model-space submatrix `outTridiag a b c K`, the bidiagonal-diagonal factorization
   `uflUpper b g K * uflDiagInv g K * uflLower c g K = outTridiag a b c K - E • 1` holds for a
   nonvanishing sequence `g` (`g (K + 1) = 0`) if and only if `g` satisfies the backward
   continued-fraction recurrence `(g k)⁻¹ = a k - E - b k * g (k + 1) * c (k + 1)`. Explicit
   closed-form inverses `uflUpperInv` and `uflLowerInv` (involving products of
   `α_{k+1} = -b_k g_{k+1}` and `β_j = -c_j g_j`) invert `outTridiag a b c K - E • 1` and yield
   `(E • 1 - outTridiag a b c K)⁻¹ 0 0 = -cfResolvent a b c K E 1`.
2. **Doorway-tridiagonal ansatz and rescaling gauge invariance**: Constructing the full
   `(M_minus + 1 + K) × (M_minus + 1 + K)` doorway-tridiagonal Hamiltonian `doorwayTridiagHam`
   and its rescaled canonical avatar `canonicalDoorwayHam` (with superdiagonal `ρ_k = b_k c_{k+1}`
   and subdiagonal `1`), we prove diagonal similarity when `∀ k < K, c (k + 1) ≠ 0`, and prove
   unconditionally that `doorwayCornerG` equals `tridiagCornerG a b c K E = (cfResolvent ... 0)⁻¹`
   depending only on `a` and `ρ`.
3. **Trailing-determinant rational representation**: Defining trailing determinants
   `trailingDet a ρ K k E` (and corresponding polynomials `trailingCharPoly a ρ K k`), we prove
   the three-term recurrence via `Matrix.det_tridiagonalMatrix_add_two`, identify
   `tridiagCornerG a b c K E = trailingDet a ρ K 0 E / trailingDet a ρ K 1 E`, establish degrees
   `K + 1` and `K` of numerator and denominator, and convert sample constraints `G_α = G(E_α)`
   into polynomial equations `trailingDet a ρ K 0 E_α - G_α * trailingDet a ρ K 1 E_α = 0`.

## Main declarations

* `outTridiag`, `uflUpper`, `uflDiagInv`, `uflLower`, `uflUpperInv`, `uflLowerInv`,
  `cfResolvent`, `ufl_mul_eq_iff`, `inv_outTridiag_sub_smul`
* `extTridiag`, `canonSubmatrix`, `doorwayModelBlock`, `doorwayTridiagB`, `doorwayTridiagC`,
  `doorwayTridiagHam`, `canonicalDoorwayHam`, `tridiagCornerG`
* `gaugeDiag_conj_doorwayTridiagHam`, `doorwayCornerG_eq_tridiagCornerG`,
  `blockFeshbachEff_doorwayTridiagHam_eq_canonical`
* `trailingDet`, `trailingCharPoly`, `trailingDet_rec`, `tridiagCornerG_eq_div_trailingDet`,
  `natDegree_trailingCharPoly`, `tridiagCornerG_eq_iff_trailingDet`

## Source correspondence

* `plafeshrev.tex` (`arXiv:2506.22854v1`):
  - `\label{eitik}`, `\label{cf}`:
    `outTridiag`, `uflUpper`, `uflDiagInv`, `uflLower`, `cfResolvent`, `ufl_mul_eq_iff`
  - `\label{[9h]}`, `\label{inlowkit}`: `uflUpperInv`, `uflLowerInv`, `inv_outTridiag_sub_smul`
  - `\label{kitie}`, `\label{spodkit}`: `doorwayTridiagHam`,
    `canonicalDoorwayHam`, `canonSubmatrix`, `gaugeDiag_conj_doorwayTridiagHam`
  - `\label{qwopo}`, `\label{[13]}`: `tridiagCornerG`, `doorwayCornerG_eq_tridiagCornerG`,
    `trailingDet`, `trailingCharPoly`, `tridiagCornerG_eq_div_trailingDet`,
    `tridiagCornerG_eq_iff_trailingDet`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_22854

open Matrix

/-! ### 1. UFL factorization and explicit inversion of `Q(H - E)Q` -/

section UFLFactorization

/-- The `K × K` tridiagonal out-of-model-space block `Q H Q`, with diagonal
`a 1, ..., a K`, superdiagonal `b 1, ..., b (K - 1)`, and subdiagonal `c 2, ..., c K`. -/
def outTridiag {R : Type*} [Zero R] (a b c : ℕ → R) (K : ℕ) : Matrix (Fin K) (Fin K) R :=
  tridiagonalMatrix (fun k ↦ c (k + 2)) (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) K

/-- Definitional expansion of `outTridiag`. -/
theorem outTridiag_def {R : Type*} [Zero R] (a b c : ℕ → R) (K : ℕ) :
    outTridiag a b c K =
      tridiagonalMatrix (fun k ↦ c (k + 2)) (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) K := by rfl

/-- Entrywise evaluation of `outTridiag`. -/
@[simp]
theorem outTridiag_apply {R : Type*} [Zero R] (a b c : ℕ → R) {K : ℕ} (i j : Fin K) :
    outTridiag a b c K i j =
      if (i : ℕ) = j then a ((i : ℕ) + 1)
      else if (i : ℕ) + 1 = j then b ((i : ℕ) + 1)
      else if (i : ℕ) = (j : ℕ) + 1 then c ((j : ℕ) + 2)
      else 0 := by
  rw [outTridiag_def, tridiagonalMatrix_apply]

/-- Every `outTridiag` matrix is tridiagonal. -/
@[simp]
theorem isTridiagonal_outTridiag {R : Type*} [Zero R] (a b c : ℕ → R) (K : ℕ) :
    (outTridiag a b c K).IsTridiagonal :=
  isTridiagonal_tridiagonalMatrix _ _ _ K

/-- `outTridiag a b c K - E • 1` shifts the diagonal entries by `-E`. -/
theorem outTridiag_sub_smul {R : Type*} [Ring R] (a b c : ℕ → R) (K : ℕ) (E : R) :
    outTridiag a b c K - E • (1 : Matrix (Fin K) (Fin K) R) =
      outTridiag (fun k ↦ a k - E) b c K := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, outTridiag_apply, outTridiag_apply]
  by_cases hij : (i : ℕ) = j
  · have heq : i = j := Fin.ext hij
    subst heq
    simp
  · have hne : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
    simp only [hij, ↓reduceIte, Matrix.one_apply_ne hne, smul_zero, sub_zero]

/-- Upper unitriangular bidiagonal factor `\mathcal{U}`: `1` on the diagonal and
`b (i + 1) * g (i + 2)` on the first superdiagonal. -/
def uflUpper {R : Type*} [Zero R] [One R] [Mul R] (b g : ℕ → R) (K : ℕ) :
    Matrix (Fin K) (Fin K) R :=
  of fun i j : Fin K ↦
    if (i : ℕ) = j then 1 else if (i : ℕ) + 1 = j then b ((i : ℕ) + 1) * g ((i : ℕ) + 2) else 0

/-- Definitional expansion of `uflUpper`. -/
theorem uflUpper_def {R : Type*} [Zero R] [One R] [Mul R] (b g : ℕ → R) (K : ℕ) :
    uflUpper b g K = of fun i j : Fin K ↦
      if (i : ℕ) = j then 1
      else if (i : ℕ) + 1 = j then b ((i : ℕ) + 1) * g ((i : ℕ) + 2)
      else 0 := by rfl

/-- Entrywise evaluation of `uflUpper`. -/
@[simp]
theorem uflUpper_apply {R : Type*} [Zero R] [One R] [Mul R] (b g : ℕ → R) {K : ℕ}
    (i j : Fin K) :
    uflUpper b g K i j =
      if (i : ℕ) = j then 1
      else if (i : ℕ) + 1 = j then b ((i : ℕ) + 1) * g ((i : ℕ) + 2)
      else 0 := by rfl

/-- Diagonal inverse factor `\mathcal{F}` with entries `(g (k + 1))⁻¹`. -/
def uflDiagInv {R : Type*} [Zero R] [Inv R] (g : ℕ → R) (K : ℕ) :
    Matrix (Fin K) (Fin K) R :=
  diagonal fun k : Fin K ↦ (g ((k : ℕ) + 1))⁻¹

/-- Definitional expansion of `uflDiagInv`. -/
theorem uflDiagInv_def {R : Type*} [Zero R] [Inv R] (g : ℕ → R) (K : ℕ) :
    uflDiagInv g K = diagonal fun k : Fin K ↦ (g ((k : ℕ) + 1))⁻¹ := by rfl

/-- Lower unitriangular bidiagonal factor `\mathcal{L}`: `1` on the diagonal and
`g (i + 1) * c (i + 1)` on the first subdiagonal. -/
def uflLower {R : Type*} [Zero R] [One R] [Mul R] (c g : ℕ → R) (K : ℕ) :
    Matrix (Fin K) (Fin K) R :=
  of fun i j : Fin K ↦
    if (i : ℕ) = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then g ((i : ℕ) + 1) * c ((i : ℕ) + 1)
    else 0

/-- Definitional expansion of `uflLower`. -/
theorem uflLower_def {R : Type*} [Zero R] [One R] [Mul R] (c g : ℕ → R) (K : ℕ) :
    uflLower c g K = of fun i j : Fin K ↦
      if (i : ℕ) = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then g ((i : ℕ) + 1) * c ((i : ℕ) + 1)
      else 0 := by rfl

/-- Entrywise evaluation of `uflLower`. -/
@[simp]
theorem uflLower_apply {R : Type*} [Zero R] [One R] [Mul R] (c g : ℕ → R) {K : ℕ}
    (i j : Fin K) :
    uflLower c g K i j =
      if (i : ℕ) = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then g ((i : ℕ) + 1) * c ((i : ℕ) + 1)
      else 0 := by rfl

private theorem uflDiagInv_mul_uflLower_apply {F : Type*} [Field F] {c g : ℕ → F} {K : ℕ}
    (hg : ∀ k : Fin K, g ((k : ℕ) + 1) ≠ 0) (r j : Fin K) :
    (uflDiagInv g K * uflLower c g K) r j =
      if (r : ℕ) = j then (g ((r : ℕ) + 1))⁻¹
      else if (r : ℕ) = (j : ℕ) + 1 then c ((r : ℕ) + 1)
      else 0 := by
  rw [uflDiagInv_def, diagonal_mul, uflLower_apply]
  split_ifs with h1 h2
  · rw [mul_one]
  · rw [← mul_assoc, inv_mul_cancel₀ (hg r), one_mul]
  · rw [mul_zero]

private theorem ufl_product_apply {F : Type*} [Field F] (b c : ℕ → F) {g : ℕ → F} {K : ℕ}
    (hgK : g (K + 1) = 0) (hg : ∀ k : Fin K, g ((k : ℕ) + 1) ≠ 0) (i j : Fin K) :
    (uflUpper b g K * uflDiagInv g K * uflLower c g K) i j =
      if (i : ℕ) = j then
        (g ((i : ℕ) + 1))⁻¹ + b ((i : ℕ) + 1) * g ((i : ℕ) + 2) * c ((i : ℕ) + 2)
      else if (i : ℕ) + 1 = j then b ((i : ℕ) + 1)
      else if (i : ℕ) = (j : ℕ) + 1 then c ((j : ℕ) + 2)
      else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  by_cases hi : (i : ℕ) + 1 < K
  · let i' : Fin K := ⟨(i : ℕ) + 1, hi⟩
    have hne : i' ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i'] at this; omega
    have hmem : i' ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i'⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _ hmem]
    have hzero :
        (∑ r ∈ (Finset.univ.erase i).erase i',
          uflUpper b g K i r * (uflDiagInv g K * uflLower c g K) r j) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hri' : r ≠ i' := (Finset.mem_erase.mp hr).1
      have h1 : (i : ℕ) ≠ r := fun h ↦ hri (Fin.ext h.symm)
      have h2 : (i : ℕ) + 1 ≠ r := fun h ↦ hri' (Fin.ext h.symm)
      simp only [uflUpper_apply, h1, h2, ↓reduceIte, zero_mul]
    have hc0 : uflUpper b g K i i = 1 := by simp [uflUpper_apply]
    have hc1 : uflUpper b g K i i' = b ((i : ℕ) + 1) * g ((i : ℕ) + 2) := by
      have hne1 : (i : ℕ) ≠ i' := by dsimp [i']; omega
      have heq1 : (i : ℕ) + 1 = i' := by dsimp [i']
      simp [uflUpper_apply, hne1, heq1]
    rw [hzero, add_zero, hc0, hc1, one_mul, uflDiagInv_mul_uflLower_apply hg i j,
      uflDiagInv_mul_uflLower_apply hg i' j]
    have hi'val : (i' : ℕ) = (i : ℕ) + 1 := rfl
    rw [hi'val]
    by_cases h1 : (i : ℕ) = j
    · have hij : i = j := Fin.ext h1
      subst hij
      have h2 : (i : ℕ) + 1 ≠ i := Nat.succ_ne_self _
      rw [ite_eq_left rfl, ite_eq_right h2, ite_eq_left rfl, ite_eq_left rfl,
        show (i : ℕ) + 1 + 1 = (i : ℕ) + 2 by omega]
    · by_cases h2 : (i : ℕ) + 1 = j
      · have h3 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
        have hgi' : g ((i : ℕ) + 2) ≠ 0 := by simpa [i'] using hg i'
        rw [ite_eq_right h1, ite_eq_right h3, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2,
          zero_add, show (i : ℕ) + 1 + 1 = (i : ℕ) + 2 by omega, mul_assoc,
          mul_inv_cancel₀ hgi', mul_one]
      · by_cases h3 : (i : ℕ) = (j : ℕ) + 1
        · have h4 : (i : ℕ) + 1 ≠ (j : ℕ) + 1 := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h4,
            ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, mul_zero, add_zero, h3]
        · have h4 : (i : ℕ) + 1 ≠ (j : ℕ) + 1 := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
            ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, mul_zero, add_zero]
  · have hi_last : (i : ℕ) + 1 = K := by omega
    rw [Finset.sum_eq_single i]
    · rw [uflUpper_apply, ite_eq_left rfl, one_mul, uflDiagInv_mul_uflLower_apply hg i j]
      have hg0 : g ((i : ℕ) + 2) = 0 := by rw [show (i : ℕ) + 2 = K + 1 by omega, hgK]
      by_cases h1 : (i : ℕ) = j
      · have hij : i = j := Fin.ext h1
        subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, hg0, mul_zero, zero_mul, add_zero]
      · by_cases h2 : (i : ℕ) + 1 = j
        · omega
        · by_cases h3 : (i : ℕ) = (j : ℕ) + 1
          · rw [ite_eq_right h1, ite_eq_left h3, ite_eq_right h1, ite_eq_right h2,
              ite_eq_left h3, h3]
          · rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h1, ite_eq_right h2,
              ite_eq_right h3]
    · intro r _ hri
      have h1 : (i : ℕ) ≠ r := fun h ↦ hri (Fin.ext h.symm)
      have h2 : (i : ℕ) + 1 ≠ r := fun h ↦ hi (h ▸ r.isLt)
      simp [uflUpper_apply, h1, h2]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- **$\mathcal{U}\mathcal{F}\mathcal{L}$ factorization criterion**:
for any sequence `g` with `g (K + 1) = 0` and `g (k + 1) ≠ 0` (`k : Fin K`),
`uflUpper b g K * uflDiagInv g K * uflLower c g K = outTridiag a b c K - E • 1` holds if and only
if `g` satisfies the backward continued-fraction recurrence
`(g (k + 1))⁻¹ = a (k + 1) - E - b (k + 1) * g (k + 2) * c (k + 2)` for every `k : Fin K`. -/
theorem ufl_mul_eq_iff {F : Type*} [Field F] (a b c : ℕ → F) {g : ℕ → F} {K : ℕ} (E : F)
    (hgK : g (K + 1) = 0) (hg : ∀ k : Fin K, g ((k : ℕ) + 1) ≠ 0) :
    uflUpper b g K * uflDiagInv g K * uflLower c g K =
        outTridiag a b c K - E • (1 : Matrix (Fin K) (Fin K) F) ↔
      ∀ k : Fin K, (g ((k : ℕ) + 1))⁻¹ =
        a ((k : ℕ) + 1) - E - b ((k : ℕ) + 1) * g ((k : ℕ) + 2) * c ((k : ℕ) + 2) := by
  rw [outTridiag_sub_smul]
  constructor
  · intro heq k
    have hkk := congrFun (congrFun heq k) k
    rw [ufl_product_apply b c hgK hg k k, outTridiag_apply] at hkk
    simp only [↓reduceIte] at hkk
    exact eq_sub_of_add_eq hkk
  · intro hrec
    ext i j
    rw [ufl_product_apply b c hgK hg i j, outTridiag_apply]
    split_ifs with h1
    · rw [hrec i]; ring
    · rfl
    · rfl
    · rfl

/-- Canonical continued-fraction sequence `f_k(E)` (for `0 ≤ k ≤ K + 1`):
`cfResolvent a b c K E (K + 1) = 0` and
`cfResolvent a b c K E k = (a k - E - b k * cfResolvent a b c K E (k + 1) * c (k + 1))⁻¹` for
`k ≤ K`. -/
def cfResolvent {F : Type*} [Field F] (a b c : ℕ → F) (K : ℕ) (E : F) (k : ℕ) : F :=
  if k ≤ K then
    (a k - E - b k * cfResolvent a b c K E (k + 1) * c (k + 1))⁻¹
  else 0
termination_by K + 1 - k

/-- Definitional expansion of `cfResolvent`. -/
theorem cfResolvent_def {F : Type*} [Field F] (a b c : ℕ → F) (K : ℕ) (E : F) (k : ℕ) :
    cfResolvent a b c K E k =
      if k ≤ K then
        (a k - E - b k * cfResolvent a b c K E (k + 1) * c (k + 1))⁻¹
      else 0 := by
  rw [cfResolvent]

/-- `cfResolvent a b c K E k = 0` for all `K + 1 ≤ k`, in particular at `k = K + 1`. -/
@[simp]
theorem cfResolvent_of_le {F : Type*} [Field F] (a b c : ℕ → F) (K : ℕ) (E : F) {k : ℕ}
    (hk : K + 1 ≤ k) : cfResolvent a b c K E k = 0 := by
  rw [cfResolvent_def, ite_eq_right (by omega)]

/-- Backward continued-fraction recurrence for `k ≤ K`. -/
theorem cfResolvent_eq {F : Type*} [Field F] (a b c : ℕ → F) (K : ℕ) (E : F) {k : ℕ}
    (hk : k ≤ K) :
    cfResolvent a b c K E k =
      (a k - E - b k * cfResolvent a b c K E (k + 1) * c (k + 1))⁻¹ := by
  rw [cfResolvent_def, ite_eq_left hk]

/-- Closed-form upper factor inverse `\mathcal{U}^{-1}`, with entry
`∏ r ∈ Finset.Ico i j, (-b (r + 1) * g (r + 2))` for `i ≤ j` and `0` for `j < i`. -/
def uflUpperInv {R : Type*} [CommRing R] (b g : ℕ → R) (K : ℕ) : Matrix (Fin K) (Fin K) R :=
  of fun i j : Fin K ↦
    if (i : ℕ) ≤ j then ∏ r ∈ Finset.Ico (i : ℕ) j, (-b (r + 1) * g (r + 2)) else 0

/-- Definitional expansion of `uflUpperInv`. -/
theorem uflUpperInv_def {R : Type*} [CommRing R] (b g : ℕ → R) (K : ℕ) :
    uflUpperInv b g K = of fun i j : Fin K ↦
      if (i : ℕ) ≤ j then ∏ r ∈ Finset.Ico (i : ℕ) j, (-b (r + 1) * g (r + 2)) else 0 := by rfl

/-- Entrywise evaluation of `uflUpperInv`. -/
@[simp]
theorem uflUpperInv_apply {R : Type*} [CommRing R] (b g : ℕ → R) {K : ℕ} (i j : Fin K) :
    uflUpperInv b g K i j =
      if (i : ℕ) ≤ j then ∏ r ∈ Finset.Ico (i : ℕ) j, (-b (r + 1) * g (r + 2)) else 0 := by rfl

/-- Closed-form lower factor inverse `\mathcal{L}^{-1}`, with entry
`∏ r ∈ Finset.Ico j i, (-c (r + 2) * g (r + 2))` for `j ≤ i` and `0` for `i < j`. -/
def uflLowerInv {R : Type*} [CommRing R] (c g : ℕ → R) (K : ℕ) : Matrix (Fin K) (Fin K) R :=
  of fun i j : Fin K ↦
    if (j : ℕ) ≤ i then ∏ r ∈ Finset.Ico (j : ℕ) i, (-c (r + 2) * g (r + 2)) else 0

/-- Definitional expansion of `uflLowerInv`. -/
theorem uflLowerInv_def {R : Type*} [CommRing R] (c g : ℕ → R) (K : ℕ) :
    uflLowerInv c g K = of fun i j : Fin K ↦
      if (j : ℕ) ≤ i then ∏ r ∈ Finset.Ico (j : ℕ) i, (-c (r + 2) * g (r + 2)) else 0 := by rfl

/-- Entrywise evaluation of `uflLowerInv`. -/
@[simp]
theorem uflLowerInv_apply {R : Type*} [CommRing R] (c g : ℕ → R) {K : ℕ} (i j : Fin K) :
    uflLowerInv c g K i j =
      if (j : ℕ) ≤ i then ∏ r ∈ Finset.Ico (j : ℕ) i, (-c (r + 2) * g (r + 2)) else 0 := by rfl

/-- Diagonal factor inverse `\mathcal{F}^{-1}` with entries `g (k + 1)`. -/
def uflDiag {R : Type*} [Zero R] (g : ℕ → R) (K : ℕ) : Matrix (Fin K) (Fin K) R :=
  diagonal fun k : Fin K ↦ g ((k : ℕ) + 1)

/-- Definitional expansion of `uflDiag`. -/
theorem uflDiag_def {R : Type*} [Zero R] (g : ℕ → R) (K : ℕ) :
    uflDiag g K = diagonal fun k : Fin K ↦ g ((k : ℕ) + 1) := by rfl

/-- Right-inverse identity `\mathcal{U} \mathcal{U}^{-1} = 1`. -/
theorem uflUpper_mul_inv {R : Type*} [CommRing R] (b g : ℕ → R) (K : ℕ) :
    uflUpper b g K * uflUpperInv b g K = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : (i : ℕ) + 1 < K
  · let i' : Fin K := ⟨(i : ℕ) + 1, hi⟩
    have hne : i' ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i'] at this; omega
    have hmem : i' ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i'⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _ hmem]
    have hzero :
        (∑ r ∈ (Finset.univ.erase i).erase i',
          uflUpper b g K i r * uflUpperInv b g K r j) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hri' : r ≠ i' := (Finset.mem_erase.mp hr).1
      have h1 : (i : ℕ) ≠ r := fun h ↦ hri (Fin.ext h.symm)
      have h2 : (i : ℕ) + 1 ≠ r := fun h ↦ hri' (Fin.ext h.symm)
      simp only [uflUpper_apply, h1, h2, ↓reduceIte, zero_mul]
    rw [hzero, add_zero]
    have hc0 : uflUpper b g K i i = 1 := by simp [uflUpper_apply]
    have hc1 : uflUpper b g K i i' = b ((i : ℕ) + 1) * g ((i : ℕ) + 2) := by
      have hne1 : (i : ℕ) ≠ i' := by dsimp [i']; omega
      have heq1 : (i : ℕ) + 1 = i' := by dsimp [i']
      simp [uflUpper_apply, hne1, heq1]
    rw [hc0, hc1, one_mul, uflUpperInv_apply, uflUpperInv_apply]
    have hi'val : (i' : ℕ) = (i : ℕ) + 1 := rfl
    rw [hi'val]
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · have hij' : (i : ℕ) ≤ j := Nat.le_of_lt hij
      have hij'' : (i : ℕ) + 1 ≤ j := hij
      have hne : i ≠ j := fun h ↦ Nat.ne_of_lt hij (congrArg Fin.val h)
      rw [ite_eq_left hij', ite_eq_left hij'', ite_eq_right hne,
        Finset.prod_eq_prod_Ico_succ_bot hij]
      ring
    · have hji' : ¬((i : ℕ) + 1 ≤ j) := by omega
      have heq : i = j := Fin.ext hij
      rw [ite_eq_left (Nat.le_of_eq hij), ite_eq_right hji', ite_eq_left heq, hij,
        Finset.Ico_self, Finset.prod_empty, mul_zero, add_zero]
    · have hji : ¬((i : ℕ) ≤ j) := by omega
      have hji' : ¬((i : ℕ) + 1 ≤ j) := by omega
      have hne : i ≠ j := fun h ↦ Nat.ne_of_gt hij (congrArg Fin.val h)
      rw [ite_eq_right hji, ite_eq_right hji', ite_eq_right hne, mul_zero, add_zero]
  · rw [Finset.sum_eq_single i]
    · rw [uflUpper_apply, ite_eq_left rfl, one_mul, uflUpperInv_apply]
      rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
      · omega
      · have heq : i = j := Fin.ext hij
        rw [ite_eq_left (Nat.le_of_eq hij), ite_eq_left heq, hij, Finset.Ico_self,
          Finset.prod_empty]
      · have hji : ¬((i : ℕ) ≤ j) := by omega
        have hne : i ≠ j := fun h ↦ Nat.ne_of_gt hij (congrArg Fin.val h)
        rw [ite_eq_right hji, ite_eq_right hne]
    · intro r _ hri
      have h1 : (i : ℕ) ≠ r := fun h ↦ hri (Fin.ext h.symm)
      have h2 : (i : ℕ) + 1 ≠ r := fun h ↦ hi (h ▸ r.isLt)
      simp [uflUpper_apply, h1, h2]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- Left-inverse identity `\mathcal{U}^{-1} \mathcal{U} = 1`. -/
theorem uflUpperInv_mul {R : Type*} [CommRing R] (b g : ℕ → R) (K : ℕ) :
    uflUpperInv b g K * uflUpper b g K = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin K))).mp (uflUpper_mul_inv b g K)

/-- Right-inverse identity `\mathcal{L} \mathcal{L}^{-1} = 1`. -/
theorem uflLower_mul_inv {R : Type*} [CommRing R] (c g : ℕ → R) (K : ℕ) :
    uflLower c g K * uflLowerInv c g K = 1 := by
  have hT : (uflLower c g K)ᵀ = uflUpper (fun k ↦ c (k + 1)) g K := by
    ext i j
    rw [Matrix.transpose_apply, uflLower_apply, uflUpper_apply]
    by_cases h1 : (j : ℕ) = i
    · have h1' : (i : ℕ) = j := h1.symm
      rw [ite_eq_left h1, ite_eq_left h1']
    · by_cases h2 : (j : ℕ) = (i : ℕ) + 1
      · have h1' : (i : ℕ) ≠ j := fun h ↦ h1 h.symm
        have h2' : (i : ℕ) + 1 = j := h2.symm
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1', ite_eq_left h2', h2,
          show (i : ℕ) + 1 + 1 = (i : ℕ) + 2 by omega, mul_comm]
      · have h1' : (i : ℕ) ≠ j := fun h ↦ h1 h.symm
        have h2' : (i : ℕ) + 1 ≠ j := fun h ↦ h2 h.symm
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h2']
  have hTinv : (uflLowerInv c g K)ᵀ = uflUpperInv (fun k ↦ c (k + 1)) g K := by
    ext i j
    rw [Matrix.transpose_apply, uflLowerInv_apply, uflUpperInv_apply]
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_one, hT, hTinv]
  exact uflUpperInv_mul _ _ K

/-- Left-inverse identity `\mathcal{L}^{-1} \mathcal{L} = 1`. -/
theorem uflLowerInv_mul {R : Type*} [CommRing R] (c g : ℕ → R) (K : ℕ) :
    uflLowerInv c g K * uflLower c g K = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin K))).mp (uflLower_mul_inv c g K)

/-- **Closed-form inversion of `Q(H - E)Q`**: if every continued-fraction pivot
`g k = cfResolvent a b c K E k` (`k = 1, ..., K`) is nonzero, then
`outTridiag a b c K - E • 1` and `E • 1 - outTridiag a b c K` are invertible,
`(outTridiag a b c K - E • 1)⁻¹ = uflLowerInv c g K * uflDiag g K * uflUpperInv b g K`,
and for `0 < K`, `(E • 1 - outTridiag a b c K)⁻¹ 0 0 = -cfResolvent a b c K E 1`. -/
theorem inv_outTridiag_sub_smul {F : Type*} [Field F] (a b c : ℕ → F) (K : ℕ) (E : F)
    (hg : ∀ k : Fin K, cfResolvent a b c K E ((k : ℕ) + 1) ≠ 0) :
    let g := cfResolvent a b c K E
    IsUnit (outTridiag a b c K - E • (1 : Matrix (Fin K) (Fin K) F)) ∧
      IsUnit (E • (1 : Matrix (Fin K) (Fin K) F) - outTridiag a b c K) ∧
      (outTridiag a b c K - E • (1 : Matrix (Fin K) (Fin K) F))⁻¹ =
        uflLowerInv c g K * uflDiag g K * uflUpperInv b g K ∧
      (∀ hK : 0 < K,
        (E • (1 : Matrix (Fin K) (Fin K) F) - outTridiag a b c K)⁻¹ ⟨0, hK⟩ ⟨0, hK⟩ =
          -g 1) := by
  intro g
  have hgK : g (K + 1) = 0 := cfResolvent_of_le a b c K E le_rfl
  have hfact : uflUpper b g K * uflDiagInv g K * uflLower c g K =
      outTridiag a b c K - E • (1 : Matrix (Fin K) (Fin K) F) := by
    refine (ufl_mul_eq_iff a b c E hgK hg).mpr fun k ↦ ?_
    have hk : (k : ℕ) + 1 ≤ K := k.isLt
    rw [show g ((k : ℕ) + 1) = cfResolvent a b c K E ((k : ℕ) + 1) from rfl,
      cfResolvent_eq a b c K E hk, inv_inv]
  have hdiag1 : uflDiagInv g K * uflDiag g K = 1 := by
    rw [uflDiagInv_def, uflDiag_def, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext k; exact inv_mul_cancel₀ (hg k)
  have hdiag2 : uflDiag g K * uflDiagInv g K = 1 := by
    rw [uflDiagInv_def, uflDiag_def, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext k; exact mul_inv_cancel₀ (hg k)
  have hLR : (outTridiag a b c K - E • (1 : Matrix (Fin K) (Fin K) F)) *
      (uflLowerInv c g K * uflDiag g K * uflUpperInv b g K) = 1 := by
    rw [← hfact]
    calc
      (uflUpper b g K * uflDiagInv g K * uflLower c g K) *
          (uflLowerInv c g K * uflDiag g K * uflUpperInv b g K)
        = uflUpper b g K * (uflDiagInv g K * (uflLower c g K * uflLowerInv c g K) *
            uflDiag g K) * uflUpperInv b g K := by simp only [Matrix.mul_assoc]
      _ = uflUpper b g K * (uflDiagInv g K * uflDiag g K) * uflUpperInv b g K := by
          rw [uflLower_mul_inv, Matrix.mul_one]
      _ = uflUpper b g K * uflUpperInv b g K := by rw [hdiag1, Matrix.mul_one]
      _ = 1 := uflUpper_mul_inv b g K
  have hRL : (uflLowerInv c g K * uflDiag g K * uflUpperInv b g K) *
      (outTridiag a b c K - E • (1 : Matrix (Fin K) (Fin K) F)) = 1 := by
    rw [← hfact]
    calc
      (uflLowerInv c g K * uflDiag g K * uflUpperInv b g K) *
          (uflUpper b g K * uflDiagInv g K * uflLower c g K)
        = uflLowerInv c g K * (uflDiag g K * (uflUpperInv b g K * uflUpper b g K) *
            uflDiagInv g K) * uflLower c g K := by simp only [Matrix.mul_assoc]
      _ = uflLowerInv c g K * (uflDiag g K * uflDiagInv g K) * uflLower c g K := by
          rw [uflUpperInv_mul, Matrix.mul_one]
      _ = uflLowerInv c g K * uflLower c g K := by rw [hdiag2, Matrix.mul_one]
      _ = 1 := uflLowerInv_mul c g K
  have hunit : IsUnit (outTridiag a b c K - E • (1 : Matrix (Fin K) (Fin K) F)) :=
    isUnit_iff_exists.mpr ⟨_, hLR, hRL⟩
  have hinv : (outTridiag a b c K - E • (1 : Matrix (Fin K) (Fin K) F))⁻¹ =
      uflLowerInv c g K * uflDiag g K * uflUpperInv b g K :=
    Matrix.inv_eq_right_inv hLR
  have hunit_neg : IsUnit (E • (1 : Matrix (Fin K) (Fin K) F) - outTridiag a b c K) := by
    rw [← neg_sub]
    exact hunit.neg
  refine ⟨hunit, hunit_neg, hinv, fun hK ↦ ?_⟩
  let z : Fin K := ⟨0, hK⟩
  have hinv_neg : (E • (1 : Matrix (Fin K) (Fin K) F) - outTridiag a b c K)⁻¹ =
      -(outTridiag a b c K - E • (1 : Matrix (Fin K) (Fin K) F))⁻¹ := by
    rw [← neg_sub (outTridiag a b c K) (E • (1 : Matrix (Fin K) (Fin K) F))]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hinv]
    exact hLR
  rw [hinv_neg, Matrix.neg_apply, hinv, Matrix.mul_apply, Finset.sum_eq_single z]
  · rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · simp [z, uflLowerInv_apply, uflDiag_def, uflUpperInv_apply]
    · intro r _ hrz
      have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hrz (Fin.ext h)
      have h0r : ¬((r : ℕ) ≤ 0) := by omega
      simp [z, uflLowerInv_apply, h0r]
    · intro hmem; exact absurd (Finset.mem_univ z) hmem
  · intro r _ hrz
    have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hrz (Fin.ext h)
    have h0r : ¬((r : ℕ) ≤ 0) := by omega
    simp [uflUpperInv_apply, h0r]
  · intro hmem; exact absurd (Finset.mem_univ z) hmem

end UFLFactorization

/-! ### 2. Doorway-tridiagonal ansatz and rescaling gauge invariance -/

section DoorwayTridiagonal

/-- Extended `(K + 1) × (K + 1)` tridiagonal matrix `Q^{(+)} H Q^{(+)}`,
indexed `0, ..., K` with diagonal `a`, superdiagonal `b`, and subdiagonal `c (k + 1)`. -/
def extTridiag {R : Type*} [Zero R] (a b c : ℕ → R) (K : ℕ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) R :=
  tridiagonalMatrix (fun k ↦ c (k + 1)) a b (K + 1)

/-- Definitional expansion of `extTridiag`. -/
theorem extTridiag_def {R : Type*} [Zero R] (a b c : ℕ → R) (K : ℕ) :
    extTridiag a b c K = tridiagonalMatrix (fun k ↦ c (k + 1)) a b (K + 1) := by rfl

/-- Canonical rescaled `(K + 1) × (K + 1)` matrix `\mathcal{S}^{(K)}`, with
diagonal `a`, superdiagonal `ρ`, and subdiagonal `1`. -/
def canonSubmatrix {R : Type*} [Zero R] [One R] (a ρ : ℕ → R) (K : ℕ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) R :=
  extTridiag a ρ (fun _ ↦ 1) K

/-- Definitional expansion of `canonSubmatrix`. -/
theorem canonSubmatrix_def {R : Type*} [Zero R] [One R] (a ρ : ℕ → R) (K : ℕ) :
    canonSubmatrix a ρ K = extTridiag a ρ (fun _ ↦ 1) K := by rfl

/-- Model-space block `P H P` on `Fin (M_minus + 1)` built from `A_minus` on `Fin M_minus`,
doorway couplings `h_col`, `h_row`, and doorway diagonal `a₀`. -/
def doorwayModelBlock {M_minus : ℕ} {R : Type*} (A_minus : Matrix (Fin M_minus) (Fin M_minus) R)
    (h_col h_row : Fin M_minus → R) (a₀ : R) :
    Matrix (Fin (M_minus + 1)) (Fin (M_minus + 1)) R :=
  of fun i j : Fin (M_minus + 1) ↦
    if hi : i.1 < M_minus then
      if hj : j.1 < M_minus then A_minus ⟨i.1, hi⟩ ⟨j.1, hj⟩ else h_col ⟨i.1, hi⟩
    else
      if hj : j.1 < M_minus then h_row ⟨j.1, hj⟩ else a₀

/-- Definitional expansion of `doorwayModelBlock`. -/
theorem doorwayModelBlock_def {M_minus : ℕ} {R : Type*}
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) R) (h_col h_row : Fin M_minus → R) (a₀ : R) :
    doorwayModelBlock A_minus h_col h_row a₀ =
      of fun i j : Fin (M_minus + 1) ↦
        if hi : i.1 < M_minus then
          if hj : j.1 < M_minus then A_minus ⟨i.1, hi⟩ ⟨j.1, hj⟩ else h_col ⟨i.1, hi⟩
        else
          if hj : j.1 < M_minus then h_row ⟨j.1, hj⟩ else a₀ := by rfl

/-- The `(Fin.last M_minus, Fin.last M_minus)` corner of `doorwayModelBlock` is `a₀`. -/
@[simp]
theorem doorwayModelBlock_last {M_minus : ℕ} {R : Type*}
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) R) (h_col h_row : Fin M_minus → R) (a₀ : R) :
    doorwayModelBlock A_minus h_col h_row a₀ (doorwayIdx M_minus) (doorwayIdx M_minus) = a₀ := by
  simp [doorwayModelBlock_def, doorwayIdx_def]

/-- Doorway-to-out coupling block `P H Q`: only `(doorwayIdx M_minus, 0)` is
possibly nonzero, with entry `b 0`. -/
def doorwayTridiagB {R : Type*} [Zero R] (b : ℕ → R) (M_minus K : ℕ) :
    Matrix (Fin (M_minus + 1)) (Fin K) R :=
  of fun i j ↦ if i = doorwayIdx M_minus ∧ j.1 = 0 then b 0 else 0

/-- Definitional expansion of `doorwayTridiagB`. -/
theorem doorwayTridiagB_def {R : Type*} [Zero R] (b : ℕ → R) (M_minus K : ℕ) :
    doorwayTridiagB b M_minus K =
      of fun i j ↦ if i = doorwayIdx M_minus ∧ j.1 = 0 then b 0 else 0 := by rfl

/-- Out-to-doorway coupling block `Q H P`: only `(0, doorwayIdx M_minus)` is
possibly nonzero, with entry `c 1`. -/
def doorwayTridiagC {R : Type*} [Zero R] (c : ℕ → R) (M_minus K : ℕ) :
    Matrix (Fin K) (Fin (M_minus + 1)) R :=
  of fun i j ↦ if i.1 = 0 ∧ j = doorwayIdx M_minus then c 1 else 0

/-- Definitional expansion of `doorwayTridiagC`. -/
theorem doorwayTridiagC_def {R : Type*} [Zero R] (c : ℕ → R) (M_minus K : ℕ) :
    doorwayTridiagC c M_minus K =
      of fun i j ↦ if i.1 = 0 ∧ j = doorwayIdx M_minus then c 1 else 0 := by rfl

/-- `(doorwayTridiagB, doorwayTridiagC)` satisfies `IsDoorwayCoupled`. -/
theorem isDoorwayCoupled_doorwayTridiag {R : Type*} [CommRing R] (b c : ℕ → R) (M_minus K : ℕ) :
    IsDoorwayCoupled (doorwayTridiagB b M_minus K) (doorwayTridiagC c M_minus K) := by
  rw [isDoorwayCoupled_iff]
  refine ⟨fun i hi k ↦ ?_, fun k j hj ↦ ?_⟩
  · simp [doorwayTridiagB_def, hi]
  · simp [doorwayTridiagC_def, hj]

/-- Full doorway-tridiagonal Hamiltonian on `Fin (M_minus + 1) ⊕ Fin K`. -/
def doorwayTridiagHam {M_minus : ℕ} {R : Type*} [Zero R]
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) R) (h_col h_row : Fin M_minus → R)
    (a b c : ℕ → R) (K : ℕ) :
    Matrix (Fin (M_minus + 1) ⊕ Fin K) (Fin (M_minus + 1) ⊕ Fin K) R :=
  fromBlocks (doorwayModelBlock A_minus h_col h_row (a 0)) (doorwayTridiagB b M_minus K)
    (doorwayTridiagC c M_minus K) (outTridiag a b c K)

/-- Definitional expansion of `doorwayTridiagHam`. -/
theorem doorwayTridiagHam_def {M_minus : ℕ} {R : Type*} [Zero R]
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) R) (h_col h_row : Fin M_minus → R)
    (a b c : ℕ → R) (K : ℕ) :
    doorwayTridiagHam A_minus h_col h_row a b c K =
      fromBlocks (doorwayModelBlock A_minus h_col h_row (a 0)) (doorwayTridiagB b M_minus K)
        (doorwayTridiagC c M_minus K) (outTridiag a b c K) := by rfl

/-- Canonical rescaled doorway-tridiagonal Hamiltonian with superdiagonal
`ρ_k = b_k c_{k+1}` and subdiagonal `1`. -/
def canonicalDoorwayHam {M_minus : ℕ} {R : Type*} [Zero R] [One R]
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) R) (h_col h_row : Fin M_minus → R)
    (a ρ : ℕ → R) (K : ℕ) :
    Matrix (Fin (M_minus + 1) ⊕ Fin K) (Fin (M_minus + 1) ⊕ Fin K) R :=
  doorwayTridiagHam A_minus h_col h_row a ρ (fun _ ↦ 1) K

/-- Definitional expansion of `canonicalDoorwayHam`. -/
theorem canonicalDoorwayHam_def {M_minus : ℕ} {R : Type*} [Zero R] [One R]
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) R) (h_col h_row : Fin M_minus → R)
    (a ρ : ℕ → R) (K : ℕ) :
    canonicalDoorwayHam A_minus h_col h_row a ρ K =
      doorwayTridiagHam A_minus h_col h_row a ρ (fun _ ↦ 1) K := by rfl

/-- Diagonal basis-rescaling matrix `diag(I, c₁, c₁ c₂, ..., c₁⋯c_K)` transforming
`doorwayTridiagHam` into `canonicalDoorwayHam`. -/
def gaugeDiag {R : Type*} [CommRing R] (c : ℕ → R) (M_minus K : ℕ) :
    Matrix (Fin (M_minus + 1) ⊕ Fin K) (Fin (M_minus + 1) ⊕ Fin K) R :=
  fromBlocks 1 0 0 (diagonal fun k : Fin K ↦ ∏ r ∈ Finset.range ((k : ℕ) + 1), c (r + 1))

/-- Definitional expansion of `gaugeDiag`. -/
theorem gaugeDiag_def {R : Type*} [CommRing R] (c : ℕ → R) (M_minus K : ℕ) :
    gaugeDiag c M_minus K =
      fromBlocks 1 0 0 (diagonal fun k : Fin K ↦ ∏ r ∈ Finset.range ((k : ℕ) + 1), c (r + 1)) := by
  rfl

/-- **Diagonal gauge similarity**: when `c (k + 1) ≠ 0` for all `k < K`, `gaugeDiag c M_minus K`
is invertible and conjugates `doorwayTridiagHam` into `canonicalDoorwayHam` with
`ρ k = b k * c (k + 1)` while fixing the model space. -/
theorem gaugeDiag_conj_doorwayTridiagHam {M_minus K : ℕ} {F : Type*} [Field F]
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) F) (h_col h_row : Fin M_minus → F)
    (a b c : ℕ → F) (hc : ∀ k : Fin K, c ((k : ℕ) + 1) ≠ 0) :
    let Λ := gaugeDiag c M_minus K
    IsUnit Λ ∧
      Λ⁻¹ * doorwayTridiagHam A_minus h_col h_row a b c K * Λ =
        canonicalDoorwayHam A_minus h_col h_row a (fun k ↦ b k * c (k + 1)) K := by
  intro Λ
  let d : Fin K → F := fun k ↦ ∏ r ∈ Finset.range ((k : ℕ) + 1), c (r + 1)
  have hd_ne : ∀ k : Fin K, d k ≠ 0 := fun k ↦
    Finset.prod_ne_zero_iff.mpr fun r hr ↦
      hc ⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) k.isLt⟩
  let Λinv : Matrix (Fin (M_minus + 1) ⊕ Fin K) (Fin (M_minus + 1) ⊕ Fin K) F :=
    fromBlocks 1 0 0 (diagonal fun k : Fin K ↦ (d k)⁻¹)
  have hLR : Λ * Λinv = 1 := by
    simp only [Λ, gaugeDiag_def, Λinv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, add_zero, zero_add, diagonal_mul_diagonal]
    rw [← fromBlocks_one]
    congr 1
    rw [← diagonal_one]
    congr 1; ext k; exact mul_inv_cancel₀ (hd_ne k)
  have hRL : Λinv * Λ = 1 := by
    simp only [Λ, gaugeDiag_def, Λinv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, add_zero, zero_add, diagonal_mul_diagonal]
    rw [← fromBlocks_one]
    congr 1
    rw [← diagonal_one]
    congr 1; ext k; exact inv_mul_cancel₀ (hd_ne k)
  have hunit : IsUnit Λ := isUnit_iff_exists.mpr ⟨Λinv, hLR, hRL⟩
  have hinv : Λ⁻¹ = Λinv := Matrix.inv_eq_right_inv hLR
  refine ⟨hunit, ?_⟩
  rw [hinv, canonicalDoorwayHam_def, doorwayTridiagHam_def, doorwayTridiagHam_def]
  simp only [Λ, Λinv, gaugeDiag_def, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  congr 1
  · ext i j
    rw [mul_diagonal, doorwayTridiagB_def, doorwayTridiagB_def, of_apply, of_apply]
    split_ifs with h
    · simp only [h.2, zero_add, Finset.prod_range_one]
    · simp
  · ext i j
    rw [diagonal_mul, doorwayTridiagC_def, doorwayTridiagC_def, of_apply, of_apply]
    split_ifs with h
    · have h0 : 0 < K := h.1 ▸ i.isLt
      simp only [d, h.1, zero_add, Finset.prod_range_one, inv_mul_cancel₀ (hc ⟨0, h0⟩)]
    · simp
  · ext i j
    rw [mul_diagonal, diagonal_mul, outTridiag_apply, outTridiag_apply]
    split_ifs with h1 h2 h3
    · have hij : i = j := Fin.ext h1
      subst hij
      change (d i)⁻¹ * a ((i : ℕ) + 1) * d i = a ((i : ℕ) + 1)
      field_simp [hd_ne i]
    · have hjval : (j : ℕ) = (i : ℕ) + 1 := h2.symm
      have hprod : d j = d i * c ((i : ℕ) + 1 + 1) := by
        simp only [d, hjval, Finset.prod_range_succ]
      change (d i)⁻¹ * b ((i : ℕ) + 1) * d j = b ((i : ℕ) + 1) * c ((i : ℕ) + 1 + 1)
      rw [hprod]
      field_simp [hd_ne i]
    · have hival : (i : ℕ) = (j : ℕ) + 1 := h3
      have hprod : d i = d j * c ((j : ℕ) + 2) := by
        simp only [d, hival, Finset.prod_range_succ, show (j : ℕ) + 1 + 1 = (j : ℕ) + 2 by omega]
      change (d i)⁻¹ * c ((j : ℕ) + 2) * d j = 1
      rw [hprod]
      field_simp [hd_ne j, hc ⟨(j : ℕ) + 1, by omega⟩]
    · simp

/-- Scalar continued-fraction formula for `\mathcal{G}(E)`:
`a 0 - E - b 0 * cfResolvent a b c K E 1 * c 1`. -/
def tridiagCornerG {F : Type*} [Field F] (a b c : ℕ → F) (K : ℕ) (E : F) : F :=
  a 0 - E - b 0 * cfResolvent a b c K E 1 * c 1

/-- Definitional expansion of `tridiagCornerG`. -/
theorem tridiagCornerG_def {F : Type*} [Field F] (a b c : ℕ → F) (K : ℕ) (E : F) :
    tridiagCornerG a b c K E = a 0 - E - b 0 * cfResolvent a b c K E 1 * c 1 := by rfl

/-- `tridiagCornerG a b c K E` equals `(cfResolvent a b c K E 0)⁻¹`. -/
theorem tridiagCornerG_eq_inv_cfResolvent_zero {F : Type*} [Field F]
    (a b c : ℕ → F) (K : ℕ) (E : F) :
    tridiagCornerG a b c K E = (cfResolvent a b c K E 0)⁻¹ := by
  rw [tridiagCornerG_def, cfResolvent_eq a b c K E (Nat.zero_le K), inv_inv]

/-- `cfResolvent` depends on `(b, c)` solely through the products `ρ k = b k * c (k + 1)`. -/
theorem cfResolvent_eq_canonical {F : Type*} [Field F] (a b c : ℕ → F) (K : ℕ) (E : F) (k : ℕ) :
    cfResolvent a b c K E k =
      cfResolvent a (fun r ↦ b r * c (r + 1)) (fun _ ↦ 1) K E k := by
  by_cases hk : k ≤ K + 1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    induction d generalizing k with
    | zero =>
      have heq : k = K + 1 := by omega
      subst heq
      rw [cfResolvent_of_le a b c K E le_rfl, cfResolvent_of_le a _ _ K E le_rfl]
    | succ d ih =>
      have hk_le : k ≤ K := by omega
      rw [cfResolvent_eq a b c K E hk_le, cfResolvent_eq a _ _ K E hk_le,
        ih (k + 1) (by omega) (by omega)]
      ring_nf
  · have hgt : K + 1 ≤ k := by omega
    rw [cfResolvent_of_le a b c K E hgt, cfResolvent_of_le a _ _ K E hgt]

/-- `tridiagCornerG` depends on `(b, c)` solely through `ρ k = b k * c (k + 1)`. -/
theorem tridiagCornerG_eq_canonical {F : Type*} [Field F] (a b c : ℕ → F) (K : ℕ) (E : F) :
    tridiagCornerG a b c K E =
      tridiagCornerG a (fun r ↦ b r * c (r + 1)) (fun _ ↦ 1) K E := by
  rw [tridiagCornerG_def, tridiagCornerG_def, cfResolvent_eq_canonical]
  ring

/-- **Realization of `doorwayCornerG` by the continued fraction**:
when all continued-fraction pivots `cfResolvent a b c K E (k + 1)` (`k : Fin K`) are nonzero,
the doorway corner element `doorwayCornerG` of `doorwayTridiagHam` equals `tridiagCornerG`. -/
theorem doorwayCornerG_eq_tridiagCornerG {M_minus K : ℕ} {F : Type*} [Field F]
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) F) (h_col h_row : Fin M_minus → F)
    (a b c : ℕ → F) (E : F) (hg : ∀ k : Fin K, cfResolvent a b c K E ((k : ℕ) + 1) ≠ 0) :
    doorwayCornerG (doorwayModelBlock A_minus h_col h_row (a 0))
        (doorwayTridiagB b M_minus K) (doorwayTridiagC c M_minus K) (outTridiag a b c K) E =
      tridiagCornerG a b c K E := by
  rw [doorwayCornerG_def, doorwayModelBlock_last, tridiagCornerG_def]
  have hsingle := doorwaySelfEnergy_of_single_channel (M_minus := M_minus) (K := K)
    (B := doorwayTridiagB b M_minus K) (C := doorwayTridiagC c M_minus K) (outTridiag a b c K) E
    (fun k hk ↦ by simp [doorwayTridiagB_def, hk])
    (fun k hk ↦ by simp [doorwayTridiagC_def, hk])
  rw [hsingle]
  cases K with
  | zero =>
    rw [cfResolvent_of_le a b c 0 E le_rfl]
    ring
  | succ K' =>
    dsimp only
    have hinv : (E • (1 : Matrix (Fin (K' + 1)) (Fin (K' + 1)) F) -
          outTridiag a b c (K' + 1))⁻¹ 0 0 = -cfResolvent a b c (K' + 1) E 1 :=
      (inv_outTridiag_sub_smul a b c (K' + 1) E hg).2.2.2 (Nat.succ_pos K')
    have hB0 : doorwayTridiagB b M_minus (K' + 1) (doorwayIdx M_minus) 0 = b 0 := by
      simp [doorwayTridiagB_def]
    have hC0 : doorwayTridiagC c M_minus (K' + 1) 0 (doorwayIdx M_minus) = c 1 := by
      simp [doorwayTridiagC_def]
    rw [hB0, hC0, hinv]
    ring

/-- **Effective-Hamiltonian gauge invariance**: when the continued-fraction pivots are nonzero,
`doorwayTridiagHam` and `canonicalDoorwayHam` produce the exact same Feshbach effective
Hamiltonian `blockFeshbachEff` (even if some `c_k = 0`). -/
theorem blockFeshbachEff_doorwayTridiagHam_eq_canonical {M_minus K : ℕ} {F : Type*} [Field F]
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) F) (h_col h_row : Fin M_minus → F)
    (a b c : ℕ → F) (E : F) (hg : ∀ k : Fin K, cfResolvent a b c K E ((k : ℕ) + 1) ≠ 0) :
    blockFeshbachEff (doorwayModelBlock A_minus h_col h_row (a 0))
        (doorwayTridiagB b M_minus K) (doorwayTridiagC c M_minus K) (outTridiag a b c K) E =
      blockFeshbachEff (doorwayModelBlock A_minus h_col h_row (a 0))
        (doorwayTridiagB (fun k ↦ b k * c (k + 1)) M_minus K)
        (doorwayTridiagC (fun _ ↦ 1) M_minus K)
        (outTridiag a (fun k ↦ b k * c (k + 1)) (fun _ ↦ 1) K) E := by
  have hg_can : ∀ k : Fin K,
      cfResolvent a (fun r ↦ b r * c (r + 1)) (fun _ ↦ 1) K E ((k : ℕ) + 1) ≠ 0 := by
    intro k
    rw [← cfResolvent_eq_canonical]
    exact hg k
  have h1 := doorwayCornerG_eq_tridiagCornerG A_minus h_col h_row a b c E hg
  have h2 := doorwayCornerG_eq_tridiagCornerG A_minus h_col h_row
    a (fun k ↦ b k * c (k + 1)) (fun _ ↦ 1) E hg_can
  have hsub : blockFeshbachEff (doorwayModelBlock A_minus h_col h_row (a 0))
        (doorwayTridiagB b M_minus K) (doorwayTridiagC c M_minus K) (outTridiag a b c K) E -
        E • (1 : Matrix (Fin (M_minus + 1)) (Fin (M_minus + 1)) F) =
      blockFeshbachEff (doorwayModelBlock A_minus h_col h_row (a 0))
        (doorwayTridiagB (fun k ↦ b k * c (k + 1)) M_minus K)
        (doorwayTridiagC (fun _ ↦ 1) M_minus K)
        (outTridiag a (fun k ↦ b k * c (k + 1)) (fun _ ↦ 1) K) E -
        E • (1 : Matrix (Fin (M_minus + 1)) (Fin (M_minus + 1)) F) := by
    ext i j
    rw [blockFeshbachEff_sub_smul_apply_of_doorway _ _ _
          (isDoorwayCoupled_doorwayTridiag b c M_minus K),
      blockFeshbachEff_sub_smul_apply_of_doorway _ _ _
          (isDoorwayCoupled_doorwayTridiag _ _ M_minus K)]
    split_ifs with hij
    · rw [h1, h2, tridiagCornerG_eq_canonical]
    · rfl
  exact sub_left_inj.mp hsub

end DoorwayTridiagonal

/-! ### 3. Trailing-determinant rational representation and algebraic system -/

section RationalRepresentation

/-- Trailing `(K + 1 - k) × (K + 1 - k)` tridiagonal determinant `D_k(E)` for `k ≤ K + 1`,
extended by `0` for `K + 1 < k` (so `D_{K+1} = 1` and `D_{K+2} = 0`). -/
def trailingDet {R : Type*} [CommRing R] (a ρ : ℕ → R) (K k : ℕ) (E : R) : R :=
  if k ≤ K + 1 then
    (tridiagonalMatrix (fun _ ↦ (1 : R)) (fun r ↦ a (k + r) - E) (fun r ↦ ρ (k + r))
      (K + 1 - k)).det
  else 0

/-- Definitional expansion of `trailingDet`. -/
theorem trailingDet_def {R : Type*} [CommRing R] (a ρ : ℕ → R) (K k : ℕ) (E : R) :
    trailingDet a ρ K k E =
      if k ≤ K + 1 then
        (tridiagonalMatrix (fun _ ↦ (1 : R)) (fun r ↦ a (k + r) - E) (fun r ↦ ρ (k + r))
          (K + 1 - k)).det
      else 0 := by rfl

/-- Boundary value `D_{K+1}(E) = 1`. -/
@[simp]
theorem trailingDet_succ_self {R : Type*} [CommRing R] (a ρ : ℕ → R) (K : ℕ) (E : R) :
    trailingDet a ρ K (K + 1) E = 1 := by
  simp [trailingDet_def]

/-- Boundary value `D_k(E) = 0` for `K + 2 ≤ k`. -/
@[simp]
theorem trailingDet_of_add_two_le {R : Type*} [CommRing R] (a ρ : ℕ → R) (K : ℕ) {k : ℕ}
    (hk : K + 2 ≤ k) (E : R) :
    trailingDet a ρ K k E = 0 := by
  rw [trailingDet_def, ite_eq_right (by omega)]

/-- Terminal step value `D_K(E) = a K - E`. -/
theorem trailingDet_self {R : Type*} [CommRing R] (a ρ : ℕ → R) (K : ℕ) (E : R) :
    trailingDet a ρ K K E = a K - E := by
  rw [trailingDet_def, ite_eq_left (Nat.le_succ K), show K + 1 - K = 1 by omega,
    det_tridiagonalMatrix_one]
  simp

private theorem trailingDet_eq_rev_det {R : Type*} [CommRing R] (a ρ : ℕ → R) (K k : ℕ) (E : R)
    (hk : k ≤ K + 1) :
    trailingDet a ρ K k E =
      (tridiagonalMatrix (fun r ↦ ρ (K - 1 - r)) (fun r ↦ a (K - r) - E)
        (fun _ ↦ (1 : R)) (K + 1 - k)).det := by
  rw [trailingDet_def, ite_eq_left hk, ← Matrix.det_submatrix_equiv_self Fin.revPerm]
  congr 1
  ext i j
  rw [submatrix_apply, Fin.revPerm_apply, Fin.revPerm_apply, tridiagonalMatrix_apply,
    tridiagonalMatrix_apply]
  have hi_val : (i.rev : ℕ) = K - k - i := by
    simp only [Fin.val_rev]; omega
  have hj_val : (j.rev : ℕ) = K - k - j := by
    simp only [Fin.val_rev]; omega
  by_cases h1 : (i : ℕ) = j
  · have h1' : (i.rev : ℕ) = j.rev := by omega
    have hidx : k + (i.rev : ℕ) = K - i := by omega
    rw [ite_eq_left h1', ite_eq_left h1, hidx]
  · by_cases h2 : (i : ℕ) + 1 = j
    · have h1' : (i.rev : ℕ) ≠ j.rev := by omega
      have h2' : (i.rev : ℕ) + 1 ≠ j.rev := by omega
      have h3' : (i.rev : ℕ) = (j.rev : ℕ) + 1 := by omega
      rw [ite_eq_right h1', ite_eq_right h2', ite_eq_left h3', ite_eq_right h1, ite_eq_left h2]
    · by_cases h3 : (i : ℕ) = (j : ℕ) + 1
      · have h1' : (i.rev : ℕ) ≠ j.rev := by omega
        have h2' : (i.rev : ℕ) + 1 = j.rev := by omega
        have hidx : k + (i.rev : ℕ) = K - 1 - j := by omega
        rw [ite_eq_right h1', ite_eq_left h2', ite_eq_right h1, ite_eq_right h2,
          ite_eq_left h3, hidx]
      · have h1' : (i.rev : ℕ) ≠ j.rev := by omega
        have h2' : (i.rev : ℕ) + 1 ≠ j.rev := by omega
        have h3' : (i.rev : ℕ) ≠ (j.rev : ℕ) + 1 := by omega
        rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h3', ite_eq_right h1,
          ite_eq_right h2, ite_eq_right h3]

/-- **Three-term recurrence for trailing determinants**:
`D_k(E) = (a k - E) * D_{k+1}(E) - ρ k * D_{k+2}(E)` for all `k ≤ K`. -/
theorem trailingDet_rec {R : Type*} [CommRing R] (a ρ : ℕ → R) (K : ℕ) {k : ℕ}
    (hk : k ≤ K) (E : R) :
    trailingDet a ρ K k E =
      (a k - E) * trailingDet a ρ K (k + 1) E - ρ k * trailingDet a ρ K (k + 2) E := by
  by_cases hkK : k = K
  · subst hkK
    rw [trailingDet_self, trailingDet_succ_self,
      trailingDet_of_add_two_le a ρ k (k := k + 2) le_rfl, mul_one, mul_zero, sub_zero]
  · have hlt : k + 1 ≤ K := by omega
    let m : ℕ := K - (k + 1)
    have hm0 : K + 1 - k = m + 2 := by omega
    have hm1 : K + 1 - (k + 1) = m + 1 := by omega
    have hm2 : K + 1 - (k + 2) = m := by omega
    rw [trailingDet_eq_rev_det a ρ K k E (by omega),
      trailingDet_eq_rev_det a ρ K (k + 1) E (by omega),
      trailingDet_eq_rev_det a ρ K (k + 2) E (by omega), hm0, hm1, hm2,
      det_tridiagonalMatrix_add_two]
    have ha : K - (m + 1) = k := by omega
    have hb : K - 1 - m = k := by omega
    rw [ha, hb, mul_one]

/-- Identification of `cfResolvent` with the ratio `D_{k+1}(E) / D_k(E)` of trailing
determinants whenever `D_1(E), ..., D_K(E)` are nonzero. -/
theorem cfResolvent_eq_div_trailingDet {F : Type*} [Field F] (a b c : ℕ → F) (K : ℕ) (E : F)
    (hD : ∀ k : ℕ, 1 ≤ k → k ≤ K → trailingDet a (fun r ↦ b r * c (r + 1)) K k E ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ K + 1) :
    cfResolvent a b c K E k =
      trailingDet a (fun r ↦ b r * c (r + 1)) K (k + 1) E /
        trailingDet a (fun r ↦ b r * c (r + 1)) K k E := by
  set ρ : ℕ → F := fun r ↦ b r * c (r + 1)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk2
  induction d generalizing k with
  | zero =>
    have heq : k = K + 1 := by omega
    subst heq
    rw [cfResolvent_of_le a b c K E le_rfl, trailingDet_of_add_two_le a ρ K (k := K + 2) (by omega),
      trailingDet_succ_self, zero_div]
  | succ d ih =>
    have hk_le : k ≤ K := by omega
    rw [cfResolvent_eq a b c K E hk_le, ih (by omega) (by omega) (by omega)]
    have hrec := trailingDet_rec a ρ K hk_le E
    by_cases hD1 : trailingDet a ρ K (k + 1) E = 0
    · exfalso
      by_cases hk1K : k + 1 ≤ K
      · exact hD (k + 1) (by omega) hk1K hD1
      · have heq : k = K := by omega
        subst heq
        rw [trailingDet_succ_self] at hD1
        exact one_ne_zero hD1
    · have heq : a k - E - b k * (trailingDet a ρ K (k + 2) E / trailingDet a ρ K (k + 1) E) *
          c (k + 1) = trailingDet a ρ K k E / trailingDet a ρ K (k + 1) E := by
        field_simp [hD1]
        rw [hrec]
        ring
      rw [heq, inv_div]

/-- **Polynomial-ratio form of `\mathcal{G}(E)`**:
when `D_1(E), ..., D_K(E)` are nonzero, `tridiagCornerG a b c K E = D_0(E) / D_1(E)`. -/
theorem tridiagCornerG_eq_div_trailingDet {F : Type*} [Field F] (a b c : ℕ → F) (K : ℕ) (E : F)
    (hD : ∀ k : ℕ, 1 ≤ k → k ≤ K → trailingDet a (fun r ↦ b r * c (r + 1)) K k E ≠ 0) :
    tridiagCornerG a b c K E =
      trailingDet a (fun r ↦ b r * c (r + 1)) K 0 E /
        trailingDet a (fun r ↦ b r * c (r + 1)) K 1 E := by
  set ρ : ℕ → F := fun r ↦ b r * c (r + 1)
  have h1 : cfResolvent a b c K E 1 = trailingDet a ρ K 2 E / trailingDet a ρ K 1 E :=
    cfResolvent_eq_div_trailingDet a b c K E hD le_rfl (by omega)
  have hD1 : trailingDet a ρ K 1 E ≠ 0 := by
    cases K with
    | zero => rw [trailingDet_succ_self]; exact one_ne_zero
    | succ K' => exact hD 1 le_rfl (Nat.succ_pos K')
  rw [tridiagCornerG_def, h1]
  have hrec := trailingDet_rec a ρ K (Nat.zero_le K) E
  field_simp [hD1]
  rw [hrec]
  ring

/-- Cleared polynomial equation equivalent to `\mathcal{G}(E) = G`:
under `D_1(E), ..., D_K(E) ≠ 0`, `tridiagCornerG a b c K E = G` if and only if
`D_0(E) - G * D_1(E) = 0`. -/
theorem tridiagCornerG_eq_iff_trailingDet {F : Type*} [Field F] (a b c : ℕ → F) (K : ℕ)
    (E G : F)
    (hD : ∀ k : ℕ, 1 ≤ k → k ≤ K → trailingDet a (fun r ↦ b r * c (r + 1)) K k E ≠ 0) :
    tridiagCornerG a b c K E = G ↔
      trailingDet a (fun r ↦ b r * c (r + 1)) K 0 E -
        G * trailingDet a (fun r ↦ b r * c (r + 1)) K 1 E = 0 := by
  have hD1 : trailingDet a (fun r ↦ b r * c (r + 1)) K 1 E ≠ 0 := by
    cases K with
    | zero => rw [trailingDet_succ_self]; exact one_ne_zero
    | succ K' => exact hD 1 le_rfl (Nat.succ_pos K')
  rw [tridiagCornerG_eq_div_trailingDet a b c K E hD, div_eq_iff hD1, sub_eq_zero]

/-- Trailing characteristic polynomial `D_k` in `Polynomial R`. -/
noncomputable def trailingCharPoly {R : Type*} [CommRing R] (a ρ : ℕ → R) (K k : ℕ) :
    Polynomial R :=
  trailingDet (fun r ↦ Polynomial.C (a r)) (fun r ↦ Polynomial.C (ρ r)) K k Polynomial.X

/-- Definitional expansion of `trailingCharPoly`. -/
theorem trailingCharPoly_def {R : Type*} [CommRing R] (a ρ : ℕ → R) (K k : ℕ) :
    trailingCharPoly a ρ K k =
      trailingDet (fun r ↦ Polynomial.C (a r)) (fun r ↦ Polynomial.C (ρ r)) K k Polynomial.X := by
  rfl

/-- Evaluating `trailingCharPoly a ρ K k` at `E` yields `trailingDet a ρ K k E`. -/
theorem eval_trailingCharPoly {R : Type*} [CommRing R] (a ρ : ℕ → R) (K k : ℕ) (E : R) :
    (trailingCharPoly a ρ K k).eval E = trailingDet a ρ K k E := by
  rw [trailingCharPoly_def, trailingDet_def, trailingDet_def]
  split_ifs with h
  · rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, tridiagonalMatrix_apply,
      tridiagonalMatrix_apply]
    split_ifs <;> simp [Polynomial.coe_evalRingHom]
  · simp

/-- Leading term and degree of `trailingCharPoly a ρ K k` (`k ≤ K + 1`):
`natDegree = K + 1 - k` and `leadingCoeff = (-1) ^ (K + 1 - k)` (so `D_0` has degree `K + 1`
and `D_1` has degree `K`). -/
theorem natDegree_trailingCharPoly {R : Type*} [CommRing R] [Nontrivial R]
    (a ρ : ℕ → R) (K : ℕ) {k : ℕ} (hk : k ≤ K + 1) :
    (trailingCharPoly a ρ K k).natDegree = K + 1 - k ∧
      (trailingCharPoly a ρ K k).leadingCoeff = (-1 : R) ^ (K + 1 - k) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    rcases d with _ | _ | d'
    · have heq : k = K + 1 := by omega
      rw [heq, trailingCharPoly_def, trailingDet_succ_self, Nat.sub_self]
      simp
    · have heq : k = K := by omega
      rw [heq, trailingCharPoly_def, trailingDet_self, show K + 1 - K = 1 by omega]
      have hp : Polynomial.C (a K) - Polynomial.X = -(Polynomial.X - Polynomial.C (a K)) := by ring
      rw [hp, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C, Polynomial.leadingCoeff_neg,
        (Polynomial.monic_X_sub_C (a K)).leadingCoeff, pow_one]
      exact ⟨rfl, rfl⟩
    · have hk_le : k ≤ K := by omega
      have hrec := trailingDet_rec (fun r ↦ Polynomial.C (a r)) (fun r ↦ Polynomial.C (ρ r))
        K hk_le Polynomial.X
      change trailingCharPoly a ρ K k =
          (Polynomial.C (a k) - Polynomial.X) * trailingCharPoly a ρ K (k + 1) -
            Polynomial.C (ρ k) * trailingCharPoly a ρ K (k + 2) at hrec
      have ih1 := ih (d' + 1) (by omega) (k := k + 1) (by omega) (by omega)
      have ih2 := ih d' (by omega) (k := k + 2) (by omega) (by omega)
      have hm1 : K + 1 - (k + 1) = d' + 1 := by omega
      have hm2 : K + 1 - (k + 2) = d' := by omega
      have hm0 : K + 1 - k = d' + 2 := by omega
      rw [hm1] at ih1
      rw [hm2] at ih2
      have hlin : Polynomial.C (a k) - Polynomial.X = -(Polynomial.X - Polynomial.C (a k)) := by
        ring
      have hlin_deg : (Polynomial.C (a k) - Polynomial.X).natDegree = 1 := by
        rw [hlin, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
      have hlin_lc : (Polynomial.C (a k) - Polynomial.X).leadingCoeff = -1 := by
        rw [hlin, Polynomial.leadingCoeff_neg, (Polynomial.monic_X_sub_C (a k)).leadingCoeff]
      have hprod_ne : ((-1 : R) * (-1 : R) ^ (d' + 1)) ≠ 0 := by
        rw [← pow_succ']
        exact (isUnit_one.neg.pow (d' + 2)).ne_zero
      have hprod_lc : ((Polynomial.C (a k) - Polynomial.X) *
          trailingCharPoly a ρ K (k + 1)).leadingCoeff = (-1 : R) ^ (d' + 2) := by
        rw [Polynomial.leadingCoeff_mul' (by rw [hlin_lc, ih1.2]; exact hprod_ne),
          hlin_lc, ih1.2, ← pow_succ']
      have hprod_deg : ((Polynomial.C (a k) - Polynomial.X) *
          trailingCharPoly a ρ K (k + 1)).natDegree = d' + 2 := by
        rw [Polynomial.natDegree_mul' (by rw [hlin_lc, ih1.2]; exact hprod_ne),
          hlin_deg, ih1.1]
        omega
      have hrem_deg : (Polynomial.C (ρ k) * trailingCharPoly a ρ K (k + 2)).natDegree <
          d' + 2 := by
        have hle := Polynomial.natDegree_C_mul_le (ρ k) (trailingCharPoly a ρ K (k + 2))
        rw [ih2.1] at hle
        omega
      have hprod_poly_ne :
          (Polynomial.C (a k) - Polynomial.X) * trailingCharPoly a ρ K (k + 1) ≠ 0 := by
        intro h0
        have hlc0 : ((Polynomial.C (a k) - Polynomial.X) *
            trailingCharPoly a ρ K (k + 1)).leadingCoeff = 0 := by simp [h0]
        rw [hprod_lc] at hlc0
        exact (isUnit_one.neg.pow (d' + 2)).ne_zero hlc0
      have hdeg_lt : (Polynomial.C (ρ k) * trailingCharPoly a ρ K (k + 2)).degree <
          ((Polynomial.C (a k) - Polynomial.X) * trailingCharPoly a ρ K (k + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree hprod_poly_ne, hprod_deg]
        exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hrem_deg)
      rw [hrec, hm0]
      refine ⟨?_, ?_⟩
      · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (hprod_deg ▸ hrem_deg), hprod_deg]
      · rw [Polynomial.leadingCoeff_sub_of_degree_lt hdeg_lt, hprod_lc]

end RationalRepresentation

end Papers.arxiv_2506_22854
