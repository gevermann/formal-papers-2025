module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Ma, Qifu Tyler Sun, Shaoteng Liu,
   and Liyang Zhou, "Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller
   Sub-packetization", arXiv:2511.09251 (v1, 2025), https://arxiv.org/abs/2511.09251.
   Original paper copyright (c) 2025 Lan Ma, Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_09251.Preliminaries
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Generic Construction 2: Binary MDS Array Codes with Optimal Repair Bandwidth

This module formalizes **Generic Construction 2** of Lan Ma,
Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou, *"Generic Construction of Optimal-Access Binary MDS
Array Codes with Smaller Sub-packetization"* (`arXiv:2511.09251v1`), constructing a
$(k + r, k, m s^{(k+r)/(s+1)})$ array code $\mathcal{C}_2$ for even $r > 2$, $s = r / 2$, and
$(s + 1) \mid (k + r)$ from a $(K + r, K, m)$ base array code $\mathbf{A}$ and $m \times m$
coefficient matrices $\mathbf{\Psi}_1, \mathbf{\Psi}_2, \mathbf{\Psi}_3, \mathbf{\Psi}_4$.

## Main declarations

- `code2GroupCount`, `code2GroupCount_def`, `code2GroupCount_mul`, `two_le_code2GroupCount`,
  `two_mul_s_mul_group_le`: group count $g = (k + r) / (s + 1)$ and base-code column bound
  $2 s g \le K + r$.
- `code2GridLen`, `code2GridLen_def`, `code2GridLen_pos`, `code2Subpacket`,
  `code2Subpacket_def`.
- `kroneckerMatrix`, `kroneckerMatrix_def`, `kroneckerMatrix_apply`, `blockDiagMatrix`,
  `blockDiagMatrix_def`: Kronecker product and block-diagonal constructors for
  `\eqref{eqn:G-cons-optrepair-1}` via Mathlib's `Matrix.kronecker` (`⊗ₖ`) and
  `Matrix.blockDiagonal`.
- `code2BlockEntry`, `code2BlockEntry_def`, `code2BlockEntry_diag_lt`,
  `code2BlockEntry_diag_eq`, `code2BlockEntry_diag_gt`, `code2BlockEntry_replace`,
  `code2BlockEntry_replace_lt`, `code2BlockEntry_replace_gt`, `code2BlockEntry_last_diag`,
  `code2BlockEntry_last_offDiag`, `code2ParityBlock_last_eq_kronecker`.
- `code2ParityBlock`, `code2ParityBlock_def`, `code2ParityCheck`, `code2ParityCheck_def`,
  `code2`, `code2_def`, `mem_code2_iff`, `code2_blockRow_sum_eq_zero`.

## Source correspondence

- Compiled TeX source:
  - Section IV-A (`\label{cons:G-cons-optrepair}`, `\eqref{eqn: G-cons-optrepair}`,
    `\eqref{eqn:G-cons-optrepair-1}`, lines 668–706): `code2GroupCount`, `code2GridLen`,
    `code2Subpacket`, `code2BlockEntry`, `code2ParityBlock_last_eq_kronecker`, `code2`.
  - Appendix E (`\eqref{eqn:opt-repair-Hc=0-1}`, lines 1234–1255): `code2_blockRow_sum_eq_zero`.

## Formalization Notes

None in the construction itself; see `Construction2Repair.lean` and `README.md#formalization-notes`
for the
index exponent typo (`s^{v-1}` vs `s^v`) and omitted terms in `\eqref{eqn:opt-repair-Hc=0-2}`.
-/

public section

open scoped Matrix BigOperators Kronecker

namespace Papers.arxiv_2511_09251

section KroneckerHelpers

/-- Kronecker product `A ⊗ B` reindexed to `Fin (p * q)` via Mathlib's `Matrix.kronecker`
(`⊗ₖ`) and `finProdFinEquiv`. -/
def kroneckerMatrix {F : Type*} [Mul F] {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) F) (B : Matrix (Fin q) (Fin q) F) :
    Matrix (Fin (p * q)) (Fin (p * q)) F :=
  (A ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv

/-- Defining formula for `kroneckerMatrix`. -/
theorem kroneckerMatrix_def {F : Type*} [Mul F] {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) F) (B : Matrix (Fin q) (Fin q) F) :
    kroneckerMatrix A B = (A ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv := by
  rfl

/-- Entrywise evaluation of `kroneckerMatrix A B` at `finProdFinEquiv (i₁, j₁)` and
`finProdFinEquiv (i₂, j₂)`. -/
@[simp, grind =]
theorem kroneckerMatrix_apply {F : Type*} [Mul F] {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) F) (B : Matrix (Fin q) (Fin q) F)
    (i₁ i₂ : Fin p) (j₁ j₂ : Fin q) :
    kroneckerMatrix A B (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂)) =
      A i₁ i₂ * B j₁ j₂ := by
  rw [kroneckerMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply, Matrix.kronecker_apply]

/-- Block-diagonal matrix `diag(D 0, ..., D (s - 1))` over `Fin (s * t)` constructed from
Mathlib's `Matrix.blockDiagonal`. -/
def blockDiagMatrix {F : Type*} [Zero F] {s t : ℕ}
    (D : Fin s → Matrix (Fin t) (Fin t) F) :
    Matrix (Fin (s * t)) (Fin (s * t)) F :=
  let e : Fin t × Fin s ≃ Fin (s * t) :=
    (Equiv.prodComm (Fin t) (Fin s)).trans finProdFinEquiv
  (Matrix.blockDiagonal D).reindex e e

/-- Defining formula for `blockDiagMatrix`. -/
theorem blockDiagMatrix_def {F : Type*} [Zero F] {s t : ℕ}
    (D : Fin s → Matrix (Fin t) (Fin t) F) :
    blockDiagMatrix D =
      (Matrix.blockDiagonal D).reindex
        ((Equiv.prodComm (Fin t) (Fin s)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin t) (Fin s)).trans finProdFinEquiv) := by
  rfl

/-- Entrywise evaluation of `blockDiagMatrix D`. -/
@[simp, grind =]
theorem blockDiagMatrix_apply {F : Type*} [Zero F] {s t : ℕ}
    (D : Fin s → Matrix (Fin t) (Fin t) F) (w₁ w₂ : Fin s) (u₁ u₂ : Fin t) :
    blockDiagMatrix D (finProdFinEquiv (w₁, u₁)) (finProdFinEquiv (w₂, u₂)) =
      if w₁ = w₂ then D w₁ u₁ u₂ else 0 := by
  let e : Fin t × Fin s ≃ Fin (s * t) :=
    (Equiv.prodComm (Fin t) (Fin s)).trans finProdFinEquiv
  have he1 : e (u₁, w₁) = finProdFinEquiv (w₁, u₁) := rfl
  have he2 : e (u₂, w₂) = finProdFinEquiv (w₂, u₂) := rfl
  rw [blockDiagMatrix_def, ← he1, ← he2, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal_apply]

end KroneckerHelpers

section Code2Def

/-- Number of node groups `g = (k + r) / (s + 1)` in Generic Construction 2. -/
@[expose] def code2GroupCount (k r s : ℕ) : ℕ :=
  (k + r) / (s + 1)

/-- Defining formula for `code2GroupCount`. -/
theorem code2GroupCount_def (k r s : ℕ) :
    code2GroupCount k r s = (k + r) / (s + 1) := rfl

/-- When `(s + 1) ∣ k + r`, `code2GroupCount k r s * (s + 1) = k + r`. -/
theorem code2GroupCount_mul {k r s : ℕ} (hdvd : (s + 1) ∣ k + r) :
    code2GroupCount k r s * (s + 1) = k + r :=
  Nat.div_mul_cancel hdvd

/-- Every node index `j < k + r` has group index `j / (s + 1) < code2GroupCount k r s`
whenever `(s + 1) ∣ k + r`. -/
theorem div_lt_code2GroupCount {k r s j : ℕ} (hdvd : (s + 1) ∣ k + r) (hj : j < k + r) :
    j / (s + 1) < code2GroupCount k r s := by
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos s), code2GroupCount_mul hdvd]
  exact hj

/-- When `2 ≤ s`, `r = 2 * s`, `1 ≤ k`, and `(s + 1) ∣ k + r`, we have
`2 ≤ code2GroupCount k r s`. -/
theorem two_le_code2GroupCount {k r s : ℕ} (hs : 2 ≤ s) (hr : r = 2 * s)
    (hk : 1 ≤ k) (hdvd : (s + 1) ∣ k + r) :
    2 ≤ code2GroupCount k r s := by
  have hmul := code2GroupCount_mul hdvd
  nlinarith

/-- Under Generic Construction 2's parameter constraint `k ≤ (s + 1) * (K + r) / r - r` with
`r = 2 * s` (`0 < s`), `1 ≤ k`, and `(s + 1) ∣ k + r`, all `2 * s * g` base-code column indices lie
strictly below `K + r`. -/
theorem two_mul_s_mul_group_le {K k r s : ℕ} (hs : 0 < s) (hr : r = 2 * s)
    (hk : 1 ≤ k) (hdvd : (s + 1) ∣ k + r) (hkK : k ≤ (s + 1) * (K + r) / r - r) :
    2 * s * code2GroupCount k r s ≤ K + r := by
  have hr_pos : 0 < r := by omega
  have hkr_le : k + r ≤ (s + 1) * (K + r) / r := by omega
  rw [Nat.le_div_iff_mul_le hr_pos, ← code2GroupCount_mul hdvd] at hkr_le
  subst hr
  have hrew : code2GroupCount k (2 * s) s * (s + 1) * (2 * s) =
      (s + 1) * (2 * s * code2GroupCount k (2 * s) s) := by
    ring
  rw [hrew] at hkr_le
  exact Nat.le_of_mul_le_mul_left hkr_le (Nat.succ_pos s)

/-- Number of `m`-symbol data chunks per node in Generic Construction 2:
`l' = s ^ ((k + r) / (s + 1))`. -/
@[expose] def code2GridLen (k r s : ℕ) : ℕ :=
  s ^ code2GroupCount k r s

/-- Defining formula for `code2GridLen`. -/
theorem code2GridLen_def (k r s : ℕ) :
    code2GridLen k r s = s ^ code2GroupCount k r s := rfl

/-- When `1 ≤ s`, `code2GridLen k r s` is strictly positive. -/
theorem code2GridLen_pos (k r : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    0 < code2GridLen k r s :=
  pow_pos hs _

/-- Sub-packetization `l = m * s ^ ((k + r) / (s + 1))` of Generic Construction 2. -/
@[expose] def code2Subpacket (k r s m : ℕ) : ℕ :=
  m * code2GridLen k r s

/-- Defining formula for `code2Subpacket`. -/
theorem code2Subpacket_def (k r s m : ℕ) :
    code2Subpacket k r s m = m * code2GridLen k r s := rfl

/-- Base-code column bound `2 * (j / (s + 1)) * s + w < K + r` for `w < s`. -/
theorem code2_colIdx_lt_of_lt {K k r s j w : ℕ}
    (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (hj : j < k + r) (hw : w < s) :
    2 * (j / (s + 1)) * s + w < K + r := by
  have hv : j / (s + 1) < code2GroupCount k r s := div_lt_code2GroupCount hdvd hj
  have h1 : (j / (s + 1) + 1) * (2 * s) ≤ code2GroupCount k r s * (2 * s) :=
    Nat.mul_le_mul_right (2 * s) hv
  have h2 : code2GroupCount k r s * (2 * s) = 2 * s * code2GroupCount k r s := by ring
  have h3 : (j / (s + 1) + 1) * (2 * s) = 2 * (j / (s + 1)) * s + 2 * s := by ring
  omega

/-- Base-code column bound `2 * (j / (s + 1)) * s + s + w < K + r` for `w < s`. -/
theorem code2_last_colIdx_lt_of_lt {K k r s j w : ℕ}
    (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (hj : j < k + r) (hw : w < s) :
    2 * (j / (s + 1)) * s + s + w < K + r := by
  have hv : j / (s + 1) < code2GroupCount k r s := div_lt_code2GroupCount hdvd hj
  have h1 : (j / (s + 1) + 1) * (2 * s) ≤ code2GroupCount k r s * (2 * s) :=
    Nat.mul_le_mul_right (2 * s) hv
  have h2 : code2GroupCount k r s * (2 * s) = 2 * s * code2GroupCount k r s := by ring
  have h3 : (j / (s + 1) + 1) * (2 * s) = 2 * (j / (s + 1)) * s + 2 * s := by ring
  omega

/-- Index identity for diagonal entries in the first `s` nodes of each group in `code2`. -/
theorem code2_diag_colIdx_eq (s j : ℕ) :
    2 * j - 2 * (j / (s + 1)) - j % (s + 1) = 2 * (j / (s + 1)) * s + j % (s + 1) := by
  have hdiv : (s + 1) * (j / (s + 1)) + j % (s + 1) = j := Nat.div_add_mod j (s + 1)
  have hmul : (s + 1) * (j / (s + 1)) = (j / (s + 1)) * s + j / (s + 1) := by ring
  rw [mul_assoc 2 (j / (s + 1)) s]
  omega

/-- Index identity for off-diagonal entries in the first `s` nodes of each group in `code2`. -/
theorem code2_offDiag_colIdx_eq (s j w : ℕ) :
    2 * (j - j % (s + 1) - j / (s + 1)) + w = 2 * (j / (s + 1)) * s + w := by
  have hdiv : (s + 1) * (j / (s + 1)) + j % (s + 1) = j := Nat.div_add_mod j (s + 1)
  have hmul : (s + 1) * (j / (s + 1)) = (j / (s + 1)) * s + j / (s + 1) := by ring
  rw [mul_assoc 2 (j / (s + 1)) s]
  omega

/-- Index identity for diagonal entries in the `(s + 1)`-st node of each group in `code2`. -/
theorem code2_last_colIdx_eq {s j w : ℕ} (hu : j % (s + 1) = s) :
    2 * (j - j / (s + 1)) - s + w = 2 * (j / (s + 1)) * s + s + w := by
  have hdiv : (s + 1) * (j / (s + 1)) + s = j := by
    simpa [hu] using Nat.div_add_mod j (s + 1)
  have hmul : (s + 1) * (j / (s + 1)) = (j / (s + 1)) * s + j / (s + 1) := by ring
  rw [mul_assoc 2 (j / (s + 1)) s]
  omega

/-- The `(a, b)`-th `m × m` block entry `H_{i, j}(a, b)` in Generic Construction 2, where
`j = v * (s + 1) + u` with `v = j / (s + 1)` and `u = j % (s + 1)`. -/
def code2BlockEntry {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a b : Fin (code2GridLen k r s)) :
    Matrix (Fin m) (Fin m) F :=
  let v : ℕ := j.1 / (s + 1)
  let u : ℕ := j.1 % (s + 1)
  let av : ℕ := sDigit s a.1 v
  if u < s then
    if b = a then
      let colIdx : ℕ := 2 * j.1 - 2 * v - u
      if hcol : colIdx < K + r then
        if av < u then A i ⟨colIdx, hcol⟩ * Ψ₁
        else if av = u then A i ⟨colIdx, hcol⟩
        else A i ⟨colIdx, hcol⟩ * Ψ₂
      else 0
    else if av = u then
      if hs : 1 ≤ s then
        if hv : v < code2GroupCount k r s then
          let w : ℕ := sDigit s b.1 v
          let vFin : Fin (code2GroupCount k r s) := ⟨v, hv⟩
          let wFin : Fin s := ⟨w, sDigit_lt hs⟩
          let bRep : Fin (code2GridLen k r s) := finReplaceDigit a vFin wFin
          if b = bRep then
            let colIdx : ℕ := 2 * (j.1 - u - v) + w
            if hcol : colIdx < K + r then
              if w < u then A i ⟨colIdx, hcol⟩ * Ψ₃
              else A i ⟨colIdx, hcol⟩ * Ψ₄
            else 0
          else 0
        else 0
      else 0
    else 0
  else
    if b = a then
      let colIdx : ℕ := 2 * (j.1 - v) - s + av
      if hcol : colIdx < K + r then A i ⟨colIdx, hcol⟩ else 0
    else 0

/-- Defining equation for `code2BlockEntry`. -/
theorem code2BlockEntry_def {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a b : Fin (code2GridLen k r s)) :
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b =
      let v : ℕ := j.1 / (s + 1)
      let u : ℕ := j.1 % (s + 1)
      let av : ℕ := sDigit s a.1 v
      if u < s then
        if b = a then
          let colIdx : ℕ := 2 * j.1 - 2 * v - u
          if hcol : colIdx < K + r then
            if av < u then A i ⟨colIdx, hcol⟩ * Ψ₁
            else if av = u then A i ⟨colIdx, hcol⟩
            else A i ⟨colIdx, hcol⟩ * Ψ₂
          else 0
        else if av = u then
          if hs : 1 ≤ s then
            if hv : v < code2GroupCount k r s then
              let w : ℕ := sDigit s b.1 v
              let vFin : Fin (code2GroupCount k r s) := ⟨v, hv⟩
              let wFin : Fin s := ⟨w, sDigit_lt hs⟩
              let bRep : Fin (code2GridLen k r s) := finReplaceDigit a vFin wFin
              if b = bRep then
                let colIdx : ℕ := 2 * (j.1 - u - v) + w
                if hcol : colIdx < K + r then
                  if w < u then A i ⟨colIdx, hcol⟩ * Ψ₃
                  else A i ⟨colIdx, hcol⟩ * Ψ₄
                else 0
              else 0
            else 0
          else 0
        else 0
      else
        if b = a then
          let colIdx : ℕ := 2 * (j.1 - v) - s + av
          if hcol : colIdx < K + r then A i ⟨colIdx, hcol⟩ else 0
        else 0 := by
  rfl

/-- Diagonal entry of `code2BlockEntry` when `u < s` and `a_v < u`. -/
theorem code2BlockEntry_diag_lt {F : Type*} [Field F] {K k r s m : ℕ}
    (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (hu : j.1 % (s + 1) < s)
    (a : Fin (code2GridLen k r s))
    (ha : sDigit s a.1 (j.1 / (s + 1)) < j.1 % (s + 1)) :
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a a =
      A i ⟨2 * (j.1 / (s + 1)) * s + j.1 % (s + 1),
        code2_colIdx_lt_of_lt hdvd hbound j.2 hu⟩ * Ψ₁ := by
  have hcol : 2 * j.1 - 2 * (j.1 / (s + 1)) - j.1 % (s + 1) < K + r :=
    (code2_diag_colIdx_eq s j.1) ▸ code2_colIdx_lt_of_lt hdvd hbound j.2 hu
  rw [code2BlockEntry_def]
  dsimp only
  rw [ite_eq_left hu, ite_eq_left rfl, dite_eq_left hcol, ite_eq_left ha]
  congr 2
  exact Fin.ext (code2_diag_colIdx_eq s j.1)

/-- Diagonal entry of `code2BlockEntry` when `u < s` and `a_v = u`. -/
theorem code2BlockEntry_diag_eq {F : Type*} [Field F] {K k r s m : ℕ}
    (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (hu : j.1 % (s + 1) < s)
    (a : Fin (code2GridLen k r s))
    (ha : sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1)) :
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a a =
      A i ⟨2 * (j.1 / (s + 1)) * s + j.1 % (s + 1),
        code2_colIdx_lt_of_lt hdvd hbound j.2 hu⟩ := by
  have hcol : 2 * j.1 - 2 * (j.1 / (s + 1)) - j.1 % (s + 1) < K + r :=
    (code2_diag_colIdx_eq s j.1) ▸ code2_colIdx_lt_of_lt hdvd hbound j.2 hu
  have hnot : ¬ sDigit s a.1 (j.1 / (s + 1)) < j.1 % (s + 1) := by omega
  rw [code2BlockEntry_def]
  dsimp only
  rw [ite_eq_left hu, ite_eq_left rfl, dite_eq_left hcol, ite_eq_right hnot, ite_eq_left ha]
  congr 1
  exact Fin.ext (code2_diag_colIdx_eq s j.1)

/-- Diagonal entry of `code2BlockEntry` when `u < s` and `u < a_v`. -/
theorem code2BlockEntry_diag_gt {F : Type*} [Field F] {K k r s m : ℕ}
    (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (hu : j.1 % (s + 1) < s)
    (a : Fin (code2GridLen k r s))
    (ha : j.1 % (s + 1) < sDigit s a.1 (j.1 / (s + 1))) :
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a a =
      A i ⟨2 * (j.1 / (s + 1)) * s + j.1 % (s + 1),
        code2_colIdx_lt_of_lt hdvd hbound j.2 hu⟩ * Ψ₂ := by
  have hcol : 2 * j.1 - 2 * (j.1 / (s + 1)) - j.1 % (s + 1) < K + r :=
    (code2_diag_colIdx_eq s j.1) ▸ code2_colIdx_lt_of_lt hdvd hbound j.2 hu
  have hnot : ¬ sDigit s a.1 (j.1 / (s + 1)) < j.1 % (s + 1) := by omega
  have hne : sDigit s a.1 (j.1 / (s + 1)) ≠ j.1 % (s + 1) := by omega
  rw [code2BlockEntry_def]
  dsimp only
  rw [ite_eq_left hu, ite_eq_left rfl, dite_eq_left hcol, ite_eq_right hnot, ite_eq_right hne]
  congr 2
  exact Fin.ext (code2_diag_colIdx_eq s j.1)

private lemma code2BlockEntry_replace_ne {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (hu : j.1 % (s + 1) < s)
    (a : Fin (code2GridLen k r s)) (ha : sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1))
    {w : Fin s} (hwu : w.1 ≠ j.1 % (s + 1)) :
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a
        (finReplaceDigit a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w) =
      if w.1 < j.1 % (s + 1) then
        A i ⟨2 * (j.1 / (s + 1)) * s + w.1,
          code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ * Ψ₃
      else
        A i ⟨2 * (j.1 / (s + 1)) * s + w.1,
          code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ * Ψ₄ := by
  set vFin : Fin (code2GroupCount k r s) := ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩
  set b : Fin (code2GridLen k r s) := finReplaceDigit a vFin w
  have hbw : sDigit s b.1 (j.1 / (s + 1)) = w.1 := sDigit_finReplaceDigit_self a vFin w
  have hne : b ≠ a := by
    intro hba
    have hd := congrArg (fun x : Fin (code2GridLen k r s) ↦ sDigit s x.1 (j.1 / (s + 1))) hba
    rw [hbw, ha] at hd
    exact hwu hd
  have hv : j.1 / (s + 1) < code2GroupCount k r s := div_lt_code2GroupCount hdvd j.2
  have hb_eq :
      b = finReplaceDigit a ⟨j.1 / (s + 1), hv⟩ ⟨sDigit s b.1 (j.1 / (s + 1)), sDigit_lt hs⟩ := by
    ext
    simp [b, vFin, hbw]
  have hcol_w :
      2 * (j.1 - j.1 % (s + 1) - j.1 / (s + 1)) + sDigit s b.1 (j.1 / (s + 1)) < K + r := by
    rw [hbw, code2_offDiag_colIdx_eq]
    exact code2_colIdx_lt_of_lt hdvd hbound j.2 w.2
  rw [code2BlockEntry_def]
  dsimp only
  rw [ite_eq_left hu, ite_eq_right hne, ite_eq_left ha, dite_eq_left hs, dite_eq_left hv,
    ite_eq_left hb_eq, dite_eq_left hcol_w]
  by_cases hlt : w.1 < j.1 % (s + 1)
  · have hlt' : sDigit s b.1 (j.1 / (s + 1)) < j.1 % (s + 1) := hbw ▸ hlt
    rw [ite_eq_left hlt', ite_eq_left hlt]
    congr 2
    exact Fin.ext (by simp only [hbw, code2_offDiag_colIdx_eq])
  · have hlt' : ¬ sDigit s b.1 (j.1 / (s + 1)) < j.1 % (s + 1) := hbw ▸ hlt
    rw [ite_eq_right hlt', ite_eq_right hlt]
    congr 2
    exact Fin.ext (by simp only [hbw, code2_offDiag_colIdx_eq])

/-- Unified entry of `code2BlockEntry` for `u < s` at `b = a(v, w)` when `a_v = u` (`w : Fin s`):
matches `A_{i, 2vs + w} * Ψ₃` (`w < u`), `A_{i, 2vs + u}` (`w = u`), and
`A_{i, 2vs + w} * Ψ₄` (`u < w`). -/
theorem code2BlockEntry_replace {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (hu : j.1 % (s + 1) < s)
    (a : Fin (code2GridLen k r s)) (ha : sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1))
    (w : Fin s) :
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a
        (finReplaceDigit a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w) =
      if w.1 < j.1 % (s + 1) then
        A i ⟨2 * (j.1 / (s + 1)) * s + w.1,
          code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ * Ψ₃
      else if w.1 = j.1 % (s + 1) then
        A i ⟨2 * (j.1 / (s + 1)) * s + j.1 % (s + 1),
          code2_colIdx_lt_of_lt hdvd hbound j.2 hu⟩
      else
        A i ⟨2 * (j.1 / (s + 1)) * s + w.1,
          code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ * Ψ₄ := by
  rcases lt_trichotomy w.1 (j.1 % (s + 1)) with hlt | heq | hgt
  · rw [code2BlockEntry_replace_ne hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hu a ha (by omega)]
    split_ifs <;> rfl
  · have hba : finReplaceDigit a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w = a :=
      Fin.ext (by
        change replaceDigit s a.1 (j.1 / (s + 1)) w.1 = a.1
        rw [heq, ← ha, replaceDigit_self])
    have hnot : ¬ w.1 < j.1 % (s + 1) := by omega
    rw [hba, code2BlockEntry_diag_eq hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hu a ha,
      ite_eq_right hnot, ite_eq_left heq]
  · rw [code2BlockEntry_replace_ne hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hu a ha (by omega)]
    have h1 : ¬ w.1 < j.1 % (s + 1) := by omega
    have h2 : w.1 ≠ j.1 % (s + 1) := by omega
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]

/-- Off-diagonal entry of `code2BlockEntry` for `w < u < s`. -/
theorem code2BlockEntry_replace_lt {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (hu : j.1 % (s + 1) < s)
    (a : Fin (code2GridLen k r s)) (ha : sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1))
    (w : Fin s) (hw : w.1 < j.1 % (s + 1)) :
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a
        (finReplaceDigit a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w) =
      A i ⟨2 * (j.1 / (s + 1)) * s + w.1,
        code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ * Ψ₃ := by
  rw [code2BlockEntry_replace hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hu a ha w, ite_eq_left hw]

/-- Off-diagonal entry of `code2BlockEntry` for `u < w < s`. -/
theorem code2BlockEntry_replace_gt {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (hu : j.1 % (s + 1) < s)
    (a : Fin (code2GridLen k r s)) (ha : sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1))
    (w : Fin s) (hw : j.1 % (s + 1) < w.1) :
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a
        (finReplaceDigit a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w) =
      A i ⟨2 * (j.1 / (s + 1)) * s + w.1,
        code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ * Ψ₄ := by
  rw [code2BlockEntry_replace hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hu a ha w]
  have h1 : ¬ w.1 < j.1 % (s + 1) := by omega
  have h2 : w.1 ≠ j.1 % (s + 1) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

/-- Diagonal entry of `code2BlockEntry` for the last node `u = s` of group `v`:
`H_{i, j}(a, a) = A_{i, 2 v s + s + a_v}`. -/
theorem code2BlockEntry_last_diag {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (hu : j.1 % (s + 1) = s)
    (a : Fin (code2GridLen k r s)) :
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a a =
      A i ⟨2 * (j.1 / (s + 1)) * s + s + sDigit s a.1 (j.1 / (s + 1)),
        code2_last_colIdx_lt_of_lt hdvd hbound j.2 (sDigit_lt hs)⟩ := by
  have hnot : ¬ j.1 % (s + 1) < s := by omega
  have hcol : 2 * (j.1 - j.1 / (s + 1)) - s + sDigit s a.1 (j.1 / (s + 1)) < K + r :=
    (code2_last_colIdx_eq hu) ▸ code2_last_colIdx_lt_of_lt hdvd hbound j.2 (sDigit_lt hs)
  rw [code2BlockEntry_def]
  dsimp only
  rw [ite_eq_right hnot, ite_eq_left rfl, dite_eq_left hcol]
  congr 1
  exact Fin.ext (code2_last_colIdx_eq hu)

/-- Off-diagonal entries of `code2BlockEntry` vanish when `u = s`. -/
theorem code2BlockEntry_last_offDiag {F : Type*} [Field F] {K k r s m : ℕ}
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (hu : ¬ j.1 % (s + 1) < s)
    {a b : Fin (code2GridLen k r s)} (hab : b ≠ a) :
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b = 0 := by
  rw [code2BlockEntry_def]
  dsimp only
  rw [ite_eq_right hu, ite_eq_right hab]

/-- When `u < s` and `a_v ≠ u`, off-diagonal entries `b ≠ a` of `code2BlockEntry` vanish. -/
theorem code2BlockEntry_eq_zero_of_ne_diag {F : Type*} [Field F] {K k r s m : ℕ}
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) {a b : Fin (code2GridLen k r s)}
    (ha : sDigit s a.1 (j.1 / (s + 1)) ≠ j.1 % (s + 1)) (hab : b ≠ a) :
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b = 0 := by
  rw [code2BlockEntry_def]
  dsimp only
  by_cases hu : j.1 % (s + 1) < s
  · rw [ite_eq_left hu, ite_eq_right hab, ite_eq_right ha]
  · rw [ite_eq_right hu, ite_eq_right hab]

/-- When `u < s`, `code2BlockEntry` vanishes outside `{a(v, w) : w < s}`. -/
theorem code2BlockEntry_eq_zero_of_not_replace {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) {a b : Fin (code2GridLen k r s)}
    (hb : ∀ w : Fin s, b ≠ finReplaceDigit a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w) :
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b = 0 := by
  have hba : b ≠ a := fun heq ↦
    hb ⟨sDigit s a.1 (j.1 / (s + 1)), sDigit_lt hs⟩
      (heq.trans (finReplaceDigit_self a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩).symm)
  rw [code2BlockEntry_def]
  dsimp only
  by_cases hu : j.1 % (s + 1) < s
  · rw [ite_eq_left hu, ite_eq_right hba]
    by_cases ha : sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1)
    · rw [ite_eq_left ha, dite_eq_left hs]
      have hv : j.1 / (s + 1) < code2GroupCount k r s := div_lt_code2GroupCount hdvd j.2
      rw [dite_eq_left hv]
      have hrep :
          b ≠ finReplaceDigit a ⟨j.1 / (s + 1), hv⟩
            ⟨sDigit s b.1 (j.1 / (s + 1)), sDigit_lt hs⟩ := hb _
      rw [ite_eq_right hrep]
    · rw [ite_eq_right ha]
  · rw [ite_eq_right hu, ite_eq_right hba]

/-- The `l × l` parity-check block `H_{i, j}` in Generic Construction 2. -/
def code2ParityBlock {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) :
    Matrix (Fin (code2Subpacket k r s m)) (Fin (code2Subpacket k r s m)) F :=
  flattenBlockMatrix (code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j)

/-- Defining formula for `code2ParityBlock`. -/
theorem code2ParityBlock_def {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) :
    code2ParityBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j =
      flattenBlockMatrix (code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j) := by
  rfl

/-- Canonical index equivalence decomposing `Fin (s ^ (g - v - 1) * (s * (s ^ v * m)))` into
`Fin (code2Subpacket k r s m)` for the Kronecker-product representation of the `(s + 1)`-st
node in group `v`. -/
def code2KroneckerEquiv (k r s m v : ℕ) (hv : v < code2GroupCount k r s) :
    Fin (s ^ (code2GroupCount k r s - v - 1) * (s * (s ^ v * m))) ≃
      Fin (code2Subpacket k r s m) :=
  let g : ℕ := code2GroupCount k r s
  have hpow1 : s ^ (g - v - 1) * s = s ^ (g - v) := by
    rw [← pow_succ]
    congr 1
    omega
  have hpow2 : s ^ (g - v) * s ^ v = code2GridLen k r s := by
    rw [code2GridLen_def, ← pow_add]
    congr 1
    omega
  let e1 : Fin (s ^ (g - v - 1) * (s * (s ^ v * m))) ≃
      (Fin (s ^ (g - v - 1)) × Fin s) × (Fin (s ^ v) × Fin m) :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _)
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)))).trans
      (Equiv.prodAssoc _ _ _).symm
  let e2 : (Fin (s ^ (g - v - 1)) × Fin s) × (Fin (s ^ v) × Fin m) ≃
      Fin (code2GridLen k r s) × Fin m :=
    (Equiv.prodAssoc (Fin (s ^ (g - v - 1)) × Fin s) (Fin (s ^ v)) (Fin m)).symm.trans
      (Equiv.prodCongr
        ((((finProdFinEquiv (m := s ^ (g - v - 1)) (n := s)).trans (finCongr hpow1)).prodCongr
          (Equiv.refl (Fin (s ^ v)))).trans
          ((finProdFinEquiv (m := s ^ (g - v)) (n := s ^ v)).trans (finCongr hpow2)))
        (Equiv.refl _))
  ((e1.trans e2).trans (eBlock m (code2GridLen k r s))).trans
    (finCongr (code2Subpacket_def k r s m).symm)

private lemma forall_fin_quad {a b c d : ℕ}
    (P : Fin (a * (b * (c * d))) → Prop)
    (h : ∀ q w r p, P (finProdFinEquiv (q, finProdFinEquiv (w, finProdFinEquiv (r, p))))) :
    ∀ x, P x := by
  intro x
  obtain ⟨⟨q, x1⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨w, x2⟩, rfl⟩ := finProdFinEquiv.surjective x1
  obtain ⟨⟨r, p⟩, rfl⟩ := finProdFinEquiv.surjective x2
  exact h q w r p

/-- Kronecker-product characterization for the `(s + 1)`-st node `j = (v + 1)(s + 1) - 1` of
each group: reindexing `code2ParityBlock` along `code2KroneckerEquiv` yields
`I_{s^{g - v - 1}} ⊗ diag(I_{s^v} ⊗ A_{i, 2(j - v) - s}, ..., I_{s^v} ⊗ A_{i, 2(j - v) - 1})`. -/
theorem code2ParityBlock_last_eq_kronecker {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (hu : j.1 % (s + 1) = s) :
    (code2ParityBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j).reindex
        (code2KroneckerEquiv k r s m (j.1 / (s + 1)) (div_lt_code2GroupCount hdvd j.2)).symm
        (code2KroneckerEquiv k r s m (j.1 / (s + 1)) (div_lt_code2GroupCount hdvd j.2)).symm =
      kroneckerMatrix
        (1 : Matrix (Fin (s ^ (code2GroupCount k r s - j.1 / (s + 1) - 1)))
          (Fin (s ^ (code2GroupCount k r s - j.1 / (s + 1) - 1))) F)
        (blockDiagMatrix fun w : Fin s ↦
          kroneckerMatrix (1 : Matrix (Fin (s ^ (j.1 / (s + 1))))
            (Fin (s ^ (j.1 / (s + 1)))) F)
            (A i ⟨2 * (j.1 - j.1 / (s + 1)) - s + w.1,
              (code2_last_colIdx_eq hu) ▸
                code2_last_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩)) := by
  set g : ℕ := code2GroupCount k r s
  set v : ℕ := j.1 / (s + 1)
  have hv : v < g := div_lt_code2GroupCount hdvd j.2
  have hpow1 : s ^ (g - v - 1) * s = s ^ (g - v) := by
    rw [← pow_succ]
    congr 1
    omega
  have hpow2 : s ^ (g - v) * s ^ v = code2GridLen k r s := by
    rw [code2GridLen_def, ← pow_add]
    congr 1
    omega
  ext x y
  induction x using forall_fin_quad with
  | h q1 w1 r1 p1 =>
  induction y using forall_fin_quad with
  | h q2 w2 r2 p2 =>
  rw [kroneckerMatrix_apply, blockDiagMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]
  let a : Fin (code2GridLen k r s) := finCongr hpow2
    (finProdFinEquiv (finCongr hpow1 (finProdFinEquiv (q1, w1)), r1))
  let b : Fin (code2GridLen k r s) := finCongr hpow2
    (finProdFinEquiv (finCongr hpow1 (finProdFinEquiv (q2, w2)), r2))
  have hex1 :
      code2KroneckerEquiv k r s m v hv
        (finProdFinEquiv (q1, finProdFinEquiv (w1, finProdFinEquiv (r1, p1)))) =
      eBlock m (code2GridLen k r s) (a, p1) := by
    ext
    simp only [code2KroneckerEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.prodAssoc_symm_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
      finProdFinEquiv.symm_apply_apply, finCongr_apply, Fin.val_cast, a]
  have hex2 :
      code2KroneckerEquiv k r s m v hv
        (finProdFinEquiv (q2, finProdFinEquiv (w2, finProdFinEquiv (r2, p2)))) =
      eBlock m (code2GridLen k r s) (b, p2) := by
    ext
    simp only [code2KroneckerEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.prodAssoc_symm_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
      finProdFinEquiv.symm_apply_apply, finCongr_apply, Fin.val_cast, b]
  rw [code2ParityBlock_def, hex1, hex2, flattenBlockMatrix_apply]
  have ha_val : a.1 = r1.1 + s ^ v * (w1.1 + s * q1.1) := by
    simp [a]
  have hb_val : b.1 = r2.1 + s ^ v * (w2.1 + s * q2.1) := by
    simp [b]
  have hav_dig : sDigit s a.1 v = w1.1 := by
    rw [sDigit_def, ha_val, Nat.add_mul_div_left _ _ (pow_pos hs v),
      Nat.div_eq_of_lt r1.2, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w1.2]
  have hab_iff : a = b ↔ q1 = q2 ∧ w1 = w2 ∧ r1 = r2 := by
    constructor
    · intro hab
      have hval : a.1 = b.1 := congrArg Fin.val hab
      rw [ha_val, hb_val] at hval
      have hr : r1 = r2 := by
        ext
        have hm := congrArg (· % s ^ v) hval
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r1.2,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r2.2] at hm
        exact hm
      have hqw : w1.1 + s * q1.1 = w2.1 + s * q2.1 := by
        have hd := congrArg (· / s ^ v) hval
        rw [Nat.add_mul_div_left _ _ (pow_pos hs v), Nat.div_eq_of_lt r1.2,
          zero_add, Nat.add_mul_div_left _ _ (pow_pos hs v),
          Nat.div_eq_of_lt r2.2, zero_add] at hd
        exact hd
      have hw : w1 = w2 := by
        ext
        have hm := congrArg (· % s) hqw
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w1.2,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w2.2] at hm
        exact hm
      have hq : q1 = q2 := by
        ext
        have hd := congrArg (· / s) hqw
        rw [Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt w1.2,
          zero_add, Nat.add_mul_div_left _ _ hs,
          Nat.div_eq_of_lt w2.2, zero_add] at hd
        exact hd
      exact ⟨hq, hw, hr⟩
    · rintro ⟨rfl, rfl, rfl⟩
      ext
      rw [ha_val]
  by_cases hq : q1 = q2
  · subst hq
    rw [Matrix.one_apply_eq, one_mul]
    by_cases hw : w1 = w2
    · subst hw
      rw [ite_eq_left rfl, kroneckerMatrix_apply]
      by_cases hr : r1 = r2
      · subst hr
        have hab : a = b := hab_iff.mpr ⟨rfl, rfl, rfl⟩
        rw [hab, Matrix.one_apply_eq, one_mul,
          code2BlockEntry_last_diag hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hu a]
        congr 1
        ext
        change 2 * v * s + s + sDigit s a.1 v = 2 * (j.1 - v) - s + w1.1
        rw [hav_dig, code2_last_colIdx_eq hu]
      · have hab : a ≠ b := fun h ↦ hr (hab_iff.mp h).2.2
        rw [Matrix.one_apply_ne hr, zero_mul,
          code2BlockEntry_last_offDiag A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j (by omega) hab.symm]
        rfl
    · have hab : a ≠ b := fun h ↦ hw (hab_iff.mp h).2.1
      rw [ite_eq_right hw,
        code2BlockEntry_last_offDiag A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j (by omega) hab.symm]
      rfl
  · have hab : a ≠ b := fun h ↦ hq (hab_iff.mp h).1
    rw [Matrix.one_apply_ne hq, zero_mul,
      code2BlockEntry_last_offDiag A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j (by omega) hab.symm]
    rfl

/-- The full `r l × (k + r) l` parity-check matrix `H` of Generic Construction 2. -/
def code2ParityCheck {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin r × Fin (code2Subpacket k r s m))
      (Fin (k + r) × Fin (code2Subpacket k r s m)) F :=
  blockMatrix (code2ParityBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄)

/-- Defining formula for `code2ParityCheck`. -/
theorem code2ParityCheck_def {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) :
    code2ParityCheck K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ =
      blockMatrix (code2ParityBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) := by
  rfl

/-- The `(k + r, k, m * s ^ ((k + r) / (s + 1)))` array code `C₂` defined by Generic
Construction 2. -/
def code2 {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) :
    TauCeti.LinearArrayCode F (Fin (k + r)) (Fin (code2Subpacket k r s m)) :=
  TauCeti.arrayCheckedBy (code2ParityCheck K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄)

/-- Defining formula for `code2`. -/
theorem code2_def {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) :
    code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ =
      TauCeti.arrayCheckedBy (code2ParityCheck K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) := by
  rfl

/-- Chunkwise parity-check equations characterizing membership in `code2`. -/
theorem mem_code2_iff {F : Type*} [Field F] {K k r s m : ℕ}
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F) :
    c ∈ code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ ↔
      ∀ (i : Fin r) (a : Fin (code2GridLen k r s)),
        ∑ j : Fin (k + r),
          ∑ b : Fin (code2GridLen k r s),
            code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b *ᵥ
              chunk m (code2GridLen k r s) (c j) b = 0 :=
  mem_arrayCheckedBy_flattenBlockMatrix_iff
    (code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) c

/-- Helper lemma expanding a single node's `a`-th block-row product in `code2`. -/
theorem code2BlockEntry_row_sum {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a : Fin (code2GridLen k r s))
    (x : Fin (code2GridLen k r s) → Fin m → F) :
    (∑ b : Fin (code2GridLen k r s),
      code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b *ᵥ x b) =
      if j.1 % (s + 1) < s then
        if sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1) then
          ∑ w : Fin s,
            code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a
              (finReplaceDigit a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w) *ᵥ
              x (finReplaceDigit a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w)
        else
          code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a a *ᵥ x a
      else
        code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a a *ᵥ x a := by
  split_ifs with hu ha
  · let vFin : Fin (code2GroupCount k r s) := ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩
    let S : Finset (Fin (code2GridLen k r s)) := Finset.univ.image (finReplaceDigit a vFin)
    have hzero : ∀ b ∈ (Finset.univ : Finset (Fin (code2GridLen k r s))),
        b ∉ S → code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b *ᵥ x b = 0 := by
      intro b _ hbS
      have hnot : ∀ w : Fin s, b ≠ finReplaceDigit a vFin w := fun w hbw ↦
        hbS (hbw ▸ Finset.mem_image_of_mem (finReplaceDigit a vFin) (Finset.mem_univ w))
      rw [code2BlockEntry_eq_zero_of_not_replace hs hdvd A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hnot,
        Matrix.zero_mulVec]
    rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
    exact Finset.sum_image fun w₁ _ w₂ _ heq ↦ finReplaceDigit_injective a vFin heq
  · refine Finset.sum_eq_single a (fun b _ hba ↦ ?_)
      (fun ha_univ ↦ absurd (Finset.mem_univ a) ha_univ)
    rw [code2BlockEntry_eq_zero_of_ne_diag A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j ha hba, Matrix.zero_mulVec]
  · refine Finset.sum_eq_single a (fun b _ hba ↦ ?_)
      (fun ha_univ ↦ absurd (Finset.mem_univ a) ha_univ)
    rw [code2BlockEntry_last_offDiag A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hu hba, Matrix.zero_mulVec]

private lemma sum_fin_trichotomy2 {M : Type*} [AddCommMonoid M] {s u : ℕ} (hu : u < s)
    (f1 : Fin s → M) (f2 : M) (f3 : Fin s → M) :
    (∑ w : Fin s, if w.1 < u then f1 w else if w.1 = u then f2 else f3 w) =
      (∑ w : Fin s, if w.1 < u then f1 w else 0) + f2 +
      (∑ w : Fin s, if u < w.1 then f3 w else 0) := by
  have hterm : ∀ w : Fin s,
      (if w.1 < u then f1 w else if w.1 = u then f2 else f3 w) =
      (if w.1 < u then f1 w else 0) + (if w = ⟨u, hu⟩ then f2 else 0) +
      (if u < w.1 then f3 w else 0) := by
    intro w
    rcases lt_trichotomy w.1 u with hlt | heq | hgt
    · have hne : w ≠ ⟨u, hu⟩ := fun h ↦ hlt.ne (congrArg Fin.val h)
      have hnot : ¬ u < w.1 := by omega
      rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_right hne, ite_eq_right hnot,
        add_zero, add_zero]
    · have hweq : w = ⟨u, hu⟩ := Fin.ext heq
      subst hweq
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_right (lt_irrefl _),
        ite_eq_left rfl, ite_eq_right (lt_irrefl _), zero_add, add_zero]
    · have h1 : ¬ w.1 < u := by omega
      have h2 : w.1 ≠ u := by omega
      have hne : w ≠ ⟨u, hu⟩ := fun h ↦ hgt.ne' (congrArg Fin.val h)
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right hne,
        ite_eq_left hgt, zero_add, zero_add]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Expanded `a`-th block-row parity-check equation for any codeword `c ∈ code2`. -/
theorem code2_blockRow_sum_eq_zero {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    {c : Fin (k + r) → Fin (code2Subpacket k r s m) → F}
    (hc : c ∈ code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄)
    (i : Fin r) (a : Fin (code2GridLen k r s)) :
    (∑ j : Fin (k + r),
      if hu : j.1 % (s + 1) < s then
        if sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1) then
          (∑ w : Fin s,
            if w.1 < j.1 % (s + 1) then
              A i ⟨2 * (j.1 / (s + 1)) * s + w.1,
                code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ *ᵥ
                (Ψ₃ *ᵥ chunk m (code2GridLen k r s) (c j)
                  (finReplaceDigit a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w))
            else 0) +
          A i ⟨2 * (j.1 / (s + 1)) * s + j.1 % (s + 1),
            code2_colIdx_lt_of_lt hdvd hbound j.2 hu⟩ *ᵥ
            chunk m (code2GridLen k r s) (c j) a +
          (∑ w : Fin s,
            if j.1 % (s + 1) < w.1 then
              A i ⟨2 * (j.1 / (s + 1)) * s + w.1,
                code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ *ᵥ
                (Ψ₄ *ᵥ chunk m (code2GridLen k r s) (c j)
                  (finReplaceDigit a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w))
            else 0)
        else
          A i ⟨2 * (j.1 / (s + 1)) * s + j.1 % (s + 1),
            code2_colIdx_lt_of_lt hdvd hbound j.2 hu⟩ *ᵥ
            ((if sDigit s a.1 (j.1 / (s + 1)) < j.1 % (s + 1) then Ψ₁ else Ψ₂) *ᵥ
              chunk m (code2GridLen k r s) (c j) a)
      else
        A i ⟨2 * (j.1 / (s + 1)) * s + s + sDigit s a.1 (j.1 / (s + 1)),
          code2_last_colIdx_lt_of_lt hdvd hbound j.2 (sDigit_lt hs)⟩ *ᵥ
          chunk m (code2GridLen k r s) (c j) a) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    ((mem_code2_iff A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c).mp hc i a)
  rw [code2BlockEntry_row_sum hs hdvd A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a]
  by_cases hu : j.1 % (s + 1) < s
  · rw [dite_eq_left hu, ite_eq_left hu]
    by_cases ha : sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1)
    · rw [ite_eq_left ha, ite_eq_left ha]
      have htri := sum_fin_trichotomy2 hu
        (fun w : Fin s ↦
          A i ⟨2 * (j.1 / (s + 1)) * s + w.1,
            code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ *ᵥ
            (Ψ₃ *ᵥ chunk m (code2GridLen k r s) (c j)
              (finReplaceDigit a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w)))
        (A i ⟨2 * (j.1 / (s + 1)) * s + j.1 % (s + 1),
          code2_colIdx_lt_of_lt hdvd hbound j.2 hu⟩ *ᵥ
          chunk m (code2GridLen k r s) (c j) a)
        (fun w : Fin s ↦
          A i ⟨2 * (j.1 / (s + 1)) * s + w.1,
            code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ *ᵥ
            (Ψ₄ *ᵥ chunk m (code2GridLen k r s) (c j)
              (finReplaceDigit a ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w)))
      rw [← htri]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [code2BlockEntry_replace hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hu a ha w]
      rcases lt_trichotomy w.1 (j.1 % (s + 1)) with hlt | heq | hgt
      · rw [ite_eq_left hlt, ite_eq_left hlt, Matrix.mulVec_mulVec]
      · have h1 : ¬ w.1 < j.1 % (s + 1) := by omega
        rw [ite_eq_right h1, ite_eq_left heq, ite_eq_right h1, ite_eq_left heq]
        congr 2
        exact Fin.ext (by
          change a.1 = replaceDigit s a.1 (j.1 / (s + 1)) w.1
          rw [heq, ← ha, replaceDigit_self])
      · have h1 : ¬ w.1 < j.1 % (s + 1) := by omega
        have h2 : w.1 ≠ j.1 % (s + 1) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2,
          Matrix.mulVec_mulVec]
    · rw [ite_eq_right ha, ite_eq_right ha]
      by_cases hlt : sDigit s a.1 (j.1 / (s + 1)) < j.1 % (s + 1)
      · rw [code2BlockEntry_diag_lt hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hu a hlt,
          ite_eq_left hlt, Matrix.mulVec_mulVec]
      · have hgt : j.1 % (s + 1) < sDigit s a.1 (j.1 / (s + 1)) := by omega
        rw [code2BlockEntry_diag_gt hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hu a hgt,
          ite_eq_right hlt, Matrix.mulVec_mulVec]
  · rw [dite_eq_right hu, ite_eq_right hu]
    have hmod : j.1 % (s + 1) < s + 1 := Nat.mod_lt j.1 (Nat.succ_pos s)
    have hlast : j.1 % (s + 1) = s := by omega
    rw [code2BlockEntry_last_diag hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hlast a]

end Code2Def

end Papers.arxiv_2511_09251
