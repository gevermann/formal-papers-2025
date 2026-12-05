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

/-!
# Generic Construction 1: Binary MDS Array Codes with Optimal Access Bandwidth

This module formalizes **Generic Construction 1** of Lan Ma,
Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou, *"Generic Construction of Optimal-Access Binary MDS
Array Codes with Smaller Sub-packetization"* (`arXiv:2511.09251v1`), constructing a
$(k + r, k, m s^{\lceil (k+r)/s \rceil})$ array code $\mathcal{C}_1$ from an arbitrary
$(K + r, K, m)$ base array code with parity-check matrix $\mathbf{A}$ and $m \times m$
coefficient matrices $\mathbf{\Psi}_1, \mathbf{\Psi}_2, \mathbf{\Psi}_3, \mathbf{\Psi}_4$.

## Main declarations

- `code1Exponent`, `code1Exponent_def`, `code1Exponent_eq_succ_div`: the base-`s` exponent
  $t = \lceil (k + r) / s \rceil = (k + r + s - 1) / s$.
- `code1GridLen`, `code1GridLen_def`, `code1GridLen_pos`, `code1Subpacket`,
  `code1Subpacket_def`.
- `code1BlockEntry`, `code1BlockEntry_def`, `code1BlockEntry_diag_lt`,
  `code1BlockEntry_diag_eq`, `code1BlockEntry_diag_gt`, `code1BlockEntry_replace`,
  `code1BlockEntry_replace_lt`, `code1BlockEntry_replace_gt`, `code1BlockEntry_replace_gt_last`,
  `code1BlockEntry_eq_zero_of_ne_diag`, `code1BlockEntry_eq_zero_of_not_replace`.
- `code1ParityBlock`, `code1ParityBlock_def`, `code1ParityCheck`, `code1ParityCheck_def`,
  `code1`, `code1_def`, `mem_code1_iff`, `code1_blockRow_sum_eq_zero`.

## Source correspondence

- Compiled TeX source:
  - Section III-A (`\label{G-construction1}`, `\eqref{eqn: G-construction2}`,
    `\eqref{eqn: G-construction2-1}`, lines 256–297): `code1GridLen`, `code1Subpacket`,
    `code1BlockEntry`, `code1ParityBlock`, `code1ParityCheck`, `code1`.
  - Appendix C (`\eqref{eqn:proof_access-mK}`, lines 974–997): `code1_blockRow_sum_eq_zero`.

## Formalization Notes

None in the construction itself; see `Construction1MDS.lean` and `README.md#formalization-notes` for
the unreduced
column-index set in Lemma 4 and the single-row hypothesis in Lemma 5.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2511_09251

section Code1Def

/-- Ceiling quotient `⌈(k + r) / s⌉ = (k + r + s - 1) / s` giving the base-`s` digit length
of block indices in Generic Construction 1. -/
@[expose] def code1Exponent (k r s : ℕ) : ℕ :=
  (k + r + s - 1) / s

/-- Defining formula for `code1Exponent`. -/
theorem code1Exponent_def (k r s : ℕ) :
    code1Exponent k r s = (k + r + s - 1) / s := rfl

/-- When `1 ≤ s` and `1 ≤ k + r`, `code1Exponent k r s = (k + r - 1) / s + 1`. -/
theorem code1Exponent_eq_succ_div {k r s : ℕ} (hs : 1 ≤ s) (hkr : 1 ≤ k + r) :
    code1Exponent k r s = (k + r - 1) / s + 1 := by
  rw [code1Exponent_def]
  have hrew : k + r + s - 1 = (k + r - 1) + s := by omega
  rw [hrew, Nat.add_div_right _ hs]

/-- Every node index `j < k + r` has quotient `j / s < code1Exponent k r s`. -/
theorem div_lt_code1Exponent {k r s j : ℕ} (hs : 1 ≤ s) (hj : j < k + r) :
    j / s < code1Exponent k r s := by
  have hkr : 1 ≤ k + r := by omega
  rw [code1Exponent_eq_succ_div hs hkr]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

/-- Number of `m`-symbol data chunks per node in Generic Construction 1:
`l' = s ^ ⌈(k + r) / s⌉`. -/
@[expose] def code1GridLen (k r s : ℕ) : ℕ :=
  s ^ code1Exponent k r s

/-- Defining formula for `code1GridLen`. -/
theorem code1GridLen_def (k r s : ℕ) :
    code1GridLen k r s = s ^ code1Exponent k r s := rfl

/-- When `1 ≤ s`, `code1GridLen k r s` is strictly positive. -/
theorem code1GridLen_pos (k r : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    0 < code1GridLen k r s :=
  pow_pos hs _

/-- Sub-packetization `l = m * s ^ ⌈(k + r) / s⌉` of Generic Construction 1. -/
@[expose] def code1Subpacket (k r s m : ℕ) : ℕ :=
  m * code1GridLen k r s

/-- Defining formula for `code1Subpacket`. -/
theorem code1Subpacket_def (k r s m : ℕ) :
    code1Subpacket k r s m = m * code1GridLen k r s := rfl

/-- Base-code column bound for `j - j % s + w` when `w < j % s` and `j < k + r ≤ K + r`. -/
theorem code1_colIdx_lt_of_lt {K k r s j w : ℕ} (hkK : k ≤ K) (hj : j < k + r)
    (hw : w < j % s) : j - j % s + w < K + r := by
  have hmod : j % s ≤ j := Nat.mod_le j s
  omega

/-- Base-code column bound for `(j - j % s + w) % (k + r)` when `j < k + r ≤ K + r`. -/
theorem code1_colIdx_mod_lt {K k r s j w : ℕ} (hkK : k ≤ K) (hj : j < k + r) :
    (j - j % s + w) % (k + r) < K + r :=
  lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)

/-- The `(a, b)`-th `m × m` block entry `H_{i, j}(a, b)` in Generic Construction 1, where
`j = v * s + u` with `v = j / s` and `u = j % s`. -/
def code1BlockEntry {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a b : Fin (code1GridLen k r s)) :
    Matrix (Fin m) (Fin m) F :=
  let v : ℕ := j.1 / s
  let u : ℕ := j.1 % s
  let av : ℕ := sDigit s a.1 v
  if b = a then
    if hcol : j.1 < K + r then
      if av < u then A i ⟨j.1, hcol⟩ * Ψ₁
      else if av = u then A i ⟨j.1, hcol⟩
      else A i ⟨j.1, hcol⟩ * Ψ₂
    else 0
  else if av = u then
    if hs : 1 ≤ s then
      if hv : v < code1Exponent k r s then
        let w : ℕ := sDigit s b.1 v
        let vFin : Fin (code1Exponent k r s) := ⟨v, hv⟩
        let wFin : Fin s := ⟨w, sDigit_lt hs⟩
        let bRep : Fin (code1GridLen k r s) := finReplaceDigit a vFin wFin
        if b = bRep then
          if w < u then
            if hcol : j.1 - u + w < K + r then
              A i ⟨j.1 - u + w, hcol⟩ * Ψ₃
            else 0
          else
            let colIdx : ℕ := (j.1 - u + w) % (k + r)
            if hcol : colIdx < K + r then
              A i ⟨colIdx, hcol⟩ * Ψ₄
            else 0
        else 0
      else 0
    else 0
  else 0

/-- Defining equation for `code1BlockEntry`. -/
theorem code1BlockEntry_def {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a b : Fin (code1GridLen k r s)) :
    code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b =
      let v : ℕ := j.1 / s
      let u : ℕ := j.1 % s
      let av : ℕ := sDigit s a.1 v
      if b = a then
        if hcol : j.1 < K + r then
          if av < u then A i ⟨j.1, hcol⟩ * Ψ₁
          else if av = u then A i ⟨j.1, hcol⟩
          else A i ⟨j.1, hcol⟩ * Ψ₂
        else 0
      else if av = u then
        if hs : 1 ≤ s then
          if hv : v < code1Exponent k r s then
            let w : ℕ := sDigit s b.1 v
            let vFin : Fin (code1Exponent k r s) := ⟨v, hv⟩
            let wFin : Fin s := ⟨w, sDigit_lt hs⟩
            let bRep : Fin (code1GridLen k r s) := finReplaceDigit a vFin wFin
            if b = bRep then
              if w < u then
                if hcol : j.1 - u + w < K + r then
                  A i ⟨j.1 - u + w, hcol⟩ * Ψ₃
                else 0
              else
                let colIdx : ℕ := (j.1 - u + w) % (k + r)
                if hcol : colIdx < K + r then
                  A i ⟨colIdx, hcol⟩ * Ψ₄
                else 0
            else 0
          else 0
        else 0
      else 0 := by
  rfl

/-- Diagonal entry of `code1BlockEntry` when `a_v < u`. -/
theorem code1BlockEntry_diag_lt {F : Type*} [Field F] {K k r s m : ℕ}
    (hkK : k ≤ K) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a : Fin (code1GridLen k r s))
    (h : sDigit s a.1 (j.1 / s) < j.1 % s) :
    code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a a =
      A i ⟨j.1, lt_of_lt_of_le j.2 (Nat.add_le_add_right hkK r)⟩ * Ψ₁ := by
  have hcol : j.1 < K + r := lt_of_lt_of_le j.2 (Nat.add_le_add_right hkK r)
  rw [code1BlockEntry_def]
  dsimp only
  rw [ite_eq_left rfl, dite_eq_left hcol, ite_eq_left h]

/-- Diagonal entry of `code1BlockEntry` when `a_v = u`. -/
theorem code1BlockEntry_diag_eq {F : Type*} [Field F] {K k r s m : ℕ}
    (hkK : k ≤ K) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a : Fin (code1GridLen k r s))
    (h : sDigit s a.1 (j.1 / s) = j.1 % s) :
    code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a a =
      A i ⟨j.1, lt_of_lt_of_le j.2 (Nat.add_le_add_right hkK r)⟩ := by
  have hcol : j.1 < K + r := lt_of_lt_of_le j.2 (Nat.add_le_add_right hkK r)
  have hnot : ¬ sDigit s a.1 (j.1 / s) < j.1 % s := by omega
  rw [code1BlockEntry_def]
  dsimp only
  rw [ite_eq_left rfl, dite_eq_left hcol, ite_eq_right hnot, ite_eq_left h]

/-- Diagonal entry of `code1BlockEntry` when `u < a_v`. -/
theorem code1BlockEntry_diag_gt {F : Type*} [Field F] {K k r s m : ℕ}
    (hkK : k ≤ K) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a : Fin (code1GridLen k r s))
    (h : j.1 % s < sDigit s a.1 (j.1 / s)) :
    code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a a =
      A i ⟨j.1, lt_of_lt_of_le j.2 (Nat.add_le_add_right hkK r)⟩ * Ψ₂ := by
  have hcol : j.1 < K + r := lt_of_lt_of_le j.2 (Nat.add_le_add_right hkK r)
  have hnot : ¬ sDigit s a.1 (j.1 / s) < j.1 % s := by omega
  have hne : sDigit s a.1 (j.1 / s) ≠ j.1 % s := by omega
  rw [code1BlockEntry_def]
  dsimp only
  rw [ite_eq_left rfl, dite_eq_left hcol, ite_eq_right hnot, ite_eq_right hne]

private lemma code1BlockEntry_replace_ne {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a : Fin (code1GridLen k r s))
    (ha : sDigit s a.1 (j.1 / s) = j.1 % s) {w : Fin s} (hwu : w.1 ≠ j.1 % s) :
    code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a
        (finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w) =
      if hw : w.1 < j.1 % s then
        A i ⟨j.1 - j.1 % s + w.1, code1_colIdx_lt_of_lt hkK j.2 hw⟩ * Ψ₃
      else
        A i ⟨(j.1 - j.1 % s + w.1) % (k + r), code1_colIdx_mod_lt hkK j.2⟩ * Ψ₄ := by
  set vFin : Fin (code1Exponent k r s) := ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩
  set b : Fin (code1GridLen k r s) := finReplaceDigit a vFin w
  have hbw : sDigit s b.1 (j.1 / s) = w.1 := sDigit_finReplaceDigit_self a vFin w
  have hne : b ≠ a := by
    intro hba
    have hd := congrArg (fun x : Fin (code1GridLen k r s) ↦ sDigit s x.1 (j.1 / s)) hba
    rw [hbw, ha] at hd
    exact hwu hd
  have hv : j.1 / s < code1Exponent k r s := div_lt_code1Exponent hs j.2
  have hb_eq : b = finReplaceDigit a ⟨j.1 / s, hv⟩ ⟨sDigit s b.1 (j.1 / s), sDigit_lt hs⟩ := by
    ext
    simp [b, vFin, hbw]
  rw [code1BlockEntry_def]
  dsimp only
  rw [ite_eq_right hne, ite_eq_left ha, dite_eq_left hs, dite_eq_left hv, ite_eq_left hb_eq]
  by_cases hlt : w.1 < j.1 % s
  · have hlt' : sDigit s b.1 (j.1 / s) < j.1 % s := hbw ▸ hlt
    have hcol : j.1 - j.1 % s + sDigit s b.1 (j.1 / s) < K + r :=
      code1_colIdx_lt_of_lt hkK j.2 hlt'
    rw [ite_eq_left hlt', dite_eq_left hcol, dite_eq_left hlt]
    congr 2
    exact Fin.ext (by simp only [hbw])
  · have hlt' : ¬ sDigit s b.1 (j.1 / s) < j.1 % s := hbw ▸ hlt
    have hcol : (j.1 - j.1 % s + sDigit s b.1 (j.1 / s)) % (k + r) < K + r :=
      code1_colIdx_mod_lt hkK j.2
    rw [ite_eq_right hlt', dite_eq_left hcol, dite_eq_right hlt]
    congr 2
    exact Fin.ext (by simp only [hbw])

/-- Unified entry of `code1BlockEntry` at `b = a(v, w)` when `a_v = u` (`w : Fin s`):
matches `A_{i, j} * Ψ₃` for `w < u`, `A_{i, j}` for `w = u`, and `A_{i, (j - u + w) % (k + r)} * Ψ₄`
for `u < w`. -/
theorem code1BlockEntry_replace {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a : Fin (code1GridLen k r s))
    (ha : sDigit s a.1 (j.1 / s) = j.1 % s) (w : Fin s) :
    code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a
        (finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w) =
      if hw : w.1 < j.1 % s then
        A i ⟨j.1 - j.1 % s + w.1, code1_colIdx_lt_of_lt hkK j.2 hw⟩ * Ψ₃
      else if w.1 = j.1 % s then
        A i ⟨j.1, lt_of_lt_of_le j.2 (Nat.add_le_add_right hkK r)⟩
      else
        A i ⟨(j.1 - j.1 % s + w.1) % (k + r), code1_colIdx_mod_lt hkK j.2⟩ * Ψ₄ := by
  rcases lt_trichotomy w.1 (j.1 % s) with hlt | heq | hgt
  · rw [code1BlockEntry_replace_ne hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a ha (by omega)]
    split_ifs <;> rfl
  · have hba : finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w = a :=
      Fin.ext (by
        change replaceDigit s a.1 (j.1 / s) w.1 = a.1
        rw [heq, ← ha, replaceDigit_self])
    have hnot : ¬ w.1 < j.1 % s := by omega
    rw [hba, code1BlockEntry_diag_eq hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a ha, dite_eq_right hnot,
      ite_eq_left heq]
  · rw [code1BlockEntry_replace_ne hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a ha (by omega)]
    have h1 : ¬ w.1 < j.1 % s := by omega
    have h2 : w.1 ≠ j.1 % s := by omega
    rw [dite_eq_right h1, dite_eq_right h1, ite_eq_right h2]

/-- Off-diagonal entry of `code1BlockEntry` for `w < u`. -/
theorem code1BlockEntry_replace_lt {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a : Fin (code1GridLen k r s))
    (ha : sDigit s a.1 (j.1 / s) = j.1 % s) (w : Fin s) (hw : w.1 < j.1 % s) :
    code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a
        (finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w) =
      A i ⟨j.1 - j.1 % s + w.1, code1_colIdx_lt_of_lt hkK j.2 hw⟩ * Ψ₃ := by
  rw [code1BlockEntry_replace hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a ha w, dite_eq_left hw]

/-- Off-diagonal entry of `code1BlockEntry` for `u < w`, including wrap-around modulo `k + r` in
the final group `v = (k + r) / s`. -/
theorem code1BlockEntry_replace_gt_last {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a : Fin (code1GridLen k r s))
    (ha : sDigit s a.1 (j.1 / s) = j.1 % s) (w : Fin s) (hw : j.1 % s < w.1) :
    code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a
        (finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w) =
      A i ⟨(j.1 - j.1 % s + w.1) % (k + r), code1_colIdx_mod_lt hkK j.2⟩ * Ψ₄ := by
  rw [code1BlockEntry_replace hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a ha w]
  have h1 : ¬ w.1 < j.1 % s := by omega
  have h2 : w.1 ≠ j.1 % s := by omega
  rw [dite_eq_right h1, ite_eq_right h2]

/-- Off-diagonal entry of `code1BlockEntry` for `u < w` in non-final groups `v < (k + r) / s`,
where `(j - u + w) % (k + r) = j - u + w`. -/
theorem code1BlockEntry_replace_gt {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (hv : j.1 / s < (k + r) / s)
    (a : Fin (code1GridLen k r s)) (ha : sDigit s a.1 (j.1 / s) = j.1 % s)
    (w : Fin s) (hw : j.1 % s < w.1) :
    code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a
        (finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w) =
      A i ⟨j.1 - j.1 % s + w.1, by
        have h1 : s * (j.1 / s + 1) ≤ s * ((k + r) / s) := Nat.mul_le_mul_left s hv
        have h2 : s * ((k + r) / s) ≤ k + r := Nat.mul_div_le (k + r) s
        have hdiv : s * (j.1 / s) + j.1 % s = j.1 := Nat.div_add_mod j.1 s
        have hmul : s * (j.1 / s + 1) = s * (j.1 / s) + s := mul_add_one s (j.1 / s)
        omega⟩ * Ψ₄ := by
  rw [code1BlockEntry_replace_gt_last hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a ha w hw]
  have h1 : s * (j.1 / s + 1) ≤ s * ((k + r) / s) := Nat.mul_le_mul_left s hv
  have h2 : s * ((k + r) / s) ≤ k + r := Nat.mul_div_le (k + r) s
  have hdiv : s * (j.1 / s) + j.1 % s = j.1 := Nat.div_add_mod j.1 s
  have hmul : s * (j.1 / s + 1) = s * (j.1 / s) + s := mul_add_one s (j.1 / s)
  have hwlt : w.1 < s := w.2
  have hlt : j.1 - j.1 % s + w.1 < k + r := by omega
  simp only [Nat.mod_eq_of_lt hlt]

/-- When `a_v ≠ u`, all off-diagonal entries `b ≠ a` of `code1BlockEntry` vanish. -/
theorem code1BlockEntry_eq_zero_of_ne_diag {F : Type*} [Field F] {K k r s m : ℕ}
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) {a b : Fin (code1GridLen k r s)}
    (ha : sDigit s a.1 (j.1 / s) ≠ j.1 % s) (hab : b ≠ a) :
    code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b = 0 := by
  rw [code1BlockEntry_def]
  dsimp only
  rw [ite_eq_right hab, ite_eq_right ha]

/-- When `a_v = u`, `code1BlockEntry` vanishes outside `{a(v, w) : w < s}`. -/
theorem code1BlockEntry_eq_zero_of_not_replace {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) {a b : Fin (code1GridLen k r s)}
    (hb : ∀ w : Fin s, b ≠ finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w) :
    code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b = 0 := by
  have hba : b ≠ a := fun heq ↦
    hb ⟨sDigit s a.1 (j.1 / s), sDigit_lt hs⟩
      (heq.trans (finReplaceDigit_self a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩).symm)
  rw [code1BlockEntry_def]
  dsimp only
  rw [ite_eq_right hba]
  by_cases ha : sDigit s a.1 (j.1 / s) = j.1 % s
  · rw [ite_eq_left ha, dite_eq_left hs]
    have hv : j.1 / s < code1Exponent k r s := div_lt_code1Exponent hs j.2
    rw [dite_eq_left hv]
    have hrep : b ≠ finReplaceDigit a ⟨j.1 / s, hv⟩ ⟨sDigit s b.1 (j.1 / s), sDigit_lt hs⟩ :=
      hb _
    rw [ite_eq_right hrep]
  · rw [ite_eq_right ha]

/-- The `l × l` parity-check block `H_{i, j}` in Generic Construction 1. -/
def code1ParityBlock {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) :
    Matrix (Fin (code1Subpacket k r s m)) (Fin (code1Subpacket k r s m)) F :=
  flattenBlockMatrix (code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j)

/-- Defining formula for `code1ParityBlock`. -/
theorem code1ParityBlock_def {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) :
    code1ParityBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j =
      flattenBlockMatrix (code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j) := by
  rfl

/-- The full `r l × (k + r) l` parity-check matrix `H` of Generic Construction 1. -/
def code1ParityCheck {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin r × Fin (code1Subpacket k r s m))
      (Fin (k + r) × Fin (code1Subpacket k r s m)) F :=
  blockMatrix (code1ParityBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄)

/-- Defining formula for `code1ParityCheck`. -/
theorem code1ParityCheck_def {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) :
    code1ParityCheck K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ =
      blockMatrix (code1ParityBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) := by
  rfl

/-- The `(k + r, k, m * s ^ ⌈(k + r) / s⌉)` array code `C₁` defined by Generic Construction 1. -/
def code1 {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) :
    TauCeti.LinearArrayCode F (Fin (k + r)) (Fin (code1Subpacket k r s m)) :=
  TauCeti.arrayCheckedBy (code1ParityCheck K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄)

/-- Defining formula for `code1`. -/
theorem code1_def {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) :
    code1 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ =
      TauCeti.arrayCheckedBy (code1ParityCheck K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) := by
  rfl

/-- Chunkwise parity-check equations characterizing membership in `code1`. -/
theorem mem_code1_iff {F : Type*} [Field F] {K k r s m : ℕ}
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code1Subpacket k r s m) → F) :
    c ∈ code1 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ ↔
      ∀ (i : Fin r) (a : Fin (code1GridLen k r s)),
        ∑ j : Fin (k + r),
          ∑ b : Fin (code1GridLen k r s),
            code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b *ᵥ
              chunk m (code1GridLen k r s) (c j) b = 0 :=
  mem_arrayCheckedBy_flattenBlockMatrix_iff
    (code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) c

/-- Helper lemma expanding a single node's `a`-th block-row product in `code1`:
if `a_{j / s} ≠ j % s` it reduces to the single diagonal chunk `a`, while if `a_{j / s} = j % s`
it reduces to the `s`-term sum over `b = a(j / s, w)` for `w : Fin s`. -/
theorem code1BlockEntry_row_sum {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin r) (j : Fin (k + r)) (a : Fin (code1GridLen k r s))
    (x : Fin (code1GridLen k r s) → Fin m → F) :
    (∑ b : Fin (code1GridLen k r s),
      code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b *ᵥ x b) =
      if sDigit s a.1 (j.1 / s) = j.1 % s then
        ∑ w : Fin s,
          code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a
            (finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w) *ᵥ
            x (finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w)
      else
        code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a a *ᵥ x a := by
  split_ifs with ha
  · let vFin : Fin (code1Exponent k r s) := ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩
    let S : Finset (Fin (code1GridLen k r s)) := Finset.univ.image (finReplaceDigit a vFin)
    have hzero : ∀ b ∈ (Finset.univ : Finset (Fin (code1GridLen k r s))),
        b ∉ S → code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b *ᵥ x b = 0 := by
      intro b _ hbS
      have hnot : ∀ w : Fin s, b ≠ finReplaceDigit a vFin w := fun w hbw ↦
        hbS (hbw ▸ Finset.mem_image_of_mem (finReplaceDigit a vFin) (Finset.mem_univ w))
      rw [code1BlockEntry_eq_zero_of_not_replace hs A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j hnot,
        Matrix.zero_mulVec]
    rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
    exact Finset.sum_image fun w₁ _ w₂ _ heq ↦ finReplaceDigit_injective a vFin heq
  · refine Finset.sum_eq_single a (fun b _ hba ↦ ?_)
      (fun ha_univ ↦ absurd (Finset.mem_univ a) ha_univ)
    rw [code1BlockEntry_eq_zero_of_ne_diag A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j ha hba, Matrix.zero_mulVec]

private lemma sum_fin_trichotomy {M : Type*} [AddCommMonoid M] {s u : ℕ} (hu : u < s)
    (f1 : ∀ w : Fin s, w.1 < u → M) (f2 : M) (f3 : Fin s → M) :
    (∑ w : Fin s,
      if hw1 : w.1 < u then f1 w hw1
      else if w.1 = u then f2
      else f3 w) =
      (∑ w : Fin s, if hw1 : w.1 < u then f1 w hw1 else 0) + f2 +
      (∑ w : Fin s, if u < w.1 then f3 w else 0) := by
  have hterm : ∀ w : Fin s,
      (if hw1 : w.1 < u then f1 w hw1 else if w.1 = u then f2 else f3 w) =
      (if hw1 : w.1 < u then f1 w hw1 else 0) + (if w = ⟨u, hu⟩ then f2 else 0) +
      (if u < w.1 then f3 w else 0) := by
    intro w
    rcases lt_trichotomy w.1 u with hlt | heq | hgt
    · have hne : w ≠ ⟨u, hu⟩ := fun h ↦ hlt.ne (congrArg Fin.val h)
      have hnot : ¬ u < w.1 := by omega
      rw [dite_eq_left hlt, dite_eq_left hlt, ite_eq_right hne, ite_eq_right hnot,
        add_zero, add_zero]
    · have hweq : w = ⟨u, hu⟩ := Fin.ext heq
      subst hweq
      rw [dite_eq_right (lt_irrefl _), ite_eq_left rfl, dite_eq_right (lt_irrefl _),
        ite_eq_left rfl, ite_eq_right (lt_irrefl _), zero_add, add_zero]
    · have h1 : ¬ w.1 < u := by omega
      have h2 : w.1 ≠ u := by omega
      have hne : w ≠ ⟨u, hu⟩ := fun h ↦ hgt.ne' (congrArg Fin.val h)
      rw [dite_eq_right h1, ite_eq_right h2, dite_eq_right h1, ite_eq_right hne,
        ite_eq_left hgt, zero_add, zero_add]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Expanded `a`-th block-row parity-check equation for any codeword `c ∈ code1`. -/
theorem code1_blockRow_sum_eq_zero {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    {c : Fin (k + r) → Fin (code1Subpacket k r s m) → F}
    (hc : c ∈ code1 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄)
    (i : Fin r) (a : Fin (code1GridLen k r s)) :
    (∑ j : Fin (k + r),
      if sDigit s a.1 (j.1 / s) = j.1 % s then
        (∑ w : Fin s,
          if hw : w.1 < j.1 % s then
            A i ⟨j.1 - j.1 % s + w.1, code1_colIdx_lt_of_lt hkK j.2 hw⟩ *ᵥ
              (Ψ₃ *ᵥ chunk m (code1GridLen k r s) (c j)
                (finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w))
          else 0) +
        A i ⟨j.1, lt_of_lt_of_le j.2 (Nat.add_le_add_right hkK r)⟩ *ᵥ
          chunk m (code1GridLen k r s) (c j) a +
        (∑ w : Fin s,
          if j.1 % s < w.1 then
            A i ⟨(j.1 - j.1 % s + w.1) % (k + r), code1_colIdx_mod_lt hkK j.2⟩ *ᵥ
              (Ψ₄ *ᵥ chunk m (code1GridLen k r s) (c j)
                (finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w))
          else 0)
      else
        A i ⟨j.1, lt_of_lt_of_le j.2 (Nat.add_le_add_right hkK r)⟩ *ᵥ
          ((if sDigit s a.1 (j.1 / s) < j.1 % s then Ψ₁ else Ψ₂) *ᵥ
            chunk m (code1GridLen k r s) (c j) a)) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    ((mem_code1_iff A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c).mp hc i a)
  rw [code1BlockEntry_row_sum hs A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a]
  by_cases ha : sDigit s a.1 (j.1 / s) = j.1 % s
  · rw [ite_eq_left ha, ite_eq_left ha]
    have htri := sum_fin_trichotomy (Nat.mod_lt j.1 hs)
      (fun w (hw : w.1 < j.1 % s) ↦
        A i ⟨j.1 - j.1 % s + w.1, code1_colIdx_lt_of_lt hkK j.2 hw⟩ *ᵥ
          (Ψ₃ *ᵥ chunk m (code1GridLen k r s) (c j)
            (finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w)))
      (A i ⟨j.1, lt_of_lt_of_le j.2 (Nat.add_le_add_right hkK r)⟩ *ᵥ
        chunk m (code1GridLen k r s) (c j) a)
      (fun w ↦
        A i ⟨(j.1 - j.1 % s + w.1) % (k + r), code1_colIdx_mod_lt hkK j.2⟩ *ᵥ
          (Ψ₄ *ᵥ chunk m (code1GridLen k r s) (c j)
            (finReplaceDigit a ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ w)))
    rw [← htri]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [code1BlockEntry_replace hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a ha w]
    rcases lt_trichotomy w.1 (j.1 % s) with hlt | heq | hgt
    · rw [dite_eq_left hlt, dite_eq_left hlt, Matrix.mulVec_mulVec]
    · have h1 : ¬ w.1 < j.1 % s := by omega
      rw [dite_eq_right h1, ite_eq_left heq, dite_eq_right h1, ite_eq_left heq]
      congr 2
      exact Fin.ext (by
        change a.1 = replaceDigit s a.1 (j.1 / s) w.1
        rw [heq, ← ha, replaceDigit_self])
    · have h1 : ¬ w.1 < j.1 % s := by omega
      have h2 : w.1 ≠ j.1 % s := by omega
      rw [dite_eq_right h1, ite_eq_right h2, dite_eq_right h1, ite_eq_right h2,
        Matrix.mulVec_mulVec]
  · rw [ite_eq_right ha, ite_eq_right ha]
    by_cases hlt : sDigit s a.1 (j.1 / s) < j.1 % s
    · rw [code1BlockEntry_diag_lt hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a hlt, ite_eq_left hlt,
        Matrix.mulVec_mulVec]
    · have hgt : j.1 % s < sDigit s a.1 (j.1 / s) := by omega
      rw [code1BlockEntry_diag_gt hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a hgt, ite_eq_right hlt,
        Matrix.mulVec_mulVec]

end Code1Def

end Papers.arxiv_2511_09251
