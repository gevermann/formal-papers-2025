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

public import Papers.arxiv_2511_09251.Construction1

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# MDS Property of Generic Construction 1

This module formalizes the MDS justification for **Generic Construction 1** of Lan Ma, Qifu Tyler
Sun, Shaoteng Liu, and Liyang Zhou, *"Generic Construction of Optimal-Access Binary MDS Array
Codes with Smaller Sub-packetization"* (`arXiv:2511.09251v1`), proving Lemma 4, Lemma 5, and
Theorem 2 under standard Lean axioms.

## Main declarations

- `code1PermIdx`, `code1RowPermEquiv`, `code1PermBlock`, `code1PermBlock_eq_one_iff`,
  `code1SubmatrixBlock`, `code1PermutedSubmatrixBlock`, `code1SubmatrixBlockRow`,
  `code1SubmatrixBlockRow_eq`, `code1PermutedSubmatrix_kernel_iff`, `code1BaseColVec`:
  block row-permutation matrix $\mathbf{P}$, submatrices $\mathbf{H}'$, $\mathbf{H}'' =
  \mathbf{P}\mathbf{H}'$, slices $\mathbf{H}''^{(a)}$, and base-code column vectors
  $\mathbf{L}_j$.
- `code1Replace`, `code1NodeColSet`, `code1ColSet`, `code1ActiveCols`, `code1ActiveColIdx`,
  `code1ColFiber`, `biUnion_code1ActiveCols_eq_univ`, `code1ActiveCols_eq_biUnion_fiber`,
  `pairwiseDisjoint_code1ColFiber`, `card_code1ColFiber_eq_one_or_two`,
  `code1BlockEntry_mem_baseColVec_mul`, `mem_code1ActiveCols_iff_exists_ne_zero`:
  syntactic unreduced column-index sets $\mathcal{U}^{(a)}$, active block-column sets
  $\mathcal{J}^{(a)}$, fibers $\mathcal{J}^{(a)}(j)$, complete-union and partition identities,
  and nonzero-column characterization.
- `code1FullGroups`, `code1ColSet_card_ge`, `exists_code1ColSet_eq_image`,
  `exists_code1ColSet_card_eq`, `code1_min_colSet_card`: full-group set $\mathcal{K}$ and minimum
  cardinality $\min_a |\mathcal{U}^{(a)}| = r$.
- `code1W1`, `code1W2`, `code1W3`, `code1W_union_eq_univ`, `code1_eq_zero_on_activeCols`,
  `code1_isMDSArrayCode`: the $\mathcal{W}_1, \mathcal{W}_2, \mathcal{W}_3$ node partition,
  inductive block-row kernel elimination on $\mathcal{J}^{(a)}$, and the MDS property of
  $\mathcal{C}_1$.

## Source correspondence

- Compiled TeX source (`arXiv:2511.09251v1`):
  - Theorem 2 (`\label{theorem: MDS-2}`, lines 304–307 and 574–576): `code1_isMDSArrayCode`.
  - Section III-B (`\eqref{eqn:H'x = 0}`, `\eqref{eqn:P-MDS}`, `\eqref{eqn:mK''=0}`,
    `\eqref{eqn:L}`, `\eqref{eqn:J_union}`, `\eqref{eqn:J_a_partition}`, lines 490–550):
    `code1RowPermEquiv`, `code1PermBlock`, `code1PermutedSubmatrixBlock`,
    `code1SubmatrixBlockRow`, `code1BaseColVec`, `code1ColSet`, `code1ActiveCols`,
    `code1ColFiber`, `biUnion_code1ActiveCols_eq_univ`, `code1ActiveCols_eq_biUnion_fiber`.
  - Lemma 4 (`\label{lemma:U=r}`, `\eqref{eqn:appen-proof-MDS2-00}`, lines 551–562) and Appendix A
    (`\eqref{eqn:appen-proof-MDS2-0}`–`\eqref{eqn:appen-proof-MDS2-2}`, lines 820–861):
    `code1FullGroups`, `code1ColSet_card_ge`, `exists_code1ColSet_card_eq`,
    `code1_min_colSet_card`.
  - Lemma 5 (`\label{lemma:J_a}`, lines 566–572) and Appendix B (`\eqref{eqn:W-pert}`–
    `\eqref{eqn:m_sec-2}`, lines 862–970): `code1W1`, `code1W2`, `code1W3`,
    `code1_eq_zero_on_activeCols`.

## Formalization Notes

1. **Syntactic unreduced column index in $\mathcal{U}^{(a)}$ and $\mathcal{J}^{(a)}(j)$ (lines
   535–537 vs. Appendices A–B, lines 826–962)**: Defining $\mathcal{U}^{(a)} \subseteq
   \{0, \ldots, (g + 1)s - 1\}$ via matrix-set membership in $\{\mathbf{L}_j\mathbf{\Psi}\}$ with
   $\mathbf{L}_j$ reduced modulo $k + r$ (`\eqref{eqn:L}`) conflates $j$ and $j - (k + r)$
   whenever $s \nmid (k + r)$ ($\mathbf{L}_{k + r} = \mathbf{L}_0$). Following Appendices A–B,
   `code1ColSet` and `code1ColFiber` track the unreduced syntactic index $v_h s + w < (g + 1)s$.
2. **Global vs. single-row kernel hypothesis in Lemma 5 (line 568 vs. Appendix B, lines
   917–961)**: Lemma 5 states $\mathbf{H}''^{(a)}\mathbf{x} = \mathbf{0} \implies \mathbf{x}_t =
   \mathbf{0}$ on $\mathcal{J}^{(a)}$ for a single $a$, whereas Appendix B invokes
   $\mathbf{H}''^{(a')}\mathbf{x} = \mathbf{0}$ at $a' = a(v_h, u_h)$ and $a' = a(v_h, \alpha)$
   from $\mathbf{H}''\mathbf{x} = \mathbf{0}$ (`\eqref{eqn:mK''=0}`).
   `code1_eq_zero_on_activeCols` assumes the global block-row kernel hypothesis.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2511_09251

/-! ### 1. Block Row Permutation, Submatrices, and Base Column Vectors -/

section BlockPermutation

/-- Arithmetic row-permutation index `i = r * j - (r * l' - 1) * (j / l')`. -/
@[expose] def code1PermIdx (r l' j : ℕ) : ℕ := r * j - (r * l' - 1) * (j / l')

/-- Defining formula for `code1PermIdx`. -/
theorem code1PermIdx_def (r l' j : ℕ) :
    code1PermIdx r l' j = r * j - (r * l' - 1) * (j / l') := by rfl

/-- Bijection on `Fin (r * l')` swapping `(i, a) : Fin r × Fin l'` into
`(a, i) : Fin l' × Fin r`. -/
def code1RowPermEquiv (r l' : ℕ) : Fin (r * l') ≃ Fin (r * l') :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin r) (Fin l')).trans
    (finProdFinEquiv.trans (finCongr (mul_comm l' r))))

/-- Defining formula for `code1RowPermEquiv`. -/
theorem code1RowPermEquiv_def (r l' : ℕ) :
    code1RowPermEquiv r l' = finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin r) (Fin l')).trans
      (finProdFinEquiv.trans (finCongr (mul_comm l' r)))) := by rfl

/-- Underlying natural-number formula `(code1RowPermEquiv r l' j).1 = code1PermIdx r l' j.1`. -/
@[simp, grind =]
theorem code1RowPermEquiv_val (r l' : ℕ) (j : Fin (r * l')) :
    (code1RowPermEquiv r l' j).1 = r * j.1 - (r * l' - 1) * (j.1 / l') := by
  have hrl : 1 ≤ r * l' := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le j.1) j.2)
  have hsub : (r * l' - 1) * (j.1 / l') + j.1 / l' = r * l' * (j.1 / l') := by
    rw [← add_one_mul, Nat.sub_add_cancel hrl]
  have hrj : r * j.1 = (r * l' - 1) * (j.1 / l') + (j.1 / l' + r * (j.1 % l')) := by
    calc
      r * j.1 = r * (l' * (j.1 / l') + j.1 % l') := by rw [Nat.div_add_mod]
      _ = r * l' * (j.1 / l') + r * (j.1 % l') := by ring
      _ = (r * l' - 1) * (j.1 / l') + (j.1 / l' + r * (j.1 % l')) := by rw [← hsub]; ring
  change j.1 / l' + r * (j.1 % l') = r * j.1 - (r * l' - 1) * (j.1 / l')
  rw [hrj, Nat.add_sub_cancel_left]

/-- Block entry `P_{i, j}` of the `(r * l') × (r * l')` block permutation matrix `P`. -/
def code1PermBlock (F : Type*) [Zero F] [One F] (r l' m : ℕ) (i j : Fin (r * l')) :
    Matrix (Fin m) (Fin m) F := if i = code1RowPermEquiv r l' j then 1 else 0

/-- Defining formula for `code1PermBlock`. -/
theorem code1PermBlock_def (F : Type*) [Zero F] [One F] (r l' m : ℕ) (i j : Fin (r * l')) :
    code1PermBlock F r l' m i j = if i = code1RowPermEquiv r l' j then 1 else 0 := by rfl

/-- When `1 ≤ m` over a nontrivial semiring, `P_{i, j} = I_m` iff
`i = r * j - (r * l' - 1) * (j / l')`. -/
theorem code1PermBlock_eq_one_iff {F : Type*} [Semiring F] [Nontrivial F] {r l' m : ℕ}
    (hm : 1 ≤ m) (i j : Fin (r * l')) :
    code1PermBlock F r l' m i j = 1 ↔ i.1 = r * j.1 - (r * l' - 1) * (j.1 / l') := by
  rw [code1PermBlock_def]
  have hone_ne : (1 : Matrix (Fin m) (Fin m) F) ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 ⟨0, hm⟩) ⟨0, hm⟩; simp at h00
  split_ifs with heq
  · exact ⟨fun _ ↦ by rw [heq, code1RowPermEquiv_val], fun _ ↦ rfl⟩
  · refine ⟨fun h01 ↦ absurd h01.symm hone_ne, fun hval ↦ absurd (Fin.ext ?_) heq⟩
    rwa [code1RowPermEquiv_val]

/-- Flattened `(r * l') × (r * l')` block-matrix representation of `H'` for selected `cols`. -/
def code1SubmatrixBlock {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) (row col : Fin (r * code1GridLen k r s)) :
    Matrix (Fin m) (Fin m) F :=
  code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ (finProdFinEquiv.symm row).1
    (cols (finProdFinEquiv.symm col).1) (finProdFinEquiv.symm row).2 (finProdFinEquiv.symm col).2

/-- Defining formula for `code1SubmatrixBlock`. -/
theorem code1SubmatrixBlock_def {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) (row col : Fin (r * code1GridLen k r s)) :
    code1SubmatrixBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols row col =
      code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ (finProdFinEquiv.symm row).1
        (cols (finProdFinEquiv.symm col).1) (finProdFinEquiv.symm row).2
        (finProdFinEquiv.symm col).2 := by rfl

/-- Row-permuted `(r * l') × (r * l')` block matrix `H'' = P * H'`. -/
def code1PermutedSubmatrixBlock {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) (idx col : Fin (r * code1GridLen k r s)) :
    Matrix (Fin m) (Fin m) F :=
  ∑ j : Fin (r * code1GridLen k r s), code1PermBlock F r (code1GridLen k r s) m idx j *
    code1SubmatrixBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols j col

/-- Evaluating `code1PermutedSubmatrixBlock` via `(code1RowPermEquiv r l').symm`. -/
@[simp]
theorem code1PermutedSubmatrixBlock_apply {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) (idx col : Fin (r * code1GridLen k r s)) :
    code1PermutedSubmatrixBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols idx col =
      code1SubmatrixBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols
        ((code1RowPermEquiv r (code1GridLen k r s)).symm idx) col := by
  change ∑ j, _ = _
  set e := code1RowPermEquiv r (code1GridLen k r s)
  refine Finset.sum_eq_single (e.symm idx) (fun j _ hj ↦ ?_)
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem) |>.trans ?_
  · have hne : idx ≠ e j := fun h ↦ hj ((e.symm_apply_eq).mpr h).symm
    rw [code1PermBlock_def, ite_eq_right hne, zero_mul]
  · rw [code1PermBlock_def, ite_eq_left (e.apply_symm_apply idx).symm, one_mul]

/-- The `a`-th `r × (r * l')` block-row slice `H''^{(a)}` of `H''`. -/
def code1SubmatrixBlockRow {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) (a : Fin (code1GridLen k r s)) (i : Fin r)
    (col : Fin (r * code1GridLen k r s)) : Matrix (Fin m) (Fin m) F :=
  code1PermutedSubmatrixBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols
    (finCongr (mul_comm (code1GridLen k r s) r) (finProdFinEquiv (a, i))) col

/-- Defining formula for `code1SubmatrixBlockRow`. -/
theorem code1SubmatrixBlockRow_def {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) (a : Fin (code1GridLen k r s)) (i : Fin r)
    (col : Fin (r * code1GridLen k r s)) :
    code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col =
      code1PermutedSubmatrixBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols
        (finCongr (mul_comm (code1GridLen k r s) r) (finProdFinEquiv (a, i))) col := by rfl

/-- Evaluating `code1SubmatrixBlockRow` at row `i` and column `finProdFinEquiv (h, b)`. -/
@[simp]
theorem code1SubmatrixBlockRow_eq {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) (a b : Fin (code1GridLen k r s)) (i h : Fin r) :
    code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i (finProdFinEquiv (h, b)) =
      code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a b := by
  simp [code1SubmatrixBlockRow_def, code1PermutedSubmatrixBlock_apply, code1RowPermEquiv_def,
    code1SubmatrixBlock_def]

/-- Equivalence between `H' x = 0` and the slicewise equations `H''^{(a)} x = 0`. -/
theorem code1PermutedSubmatrix_kernel_iff {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) (x : Fin (r * code1GridLen k r s) → Fin m → F) :
    (∀ row : Fin (r * code1GridLen k r s),
      ∑ col : Fin (r * code1GridLen k r s),
        code1SubmatrixBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols row col *ᵥ x col = 0) ↔
      (∀ (a : Fin (code1GridLen k r s)) (i : Fin r),
        ∑ col : Fin (r * code1GridLen k r s),
          code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col *ᵥ x col = 0) := by
  constructor
  · intro hker a i
    rw [Finset.sum_congr rfl fun col _ ↦ by
      rw [code1SubmatrixBlockRow_def, code1PermutedSubmatrixBlock_apply]]
    exact hker _
  · intro hslice row
    let e := code1RowPermEquiv r (code1GridLen k r s)
    let p := finProdFinEquiv.symm (finCongr (mul_comm r (code1GridLen k r s)) (e row))
    have h := hslice p.1 p.2
    have hcast : finCongr (mul_comm (code1GridLen k r s) r) (finProdFinEquiv (p.1, p.2)) =
        e row := by
      rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
      exact Fin.ext rfl
    have hrow : e.symm (finCongr (mul_comm (code1GridLen k r s) r)
        (finProdFinEquiv (p.1, p.2))) = row := by
      rw [hcast, e.symm_apply_apply]
    rwa [Finset.sum_congr rfl fun col _ ↦ by
      rw [code1SubmatrixBlockRow_def, code1PermutedSubmatrixBlock_apply, hrow]] at h

/-- Base-code block-column vector `L_j` whose `i`-th `m × m` block is `A_{i, j % (k + r)}`. -/
def code1BaseColVec {F : Type*} (K k r m : ℕ) (hkr : 0 < k + r) (hkK : k ≤ K)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (j : ℕ) (i : Fin r) :
    Matrix (Fin m) (Fin m) F :=
  A i ⟨j % (k + r), lt_of_lt_of_le (Nat.mod_lt j hkr) (Nat.add_le_add_right hkK r)⟩

/-- Defining formula for `code1BaseColVec`. -/
theorem code1BaseColVec_def {F : Type*} (K k r m : ℕ) (hkr : 0 < k + r) (hkK : k ≤ K)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (j : ℕ) (i : Fin r) :
    code1BaseColVec K k r m hkr hkK A j i =
      A i ⟨j % (k + r), lt_of_lt_of_le (Nat.mod_lt j hkr) (Nat.add_le_add_right hkK r)⟩ := by rfl

end BlockPermutation

/-! ### 2. Syntactic Column-Index Sets, Active Columns, and Fiber Partition -/

section ActiveColumns

/-- Digit replacement on `Fin (code1GridLen k r s)` at position `c.1 / s`. -/
def code1Replace {k r s : ℕ} (hs : 1 ≤ s) (a : Fin (code1GridLen k r s))
    (c : Fin (k + r)) (w : Fin s) : Fin (code1GridLen k r s) :=
  finReplaceDigit a ⟨c.1 / s, div_lt_code1Exponent hs c.2⟩ w

/-- Defining formula for `code1Replace`. -/
theorem code1Replace_def {k r s : ℕ} (hs : 1 ≤ s) (a : Fin (code1GridLen k r s))
    (c : Fin (k + r)) (w : Fin s) :
    code1Replace hs a c w = finReplaceDigit a ⟨c.1 / s, div_lt_code1Exponent hs c.2⟩ w := by rfl

@[simp]
private lemma sDigit_code1Replace_self {k r s : ℕ} (hs : 1 ≤ s) (a : Fin (code1GridLen k r s))
    (c : Fin (k + r)) (w : Fin s) :
    sDigit s (code1Replace hs a c w).1 (c.1 / s) = w.1 :=
  sDigit_finReplaceDigit_self a ⟨c.1 / s, div_lt_code1Exponent hs c.2⟩ w

private lemma sDigit_code1Replace_ne {k r s : ℕ} (hs : 1 ≤ s) (a : Fin (code1GridLen k r s))
    (c : Fin (k + r)) {v : ℕ} (hv : v ≠ c.1 / s) (w : Fin s) :
    sDigit s (code1Replace hs a c w).1 v = sDigit s a.1 v :=
  sDigit_finReplaceDigit_ne a ⟨c.1 / s, div_lt_code1Exponent hs c.2⟩ hv w

private lemma code1Replace_eq_self {k r s : ℕ} (hs : 1 ≤ s) (a : Fin (code1GridLen k r s))
    (c : Fin (k + r)) {w : Fin s} (hw : w.1 = sDigit s a.1 (c.1 / s)) :
    code1Replace hs a c w = a :=
  Fin.ext (by change replaceDigit s a.1 (c.1 / s) w.1 = a.1; rw [hw, replaceDigit_self])

private lemma code1Replace_idem {k r s : ℕ} (hs : 1 ≤ s) (a : Fin (code1GridLen k r s))
    {c₁ c₂ : Fin (k + r)} (hv : c₁.1 / s = c₂.1 / s) (w₁ w₂ : Fin s) :
    code1Replace hs (code1Replace hs a c₁ w₁) c₂ w₂ = code1Replace hs a c₂ w₂ :=
  Fin.ext (by
    change replaceDigit s (replaceDigit s a.1 (c₁.1 / s) w₁.1) (c₂.1 / s) w₂.1 =
      replaceDigit s a.1 (c₂.1 / s) w₂.1
    rw [hv, replaceDigit_idem w₁.2])

/-- Every node index `j < k + r` is strictly below `((k + r) / s + 1) * s` when `1 ≤ s`. -/
theorem code1_lt_group_succ_mul {k r s j : ℕ} (hs : 1 ≤ s) (hj : j < k + r) :
    j < ((k + r) / s + 1) * s := by
  have := Nat.div_add_mod (k + r) s; have := Nat.mod_lt (k + r) hs
  have : ((k + r) / s + 1) * s = s * ((k + r) / s) + s := by ring
  omega

/-- Every group-offset index `(c.1 / s) * s + w.1` is strictly below `((k + r) / s + 1) * s`. -/
theorem code1_group_add_lt {k r s : ℕ} (c : Fin (k + r)) (w : Fin s) :
    (c.1 / s) * s + w.1 < ((k + r) / s + 1) * s := by
  calc
    (c.1 / s) * s + w.1 < (c.1 / s) * s + s := Nat.add_lt_add_left w.2 _
    _ = (c.1 / s + 1) * s := by ring
    _ ≤ ((k + r) / s + 1) * s :=
      Nat.mul_le_mul_right s (Nat.add_le_add_right (Nat.div_le_div_right c.2.le) 1)

/-- Syntactic unreduced column indices contributed by selected node `h : Fin r` in block row
`a`. -/
def code1NodeColSet (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) (h : Fin r) : Finset (Fin (((k + r) / s + 1) * s)) :=
  if sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s then
    Finset.univ.image fun w : Fin s ↦ ⟨((cols h).1 / s) * s + w.1, code1_group_add_lt (cols h) w⟩
  else {⟨(cols h).1, code1_lt_group_succ_mul hs (cols h).2⟩}

/-- Defining formula for `code1NodeColSet`. -/
theorem code1NodeColSet_def (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) (h : Fin r) :
    code1NodeColSet k r s hs cols a h =
      if sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s then
        Finset.univ.image fun w : Fin s ↦
          ⟨((cols h).1 / s) * s + w.1, code1_group_add_lt (cols h) w⟩
      else {⟨(cols h).1, code1_lt_group_succ_mul hs (cols h).2⟩} := by rfl

/-- Syntactic unreduced column-index set `U^{(a)} ⊆ Fin (((k + r) / s + 1) * s)`. -/
def code1ColSet (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) : Finset (Fin (((k + r) / s + 1) * s)) :=
  Finset.univ.biUnion (code1NodeColSet k r s hs cols a)

/-- Defining formula for `code1ColSet`. -/
theorem code1ColSet_def (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) :
    code1ColSet k r s hs cols a = Finset.univ.biUnion (code1NodeColSet k r s hs cols a) := by rfl

/-- Active block-column set `J^{(a)} ⊆ Fin r × Fin l'` of `H''^{(a)}`. -/
def code1ActiveCols (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) : Finset (Fin r × Fin (code1GridLen k r s)) :=
  Finset.univ.biUnion fun h : Fin r ↦
    if sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s then
      Finset.univ.image fun w : Fin s ↦ (h, code1Replace hs a (cols h) w)
    else {(h, a)}

/-- Defining formula for `code1ActiveCols`. -/
theorem code1ActiveCols_def (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) :
    code1ActiveCols k r s hs cols a =
      Finset.univ.biUnion fun h : Fin r ↦
        if sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s then
          Finset.univ.image fun w : Fin s ↦ (h, code1Replace hs a (cols h) w)
        else {(h, a)} := by rfl

/-- Every diagonal block column `(h, a)` belongs to `code1ActiveCols k r s hs cols a`. -/
theorem mem_code1ActiveCols_diag {k r s : ℕ} (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) (h : Fin r) :
    (h, a) ∈ code1ActiveCols k r s hs cols a := by
  rw [code1ActiveCols_def, Finset.mem_biUnion]
  refine ⟨h, Finset.mem_univ h, ?_⟩
  split_ifs with ha
  · exact Finset.mem_image.mpr ⟨⟨(cols h).1 % s, Nat.mod_lt _ hs⟩, Finset.mem_univ _,
      Prod.ext rfl (code1Replace_eq_self hs a (cols h) ha.symm)⟩
  · exact Finset.mem_singleton_self (h, a)

/-- Complete union identity: the union of `code1ActiveCols` over all `a : Fin l'` is `univ`. -/
theorem biUnion_code1ActiveCols_eq_univ (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r)) :
    (Finset.univ : Finset (Fin (code1GridLen k r s))).biUnion
      (code1ActiveCols k r s hs cols) = Finset.univ := by
  ext ⟨h, b⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨b, mem_code1ActiveCols_diag hs cols b h⟩

/-- Syntactic unreduced column index attached to block column `p = (h, b)` in block row `a`. -/
def code1ActiveColIdx (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) (p : Fin r × Fin (code1GridLen k r s)) :
    Fin (((k + r) / s + 1) * s) :=
  if p.2 = a then ⟨(cols p.1).1, code1_lt_group_succ_mul hs (cols p.1).2⟩
  else ⟨((cols p.1).1 / s) * s + sDigit s p.2.1 ((cols p.1).1 / s),
    code1_group_add_lt (cols p.1) ⟨sDigit s p.2.1 ((cols p.1).1 / s), sDigit_lt hs⟩⟩

/-- Defining formula for `code1ActiveColIdx`. -/
theorem code1ActiveColIdx_def (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) (p : Fin r × Fin (code1GridLen k r s)) :
    code1ActiveColIdx k r s hs cols a p =
      if p.2 = a then ⟨(cols p.1).1, code1_lt_group_succ_mul hs (cols p.1).2⟩
      else ⟨((cols p.1).1 / s) * s + sDigit s p.2.1 ((cols p.1).1 / s),
        code1_group_add_lt (cols p.1) ⟨sDigit s p.2.1 ((cols p.1).1 / s), sDigit_lt hs⟩⟩ := by rfl

private lemma code1ActiveColIdx_replace {k r s : ℕ} (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) (h : Fin r)
    (ha : sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s) (w : Fin s) :
    code1ActiveColIdx k r s hs cols a (h, code1Replace hs a (cols h) w) =
      ⟨((cols h).1 / s) * s + w.1, code1_group_add_lt (cols h) w⟩ := by
  rw [code1ActiveColIdx_def]
  split_ifs with hba
  · have hdig : w.1 = (cols h).1 % s := by
      have hd := congrArg (fun z : Fin (code1GridLen k r s) ↦ sDigit s z.1 ((cols h).1 / s)) hba
      dsimp only at hd
      rwa [sDigit_code1Replace_self, ha] at hd
    exact Fin.ext (by dsimp only; rw [hdig, mul_comm ((cols h).1 / s) s, Nat.div_add_mod])
  · exact Fin.ext (by dsimp only; rw [sDigit_code1Replace_self])

/-- Image of `code1ActiveCols` under `code1ActiveColIdx` equals `code1ColSet`. -/
theorem code1ActiveCols_image_idx (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) :
    (code1ActiveCols k r s hs cols a).image (code1ActiveColIdx k r s hs cols a) =
      code1ColSet k r s hs cols a := by
  rw [code1ActiveCols_def, code1ColSet_def, Finset.biUnion_image]
  refine Finset.biUnion_congr rfl fun h _ ↦ ?_
  rw [code1NodeColSet_def]
  split_ifs with ha
  · rw [Finset.image_image]
    exact Finset.image_congr fun w _ ↦ code1ActiveColIdx_replace hs cols a h ha w
  · simp [code1ActiveColIdx_def]

/-- Active column fiber `J^{(a)}(j) ⊆ J^{(a)}` associated with syntactic column index `j`. -/
def code1ColFiber (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) (j : Fin (((k + r) / s + 1) * s)) :
    Finset (Fin r × Fin (code1GridLen k r s)) :=
  (code1ActiveCols k r s hs cols a).filter (fun p ↦ code1ActiveColIdx k r s hs cols a p = j)

/-- Defining formula for `code1ColFiber`. -/
theorem code1ColFiber_def (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) (j : Fin (((k + r) / s + 1) * s)) :
    code1ColFiber k r s hs cols a j =
      (code1ActiveCols k r s hs cols a).filter
        (fun p ↦ code1ActiveColIdx k r s hs cols a p = j) := by rfl

/-- Partition identity: `J^{(a)}` is the union of `J^{(a)}(j)` over `j ∈ U^{(a)}`. -/
theorem code1ActiveCols_eq_biUnion_fiber (k r s : ℕ) (hs : 1 ≤ s)
    (cols : Fin r → Fin (k + r)) (a : Fin (code1GridLen k r s)) :
    (code1ColSet k r s hs cols a).biUnion (code1ColFiber k r s hs cols a) =
      code1ActiveCols k r s hs cols a := by
  rw [← code1ActiveCols_image_idx k r s hs cols a]
  ext p
  simp only [code1ColFiber_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨_, ⟨p, hp, rfl⟩, hp, rfl⟩⟩

/-- Distinct syntactic indices `j₁ ≠ j₂` have disjoint fibers `J^{(a)}(j₁)` and `J^{(a)}(j₂)`. -/
theorem pairwiseDisjoint_code1ColFiber (k r s : ℕ) (hs : 1 ≤ s)
    (cols : Fin r → Fin (k + r)) (a : Fin (code1GridLen k r s)) :
    (Set.univ : Set (Fin (((k + r) / s + 1) * s))).PairwiseDisjoint
      (code1ColFiber k r s hs cols a) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- For strictly monotone `cols` and every `j ∈ U^{(a)}`, `J^{(a)}(j)` has cardinality `1` or
`2`. -/
theorem card_code1ColFiber_eq_one_or_two {k r s : ℕ} (hs : 1 ≤ s)
    {cols : Fin r → Fin (k + r)} (hcols : StrictMono cols)
    (a : Fin (code1GridLen k r s)) {j : Fin (((k + r) / s + 1) * s)}
    (hj : j ∈ code1ColSet k r s hs cols a) :
    (code1ColFiber k r s hs cols a j).card = 1 ∨
      (code1ColFiber k r s hs cols a j).card = 2 := by
  set F := code1ColFiber k r s hs cols a j
  have hne : F.Nonempty := by
    rcases Finset.mem_image.mp (code1ActiveCols_image_idx k r s hs cols a ▸ hj) with ⟨p, hp, rfl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hsplit : F.card = (F.filter (fun p ↦ p.2 = a)).card + (F.filter (fun p ↦ p.2 ≠ a)).card :=
    (Finset.card_filter_add_card_filter_not
      (fun p : Fin r × Fin (code1GridLen k r s) ↦ p.2 = a)).symm
  have hdiag_le : (F.filter (fun p ↦ p.2 = a)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
    obtain ⟨hf₁, hb₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hf₂, hb₂⟩ := Finset.mem_filter.mp hp₂
    have hi₁ := (Finset.mem_filter.mp hf₁).2; rw [code1ActiveColIdx_def, ite_eq_left hb₁] at hi₁
    have hi₂ := (Finset.mem_filter.mp hf₂).2; rw [code1ActiveColIdx_def, ite_eq_left hb₂] at hi₂
    have hc := congrArg Fin.val (hi₁.trans hi₂.symm)
    exact Prod.ext (hcols.injective (Fin.ext hc)) (hb₁.trans hb₂.symm)
  have hoff_uniq : ∀ p ∈ F.filter (fun p ↦ p.2 ≠ a),
      (cols p.1).1 = (j.1 / s) * s + sDigit s a.1 (j.1 / s) ∧
        p.2 = code1Replace hs a (cols p.1) ⟨j.1 % s, Nat.mod_lt _ hs⟩ := by
    intro p hp
    obtain ⟨hf, hne_a⟩ := Finset.mem_filter.mp hp
    obtain ⟨hact, hidx⟩ := Finset.mem_filter.mp hf
    rcases Finset.mem_biUnion.mp (code1ActiveCols_def k r s hs cols a ▸ hact) with ⟨h, _, hh⟩
    split_ifs at hh with ha
    · rcases Finset.mem_image.mp hh with ⟨w, _, hpw⟩
      have hp1 : p.1 = h := (congrArg Prod.fst hpw).symm
      have hp2 : p.2 = code1Replace hs a (cols p.1) w := by
        rw [hp1]; exact (congrArg Prod.snd hpw).symm
      have hval : ((cols p.1).1 / s) * s + w.1 = j.1 := by
        have hp_eq : p = (p.1, code1Replace hs a (cols p.1) w) := Prod.ext rfl hp2
        have ha' : sDigit s a.1 ((cols p.1).1 / s) = (cols p.1).1 % s := hp1 ▸ ha
        rw [hp_eq, code1ActiveColIdx_replace hs cols a p.1 ha' w] at hidx
        exact congrArg Fin.val hidx
      have hv_eq : (cols p.1).1 / s = j.1 / s := by
        rw [← hval, add_comm (((cols p.1).1 / s) * s) w.1, Nat.add_mul_div_right _ _ hs,
          Nat.div_eq_of_lt w.2, zero_add]
      have hw_eq : w = ⟨j.1 % s, Nat.mod_lt _ hs⟩ := Fin.ext (by
        dsimp only
        rw [← hval, add_comm (((cols p.1).1 / s) * s) w.1, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt w.2])
      have ha' : sDigit s a.1 ((cols p.1).1 / s) = (cols p.1).1 % s := hp1 ▸ ha
      refine ⟨?_, hp2.trans (congrArg _ hw_eq)⟩
      rw [← Nat.div_add_mod (cols p.1).1 s, mul_comm, ← ha', hv_eq]
    · exact absurd (congrArg Prod.snd (Finset.mem_singleton.mp hh)) hne_a
  have hoff_le : (F.filter (fun p ↦ p.2 ≠ a)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
    obtain ⟨hc₁, hb₁⟩ := hoff_uniq p₁ hp₁
    obtain ⟨hc₂, hb₂⟩ := hoff_uniq p₂ hp₂
    have hp1_eq : p₁.1 = p₂.1 := hcols.injective (Fin.ext (hc₁.trans hc₂.symm))
    exact Prod.ext hp1_eq (by rw [hb₁, hb₂, hp1_eq])
  have hpos : 1 ≤ F.card := Finset.card_pos.mpr hne
  omega

/-- Every block column outside `code1ActiveCols` vanishes identically in row `a`. -/
theorem code1BlockEntry_eq_zero_of_not_mem_code1ActiveCols {F : Type*} [Field F]
    {K k r s m : ℕ} (hs : 1 ≤ s) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) {p : Fin r × Fin (code1GridLen k r s)}
    (hp : p ∉ code1ActiveCols k r s hs cols a) (i : Fin r) :
    code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p.1) a p.2 = 0 := by
  by_cases ha : sDigit s a.1 ((cols p.1).1 / s) = (cols p.1).1 % s
  · refine code1BlockEntry_eq_zero_of_not_replace hs A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p.1) fun w hbw ↦ hp ?_
    rw [code1ActiveCols_def, Finset.mem_biUnion]
    exact ⟨p.1, Finset.mem_univ _, ite_eq_left ha ▸ Finset.mem_image.mpr
      ⟨w, Finset.mem_univ w, Prod.ext rfl (code1Replace_def hs a (cols p.1) w ▸ hbw.symm)⟩⟩
  · refine code1BlockEntry_eq_zero_of_ne_diag A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p.1) ha fun hba ↦ hp ?_
    have hp_eq : p = (p.1, a) := Prod.ext rfl hba
    rw [hp_eq]
    exact mem_code1ActiveCols_diag hs cols a p.1

/-- Every active block column `p ∈ code1ActiveCols` has the form `L_j * Ψ` for
`Ψ ∈ {1, Ψ₁, Ψ₂, Ψ₃, Ψ₄}` with `j = code1ActiveColIdx`. -/
theorem code1BlockEntry_mem_baseColVec_mul {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) {p : Fin r × Fin (code1GridLen k r s)}
    (hp : p ∈ code1ActiveCols k r s hs cols a) :
    have hkr : 0 < k + r := lt_of_le_of_lt (Nat.zero_le (cols p.1).1) (cols p.1).2
    ∃ Ψ ∈ ({(1 : Matrix (Fin m) (Fin m) F), Ψ₁, Ψ₂, Ψ₃, Ψ₄} : Set (Matrix (Fin m) (Fin m) F)),
      ∀ i : Fin r, code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p.1) a p.2 =
        code1BaseColVec K k r m hkr hkK A (code1ActiveColIdx k r s hs cols a p).1 i * Ψ := by
  rcases p with ⟨h, b⟩
  rcases Finset.mem_biUnion.mp (code1ActiveCols_def k r s hs cols a ▸ hp) with ⟨h', _, hh'⟩
  split_ifs at hh' with ha
  · rcases Finset.mem_image.mp hh' with ⟨w, _, heq⟩
    have hh_eq : h = h' := (congrArg Prod.fst heq).symm
    have hb : b = code1Replace hs a (cols h') w := (congrArg Prod.snd heq).symm
    rw [hh_eq, hb]
    have hidx := code1ActiveColIdx_replace hs cols a h' ha w
    have hsub : (cols h').1 - (cols h').1 % s + w.1 = ((cols h').1 / s) * s + w.1 := by
      have := Nat.div_add_mod (cols h').1 s; have := mul_comm s ((cols h').1 / s); omega
    rcases lt_trichotomy w.1 ((cols h').1 % s) with hlt | hw_eq | hgt
    · refine ⟨Ψ₃, by simp, fun i ↦ ?_⟩
      have hblk : code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h') a
          (code1Replace hs a (cols h') w) =
          A i ⟨(cols h').1 - (cols h').1 % s + w.1, code1_colIdx_lt_of_lt hkK (cols h').2 hlt⟩ *
            Ψ₃ :=
        code1BlockEntry_replace_lt hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h') a ha w hlt
      rw [hblk, hidx, code1BaseColVec_def]
      have hlt_kr : ((cols h').1 / s) * s + w.1 < k + r := by
        have := (cols h').2; have := Nat.mod_le (cols h').1 s; omega
      exact congrArg (· * Ψ₃)
        (congrArg (A i) (Fin.ext (hsub.trans (Nat.mod_eq_of_lt hlt_kr).symm)))
    · refine ⟨1, by simp, fun i ↦ ?_⟩
      have hba := code1Replace_eq_self hs a (cols h') (hw_eq.trans ha.symm)
      rw [hba, code1BlockEntry_diag_eq hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h') a ha,
        code1ActiveColIdx_def, ite_eq_left rfl, code1BaseColVec_def, mul_one]
      exact congrArg (A i) (Fin.ext (Nat.mod_eq_of_lt (cols h').2).symm)
    · refine ⟨Ψ₄, by simp, fun i ↦ ?_⟩
      have hblk : code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h') a
          (code1Replace hs a (cols h') w) =
          A i ⟨((cols h').1 - (cols h').1 % s + w.1) % (k + r),
            code1_colIdx_mod_lt hkK (cols h').2⟩ * Ψ₄ :=
        code1BlockEntry_replace_gt_last hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h') a ha w hgt
      rw [hblk, hidx, code1BaseColVec_def]
      exact congrArg (· * Ψ₄) (congrArg (A i) (Fin.ext (congrArg (· % (k + r)) hsub)))
  · have hhb := Finset.mem_singleton.mp hh'
    have hh_eq : h = h' := congrArg Prod.fst hhb
    have hb_eq : b = a := congrArg Prod.snd hhb
    rw [hh_eq, hb_eq]
    by_cases hlt : sDigit s a.1 ((cols h').1 / s) < (cols h').1 % s
    · refine ⟨Ψ₁, by simp, fun i ↦ ?_⟩
      rw [code1BlockEntry_diag_lt hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h') a hlt,
        code1ActiveColIdx_def, ite_eq_left rfl, code1BaseColVec_def]
      exact congrArg (· * Ψ₁) (congrArg (A i) (Fin.ext (Nat.mod_eq_of_lt (cols h').2).symm))
    · refine ⟨Ψ₂, by simp, fun i ↦ ?_⟩
      rw [code1BlockEntry_diag_gt hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h') a (by omega),
        code1ActiveColIdx_def, ite_eq_left rfl, code1BaseColVec_def]
      exact congrArg (· * Ψ₂) (congrArg (A i) (Fin.ext (Nat.mod_eq_of_lt (cols h').2).symm))

/-- Nonzero-matrix characterization of `code1ActiveCols`: when `1 ≤ m`, `k ≤ K`, `A` is MDS, and
`Ψ₁..Ψ₄` have rank `m`, block column `p` of `H''^{(a)}` is nonzero iff `p ∈ code1ActiveCols`. -/
theorem mem_code1ActiveCols_iff_exists_ne_zero {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hm : 1 ≤ m) (hkK : k ≤ K)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (cols : Fin r → Fin (k + r)) (a : Fin (code1GridLen k r s))
    (p : Fin r × Fin (code1GridLen k r s)) :
    p ∈ code1ActiveCols k r s hs cols a ↔
      ∃ i : Fin r, code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p.1) a p.2 ≠ 0 := by
  constructor
  · intro hp
    by_contra hzero; push Not at hzero
    obtain ⟨Ψ, hΨset, hΨeq⟩ := code1BlockEntry_mem_baseColVec_mul hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a hp
    have hkr : 0 < k + r := lt_of_le_of_lt (Nat.zero_le (cols p.1).1) (cols p.1).2
    have hΨrk : Ψ.rank = m := by
      rcases hΨset with rfl | rfl | rfl | rfl | rfl
      · exact (rank_eq_of_mulVec_eq_zero fun v hv ↦ by simpa using hv).trans (by simp)
      · exact hΨ₁
      · exact hΨ₂
      · exact hΨ₃
      · exact hΨ₄
    let e0 : Fin m → F := Pi.single ⟨0, hm⟩ 1
    have he0 : e0 ≠ 0 := fun h0 ↦
      (one_ne_zero (α := F)) (by simpa [e0] using congrFun h0 ⟨0, hm⟩)
    let y : Fin m → F := Ψ *ᵥ e0
    have hy_ne : y ≠ 0 := fun hy0 ↦ he0 (mulVec_eq_zero_of_rank_eq (by simpa using hΨrk) hy0)
    let col0 : Fin (K + r) := ⟨(code1ActiveColIdx k r s hs cols a p).1 % (k + r),
      lt_of_lt_of_le (Nat.mod_lt _ hkr) (Nat.add_le_add_right hkK r)⟩
    have hr_pos : 1 ≤ r := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le p.1.1) p.1.2)
    obtain ⟨S, hcolS, hScard⟩ :=
      Finset.exists_superset_card_eq (s := ({col0} : Finset (Fin (K + r))))
        (by simpa using hr_pos) (by simp)
    let oiso : Fin r ≃o S := S.orderIsoOfFin hScard
    let p0 : Fin r := oiso.symm ⟨col0, hcolS (Finset.mem_singleton_self col0)⟩
    have hsum : ∀ i : Fin r, ∑ q : Fin r, A i (oiso q).1 *ᵥ (if q = p0 then y else 0) = 0 := by
      intro i
      have hterm : ∀ q : Fin r, A i (oiso q).1 *ᵥ (if q = p0 then y else 0) =
          if q = p0 then A i (oiso q).1 *ᵥ y else 0 := fun q ↦ by split_ifs <;> simp
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have ho : (oiso p0).1 = col0 := congrArg Subtype.val (oiso.apply_symm_apply _)
      have hi := hzero i; rw [hΨeq i, code1BaseColVec_def] at hi
      rw [ho, show y = Ψ *ᵥ e0 from rfl, Matrix.mulVec_mulVec]
      dsimp only [col0]
      rw [hi, Matrix.zero_mulVec]
    have hcol_inj : Function.Injective (fun q : Fin r ↦ (oiso q).1) :=
      fun _ _ hq ↦ oiso.injective (Subtype.ext hq)
    exact hy_ne
      (by simpa using baseCode_eq_zero_of_indexed_sum_mulVec_eq_zero hA hcol_inj hsum p0)
  · rintro ⟨i, hi⟩
    by_contra hp
    exact hi (code1BlockEntry_eq_zero_of_not_mem_code1ActiveCols hs A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a hp i)

end ActiveColumns

/-! ### 3. Minimum Column-Set Cardinality -/

section MinColSetCard

/-- Subset `K ⊆ Fin ((k + r) / s + 1)` of full `s`-element groups contained in
`Set.range cols`. -/
def code1FullGroups (k r s : ℕ) (cols : Fin r → Fin (k + r)) : Finset (Fin ((k + r) / s + 1)) :=
  Finset.univ.filter fun v ↦ ∀ w : Fin s, ∃ h : Fin r, (cols h).1 = v.1 * s + w.1

/-- Defining formula for `code1FullGroups`. -/
theorem code1FullGroups_def (k r s : ℕ) (cols : Fin r → Fin (k + r)) :
    code1FullGroups k r s cols =
      Finset.univ.filter fun v ↦ ∀ w : Fin s, ∃ h : Fin r, (cols h).1 = v.1 * s + w.1 := by rfl

/-- Every selected column `cols h` belongs to `code1ColSet` for every `a`. -/
theorem mem_code1ColSet_col {k r s : ℕ} (hs : 1 ≤ s) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) (h : Fin r) :
    ⟨(cols h).1, code1_lt_group_succ_mul hs (cols h).2⟩ ∈ code1ColSet k r s hs cols a := by
  rw [code1ColSet_def, Finset.mem_biUnion]
  refine ⟨h, Finset.mem_univ h, ?_⟩
  rw [code1NodeColSet_def]
  split_ifs with ha
  · refine Finset.mem_image.mpr ⟨⟨(cols h).1 % s, Nat.mod_lt _ hs⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by dsimp only; rw [mul_comm ((cols h).1 / s) s, Nat.div_add_mod])
  · exact Finset.mem_singleton_self _

/-- Every block row `a` satisfies `r ≤ |U^{(a)}|` when `cols` is strictly monotone. -/
theorem code1ColSet_card_ge {k r s : ℕ} (hs : 1 ≤ s) {cols : Fin r → Fin (k + r)}
    (hcols : StrictMono cols) (a : Fin (code1GridLen k r s)) :
    r ≤ (code1ColSet k r s hs cols a).card := by
  let emb : Fin r → Fin (((k + r) / s + 1) * s) :=
    fun h ↦ ⟨(cols h).1, code1_lt_group_succ_mul hs (cols h).2⟩
  have hinj : Function.Injective emb := fun x y heq ↦ by
    have hv := congrArg Fin.val heq
    exact hcols.injective (Fin.ext hv)
  have hsub : Finset.univ.image emb ⊆ code1ColSet k r s hs cols a := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨h, _, rfl⟩
    exact mem_code1ColSet_col hs cols a h
  simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub

private lemma exists_grid_forall_sDigit_eq {k r s : ℕ} (hs : 1 ≤ s)
    (d : Fin (code1Exponent k r s) → Fin s) :
    ∃ a : Fin (code1GridLen k r s),
      ∀ v : Fin (code1Exponent k r s), sDigit s a.1 v.1 = (d v).1 := by
  suffices ∀ n ≤ code1Exponent k r s, ∃ a : Fin (code1GridLen k r s),
      ∀ v : Fin (code1Exponent k r s), v.1 < n → sDigit s a.1 v.1 = (d v).1 by
    obtain ⟨a, ha⟩ := this _ le_rfl; exact ⟨a, fun v ↦ ha v v.2⟩
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨⟨0, code1GridLen_pos k r hs⟩, fun _ hv ↦ absurd hv (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le hn)
    let vn : Fin (code1Exponent k r s) := ⟨n, hn⟩
    let a' : Fin (code1GridLen k r s) := finReplaceDigit a vn (d vn)
    refine ⟨a', fun v hv ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hv) with hveq | hvlt
    · have hv' : v = vn := Fin.ext hveq; subst hv'
      exact sDigit_finReplaceDigit_self a vn (d vn)
    · rw [show a'.1 = (finReplaceDigit a vn (d vn)).1 from rfl,
        sDigit_finReplaceDigit_ne a vn (Nat.ne_of_lt hvlt) (d vn)]
      exact ha v hvlt

/-- Upper bound `code1Exponent k r s ≤ (k + r) / s + 1` when `1 ≤ s`. -/
theorem code1Exponent_le_div_succ {k r s : ℕ} (hs : 1 ≤ s) :
    code1Exponent k r s ≤ (k + r) / s + 1 := by
  rw [code1Exponent_def, ← Nat.add_div_right (k + r) hs]
  exact Nat.div_le_div_right (by omega)

/-- Existence of a digit-avoiding block-row index `a` with
`U^{(a)} = {cols 0, ..., cols (r - 1)}`. -/
theorem exists_code1ColSet_eq_image (k r s : ℕ) (hs : 1 ≤ s) (cols : Fin r → Fin (k + r)) :
    ∃ a : Fin (code1GridLen k r s),
      (∀ v : Fin (code1Exponent k r s),
        ⟨v.1, lt_of_lt_of_le v.2 (code1Exponent_le_div_succ hs)⟩ ∉ code1FullGroups k r s cols →
          ∀ h : Fin r, (cols h).1 ≠ v.1 * s + sDigit s a.1 v.1) ∧
      code1ColSet k r s hs cols a =
        Finset.univ.image fun h : Fin r ↦
          ⟨(cols h).1, code1_lt_group_succ_mul hs (cols h).2⟩ := by
  classical
  let d : Fin (code1Exponent k r s) → Fin s := fun v ↦
    if hv : ∃ w : Fin s, ∀ h : Fin r, (cols h).1 ≠ v.1 * s + w.1 then Classical.choose hv
    else ⟨0, hs⟩
  obtain ⟨a, ha⟩ := exists_grid_forall_sDigit_eq hs d
  refine ⟨a, fun v hvnot ↦ ?_, Finset.Subset.antisymm ?_ fun j hj ↦ ?_⟩
  · simp only [code1FullGroups_def, Finset.mem_filter, Finset.mem_univ, true_and] at hvnot
    push Not at hvnot
    rw [ha v]; dsimp only [d]; rw [dite_eq_left hvnot]; exact Classical.choose_spec hvnot
  · intro j hj
    rcases Finset.mem_biUnion.mp (code1ColSet_def k r s hs cols a ▸ hj) with ⟨h, _, hh⟩
    let vh : Fin (code1Exponent k r s) := ⟨(cols h).1 / s, div_lt_code1Exponent hs (cols h).2⟩
    rw [code1NodeColSet_def] at hh
    by_cases hfull : ∃ w : Fin s, ∀ p : Fin r, (cols p).1 ≠ vh.1 * s + w.1
    · have hdig_ne : sDigit s a.1 ((cols h).1 / s) ≠ (cols h).1 % s := fun heq ↦ by
        have hspec : ∀ p : Fin r, (cols p).1 ≠ vh.1 * s + (d vh).1 := by
          dsimp only [d]; rw [dite_eq_left hfull]; exact Classical.choose_spec hfull
        refine hspec h ?_
        rw [← ha vh]
        change (cols h).1 = ((cols h).1 / s) * s + sDigit s a.1 ((cols h).1 / s)
        rw [heq, mul_comm, Nat.div_add_mod]
      rw [ite_eq_right hdig_ne, Finset.mem_singleton] at hh
      exact hh ▸ Finset.mem_image_of_mem _ (Finset.mem_univ h)
    · push Not at hfull
      split_ifs at hh with hdig
      · rcases Finset.mem_image.mp hh with ⟨w, _, rfl⟩
        obtain ⟨p, hp⟩ := hfull w
        exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, Fin.ext hp⟩
      · exact Finset.mem_singleton.mp hh ▸ Finset.mem_image_of_mem _ (Finset.mem_univ h)
  · rcases Finset.mem_image.mp hj with ⟨h, _, rfl⟩
    exact mem_code1ColSet_col hs cols a h

/-- Existence of a block-row index `a` achieving `|U^{(a)}| = r`. -/
theorem exists_code1ColSet_card_eq {k r s : ℕ} (hs : 1 ≤ s) {cols : Fin r → Fin (k + r)}
    (hcols : StrictMono cols) :
    ∃ a : Fin (code1GridLen k r s), (code1ColSet k r s hs cols a).card = r := by
  obtain ⟨a, -, ha_eq⟩ := exists_code1ColSet_eq_image k r s hs cols
  let emb : Fin r → Fin (((k + r) / s + 1) * s) :=
    fun h ↦ ⟨(cols h).1, code1_lt_group_succ_mul hs (cols h).2⟩
  have hinj : Function.Injective emb := fun x y heq ↦ by
    have hv := congrArg Fin.val heq
    exact hcols.injective (Fin.ext hv)
  exact ⟨a, by rw [ha_eq, Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩

/-- Minimum cardinality of `code1ColSet` over all `0 ≤ a < l'` equals `r`. -/
theorem code1_min_colSet_card {k r s : ℕ} (hs : 1 ≤ s) {cols : Fin r → Fin (k + r)}
    (hcols : StrictMono cols) :
    (Finset.univ : Finset (Fin (code1GridLen k r s))).inf'
      ⟨⟨0, code1GridLen_pos k r hs⟩, Finset.mem_univ _⟩
      (fun a ↦ (code1ColSet k r s hs cols a).card) = r := by
  obtain ⟨a₀, ha₀⟩ := exists_code1ColSet_card_eq hs hcols
  exact le_antisymm (le_trans (Finset.inf'_le _ (Finset.mem_univ a₀)) ha₀.le)
    (Finset.le_inf' _ _ fun a _ ↦ code1ColSet_card_ge hs hcols a)

end MinColSetCard

/-! ### 4. Inductive Kernel Elimination and the MDS Property -/

section KernelEliminationAndMDS

/-- Node subset `W₁` of `Fin r` at block row `a`. -/
def code1W1 (k r s : ℕ) (cols : Fin r → Fin (k + r)) (a : Fin (code1GridLen k r s)) :
    Finset (Fin r) :=
  Finset.univ.filter fun h ↦ sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s ∨
    ¬ ∃ p : Fin r, (cols p).1 / s = (cols h).1 / s ∧
      (cols p).1 % s = sDigit s a.1 ((cols h).1 / s)

/-- Node subset `W₂` of `Fin r` at block row `a`. -/
def code1W2 (k r s : ℕ) (cols : Fin r → Fin (k + r)) (a : Fin (code1GridLen k r s)) :
    Finset (Fin r) :=
  Finset.univ.filter fun h ↦ (cols h).1 % s < sDigit s a.1 ((cols h).1 / s) ∧
    ∃ p : Fin r, (cols p).1 / s = (cols h).1 / s ∧
      (cols p).1 % s = sDigit s a.1 ((cols h).1 / s)

/-- Node subset `W₃` of `Fin r` at block row `a`. -/
def code1W3 (k r s : ℕ) (cols : Fin r → Fin (k + r)) (a : Fin (code1GridLen k r s)) :
    Finset (Fin r) :=
  Finset.univ.filter fun h ↦ sDigit s a.1 ((cols h).1 / s) < (cols h).1 % s ∧
    ∃ p : Fin r, (cols p).1 / s = (cols h).1 / s ∧
      (cols p).1 % s = sDigit s a.1 ((cols h).1 / s)

/-- `code1W1`, `code1W2`, and `code1W3` partition `Finset.univ : Finset (Fin r)`. -/
theorem code1W_union_eq_univ (k r s : ℕ) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) :
    code1W1 k r s cols a ∪ code1W2 k r s cols a ∪ code1W3 k r s cols a = Finset.univ ∧
      Disjoint (code1W1 k r s cols a) (code1W2 k r s cols a) ∧
      Disjoint (code1W1 k r s cols a) (code1W3 k r s cols a) ∧
      Disjoint (code1W2 k r s cols a) (code1W3 k r s cols a) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun h h1 h2 ↦ ?_,
    Finset.disjoint_left.mpr fun h h1 h3 ↦ ?_, Finset.disjoint_left.mpr fun h h2 h3 ↦ ?_⟩
  · ext h
    simp only [code1W1, code1W2, code1W3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases hex : ∃ p : Fin r, (cols p).1 / s = (cols h).1 / s ∧
        (cols p).1 % s = sDigit s a.1 ((cols h).1 / s)
    · rcases lt_trichotomy (sDigit s a.1 ((cols h).1 / s)) ((cols h).1 % s) with hlt | heq | hgt
      · exact Or.inr ⟨hlt, hex⟩
      · exact Or.inl (Or.inl (Or.inl heq))
      · exact Or.inl (Or.inr ⟨hgt, hex⟩)
    · exact Or.inl (Or.inl (Or.inr hex))
  · rcases (Finset.mem_filter.mp h1).2 with heq | hnot
    · have := (Finset.mem_filter.mp h2).2.1; omega
    · exact hnot (Finset.mem_filter.mp h2).2.2
  · rcases (Finset.mem_filter.mp h1).2 with heq | hnot
    · have := (Finset.mem_filter.mp h3).2.1; omega
    · exact hnot (Finset.mem_filter.mp h3).2.2
  · have := (Finset.mem_filter.mp h2).2.1; have := (Finset.mem_filter.mp h3).2.1; omega

private lemma code1ColSet_replace_ssubset_of_not_mem {k r s : ℕ} (hs : 1 ≤ s)
    (cols : Fin r → Fin (k + r)) (a : Fin (code1GridLen k r s)) (h : Fin r)
    (ha : sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s) {α : Fin s}
    (hα : ∀ p : Fin r, (cols p).1 ≠ ((cols h).1 / s) * s + α.1) :
    code1ColSet k r s hs cols (code1Replace hs a (cols h) α) ⊂ code1ColSet k r s hs cols a := by
  set a' := code1Replace hs a (cols h) α
  let jα : Fin (((k + r) / s + 1) * s) :=
    ⟨((cols h).1 / s) * s + α.1, code1_group_add_lt (cols h) α⟩
  refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨jα, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_biUnion.mp (code1ColSet_def k r s hs cols a' ▸ hj) with ⟨p, _, hp⟩
    by_cases hvp : (cols p).1 / s = (cols h).1 / s
    · have hdig' : sDigit s a'.1 ((cols p).1 / s) ≠ (cols p).1 % s := by
        rw [hvp, sDigit_code1Replace_self]
        exact fun heq ↦ hα p (by rw [heq, ← hvp, mul_comm, Nat.div_add_mod])
      rw [code1NodeColSet_def, ite_eq_right hdig', Finset.mem_singleton] at hp
      exact hp ▸ mem_code1ColSet_col hs cols a p
    · have hdig_eq := sDigit_code1Replace_ne hs a (cols h) hvp α
      rw [code1ColSet_def, Finset.mem_biUnion]
      refine ⟨p, Finset.mem_univ p, ?_⟩
      rw [code1NodeColSet_def, ← hdig_eq]; exact hp
  · rw [code1ColSet_def, Finset.mem_biUnion]
    refine ⟨h, Finset.mem_univ h, ?_⟩
    rw [code1NodeColSet_def, ite_eq_left ha]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ α)
  · intro hj'
    rcases Finset.mem_biUnion.mp (code1ColSet_def k r s hs cols a' ▸ hj') with ⟨p, _, hp⟩
    rw [code1NodeColSet_def] at hp
    split_ifs at hp with hdig'
    · rcases Finset.mem_image.mp hp with ⟨w, _, hw⟩
      have hval : ((cols p).1 / s) * s + w.1 = ((cols h).1 / s) * s + α.1 := congrArg Fin.val hw
      have hvp : (cols p).1 / s = (cols h).1 / s := by
        have h1 : (((cols p).1 / s) * s + w.1) / s = (cols p).1 / s := by
          rw [add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt w.2, zero_add]
        have h2 : (((cols h).1 / s) * s + α.1) / s = (cols h).1 / s := by
          rw [add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt α.2, zero_add]
        rw [← h1, hval, h2]
      have hup : (cols p).1 % s = α.1 := by rw [← hdig', hvp, sDigit_code1Replace_self]
      exact hα p (by rw [← hvp, ← hup, mul_comm, Nat.div_add_mod])
    · exact hα p (congrArg Fin.val (Finset.mem_singleton.mp hp)).symm

private lemma code1ColSet_replace_eq_of_same_group {k r s : ℕ} (hs : 1 ≤ s)
    (cols : Fin r → Fin (k + r)) (a : Fin (code1GridLen k r s)) {p q : Fin r}
    (hv : (cols q).1 / s = (cols p).1 / s)
    (hq : (cols q).1 % s = sDigit s a.1 ((cols p).1 / s)) :
    code1ColSet k r s hs cols (code1Replace hs a (cols p) ⟨(cols p).1 % s, Nat.mod_lt _ hs⟩) =
      code1ColSet k r s hs cols a := by
  set up : Fin s := ⟨(cols p).1 % s, Nat.mod_lt _ hs⟩
  set a' := code1Replace hs a (cols p) up
  have hmem_grp : ∀ (b : Fin (code1GridLen k r s)) (z : Fin r),
      (cols z).1 / s = (cols p).1 / s → sDigit s b.1 ((cols z).1 / s) = (cols z).1 % s →
      ∀ w : Fin s, (⟨((cols p).1 / s) * s + w.1, code1_group_add_lt (cols p) w⟩ :
        Fin (((k + r) / s + 1) * s)) ∈ code1ColSet k r s hs cols b := fun b z hzv hzb w ↦ by
    rw [code1ColSet_def, Finset.mem_biUnion]
    refine ⟨z, Finset.mem_univ z, ?_⟩
    rw [code1NodeColSet_def, ite_eq_left hzb, Finset.mem_image]
    exact ⟨w, Finset.mem_univ w, Fin.ext (by dsimp only; rw [hzv])⟩
  ext j
  constructor <;> intro hj
  · rcases Finset.mem_biUnion.mp (code1ColSet_def k r s hs cols a' ▸ hj) with ⟨z, _, hz⟩
    by_cases hzv : (cols z).1 / s = (cols p).1 / s
    · rw [code1NodeColSet_def] at hz
      split_ifs at hz with hzd
      · rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
        have hjeq : (⟨((cols z).1 / s) * s + w.1, code1_group_add_lt (cols z) w⟩ :
            Fin (((k + r) / s + 1) * s)) =
            ⟨((cols p).1 / s) * s + w.1, code1_group_add_lt (cols p) w⟩ :=
          Fin.ext (by dsimp only; rw [hzv])
        exact hjeq ▸ hmem_grp a q hv (by rw [hv, hq]) w
      · exact Finset.mem_singleton.mp hz ▸ mem_code1ColSet_col hs cols a z
    · have hd := sDigit_code1Replace_ne hs a (cols p) hzv up
      rw [code1ColSet_def, Finset.mem_biUnion]
      refine ⟨z, Finset.mem_univ z, ?_⟩
      rw [code1NodeColSet_def, ← hd]; exact hz
  · rcases Finset.mem_biUnion.mp (code1ColSet_def k r s hs cols a ▸ hj) with ⟨z, _, hz⟩
    by_cases hzv : (cols z).1 / s = (cols p).1 / s
    · rw [code1NodeColSet_def] at hz
      split_ifs at hz with hzd
      · rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
        have hjeq : (⟨((cols z).1 / s) * s + w.1, code1_group_add_lt (cols z) w⟩ :
            Fin (((k + r) / s + 1) * s)) =
            ⟨((cols p).1 / s) * s + w.1, code1_group_add_lt (cols p) w⟩ :=
          Fin.ext (by dsimp only; rw [hzv])
        exact hjeq ▸ hmem_grp a' p rfl (sDigit_code1Replace_self hs a (cols p) up) w
      · exact Finset.mem_singleton.mp hz ▸ mem_code1ColSet_col hs cols a' z
    · have hd := sDigit_code1Replace_ne hs a (cols p) hzv up
      rw [code1ColSet_def, Finset.mem_biUnion]
      refine ⟨z, Finset.mem_univ z, ?_⟩
      rw [code1NodeColSet_def, hd]; exact hz

private def nodeToBaseTerm {F : Type*} [Field F] {k r s m : ℕ} (hs : 1 ≤ s)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (cols : Fin r → Fin (k + r))
    (x : Fin r → Fin (code1GridLen k r s) → Fin m → F)
    (a : Fin (code1GridLen k r s)) (h p : Fin r) : Fin m → F :=
  if sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s then
    if (cols p).1 / s = (cols h).1 / s then
      let b := code1Replace hs a (cols h) ⟨(cols p).1 % s, Nat.mod_lt _ hs⟩
      if (cols p).1 % s < (cols h).1 % s then Ψ₃ *ᵥ x h b
      else if (cols p).1 % s = (cols h).1 % s then x h a
      else Ψ₄ *ᵥ x h b
    else 0
  else if p = h then
    (if sDigit s a.1 ((cols h).1 / s) < (cols h).1 % s then Ψ₁ else Ψ₂) *ᵥ x h a
  else 0

private lemma row_sum_eq_sum_nodeToBaseTerm {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) {cols : Fin r → Fin (k + r)}
    (hcols : StrictMono cols) (x : Fin r → Fin (code1GridLen k r s) → Fin m → F)
    (a : Fin (code1GridLen k r s)) (h : Fin r)
    (hoff : sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s →
      ∀ w : Fin s, (∀ p : Fin r, (cols p).1 ≠ ((cols h).1 / s) * s + w.1) →
        x h (code1Replace hs a (cols h) w) = 0)
    (i : Fin r) :
    (∑ b : Fin (code1GridLen k r s),
      code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a b *ᵥ x h b) =
      ∑ p : Fin r, A i ⟨(cols p).1, lt_of_lt_of_le (cols p).2 (Nat.add_le_add_right hkK r)⟩ *ᵥ
        nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h p := by
  let colK : Fin r → Fin (K + r) :=
    fun p ↦ ⟨(cols p).1, lt_of_lt_of_le (cols p).2 (Nat.add_le_add_right hkK r)⟩
  rw [code1BlockEntry_row_sum hs A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a (x h)]
  by_cases ha : sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s
  · rw [ite_eq_left ha]
    let Pset : Finset (Fin r) := Finset.univ.filter (fun p ↦ (cols p).1 / s = (cols h).1 / s)
    let remMap : Fin r → Fin s := fun p ↦ ⟨(cols p).1 % s, Nat.mod_lt _ hs⟩
    have hrem_inj : Set.InjOn remMap Pset := fun p₁ hp₁ p₂ hp₂ hrem ↦ by
      have hv₁ := (Finset.mem_filter.mp hp₁).2; have hv₂ := (Finset.mem_filter.mp hp₂).2
      have hm : (cols p₁).1 % s = (cols p₂).1 % s := congrArg Fin.val hrem
      exact hcols.injective (Fin.ext (by
        rw [← Nat.div_add_mod (cols p₁).1 s, ← Nat.div_add_mod (cols p₂).1 s, hv₁, hv₂, hm]))
    have hzero_out : ∀ w ∈ (Finset.univ : Finset (Fin s)), w ∉ Pset.image remMap →
        code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a
          (finReplaceDigit a ⟨(cols h).1 / s, div_lt_code1Exponent hs (cols h).2⟩ w) *ᵥ
          x h (finReplaceDigit a ⟨(cols h).1 / s, div_lt_code1Exponent hs (cols h).2⟩ w) = 0 := by
      intro w _ hw_not
      have hnot_col : ∀ p : Fin r, (cols p).1 ≠ ((cols h).1 / s) * s + w.1 := fun p hp_eq ↦
        hw_not (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
          rw [hp_eq, add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt w.2, zero_add]⟩,
          Fin.ext (by dsimp [remMap]; rw [hp_eq, add_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt w.2])⟩)
      rw [← code1Replace_def hs a (cols h) w, hoff ha w hnot_col, Matrix.mulVec_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Pset.image remMap)) hzero_out,
      Finset.sum_image hrem_inj]
    have hrhs_filter : (∑ p : Fin r, A i (colK p) *ᵥ nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h p) =
        ∑ p ∈ Pset, A i (colK p) *ᵥ nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h p := by
      refine (Finset.sum_subset (Finset.subset_univ Pset) fun p _ hp_not ↦ ?_).symm
      have hvp : (cols p).1 / s ≠ (cols h).1 / s :=
        fun hv ↦ hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hv⟩)
      simp [nodeToBaseTerm, ha, hvp]
    rw [hrhs_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hvp : (cols p).1 / s = (cols h).1 / s := (Finset.mem_filter.mp hp).2
    have hcol_eq : (cols h).1 - (cols h).1 % s + (cols p).1 % s = (cols p).1 := by
      have h1 := Nat.div_add_mod (cols h).1 s; have h2 := Nat.div_add_mod (cols p).1 s
      rw [hvp] at h2; omega
    rw [code1BlockEntry_replace hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a ha (remMap p)]
    dsimp only [nodeToBaseTerm, remMap]
    rw [ite_eq_left ha, ite_eq_left hvp, ← code1Replace_def hs a (cols h)]
    rcases lt_trichotomy ((cols p).1 % s) ((cols h).1 % s) with hlt | heq | hgt
    · rw [dite_eq_left hlt, ite_eq_left hlt, Matrix.mulVec_mulVec]
      have hc : (⟨(cols h).1 - (cols h).1 % s + (cols p).1 % s,
          code1_colIdx_lt_of_lt hkK (cols h).2 hlt⟩ : Fin (K + r)) = colK p := Fin.ext hcol_eq
      rw [hc]
    · have h1 : ¬ (cols p).1 % s < (cols h).1 % s := by omega
      have hb_self := code1Replace_eq_self hs a (cols h)
        (w := ⟨(cols p).1 % s, Nat.mod_lt _ hs⟩) (heq.trans ha.symm)
      have hc : (⟨(cols h).1, lt_of_lt_of_le (cols h).2 (Nat.add_le_add_right hkK r)⟩ :
          Fin (K + r)) = colK p := Fin.ext (by
        dsimp only [colK]; have := Nat.mod_le (cols h).1 s; omega)
      rw [dite_eq_right h1, ite_eq_left heq, ite_eq_right h1, ite_eq_left heq, hb_self, hc]
    · have h1 : ¬ (cols p).1 % s < (cols h).1 % s := by omega
      have h2 : (cols p).1 % s ≠ (cols h).1 % s := by omega
      rw [dite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2,
        Matrix.mulVec_mulVec]
      have hc : (⟨((cols h).1 - (cols h).1 % s + (cols p).1 % s) % (k + r),
          code1_colIdx_mod_lt hkK (cols h).2⟩ : Fin (K + r)) = colK p :=
        Fin.ext (by dsimp only [colK]; rw [hcol_eq, Nat.mod_eq_of_lt (cols p).2])
      rw [hc]
  · rw [ite_eq_right ha]
    have hrhs : (∑ p : Fin r, A i (colK p) *ᵥ nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h p) =
        A i (colK h) *ᵥ nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h h :=
      Finset.sum_eq_single h (fun p _ hph ↦ by simp [nodeToBaseTerm, ha, hph])
        (fun hh ↦ absurd (Finset.mem_univ h) hh)
    rw [hrhs]; dsimp only [nodeToBaseTerm]; rw [ite_eq_right ha, ite_eq_left rfl]
    by_cases hlt : sDigit s a.1 ((cols h).1 / s) < (cols h).1 % s
    · rw [code1BlockEntry_diag_lt hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a hlt, ite_eq_left hlt,
        Matrix.mulVec_mulVec]
    · rw [code1BlockEntry_diag_gt hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a (by omega), ite_eq_right hlt,
        Matrix.mulVec_mulVec]

private lemma sum_nodeToBaseTerm_eq_zero {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K) {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {cols : Fin r → Fin (k + r)} (hcols : StrictMono cols)
    {x : Fin r → Fin (code1GridLen k r s) → Fin m → F}
    (hx : ∀ (a : Fin (code1GridLen k r s)) (i : Fin r),
      ∑ h : Fin r, ∑ b : Fin (code1GridLen k r s),
        code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a b *ᵥ x h b = 0)
    (a : Fin (code1GridLen k r s))
    (hoff : ∀ h : Fin r, sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s →
      ∀ w : Fin s, (∀ p : Fin r, (cols p).1 ≠ ((cols h).1 / s) * s + w.1) →
        x h (code1Replace hs a (cols h) w) = 0) :
    ∀ p : Fin r, ∑ h : Fin r, nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h p = 0 := by
  let colK : Fin r → Fin (K + r) :=
    fun p ↦ ⟨(cols p).1, lt_of_lt_of_le (cols p).2 (Nat.add_le_add_right hkK r)⟩
  have hcol_inj : Function.Injective colK := fun x y heq ↦ by
    have hv := congrArg Fin.val heq
    exact hcols.injective (Fin.ext hv)
  refine baseCode_eq_zero_of_indexed_sum_mulVec_eq_zero hA hcol_inj fun i ↦ ?_
  calc
    ∑ p : Fin r, A i (colK p) *ᵥ (∑ h : Fin r, nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h p)
        = ∑ p : Fin r, ∑ h : Fin r,
            A i (colK p) *ᵥ nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h p :=
          Finset.sum_congr rfl fun p _ ↦ Matrix.mulVec_sum _ _ _
    _ = ∑ h : Fin r, ∑ p : Fin r,
          A i (colK p) *ᵥ nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h p := Finset.sum_comm
    _ = ∑ h : Fin r, ∑ b : Fin (code1GridLen k r s),
          code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a b *ᵥ x h b :=
        Finset.sum_congr rfl fun h _ ↦
          (row_sum_eq_sum_nodeToBaseTerm hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ hcols x a h (hoff h) i).symm
    _ = 0 := hx a i

private lemma eval_ybar_W1 {F : Type*} [Field F] {k r s m : ℕ} (hs : 1 ≤ s)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) {cols : Fin r → Fin (k + r)}
    (hcols : StrictMono cols) (x : Fin r → Fin (code1GridLen k r s) → Fin m → F)
    (a : Fin (code1GridLen k r s)) {p : Fin r} (hp : p ∈ code1W1 k r s cols a) :
    (∑ h : Fin r, nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h p) =
      if sDigit s a.1 ((cols p).1 / s) = (cols p).1 % s then x p a
      else (if sDigit s a.1 ((cols p).1 / s) < (cols p).1 % s then Ψ₁ else Ψ₂) *ᵥ x p a := by
  have hp_prop := (Finset.mem_filter.mp hp).2
  have hsingle : (∑ h : Fin r, nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h p) =
      nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a p p := by
    refine Finset.sum_eq_single p (fun h _ hhp ↦ ?_) (fun hp' ↦ absurd (Finset.mem_univ p) hp')
    dsimp only [nodeToBaseTerm]
    by_cases hah : sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s
    · rw [ite_eq_left hah]
      by_cases hvp : (cols p).1 / s = (cols h).1 / s
      · exfalso
        rcases hp_prop with hap | hnot
        · have hm : (cols h).1 % s = (cols p).1 % s := by rw [← hah, ← hvp, hap]
          exact hhp (hcols.injective (Fin.ext (by
            rw [← Nat.div_add_mod (cols h).1 s, ← Nat.div_add_mod (cols p).1 s, hvp, hm])))
        · exact hnot ⟨h, hvp.symm, hah.symm.trans (congrArg (sDigit s a.1) hvp.symm)⟩
      · exact ite_eq_right hvp
    · rw [ite_eq_right hah, ite_eq_right (Ne.symm hhp)]
  rw [hsingle]; dsimp only [nodeToBaseTerm]
  by_cases hap : sDigit s a.1 ((cols p).1 / s) = (cols p).1 % s
  · rw [ite_eq_left hap, ite_eq_left rfl, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
      ite_eq_left hap]
  · rw [ite_eq_right hap, ite_eq_left rfl, ite_eq_right hap]

private lemma eval_ybar_pair {F : Type*} [Field F] {k r s m : ℕ} (hs : 1 ≤ s)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) {cols : Fin r → Fin (k + r)}
    (hcols : StrictMono cols) (x : Fin r → Fin (code1GridLen k r s) → Fin m → F)
    (a : Fin (code1GridLen k r s)) {p q : Fin r}
    (hap_ne : sDigit s a.1 ((cols p).1 / s) ≠ (cols p).1 % s)
    (hv : (cols q).1 / s = (cols p).1 / s)
    (huq : (cols q).1 % s = sDigit s a.1 ((cols p).1 / s)) :
    (∑ h : Fin r, nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h p) =
      (if sDigit s a.1 ((cols p).1 / s) < (cols p).1 % s then Ψ₁ else Ψ₂) *ᵥ x p a +
      (if (cols p).1 % s < (cols q).1 % s then Ψ₃ else Ψ₄) *ᵥ
        x q (code1Replace hs a (cols q) ⟨(cols p).1 % s, Nat.mod_lt _ hs⟩) := by
  have hpq : p ≠ q := fun heq ↦ hap_ne (by rw [← huq, heq])
  have hzero : ∀ h ∈ (Finset.univ : Finset (Fin r)), h ∉ ({p, q} : Finset (Fin r)) →
      nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a h p = 0 := fun h _ hnot ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    dsimp only [nodeToBaseTerm]
    by_cases hah : sDigit s a.1 ((cols h).1 / s) = (cols h).1 % s
    · rw [ite_eq_left hah]
      by_cases hvp : (cols p).1 / s = (cols h).1 / s
      · exfalso
        have hm : (cols h).1 % s = (cols q).1 % s := by rw [← hah, ← hvp, huq]
        exact hnot.2 (hcols.injective (Fin.ext (by
          rw [← Nat.div_add_mod (cols h).1 s, ← Nat.div_add_mod (cols q).1 s, ← hvp, hv, hm])))
      · exact ite_eq_right hvp
    · rw [ite_eq_right hah, ite_eq_right (Ne.symm hnot.1)]
  rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin r))) hzero,
    Finset.sum_pair hpq]
  have hp_term : nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a p p =
      (if sDigit s a.1 ((cols p).1 / s) < (cols p).1 % s then Ψ₁ else Ψ₂) *ᵥ x p a := by
    dsimp only [nodeToBaseTerm]; rw [ite_eq_right hap_ne, ite_eq_left rfl]
  have haq : sDigit s a.1 ((cols q).1 / s) = (cols q).1 % s := by rw [hv, huq]
  have hup_ne_uq : (cols p).1 % s ≠ (cols q).1 % s := fun heq ↦ hap_ne (huq.symm.trans heq.symm)
  have hq_term : nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x a q p =
      (if (cols p).1 % s < (cols q).1 % s then Ψ₃ else Ψ₄) *ᵥ
        x q (code1Replace hs a (cols q) ⟨(cols p).1 % s, Nat.mod_lt _ hs⟩) := by
    dsimp only [nodeToBaseTerm]; rw [ite_eq_left haq, ite_eq_left hv.symm]
    by_cases hlt : (cols p).1 % s < (cols q).1 % s
    · rw [ite_eq_left hlt, ite_eq_left hlt]
    · rw [ite_eq_right hlt, ite_eq_right hup_ne_uq, ite_eq_right hlt]
  rw [hp_term, hq_term]

/-- Global block-row kernel elimination on `code1ActiveCols`: if every block-row slice `H''^{(a)}`
annihilates `x`, then `x` vanishes on `code1ActiveCols k r s hs cols a` for every `a`. -/
theorem code1_eq_zero_on_activeCols {F : Type*} [Field F] {K k r s m : ℕ} (hs : 1 ≤ s)
    (hkK : k ≤ K) {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    {cols : Fin r → Fin (k + r)} (hcols : StrictMono cols)
    {x : Fin r → Fin (code1GridLen k r s) → Fin m → F}
    (hx : ∀ (a : Fin (code1GridLen k r s)) (i : Fin r),
      ∑ h : Fin r, ∑ b : Fin (code1GridLen k r s),
        code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a b *ᵥ x h b = 0) :
    ∀ (a : Fin (code1GridLen k r s)) (p : Fin r × Fin (code1GridLen k r s)),
      p ∈ code1ActiveCols k r s hs cols a → x p.1 p.2 = 0 := by
  suffices ∀ n : ℕ, ∀ a : Fin (code1GridLen k r s), (code1ColSet k r s hs cols a).card = n →
      ∀ p ∈ code1ActiveCols k r s hs cols a, x p.1 p.2 = 0 from fun a p hp ↦ this _ a rfl p hp
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hoff_n : ∀ b : Fin (code1GridLen k r s), (code1ColSet k r s hs cols b).card = n →
        ∀ h : Fin r, sDigit s b.1 ((cols h).1 / s) = (cols h).1 % s →
        ∀ w : Fin s, (∀ q : Fin r, (cols q).1 ≠ ((cols h).1 / s) * s + w.1) →
          x h (code1Replace hs b (cols h) w) = 0 := fun b hb h hbh w hw_not ↦ by
      set b' := code1Replace hs b (cols h) w
      have hlt : (code1ColSet k r s hs cols b').card < n :=
        hb ▸ Finset.card_lt_card (code1ColSet_replace_ssubset_of_not_mem hs cols b h hbh hw_not)
      exact ih _ hlt b' rfl (h, b') (mem_code1ActiveCols_diag hs cols b' h)
    have hybar_n : ∀ b : Fin (code1GridLen k r s), (code1ColSet k r s hs cols b).card = n →
        ∀ p : Fin r, ∑ h : Fin r, nodeToBaseTerm hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x b h p = 0 :=
      fun b hb ↦ sum_nodeToBaseTerm_eq_zero hs hkK hA hcols hx b (hoff_n b hb)
    have hpair_zero : ∀ b : Fin (code1GridLen k r s), (code1ColSet k r s hs cols b).card = n →
        ∀ p q : Fin r, sDigit s b.1 ((cols p).1 / s) ≠ (cols p).1 % s →
          (cols q).1 / s = (cols p).1 / s →
          (cols q).1 % s = sDigit s b.1 ((cols p).1 / s) →
          x p b = 0 ∧ x q (code1Replace hs b (cols q) ⟨(cols p).1 % s, Nat.mod_lt _ hs⟩) = 0 := by
      intro b hb p q hbp_ne hv huq
      set up : Fin s := ⟨(cols p).1 % s, Nat.mod_lt _ hs⟩
      set uq : Fin s := ⟨(cols q).1 % s, Nat.mod_lt _ hs⟩
      set b' := code1Replace hs b (cols q) up
      have hb'_eq : b' = code1Replace hs b (cols p) up :=
        Fin.ext (by simp [b', code1Replace_def, hv])
      have hcard_b' : (code1ColSet k r s hs cols b').card = n := by
        rw [hb'_eq, code1ColSet_replace_eq_of_same_group hs cols b hv huq, hb]
      have heq1 := hybar_n b hb p
      rw [eval_ybar_pair hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ hcols x b hbp_ne hv huq] at heq1
      have hdig_b' : sDigit s b'.1 ((cols q).1 / s) = (cols p).1 % s :=
        sDigit_code1Replace_self hs b (cols q) up
      have hbq'_ne : sDigit s b'.1 ((cols q).1 / s) ≠ (cols q).1 % s := by
        rw [hdig_b', huq]; exact Ne.symm hbp_ne
      have heq2 := hybar_n b' hcard_b' q
      rw [eval_ybar_pair hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ hcols x b' hbq'_ne hv.symm hdig_b'.symm] at heq2
      have hb'' : code1Replace hs b' (cols p) uq = b := by
        rw [code1Replace_idem hs b hv up uq]
        exact code1Replace_eq_self hs b (cols p) huq
      rw [hb''] at heq2
      rcases lt_trichotomy (sDigit s b.1 ((cols p).1 / s)) ((cols p).1 % s) with hlt | heq | hgt
      · have hgt' : ¬ (cols p).1 % s < (cols q).1 % s := by omega
        have hnot_lt2 : ¬ sDigit s b'.1 ((cols q).1 / s) < (cols q).1 % s := by
          rw [hdig_b', huq]; omega
        have hlt_qp : (cols q).1 % s < (cols p).1 % s := by rw [huq]; exact hlt
        rw [ite_eq_left hlt, ite_eq_right hgt'] at heq1
        rw [ite_eq_right hnot_lt2, ite_eq_left hlt_qp, add_comm] at heq2
        exact eq_zero_of_psiPair_mulVec hΨpair heq1 heq2
      · exact absurd heq hbp_ne
      · have hlt_pq : (cols p).1 % s < (cols q).1 % s := by rw [huq]; exact hgt
        have hnot1 : ¬ sDigit s b.1 ((cols p).1 / s) < (cols p).1 % s := by omega
        have hlt2 : sDigit s b'.1 ((cols q).1 / s) < (cols q).1 % s := by
          rw [hdig_b', huq]; exact hgt
        have hnot_qp : ¬ (cols q).1 % s < (cols p).1 % s := by rw [huq]; omega
        rw [ite_eq_right hnot1, ite_eq_left hlt_pq] at heq1
        rw [ite_eq_left hlt2, ite_eq_right hnot_qp, add_comm] at heq2
        exact eq_zero_of_psiPair_mulVec_swap hΨpair heq1 heq2
    intro a ha_card p0 hmem
    have hdiag_zero : ∀ p : Fin r, x p a = 0 := fun p ↦ by
      have hp_mem : p ∈ code1W1 k r s cols a ∪ code1W2 k r s cols a ∪ code1W3 k r s cols a :=
        (code1W_union_eq_univ k r s cols a).1.symm ▸ Finset.mem_univ p
      rcases Finset.mem_union.mp hp_mem with hp12 | hp3
      · rcases Finset.mem_union.mp hp12 with hp1 | hp2
        · have hy := hybar_n a ha_card p
          rw [eval_ybar_W1 hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ hcols x a hp1] at hy
          split_ifs at hy with hap hlt
          · exact hy
          · exact mulVec_eq_zero_of_rank_eq (by simpa using hΨ₁) hy
          · exact mulVec_eq_zero_of_rank_eq (by simpa using hΨ₂) hy
        · rcases (Finset.mem_filter.mp hp2).2 with ⟨_, q, hv, huq⟩
          exact (hpair_zero a ha_card p q (by omega) hv huq).1
      · rcases (Finset.mem_filter.mp hp3).2 with ⟨_, q, hv, huq⟩
        exact (hpair_zero a ha_card p q (by omega) hv huq).1
    rcases Finset.mem_biUnion.mp (code1ActiveCols_def k r s hs cols a ▸ hmem) with ⟨h, _, hh⟩
    split_ifs at hh with hah
    · rcases Finset.mem_image.mp hh with ⟨w, _, heq⟩
      rw [← heq]
      by_cases hw_uh : w.1 = (cols h).1 % s
      · rw [code1Replace_eq_self hs a (cols h) (hw_uh.trans hah.symm)]
        exact hdiag_zero h
      · by_cases hex : ∃ p : Fin r, (cols p).1 = ((cols h).1 / s) * s + w.1
        · rcases hex with ⟨p, hp_col⟩
          have hvp : (cols p).1 / s = (cols h).1 / s := by
            rw [hp_col, add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt w.2, zero_add]
          have hup : (cols p).1 % s = w.1 := by
            rw [hp_col, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w.2]
          have hap_ne : sDigit s a.1 ((cols p).1 / s) ≠ (cols p).1 % s := by
            rw [hvp, hah, hup]; exact Ne.symm hw_uh
          have hpz := (hpair_zero a ha_card p h hap_ne hvp.symm (by rw [hvp, hah])).2
          have hw' : (⟨(cols p).1 % s, Nat.mod_lt _ hs⟩ : Fin s) = w := Fin.ext hup
          rwa [hw'] at hpz
        · push Not at hex
          exact hoff_n a ha_card h hah w hex
    · rw [Finset.mem_singleton.mp hh]
      exact hdiag_zero h

/-- If the `(K + r, K, m)` base array code checked by `blockMatrix A` is MDS and the coefficient
matrices `Ψ₁, Ψ₂` (`rank = m`) and `[[Ψ₁, Ψ₄], [Ψ₃, Ψ₂]]` (`rank = 2 * m`) have full rank, then
the `(k + r, k, m * s ^ ⌈(k + r) / s⌉)` array code `code1` is MDS. -/
theorem code1_isMDSArrayCode {F : Type*} [Field F] {K k r s m : ℕ} (hs : 1 ≤ s) (hkK : k ≤ K)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F} {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m) :
    TauCeti.IsMDSArrayCode (code1 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k := by
  rw [code1_def, code1ParityCheck_def]
  refine isMDSArrayCode_of_blockRow_kernel_trivial _ fun cols hcols x hx ↦ ?_
  let x' : Fin r → Fin (m * code1GridLen k r s) → F := x
  let xc : Fin r → Fin (code1GridLen k r s) → Fin m → F :=
    fun h b ↦ chunk m (code1GridLen k r s) (x' h) b
  let xFlat : Fin (r * code1GridLen k r s) → Fin m → F :=
    fun col ↦ xc (finProdFinEquiv.symm col).1 (finProdFinEquiv.symm col).2
  have hsub_ker : ∀ row : Fin (r * code1GridLen k r s),
      ∑ col : Fin (r * code1GridLen k r s),
        code1SubmatrixBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols row col *ᵥ xFlat col = 0 := by
    intro row
    set rc := finProdFinEquiv.symm row
    have hx' : ∑ h : Fin r,
        flattenBlockMatrix (code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ rc.1 (cols h)) *ᵥ x' h =
          0 := by
      have hrc := hx rc.1
      simp only [code1ParityBlock_def] at hrc
      exact hrc
    have hchunk : ∑ h : Fin r,
        chunk m (code1GridLen k r s)
          (flattenBlockMatrix (code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ rc.1 (cols h)) *ᵥ x' h)
          rc.2 = 0 := by
      have hm := congrFun (congrArg (chunkLinearEquiv F m (code1GridLen k r s)) hx') rc.2
      simpa only [map_sum, map_zero, Finset.sum_apply, Pi.zero_apply,
        chunkLinearEquiv_apply] using hm
    rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl, Fintype.sum_prod_type, ← hchunk]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [chunk_flattenBlockMatrix_mulVec]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hev : finProdFinEquiv.symm (finProdFinEquiv (h, b)) = (h, b) :=
      finProdFinEquiv.symm_apply_apply (h, b)
    simp only [code1SubmatrixBlock_def, xFlat, hev, rc, xc]
  have hslice_ker :=
    (code1PermutedSubmatrix_kernel_iff K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols xFlat).mp hsub_ker
  have hxc_ker : ∀ (a : Fin (code1GridLen k r s)) (i : Fin r),
      ∑ h : Fin r, ∑ b : Fin (code1GridLen k r s),
        code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a b *ᵥ xc h b = 0 := by
    intro a i
    have hs_ai := hslice_ker a i
    rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl, Fintype.sum_prod_type] at hs_ai
    rw [← hs_ai]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hev : finProdFinEquiv.symm (finProdFinEquiv (h, b)) = (h, b) :=
      finProdFinEquiv.symm_apply_apply (h, b)
    simp only [code1SubmatrixBlockRow_eq, xFlat, hev]
  have hall_active := code1_eq_zero_on_activeCols hs hkK hA hΨ₁ hΨ₂ hΨpair hcols hxc_ker
  intro h
  change x' h = (0 : Fin (m * code1GridLen k r s) → F)
  refine (chunkLinearEquiv F m (code1GridLen k r s)).injective ?_
  rw [map_zero, chunkLinearEquiv_apply]
  ext b q
  have hmem_univ : (h, b) ∈ (Finset.univ : Finset (Fin (code1GridLen k r s))).biUnion
      (code1ActiveCols k r s hs cols) := by
    rw [biUnion_code1ActiveCols_eq_univ]; exact Finset.mem_univ (h, b)
  rcases Finset.mem_biUnion.mp hmem_univ with ⟨a, _, hab⟩
  exact congrFun (hall_active a (h, b) hab) q

end KernelEliminationAndMDS

end Papers.arxiv_2511_09251
