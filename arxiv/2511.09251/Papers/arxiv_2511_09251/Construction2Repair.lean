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

public import Papers.arxiv_2511_09251.Construction2Access
public import Mathlib.Algebra.Order.Field.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Optimal Repair Property and Average Access Bandwidth of Generic Construction 2

This module completes the formalization of Section IV and Appendix E of Lan Ma, Qifu Tyler Sun,
Shaoteng Liu, and Liyang Zhou, *"Generic Construction of Optimal-Access Binary MDS Array Codes
with Smaller Sub-packetization"* (`arXiv:2511.09251v1`), proving the repaired summed block-row
parity equation (`\eqref{eqn:opt-repair-Hc=0-2}`), single-node linear repair of the group-final
nodes $j = v(s + 1) + s$ and unified Theorem 9, the optimal
repair bandwidth Theorem 8, and the average single-node
accessed symbol bound Proposition 10 via genuine essential
coordinate support of the concrete linear helper maps under standard Lean axioms.

## Main declarations

- `code2ZeroDigitIndices`, `code2ZeroDigitEquiv`, `code2SumHelperMap`: zero-digit base indices
  $\{a : a_v = 0\}$ and the $F$-linear $s$-fold chunk-sum helper map for repairing
  $j = v(s + 1) + s$.
- `code2GroupAggregatedVec`, `code2_summed_blockRow_eq_zero`: repaired summed block-row parity
  equation summing `code2_blockRow_sum_eq_zero` over $a(v, 0), \dots, a(v, s - 1)$ for $a_v = 0$.
- `code2_eq_zero_of_sumHelper_eq_zero`, `code2_hasLinearRepair_of_mod_eq`,
  `code2_hasLinearRepair`: single-node linear recovery for $j \bmod (s + 1) = s$ and unified
  $(k + s - 1)$-helper linear repair for every node $j \in \{0, \dots, k + r - 1\}$.
- `code2_isOptimalRepairNode_gen`, `code2_hasOptimalRepairBandwidth_gen`,
  `code2_isOptimalRepairNode`, `code2_hasOptimalRepairBandwidth`: optimal repair bandwidth of
  $\mathcal{C}_2$ with $d = k + s - 1$ helpers alongside optimal access for the
  $\frac{s}{s + 1}(k + r)$ nodes with $j \bmod (s + 1) < s$.
- `essentialCoords`, `essentialCoords_code2AccessHelperMap`, `essentialCoords_code2SumHelperMap`,
  `code2RepairHelperFinset`, `code2RepairHelperMap`, `code2RepairHelperMap_recovers`,
  `code2NodeAccessCount`, `code2OptimalBandwidth`, `code2_average_accessed_symbols`: essential
  coordinate support of linear helper maps and exact average accessed symbol count
  $\frac{2s}{s + 1}\gamma < 2\gamma$.

## Source correspondence

- Compiled TeX source:
  - Section IV-A, Theorem 8 (`\label{theorem:optimal-repair}`, lines 722–726):
    `code2_isOptimalRepairNode`, `code2_hasOptimalRepairBandwidth`.
  - Section IV-B (`\eqref{eqn:chunk-opt-repair}`, Theorem 9 `\label{theorem:optrepair-M}`,
    Proposition 10 `\label{prop:average_number-access}`, lines 739–804):
    `code2SumHelperMap`, `code2_hasLinearRepair`, `essentialCoords`, `code2RepairHelperMap`,
    `code2NodeAccessCount`, `code2_average_accessed_symbols`.
  - Appendix E (`\label{appendix:proof-optrepair-M}`, `\eqref{eqn:opt-repair-Hc=0-2}`,
    `\eqref{eqn:opt-repair-Hc=0-3}`, lines 1258–1317):
    `code2GroupAggregatedVec`, `code2_summed_blockRow_eq_zero`, `code2_hasLinearRepair_of_mod_eq`.

## Formalization Notes

In Appendix E, display `\eqref{eqn:opt-repair-Hc=0-2}` contains three purely clerical typos when
summing `\eqref{eqn:opt-repair-Hc=0-1}` over $a(v, 0), \dots, a(v, s - 1)$ for $a_v = 0$:
(1) the shift exponent in groups $v' \neq v$ is written $w s^{v - 1}$ instead of $w s^v$
(i.e. `finReplaceDigit _ v w`); (2) the $(s + 1)$-st node summand
$\mathbf{A}_{i, 2 v' s + s + a_{v'}} \sum_{w = 0}^{s - 1} \mathbf{c}_{v'(s + 1) + s, a(v, w)}$ in
groups $v' \neq v$ (which belongs to $\mathcal{M}^{(v, s)}$) is omitted from the printed display;
and (3) in group $v$, chunk subscripts $w$, $u'$, $u' + w$ are printed as shorthand for
$a(v, w)$, $a(v, u')$, $a(v, u' + w)$. Theorem `code2_summed_blockRow_eq_zero` proves the exact
summed identity, from which `\eqref{eqn:opt-repair-Hc=0-3}` and Theorem 9 follow unchanged.
See `README.md#formalization-notes`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2511_09251

private lemma ite_true_rep {α : Type*} {P : Prop} [Decidable P] (hp : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun h ↦ (h hp).elim

private lemma ite_false_rep {α : Type*} {P : Prop} [Decidable P] (hp : ¬ P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun h ↦ (hp h).elim

private lemma dite_true_rep {α : Type*} {P : Prop} [Decidable P] (hp : P)
    (t : P → α) (e : ¬ P → α) : dite P t e = t hp := by split_ifs; rfl

private lemma dite_false_rep {α : Type*} {P : Prop} [Decidable P] (hp : ¬ P)
    (t : P → α) (e : ¬ P → α) : dite P t e = e hp := by split_ifs; rfl

/-! ### 1. Sum Helper Map and Repaired Block-Row Identity (`\eqref{eqn:opt-repair-Hc=0-2}`) -/

section SummedBlockRow

/-- Chunk indices `a : Fin (code2GridLen k r s)` whose `v`-th base-`s` digit equals `0`. -/
def code2ZeroDigitIndices (k r s : ℕ) (v : Fin (code2GroupCount k r s)) :
    Finset (Fin (code2GridLen k r s)) :=
  Finset.univ.filter fun a : Fin (code2GridLen k r s) ↦ sDigit s a.1 v.1 = 0

/-- Defining formula for `code2ZeroDigitIndices`. -/
theorem code2ZeroDigitIndices_def (k r s : ℕ) (v : Fin (code2GroupCount k r s)) :
    code2ZeroDigitIndices k r s v =
      Finset.univ.filter fun a : Fin (code2GridLen k r s) ↦ sDigit s a.1 v.1 = 0 := by rfl

/-- Membership criterion for `code2ZeroDigitIndices`. -/
@[simp, grind =]
theorem mem_code2ZeroDigitIndices {k r s : ℕ} {v : Fin (code2GroupCount k r s)}
    {a : Fin (code2GridLen k r s)} :
    a ∈ code2ZeroDigitIndices k r s v ↔ sDigit s a.1 v.1 = 0 := by
  simp [code2ZeroDigitIndices_def]

/-- `code2ZeroDigitIndices k r s v` has cardinality `s ^ (code2GroupCount k r s - 1)`. -/
theorem card_code2ZeroDigitIndices {k r s : ℕ} (hs : 1 ≤ s) (v : Fin (code2GroupCount k r s)) :
    (code2ZeroDigitIndices k r s v).card = s ^ (code2GroupCount k r s - 1) :=
  sDigit_filter_card hs v ⟨0, hs⟩

private lemma mul_card_code2ZeroDigitIndices {k r s : ℕ} (hs : 1 ≤ s)
    (v : Fin (code2GroupCount k r s)) :
    s * (code2ZeroDigitIndices k r s v).card = code2GridLen k r s := by
  have hg : 0 < code2GroupCount k r s := lt_of_le_of_lt (Nat.zero_le _) v.2
  rw [card_code2ZeroDigitIndices hs v, code2GridLen_def, ← pow_succ']; congr 1; omega

/-- Canonical equivalence identifying `Fin (code2Subpacket k r s m / s)` with
`code2ZeroDigitIndices k r s v × Fin m`. -/
def code2ZeroDigitEquiv {k r s : ℕ} (hs : 1 ≤ s) (m : ℕ)
    (v : Fin (code2GroupCount k r s)) :
    Fin (code2Subpacket k r s m / s) ≃ code2ZeroDigitIndices k r s v × Fin m := by
  have hmul : s * ((code2ZeroDigitIndices k r s v).card * m) = code2Subpacket k r s m := by
    calc s * ((code2ZeroDigitIndices k r s v).card * m)
        = m * (s * (code2ZeroDigitIndices k r s v).card) := by ring
      _ = code2Subpacket k r s m := by
        rw [mul_card_code2ZeroDigitIndices hs v, code2Subpacket_def]
  exact (finCongr (Nat.div_eq_of_eq_mul_right hs hmul.symm)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr
      ((code2ZeroDigitIndices k r s v).orderIsoOfFin rfl).toEquiv (Equiv.refl (Fin m))))

/-- `F`-linear helper map for repairing the `(s + 1)`-st node of group `v`, evaluating the
`s`-fold chunk sums `∑ z : Fin s, chunk m l' vec (finReplaceDigit a v z)` over
`a ∈ code2ZeroDigitIndices k r s v`. -/
def code2SumHelperMap (F : Type*) [Semiring F] {k r s : ℕ} (hs : 1 ≤ s) (m : ℕ)
    (v : Fin (code2GroupCount k r s)) :
    (Fin (code2Subpacket k r s m) → F) →ₗ[F] (Fin (code2Subpacket k r s m / s) → F) where
  toFun vec idx := ∑ z : Fin s, chunk m (code2GridLen k r s) vec
    (finReplaceDigit (code2ZeroDigitEquiv hs m v idx).1.1 v z) (code2ZeroDigitEquiv hs m v idx).2
  map_add' x y := funext fun _ ↦ (Finset.sum_congr rfl fun _ _ ↦
    (chunk_apply m (code2GridLen k r s) (x + y) _ _).trans
      (congrArg₂ (· + ·) (chunk_apply m (code2GridLen k r s) x _ _).symm
        (chunk_apply m (code2GridLen k r s) y _ _).symm)).trans Finset.sum_add_distrib
  map_smul' a x := funext fun _ ↦ (Finset.sum_congr rfl fun _ _ ↦
    (chunk_apply m (code2GridLen k r s) (a • x) _ _).trans
      (congrArg (a * ·) (chunk_apply m (code2GridLen k r s) x _ _).symm)).trans
    (Finset.mul_sum _ _ _).symm

/-- Defining formula for `code2SumHelperMap`. -/
theorem code2SumHelperMap_def (F : Type*) [Semiring F] {k r s : ℕ} (hs : 1 ≤ s) (m : ℕ)
    (v : Fin (code2GroupCount k r s)) :
    code2SumHelperMap F hs m v =
      { toFun := fun vec idx ↦ ∑ z : Fin s, chunk m (code2GridLen k r s) vec
          (finReplaceDigit (code2ZeroDigitEquiv hs m v idx).1.1 v z)
          (code2ZeroDigitEquiv hs m v idx).2
        map_add' := fun x y ↦ funext fun _ ↦ (Finset.sum_congr rfl fun _ _ ↦
          (chunk_apply m (code2GridLen k r s) (x + y) _ _).trans
            (congrArg₂ (· + ·) (chunk_apply m (code2GridLen k r s) x _ _).symm
              (chunk_apply m (code2GridLen k r s) y _ _).symm)).trans Finset.sum_add_distrib
        map_smul' := fun a x ↦ funext fun _ ↦ (Finset.sum_congr rfl fun _ _ ↦
          (chunk_apply m (code2GridLen k r s) (a • x) _ _).trans
            (congrArg (a * ·) (chunk_apply m (code2GridLen k r s) x _ _).symm)).trans
          (Finset.mul_sum _ _ _).symm } := by rfl

/-- Coordinatewise evaluation of `code2SumHelperMap`. -/
@[simp, grind =]
theorem code2SumHelperMap_apply (F : Type*) [Semiring F] {k r s : ℕ} (hs : 1 ≤ s) (m : ℕ)
    (v : Fin (code2GroupCount k r s)) (vec : Fin (code2Subpacket k r s m) → F)
    (idx : Fin (code2Subpacket k r s m / s)) :
    code2SumHelperMap F hs m v vec idx =
      ∑ z : Fin s, chunk m (code2GridLen k r s) vec
        (finReplaceDigit (code2ZeroDigitEquiv hs m v idx).1.1 v z)
        (code2ZeroDigitEquiv hs m v idx).2 := by rfl

/-- `code2SumHelperMap` vanishes on `vec` iff every `s`-fold chunk sum over `z : Fin s` vanishes
for all `a` with `sDigit s a.1 v.1 = 0`. -/
theorem code2SumHelperMap_eq_zero_iff {F : Type*} [Semiring F] {k r s : ℕ} (hs : 1 ≤ s) (m : ℕ)
    (v : Fin (code2GroupCount k r s)) (vec : Fin (code2Subpacket k r s m) → F) :
    code2SumHelperMap F hs m v vec = 0 ↔
      ∀ a : Fin (code2GridLen k r s), sDigit s a.1 v.1 = 0 →
        (∑ z : Fin s, chunk m (code2GridLen k r s) vec (finReplaceDigit a v z)) = 0 := by
  refine ⟨fun h a ha0 ↦ funext fun p ↦ ?_, fun h ↦ funext fun idx ↦ ?_⟩
  · let ap : code2ZeroDigitIndices k r s v × Fin m := (⟨a, mem_code2ZeroDigitIndices.mpr ha0⟩, p)
    have hidx := congrFun h ((code2ZeroDigitEquiv hs m v).symm ap)
    simp only [code2SumHelperMap_apply, Equiv.apply_symm_apply, Pi.zero_apply] at hidx
    simpa [ap, Finset.sum_apply] using hidx
  · set ap := code2ZeroDigitEquiv hs m v idx
    simpa [ap, Finset.sum_apply] using
      congrFun (h ap.1.1 (mem_code2ZeroDigitIndices.mp ap.1.2)) ap.2

/-- Base-code column bound `2 * v * s + w < K + r` for group `v` and `w < s`. -/
theorem code2_groupCol_lt {K k r s : ℕ} (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (v : Fin (code2GroupCount k r s)) (w : Fin s) : 2 * v.1 * s + w.1 < K + r := by
  have := v.2; have := w.2; nlinarith

/-- Base-code column bound `2 * v * s + s + w < K + r` for group `v` and `w < s`. -/
theorem code2_groupLastCol_lt {K k r s : ℕ} (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (v : Fin (code2GroupCount k r s)) {w : ℕ} (hw : w < s) : 2 * v.1 * s + s + w < K + r := by
  have := v.2; nlinarith

/-- Aggregated in-group vector `b_{u'}` (`u' : Fin s`) in group `v` at zero-digit base row `a`
obtained after summing the parity-check block rows `a(v, 0), ..., a(v, s - 1)`. -/
def code2GroupAggregatedVec {F : Type*} [Field F] {k r s m : ℕ} (hdvd : (s + 1) ∣ k + r)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (v : Fin (code2GroupCount k r s)) (a : Fin (code2GridLen k r s)) (u' : Fin s) : Fin m → F :=
  Ψ₁ *ᵥ (∑ w : Fin s, if w.1 < u'.1 then
      chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v u'.castSucc))
        (finReplaceDigit a v w) else 0) +
  chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v u'.castSucc))
    (finReplaceDigit a v u') +
  Ψ₂ *ᵥ (∑ w : Fin s, if u'.1 < w.1 then
      chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v u'.castSucc))
        (finReplaceDigit a v w) else 0) +
  Ψ₄ *ᵥ (∑ w : Fin s, if w.1 < u'.1 then
      chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v w.castSucc))
        (finReplaceDigit a v u') else 0) +
  Ψ₃ *ᵥ (∑ w : Fin s, if u'.1 < w.1 then
      chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v w.castSucc))
        (finReplaceDigit a v u') else 0)

/-- Defining formula for `code2GroupAggregatedVec`. -/
theorem code2GroupAggregatedVec_def {F : Type*} [Field F] {k r s m : ℕ} (hdvd : (s + 1) ∣ k + r)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (v : Fin (code2GroupCount k r s)) (a : Fin (code2GridLen k r s)) (u' : Fin s) :
    code2GroupAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a u' =
      Ψ₁ *ᵥ (∑ w : Fin s, if w.1 < u'.1 then
          chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v u'.castSucc))
            (finReplaceDigit a v w) else 0) +
      chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v u'.castSucc))
        (finReplaceDigit a v u') +
      Ψ₂ *ᵥ (∑ w : Fin s, if u'.1 < w.1 then
          chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v u'.castSucc))
            (finReplaceDigit a v w) else 0) +
      Ψ₄ *ᵥ (∑ w : Fin s, if w.1 < u'.1 then
          chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v w.castSucc))
            (finReplaceDigit a v u') else 0) +
      Ψ₃ *ᵥ (∑ w : Fin s, if u'.1 < w.1 then
          chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v w.castSucc))
            (finReplaceDigit a v u') else 0) := by rfl

private def diagPsi {F : Type*} [Field F] {m : ℕ}
    (Ψ₁ Ψ₂ : Matrix (Fin m) (Fin m) F) (av u : ℕ) : Matrix (Fin m) (Fin m) F :=
  if av < u then Ψ₁ else if av = u then 1 else Ψ₂

private lemma sum_fin_trichotomy {M : Type*} [AddCommMonoid M] {s u : ℕ} (hu : u < s)
    (f1 : Fin s → M) (f2 : M) (f3 : Fin s → M) :
    (∑ w : Fin s, if w.1 < u then f1 w else if w.1 = u then f2 else f3 w) =
      (∑ w : Fin s, if w.1 < u then f1 w else 0) + f2 +
      (∑ w : Fin s, if u < w.1 then f3 w else 0) := by
  have hterm : ∀ w : Fin s,
      (if w.1 < u then f1 w else if w.1 = u then f2 else f3 w) =
      (if w.1 < u then f1 w else 0) + (if w = ⟨u, hu⟩ then f2 else 0) +
      (if u < w.1 then f3 w else 0) := by
    intro w; rcases lt_trichotomy w.1 u with hlt | rfl | hgt
    · simp [hlt, show w ≠ ⟨u, hu⟩ from fun h ↦ hlt.ne (congrArg Fin.val h),
        show ¬ u < w.1 by omega]
    · simp
    · simp [show ¬ w.1 < u by omega, show w.1 ≠ u by omega,
        show w ≠ ⟨u, hu⟩ from fun h ↦ hgt.ne' (congrArg Fin.val h), hgt]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private def singleNodeRowTerm {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (i : Fin r) (j : Fin (k + r)) (b : Fin (code2GridLen k r s)) : Fin m → F :=
  if hu : j.1 % (s + 1) < s then
    if sDigit s b.1 (j.1 / (s + 1)) = j.1 % (s + 1) then
      (∑ w : Fin s,
        if w.1 < j.1 % (s + 1) then
          A i ⟨2 * (j.1 / (s + 1)) * s + w.1,
            code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ *ᵥ
            (Ψ₃ *ᵥ chunk m (code2GridLen k r s) (c j)
              (finReplaceDigit b ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w))
        else 0) +
      A i ⟨2 * (j.1 / (s + 1)) * s + j.1 % (s + 1),
        code2_colIdx_lt_of_lt hdvd hbound j.2 hu⟩ *ᵥ
        chunk m (code2GridLen k r s) (c j) b +
      (∑ w : Fin s,
        if j.1 % (s + 1) < w.1 then
          A i ⟨2 * (j.1 / (s + 1)) * s + w.1,
            code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ *ᵥ
            (Ψ₄ *ᵥ chunk m (code2GridLen k r s) (c j)
              (finReplaceDigit b ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w))
        else 0)
    else
      A i ⟨2 * (j.1 / (s + 1)) * s + j.1 % (s + 1),
        code2_colIdx_lt_of_lt hdvd hbound j.2 hu⟩ *ᵥ
        ((if sDigit s b.1 (j.1 / (s + 1)) < j.1 % (s + 1) then Ψ₁ else Ψ₂) *ᵥ
          chunk m (code2GridLen k r s) (c j) b)
  else
    A i ⟨2 * (j.1 / (s + 1)) * s + s + sDigit s b.1 (j.1 / (s + 1)),
      code2_last_colIdx_lt_of_lt hdvd hbound j.2 (sDigit_lt hs)⟩ *ᵥ
      chunk m (code2GridLen k r s) (c j) b

private def groupBlockRowTerm {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (i : Fin r) (v' : Fin (code2GroupCount k r s)) (b : Fin (code2GridLen k r s)) :
    Fin m → F :=
  (∑ u' : Fin s,
    if u'.1 < sDigit s b.1 v'.1 then
      A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
        (Ψ₃ *ᵥ chunk m (code2GridLen k r s)
          (c (code2NodeOfGroupMod hdvd v'
            ⟨sDigit s b.1 v'.1, (sDigit_lt hs).trans (Nat.lt_succ_self s)⟩))
          (finReplaceDigit b v' u'))
    else 0) +
  (∑ u' : Fin s,
    A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
      (diagPsi Ψ₁ Ψ₂ (sDigit s b.1 v'.1) u'.1 *ᵥ
        chunk m (code2GridLen k r s)
          (c (code2NodeOfGroupMod hdvd v' u'.castSucc)) b)) +
  (∑ u' : Fin s,
    if sDigit s b.1 v'.1 < u'.1 then
      A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
        (Ψ₄ *ᵥ chunk m (code2GridLen k r s)
          (c (code2NodeOfGroupMod hdvd v'
            ⟨sDigit s b.1 v'.1, (sDigit_lt hs).trans (Nat.lt_succ_self s)⟩))
          (finReplaceDigit b v' u'))
    else 0) +
  A i ⟨2 * v'.1 * s + s + sDigit s b.1 v'.1, code2_groupLastCol_lt hbound v' (sDigit_lt hs)⟩ *ᵥ
    chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v' (Fin.last s))) b

private lemma mulVec_mulVec_sum_ite {F : Type*} [Field F] {s m : ℕ}
    (M N : Matrix (Fin m) (Fin m) F) (P : Fin s → Prop) [DecidablePred P]
    (x : Fin s → Fin m → F) :
    M *ᵥ (N *ᵥ ∑ w : Fin s, if P w then x w else 0) =
      ∑ w : Fin s, if P w then M *ᵥ (N *ᵥ x w) else 0 := by
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · rfl
  · rw [Matrix.mulVec_zero, Matrix.mulVec_zero]

private lemma mulVec_diagPsi_sum {F : Type*} [Field F] {s m : ℕ}
    (M Ψ₁ Ψ₂ : Matrix (Fin m) (Fin m) F) (u' : Fin s) (x : Fin s → Fin m → F) :
    M *ᵥ (Ψ₁ *ᵥ ∑ w : Fin s, if w.1 < u'.1 then x w else 0) +
      M *ᵥ x u' +
      M *ᵥ (Ψ₂ *ᵥ ∑ w : Fin s, if u'.1 < w.1 then x w else 0) =
    ∑ z : Fin s, M *ᵥ (diagPsi Ψ₁ Ψ₂ z.1 u'.1 *ᵥ x z) := by
  rw [mulVec_mulVec_sum_ite, mulVec_mulVec_sum_ite, ← sum_fin_trichotomy u'.2]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  dsimp [diagPsi]; split_ifs with h1 h2
  · rfl
  · obtain rfl : w = u' := Fin.ext h2; rw [Matrix.one_mulVec]
  · rfl

private lemma code2_singleGroup_blockRow {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (i : Fin r) (v' : Fin (code2GroupCount k r s)) (b : Fin (code2GridLen k r s)) :
    (∑ u : Fin (s + 1),
      singleNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i (code2NodeOfGroupMod hdvd v' u) b) =
      groupBlockRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i v' b := by
  rw [Fin.sum_univ_castSucc, groupBlockRowTerm]
  congr 1
  · set dFin : Fin s := ⟨sDigit s b.1 v'.1, sDigit_lt hs⟩
    have h1 := (Finset.sum_ite_eq' (Finset.univ : Finset (Fin s)) dFin fun _ ↦
      ∑ w : Fin s,
        if w.1 < sDigit s b.1 v'.1 then
          A i ⟨2 * v'.1 * s + w.1, code2_groupCol_lt hbound v' w⟩ *ᵥ
            (Ψ₃ *ᵥ chunk m (code2GridLen k r s)
              (c (code2NodeOfGroupMod hdvd v' dFin.castSucc)) (finReplaceDigit b v' w))
        else 0).trans (ite_true_rep (Finset.mem_univ _) _ _)
    have h3 := (Finset.sum_ite_eq' (Finset.univ : Finset (Fin s)) dFin fun _ ↦
      ∑ w : Fin s,
        if sDigit s b.1 v'.1 < w.1 then
          A i ⟨2 * v'.1 * s + w.1, code2_groupCol_lt hbound v' w⟩ *ᵥ
            (Ψ₄ *ᵥ chunk m (code2GridLen k r s)
              (c (code2NodeOfGroupMod hdvd v' dFin.castSucc)) (finReplaceDigit b v' w))
        else 0).trans (ite_true_rep (Finset.mem_univ _) _ _)
    refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 rfl) h3)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    have hj_div := code2NodeOfGroupMod_div hdvd v' u'.castSucc
    have hj_mod : (code2NodeOfGroupMod hdvd v' u'.castSucc).1 % (s + 1) = u'.1 := by
      rw [code2NodeOfGroupMod_mod, Fin.val_castSucc]
    have hu_lt : (code2NodeOfGroupMod hdvd v' u'.castSucc).1 % (s + 1) < s := hj_mod ▸ u'.2
    have hcol_u :
        (⟨2 * ((code2NodeOfGroupMod hdvd v' u'.castSucc).1 / (s + 1)) * s +
            (code2NodeOfGroupMod hdvd v' u'.castSucc).1 % (s + 1),
          code2_colIdx_lt_of_lt hdvd hbound (code2NodeOfGroupMod hdvd v' u'.castSucc).2 hu_lt⟩ :
          Fin (K + r)) = ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ := by
      apply Fin.ext
      change 2 * ((code2NodeOfGroupMod hdvd v' u'.castSucc).1 / (s + 1)) * s +
          (code2NodeOfGroupMod hdvd v' u'.castSucc).1 % (s + 1) = 2 * v'.1 * s + u'.1
      rw [hj_div, hj_mod]
    dsimp only [singleNodeRowTerm]; rw [dite_true_rep hu_lt]
    by_cases heq : sDigit s b.1 v'.1 = u'.1
    · have hu_eq : u' = dFin := Fin.ext heq.symm; subst hu_eq
      have heq' : sDigit s b.1 ((code2NodeOfGroupMod hdvd v' dFin.castSucc).1 / (s + 1)) =
          (code2NodeOfGroupMod hdvd v' dFin.castSucc).1 % (s + 1) := by rw [hj_div, hj_mod]
      have hv_eq :
          (⟨(code2NodeOfGroupMod hdvd v' dFin.castSucc).1 / (s + 1),
            div_lt_code2GroupCount hdvd (code2NodeOfGroupMod hdvd v' dFin.castSucc).2⟩ :
            Fin (code2GroupCount k r s)) = v' := Fin.ext hj_div
      rw [ite_true_rep heq', ite_true_rep rfl, ite_true_rep rfl, hcol_u]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [hj_mod]; split_ifs
        · rw [hv_eq]; congr 2; apply Fin.ext
          change 2 * ((code2NodeOfGroupMod hdvd v' dFin.castSucc).1 / (s + 1)) * s + w.1 =
            2 * v'.1 * s + w.1
          rw [hj_div]
        · rfl
      · dsimp only [diagPsi]
        rw [ite_false_rep (lt_irrefl _), ite_true_rep (rfl : sDigit s b.1 v'.1 = dFin.1),
          Matrix.one_mulVec]
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [hj_mod]; split_ifs
        · rw [hv_eq]; congr 2; apply Fin.ext
          change 2 * ((code2NodeOfGroupMod hdvd v' dFin.castSucc).1 / (s + 1)) * s + w.1 =
            2 * v'.1 * s + w.1
          rw [hj_div]
        · rfl
    · have hu_ne : u' ≠ dFin := fun h ↦ heq (congrArg Fin.val h).symm
      have heq' : sDigit s b.1 ((code2NodeOfGroupMod hdvd v' u'.castSucc).1 / (s + 1)) ≠
          (code2NodeOfGroupMod hdvd v' u'.castSucc).1 % (s + 1) := by rwa [hj_div, hj_mod]
      rw [ite_false_rep heq', ite_false_rep hu_ne, ite_false_rep hu_ne, zero_add, add_zero,
        hcol_u]
      dsimp only [diagPsi]
      by_cases hlt : sDigit s b.1 v'.1 < u'.1
      · have hlt' : sDigit s b.1 ((code2NodeOfGroupMod hdvd v' u'.castSucc).1 / (s + 1)) <
            (code2NodeOfGroupMod hdvd v' u'.castSucc).1 % (s + 1) := by rwa [hj_div, hj_mod]
        rw [ite_true_rep hlt', ite_true_rep hlt]
      · have hlt' : ¬ sDigit s b.1 ((code2NodeOfGroupMod hdvd v' u'.castSucc).1 / (s + 1)) <
            (code2NodeOfGroupMod hdvd v' u'.castSucc).1 % (s + 1) := by rwa [hj_div, hj_mod]
        rw [ite_false_rep hlt', ite_false_rep hlt, ite_false_rep heq]
  · have hj_div := code2NodeOfGroupMod_div hdvd v' (Fin.last s)
    have hj_mod : (code2NodeOfGroupMod hdvd v' (Fin.last s)).1 % (s + 1) = s := by
      rw [code2NodeOfGroupMod_mod, Fin.val_last]
    have hnot : ¬ (code2NodeOfGroupMod hdvd v' (Fin.last s)).1 % (s + 1) < s := by
      rw [hj_mod]; exact lt_irrefl s
    dsimp only [singleNodeRowTerm]; rw [dite_false_rep hnot]; congr 2; apply Fin.ext
    change 2 * ((code2NodeOfGroupMod hdvd v' (Fin.last s)).1 / (s + 1)) * s + s +
        sDigit s b.1 ((code2NodeOfGroupMod hdvd v' (Fin.last s)).1 / (s + 1)) =
      2 * v'.1 * s + s + sDigit s b.1 v'.1
    rw [hj_div]

/-- Summed block-row parity-check equation over `finReplaceDigit a v z` (`z : Fin s`) for any
codeword `c ∈ code2` and zero-digit base row `a` (`sDigit s a.1 v.1 = 0`). -/
theorem code2_summed_blockRow_eq_zero {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    {c : Fin (k + r) → Fin (code2Subpacket k r s m) → F}
    (hc : c ∈ code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄)
    (v : Fin (code2GroupCount k r s))
    {a : Fin (code2GridLen k r s)} (_ha0 : sDigit s a.1 v.1 = 0)
    (i : Fin r) :
    (∑ v' ∈ Finset.univ.erase v,
      ((∑ u' : Fin s,
          if u'.1 < sDigit s a.1 v'.1 then
            A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
              (Ψ₃ *ᵥ ∑ z : Fin s,
                chunk m (code2GridLen k r s)
                  (c (code2NodeOfGroupMod hdvd v'
                    ⟨sDigit s a.1 v'.1, (sDigit_lt hs).trans (Nat.lt_succ_self s)⟩))
                  (finReplaceDigit (finReplaceDigit a v' u') v z))
          else 0) +
        (∑ u' : Fin s,
          A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
            ((if sDigit s a.1 v'.1 < u'.1 then Ψ₁
              else if sDigit s a.1 v'.1 = u'.1 then 1 else Ψ₂) *ᵥ
              ∑ z : Fin s,
                chunk m (code2GridLen k r s)
                  (c (code2NodeOfGroupMod hdvd v' u'.castSucc))
                  (finReplaceDigit a v z))) +
        (∑ u' : Fin s,
          if sDigit s a.1 v'.1 < u'.1 then
            A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
              (Ψ₄ *ᵥ ∑ z : Fin s,
                chunk m (code2GridLen k r s)
                  (c (code2NodeOfGroupMod hdvd v'
                    ⟨sDigit s a.1 v'.1, (sDigit_lt hs).trans (Nat.lt_succ_self s)⟩))
                  (finReplaceDigit (finReplaceDigit a v' u') v z))
          else 0) +
        A i ⟨2 * v'.1 * s + s + sDigit s a.1 v'.1,
          code2_groupLastCol_lt hbound v' (sDigit_lt hs)⟩ *ᵥ
          (∑ z : Fin s,
            chunk m (code2GridLen k r s)
              (c (code2NodeOfGroupMod hdvd v' (Fin.last s)))
              (finReplaceDigit a v z)))) +
    (∑ u' : Fin s,
      A i ⟨2 * v.1 * s + u'.1, code2_groupCol_lt hbound v u'⟩ *ᵥ
        code2GroupAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a u') +
    (∑ u' : Fin s,
      A i ⟨2 * v.1 * s + s + u'.1, code2_groupLastCol_lt hbound v u'.2⟩ *ᵥ
        chunk m (code2GridLen k r s)
          (c (code2NodeOfGroupMod hdvd v (Fin.last s)))
          (finReplaceDigit a v u')) = 0 := by
  have hsum_zero :
      (∑ z : Fin s, ∑ v' : Fin (code2GroupCount k r s),
        groupBlockRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i v' (finReplaceDigit a v z)) = 0 := by
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hrow :
        (∑ j : Fin (k + r),
          singleNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i j (finReplaceDigit a v z)) = 0 :=
      code2_blockRow_sum_eq_zero hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ hc i (finReplaceDigit a v z)
    rw [← Fintype.sum_equiv (code2GroupModEquiv hdvd) _
      (fun j ↦ singleNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i j (finReplaceDigit a v z))
      (fun _ ↦ rfl), Fintype.sum_prod_type] at hrow
    refine (Finset.sum_congr rfl fun v' _ ↦ ?_).trans hrow
    rw [← code2_singleGroup_blockRow hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i v' (finReplaceDigit a v z)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [code2GroupModEquiv_apply]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm] at hsum_zero
  rw [add_assoc]
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) hsum_zero
  · refine Finset.sum_congr rfl fun v' hv' ↦ ?_
    have hvne : v' ≠ v := (Finset.mem_erase.mp hv').1
    have hdig : ∀ z : Fin s, sDigit s (finReplaceDigit a v z).1 v'.1 = sDigit s a.1 v'.1 :=
      fun z ↦ sDigit_finReplaceDigit_ne a v (Fin.val_ne_of_ne hvne) z
    have hnode_dig : ∀ z : Fin s,
        code2NodeOfGroupMod hdvd v'
          ⟨sDigit s (finReplaceDigit a v z).1 v'.1,
            (sDigit_lt hs).trans (Nat.lt_succ_self s)⟩ =
        code2NodeOfGroupMod hdvd v'
          ⟨sDigit s a.1 v'.1, (sDigit_lt hs).trans (Nat.lt_succ_self s)⟩ :=
      fun z ↦ congrArg (code2NodeOfGroupMod hdvd v') (Fin.ext (hdig z))
    dsimp only [groupBlockRowTerm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      by_cases hlt : u'.1 < sDigit s a.1 v'.1
      · rw [ite_true_rep hlt, Matrix.mulVec_sum, Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by
          rw [hnode_dig z, hdig z, ite_true_rep hlt, finReplaceDigit_comm a hvne.symm z u']
      · rw [ite_false_rep hlt]
        refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
        exact ite_false_rep (fun h ↦ hlt ((hdig z) ▸ h)) _ 0
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [hdig z]; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      by_cases hlt : sDigit s a.1 v'.1 < u'.1
      · rw [ite_true_rep hlt, Matrix.mulVec_sum, Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by
          rw [hnode_dig z, hdig z, ite_true_rep hlt, finReplaceDigit_comm a hvne.symm z u']
      · rw [ite_false_rep hlt]
        refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
        exact ite_false_rep (fun h ↦ hlt ((hdig z) ▸ h)) _ 0
    · rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      congr 2; apply Fin.ext
      change 2 * v'.1 * s + s + sDigit s a.1 v'.1 =
        2 * v'.1 * s + s + sDigit s (finReplaceDigit a v z).1 v'.1
      rw [hdig z]
  · have hv_rhs :
        (∑ z : Fin s,
          groupBlockRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i v (finReplaceDigit a v z)) =
        (∑ z : Fin s,
          ((∑ u' : Fin s,
              if u'.1 < z.1 then
                A i ⟨2 * v.1 * s + u'.1, code2_groupCol_lt hbound v u'⟩ *ᵥ
                  (Ψ₃ *ᵥ chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v z.castSucc))
                    (finReplaceDigit a v u'))
              else 0) +
            (∑ u' : Fin s,
              A i ⟨2 * v.1 * s + u'.1, code2_groupCol_lt hbound v u'⟩ *ᵥ
                (diagPsi Ψ₁ Ψ₂ z.1 u'.1 *ᵥ
                  chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v u'.castSucc))
                    (finReplaceDigit a v z))) +
            (∑ u' : Fin s,
              if z.1 < u'.1 then
                A i ⟨2 * v.1 * s + u'.1, code2_groupCol_lt hbound v u'⟩ *ᵥ
                  (Ψ₄ *ᵥ chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v z.castSucc))
                    (finReplaceDigit a v u'))
              else 0) +
            A i ⟨2 * v.1 * s + s + z.1, code2_groupLastCol_lt hbound v z.2⟩ *ᵥ
              chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v (Fin.last s)))
                (finReplaceDigit a v z))) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hself := sDigit_finReplaceDigit_self a v z
      have hnode : code2NodeOfGroupMod hdvd v
          ⟨sDigit s (finReplaceDigit a v z).1 v.1, (sDigit_lt hs).trans (Nat.lt_succ_self s)⟩ =
          code2NodeOfGroupMod hdvd v z.castSucc :=
        congrArg (code2NodeOfGroupMod hdvd v) (Fin.ext hself)
      dsimp only [groupBlockRowTerm]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun u' _ ↦ ?_) (Finset.sum_congr rfl fun u' _ ↦ ?_))
        (Finset.sum_congr rfl fun u' _ ↦ ?_)) ?_
      · have hidem := finReplaceDigit_idem a v z u'; rw [hnode, hself, hidem]
      · rw [hself]
      · have hidem := finReplaceDigit_idem a v z u'; rw [hnode, hself, hidem]
      · congr 2; apply Fin.ext
        change 2 * v.1 * s + s + sDigit s (finReplaceDigit a v z).1 v.1 = 2 * v.1 * s + s + z.1
        rw [hself]
    rw [hv_rhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ rfl
    refine Eq.trans ?_
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm) Finset.sum_comm).symm
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [code2GroupAggregatedVec_def, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_add, mulVec_diagPsi_sum, mulVec_mulVec_sum_ite, mulVec_mulVec_sum_ite]
    abel

end SummedBlockRow

/-! ### 2. Group-Final Node Recovery (`j % (s + 1) = s`) and Unified Theorem 9 -/

section GroupFinalAndUnifiedRepair

/-- Kernel vanishing lemma for repairing a group-final node `j` (`j % (s + 1) = s`) in Generic
Construction 2: if `code2SumHelperMap` vanishes on `c t` for every `t ∈ code2HelperFinsetLast`,
then `c j = 0`. -/
theorem code2_eq_zero_of_sumHelper_eq_zero {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) = s)
    {c : Fin (k + r) → Fin (code2Subpacket k r s m) → F}
    (hc : c ∈ code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄)
    (hobs : ∀ t : (↑(code2HelperFinsetLast k r s j) : Set (Fin (k + r))),
      code2SumHelperMap F hs m ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ (c t.1) = 0) :
    c j = 0 := by
  set v : Fin (code2GroupCount k r s) := ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩
  have hj_eq : code2NodeOfGroupMod hdvd v (Fin.last s) = j :=
    Fin.ext (calc (code2NodeOfGroupMod hdvd v (Fin.last s)).1
        = (s + 1) * (j.1 / (s + 1)) + s := by rw [code2NodeOfGroupMod_val, Fin.val_last, mul_comm]
      _ = (s + 1) * (j.1 / (s + 1)) + j.1 % (s + 1) := by rw [hu]
      _ = j.1 := Nat.div_add_mod j.1 (s + 1))
  have hhelper_sum : ∀ t : Fin (k + r), t.1 / (s + 1) ≠ v.1 →
      ∀ b : Fin (code2GridLen k r s), sDigit s b.1 v.1 = 0 →
        (∑ z : Fin s, chunk m (code2GridLen k r s) (c t) (finReplaceDigit b v z)) = 0 := by
    intro t htne b hb0
    exact (code2SumHelperMap_eq_zero_iff hs m v (c t)).mp
      (hobs ⟨t, (mem_code2HelperFinsetLast_iff hu).mpr htne⟩) b hb0
  have hchunk_zero : ∀ a : Fin (code2GridLen k r s), sDigit s a.1 v.1 = 0 →
      ∀ u' : Fin s, chunk m (code2GridLen k r s) (c j) (finReplaceDigit a v u') = 0 := by
    intro a ha0
    have hcard_sum : Fintype.card (Fin s ⊕ Fin s) = r := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    let eIdx : Fin r ≃ Fin s ⊕ Fin s := (Fintype.equivFinOfCardEq hcard_sum).symm
    let col0 : Fin s ⊕ Fin s → Fin (K + r) :=
      Sum.elim
        (fun u' ↦ ⟨2 * v.1 * s + u'.1, code2_groupCol_lt hbound v u'⟩)
        (fun u' ↦ ⟨2 * v.1 * s + s + u'.1, code2_groupLastCol_lt hbound v u'.2⟩)
    have hcol0_inj : Function.Injective col0 := by
      rintro (u₁ | u₁) (u₂ | u₂) heq <;>
        have hv := congrArg Fin.val heq <;> dsimp only [col0, Sum.elim_inl, Sum.elim_inr] at hv
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · have := u₁.2; omega
      · have := u₂.2; omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    let y0 : Fin s ⊕ Fin s → Fin m → F :=
      Sum.elim (code2GroupAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a)
        (fun u' ↦ chunk m (code2GridLen k r s) (c j) (finReplaceDigit a v u'))
    have hsum0 : ∀ i : Fin r, ∑ idx : Fin r, A i (col0 (eIdx idx)) *ᵥ y0 (eIdx idx) = 0 := by
      intro i
      rw [Fintype.sum_equiv eIdx _ (fun z ↦ A i (col0 z) *ᵥ y0 z) (fun _ ↦ rfl),
        Fintype.sum_sum_type]
      have htot := code2_summed_blockRow_eq_zero hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ hc v ha0 i
      rw [hj_eq, add_assoc] at htot
      have herase :
          (∑ v' ∈ Finset.univ.erase v,
            ((∑ u' : Fin s,
                if u'.1 < sDigit s a.1 v'.1 then
                  A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
                    (Ψ₃ *ᵥ ∑ z : Fin s,
                      chunk m (code2GridLen k r s)
                        (c (code2NodeOfGroupMod hdvd v'
                          ⟨sDigit s a.1 v'.1, (sDigit_lt hs).trans (Nat.lt_succ_self s)⟩))
                        (finReplaceDigit (finReplaceDigit a v' u') v z))
                else 0) +
              (∑ u' : Fin s,
                A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
                  ((if sDigit s a.1 v'.1 < u'.1 then Ψ₁
                    else if sDigit s a.1 v'.1 = u'.1 then 1 else Ψ₂) *ᵥ
                    ∑ z : Fin s,
                      chunk m (code2GridLen k r s)
                        (c (code2NodeOfGroupMod hdvd v' u'.castSucc))
                        (finReplaceDigit a v z))) +
              (∑ u' : Fin s,
                if sDigit s a.1 v'.1 < u'.1 then
                  A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
                    (Ψ₄ *ᵥ ∑ z : Fin s,
                      chunk m (code2GridLen k r s)
                        (c (code2NodeOfGroupMod hdvd v'
                          ⟨sDigit s a.1 v'.1, (sDigit_lt hs).trans (Nat.lt_succ_self s)⟩))
                        (finReplaceDigit (finReplaceDigit a v' u') v z))
                else 0) +
              A i ⟨2 * v'.1 * s + s + sDigit s a.1 v'.1,
                code2_groupLastCol_lt hbound v' (sDigit_lt hs)⟩ *ᵥ
                (∑ z : Fin s,
                  chunk m (code2GridLen k r s)
                    (c (code2NodeOfGroupMod hdvd v' (Fin.last s)))
                    (finReplaceDigit a v z)))) = 0 := by
        refine Finset.sum_eq_zero fun v' hv' ↦ ?_
        have hvne : v'.1 ≠ v.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hv').1
        have hnode_ne : ∀ w : Fin (s + 1), (code2NodeOfGroupMod hdvd v' w).1 / (s + 1) ≠ v.1 :=
          fun w ↦ (code2NodeOfGroupMod_div hdvd v' w).trans_ne hvne
        have hrep0 : ∀ u' : Fin s, sDigit s (finReplaceDigit a v' u').1 v.1 = 0 :=
          fun u' ↦ (sDigit_finReplaceDigit_ne a v' hvne.symm u').trans ha0
        have h1 : (∑ u' : Fin s,
            if u'.1 < sDigit s a.1 v'.1 then
              A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
                (Ψ₃ *ᵥ ∑ z : Fin s,
                  chunk m (code2GridLen k r s)
                    (c (code2NodeOfGroupMod hdvd v'
                      ⟨sDigit s a.1 v'.1, (sDigit_lt hs).trans (Nat.lt_succ_self s)⟩))
                    (finReplaceDigit (finReplaceDigit a v' u') v z))
            else 0) = 0 := Finset.sum_eq_zero fun u' _ ↦ by
          split_ifs
          · rw [hhelper_sum _ (hnode_ne _) _ (hrep0 u'), Matrix.mulVec_zero, Matrix.mulVec_zero]
          · rfl
        have h2 : (∑ u' : Fin s,
            A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
              ((if sDigit s a.1 v'.1 < u'.1 then Ψ₁
                else if sDigit s a.1 v'.1 = u'.1 then 1 else Ψ₂) *ᵥ
                ∑ z : Fin s,
                  chunk m (code2GridLen k r s)
                    (c (code2NodeOfGroupMod hdvd v' u'.castSucc))
                    (finReplaceDigit a v z))) = 0 := Finset.sum_eq_zero fun u' _ ↦ by
          rw [hhelper_sum _ (hnode_ne _) _ ha0, Matrix.mulVec_zero, Matrix.mulVec_zero]
        have h3 : (∑ u' : Fin s,
            if sDigit s a.1 v'.1 < u'.1 then
              A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
                (Ψ₄ *ᵥ ∑ z : Fin s,
                  chunk m (code2GridLen k r s)
                    (c (code2NodeOfGroupMod hdvd v'
                      ⟨sDigit s a.1 v'.1, (sDigit_lt hs).trans (Nat.lt_succ_self s)⟩))
                    (finReplaceDigit (finReplaceDigit a v' u') v z))
            else 0) = 0 := Finset.sum_eq_zero fun u' _ ↦ by
          split_ifs
          · rw [hhelper_sum _ (hnode_ne _) _ (hrep0 u'), Matrix.mulVec_zero, Matrix.mulVec_zero]
          · rfl
        have h4 : A i ⟨2 * v'.1 * s + s + sDigit s a.1 v'.1,
              code2_groupLastCol_lt hbound v' (sDigit_lt hs)⟩ *ᵥ
            (∑ z : Fin s,
              chunk m (code2GridLen k r s)
                (c (code2NodeOfGroupMod hdvd v' (Fin.last s)))
                (finReplaceDigit a v z)) = 0 := by
          rw [hhelper_sum _ (hnode_ne _) _ ha0, Matrix.mulVec_zero]
        rw [h1, h2, h3, h4, add_zero, add_zero, add_zero]
      rwa [herase, zero_add] at htot
    have hy_zero := baseCode_eq_zero_of_indexed_sum_mulVec_eq_zero hA
      (hcol0_inj.comp eIdx.injective) hsum0
    intro u'; simpa [y0] using hy_zero (eIdx.symm (Sum.inr u'))
  ext x; rw [Pi.zero_apply]
  set bp := (eBlock m (code2GridLen k r s)).symm x
  set a : Fin (code2GridLen k r s) := finReplaceDigit bp.1 v ⟨0, hs⟩
  have ha0 : sDigit s a.1 v.1 = 0 := sDigit_finReplaceDigit_self bp.1 v ⟨0, hs⟩
  have hb_eq : finReplaceDigit a v ⟨sDigit s bp.1.1 v.1, sDigit_lt hs⟩ = bp.1 := by
    apply Fin.ext
    change replaceDigit s (replaceDigit s bp.1.1 v.1 0) v.1 (sDigit s bp.1.1 v.1) = bp.1.1
    rw [replaceDigit_idem hs, replaceDigit_self]
  have hb0 : chunk m (code2GridLen k r s) (c j) bp.1 = 0 :=
    hb_eq ▸ hchunk_zero a ha0 ⟨sDigit s bp.1.1 v.1, sDigit_lt hs⟩
  have hbp := (chunk_apply m (code2GridLen k r s) (c j) bp.1 bp.2).symm.trans (congrFun hb0 bp.2)
  have hx_eq : (eBlock m (code2GridLen k r s) (bp.1, bp.2) : Fin (code2Subpacket k r s m)) = x :=
    (eBlock m (code2GridLen k r s)).apply_symm_apply x
  exact hx_eq ▸ hbp

/-- Linear repair of any group-final node `j` (`j % (s + 1) = s`) in Generic Construction 2 from
`code2HelperFinsetLast k r s j` downloading `code2Subpacket k r s m / s` symbols per helper. -/
theorem code2_hasLinearRepair_of_mod_eq {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) = s) :
    TauCeti.HasLinearRepair (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) j
      (↑(code2HelperFinsetLast k r s j) : Set (Fin (k + r)))
      (fun _ ↦ code2Subpacket k r s m / s) :=
  hasLinearRepair_of_eq_zero _ j _ (notMem_code2HelperFinsetLast_self k r s j) _
    (fun _ ↦ code2SumHelperMap F hs m ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩)
    fun _ hc hobs ↦ code2_eq_zero_of_sumHelper_eq_zero hs hr hdvd hbound hA Ψ₁ Ψ₂ Ψ₃ Ψ₄ hu hc hobs

/-- Unified single-node linear repair for every node `j : Fin (k + r)` of Generic Construction 2
connecting to `k + s - 1` helpers and downloading `code2Subpacket k r s m / s` symbols per
helper. -/
theorem code2_hasLinearRepair {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    (j : Fin (k + r)) :
    ∃ D : Set (Fin (k + r)), j ∉ D ∧ D.ncard = k + s - 1 ∧
      TauCeti.HasLinearRepair (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) j D
        (fun _ ↦ code2Subpacket k r s m / s) := by
  by_cases hu : j.1 % (s + 1) < s
  · have hsr : s ≤ r := by omega
    obtain ⟨G, hGsub, hGcard⟩ := exists_subset_code2OtherNodes_card hsr hdvd j
    refine ⟨↑(code2HelperFinsetLt k r s j G), notMem_code2HelperFinsetLt_self hu hGsub,
      ncard_coe_code2HelperFinsetLt hdvd hu hGsub hGcard, ?_⟩
    exact hasLinearRepair_of_eq_zero _ j _ (notMem_code2HelperFinsetLt_self hu hGsub) _
      (fun _ ↦ code2AccessHelperMap F hs hdvd m hu) fun _ hc hobs ↦
      code2_eq_zero_of_accessedCoords_eq_zero hs hsr hdvd hbound hA
        hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair hu hGsub hGcard hc fun t x ↦
        (code2AccessHelperMap_eq_zero_iff hs hdvd m hu _).mp (hobs t) x
  · have hlt : j.1 % (s + 1) < s + 1 := Nat.mod_lt j.1 (Nat.succ_pos s)
    have hu_eq : j.1 % (s + 1) = s := by omega
    exact ⟨↑(code2HelperFinsetLast k r s j), notMem_code2HelperFinsetLast_self k r s j,
      ncard_coe_code2HelperFinsetLast hs hr hdvd hu_eq,
      code2_hasLinearRepair_of_mod_eq hs hr hdvd hbound hA Ψ₁ Ψ₂ Ψ₃ Ψ₄ hu_eq⟩

end GroupFinalAndUnifiedRepair

/-! ### 3. Optimal Repair Bandwidth of Generic Construction 2 (Section IV-A, Theorem 8) -/

section OptimalRepairBandwidth

/-- Every node `j : Fin (k + r)` of Generic Construction 2 (`1 ≤ s`, `r = 2 * s`) achieves
optimal repair bandwidth with `d = k + s - 1` helper nodes. -/
theorem code2_isOptimalRepairNode_gen {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hk : 1 ≤ k) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    (j : Fin (k + r)) :
    IsOptimalRepairNode (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k (k + s - 1) j := by
  classical
  by_cases hu : j.1 % (s + 1) < s
  · exact (code2_isOptimalAccessNode_of_mod_lt hs (by omega) hk hdvd hbound hA
      hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair hu).isOptimalRepairNode
  · have hlt : j.1 % (s + 1) < s + 1 := Nat.mod_lt j.1 (Nat.succ_pos s)
    have hu_eq : j.1 % (s + 1) = s := by omega
    have hg : 0 < code2GroupCount k r s :=
      lt_of_le_of_lt (Nat.zero_le _) (div_lt_code2GroupCount hdvd j.2)
    have hsub : k + s - 1 - k + 1 = s := by omega
    have hmul_sub := mul_div_code2Subpacket hg m
    rw [isOptimalRepairNode_def, Fintype.card_fin, Fintype.card_fin, hsub]
    refine ⟨hk, by omega, by omega, ⟨(k + s - 1) * (code2Subpacket k r s m / s), ?_⟩, ?_⟩
    · rw [← mul_left_comm, hmul_sub]
    · refine ⟨↑(code2HelperFinsetLast k r s j), fun _ ↦ code2Subpacket k r s m / s,
        notMem_code2HelperFinsetLast_self k r s j,
        ncard_coe_code2HelperFinsetLast hs hr hdvd hu_eq,
        code2_hasLinearRepair_of_mod_eq hs hr hdvd hbound hA Ψ₁ Ψ₂ Ψ₃ Ψ₄ hu_eq, ?_⟩
      rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ncard_coe_code2HelperFinsetLast hs hr hdvd hu_eq, ← mul_left_comm, hmul_sub]

/-- General `1 ≤ s` form of optimal repair bandwidth for Generic Construction 2. -/
theorem code2_hasOptimalRepairBandwidth_gen {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hk : 1 ≤ k) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m) :
    HasOptimalRepairBandwidth (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k (k + s - 1) := by
  rw [hasOptimalRepairBandwidth_def]
  exact code2_isOptimalRepairNode_gen hs hr hk hdvd hbound hA hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair

/-- Under `2 ≤ s`, `r = 2 * s`, `1 ≤ k`, `(s + 1) ∣ k + r`, and `k ≤ (s + 1) * (K + r) / r - r`,
every node `j` of Generic Construction 2 achieves optimal repair bandwidth with `d = k + s - 1`
helpers. -/
theorem code2_isOptimalRepairNode {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 2 ≤ s) (hr : r = 2 * s) (hk : 1 ≤ k) (hdvd : (s + 1) ∣ k + r)
    (hkK : k ≤ (s + 1) * (K + r) / r - r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    (j : Fin (k + r)) :
    IsOptimalRepairNode (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k (k + s - 1) j :=
  code2_isOptimalRepairNode_gen (by omega) hr hk hdvd
    (two_mul_s_mul_group_le (by omega) hr hk hdvd hkK) hA hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair j

/-- Generic Construction 2 achieves optimal repair bandwidth across all `k + r` nodes with
`d = k + s - 1` helpers, while simultaneously achieving optimal access bandwidth on all
`s * (k + r) / (s + 1)` nodes satisfying `j % (s + 1) < s`. -/
theorem code2_hasOptimalRepairBandwidth {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 2 ≤ s) (hr : r = 2 * s) (hk : 1 ≤ k) (hdvd : (s + 1) ∣ k + r)
    (hkK : k ≤ (s + 1) * (K + r) / r - r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m) :
    HasOptimalRepairBandwidth (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k (k + s - 1) ∧
      ∀ j : Fin (k + r), j.1 % (s + 1) < s →
        IsOptimalAccessNode (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k (k + s - 1) j := by
  have hbound := two_mul_s_mul_group_le (by omega) hr hk hdvd hkK
  exact ⟨code2_hasOptimalRepairBandwidth_gen (by omega) hr hk hdvd hbound hA
      hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair,
    fun _ hu ↦ code2_isOptimalAccessNode_of_mod_lt (by omega) (by omega) hk hdvd hbound hA
      hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair hu⟩

end OptimalRepairBandwidth

/-! ### 4. Essential Coordinate Support and Average Accessed Symbols (Proposition 10) -/

section AverageAccessedSymbols

/-- Essential coordinate support of a linear map `f : (α → F) →ₗ[F] W`: the set of coordinates
`x : α` on whose standard basis vector `Pi.single x 1` the map `f` is nonzero. -/
def essentialCoords {F α W : Type*} [Semiring F] [DecidableEq α] [AddCommMonoid W] [Module F W]
    (f : (α → F) →ₗ[F] W) : Set α :=
  {x : α | f (Pi.single x 1) ≠ 0}

/-- Defining formula for `essentialCoords`. -/
theorem essentialCoords_def {F α W : Type*} [Semiring F] [DecidableEq α] [AddCommMonoid W]
    [Module F W] (f : (α → F) →ₗ[F] W) :
    essentialCoords f = {x : α | f (Pi.single x 1) ≠ 0} := by rfl

/-- Membership criterion for `essentialCoords`. -/
@[simp, grind =]
theorem mem_essentialCoords {F α W : Type*} [Semiring F] [DecidableEq α] [AddCommMonoid W]
    [Module F W] {f : (α → F) →ₗ[F] W} {x : α} :
    x ∈ essentialCoords f ↔ f (Pi.single x 1) ≠ 0 := Iff.rfl

/-- A linear map on a finite coordinate space depends only on its `essentialCoords`. -/
theorem map_eq_of_eqOn_essentialCoords {F α W : Type*} [Semiring F] [Finite α] [DecidableEq α]
    [AddCommMonoid W] [Module F W] (f : (α → F) →ₗ[F] W) {u v : α → F}
    (h : ∀ x ∈ essentialCoords f, u x = v x) : f u = f v := by
  let _inst : Fintype α := Fintype.ofFinite α
  rw [pi_eq_sum_univ' u, pi_eq_sum_univ' v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul]
  by_cases hx : f (Pi.single x 1) = 0
  · rw [hx, smul_zero, smul_zero]
  · rw [h x hx]

/-- If `f v = 0` whenever `v` vanishes on `S`, then `essentialCoords f ⊆ S`. -/
theorem essentialCoords_subset_of_eq_zero {F α W : Type*} [Semiring F] [DecidableEq α]
    [AddCommMonoid W] [Module F W] {f : (α → F) →ₗ[F] W} {S : Set α}
    (h : ∀ v : α → F, (∀ x ∈ S, v x = 0) → f v = 0) : essentialCoords f ⊆ S := by
  intro x hx
  by_contra hxS
  exact hx (h (Pi.single x 1) fun y hyS ↦ Pi.single_eq_of_ne (by rintro rfl; exact hxS hyS) 1)

/-- Over any nontrivial semiring, the essential coordinate support of `code2AccessHelperMap`
equals `code2AccessedCoords k r s m j`. -/
theorem essentialCoords_code2AccessHelperMap (F : Type*) [Semiring F] [Nontrivial F]
    {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (m : ℕ)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) :
    essentialCoords (code2AccessHelperMap F hs hdvd m hu) = code2AccessedCoords k r s m j := by
  refine Set.Subset.antisymm (essentialCoords_subset_of_eq_zero fun v hv ↦
      (code2AccessHelperMap_eq_zero_iff hs hdvd m hu v).mpr fun x ↦ hv x.1 x.2) ?_
  intro x hx
  rw [mem_essentialCoords]
  intro hzero
  let idx := (code2AccessedCoordsEquiv hs hdvd m hu).symm ⟨x, hx⟩
  have hval := congrFun hzero idx
  rw [code2AccessHelperMap_apply, Equiv.apply_symm_apply, Pi.single_eq_same] at hval
  exact one_ne_zero hval

/-- Each helper under `code2AccessHelperMap` reads `code2Subpacket k r s m / s` coordinates. -/
theorem card_essentialCoords_code2AccessHelperMap (F : Type*) [Semiring F] [Nontrivial F]
    {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (m : ℕ)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) :
    Nat.card (essentialCoords (code2AccessHelperMap F hs hdvd m hu)) =
      code2Subpacket k r s m / s := by
  rw [essentialCoords_code2AccessHelperMap, card_code2AccessedCoords_eq_div hs hdvd hu]

/-- Over any nontrivial semiring, the essential coordinate support of `code2SumHelperMap` is all
of `Set.univ` (all `code2Subpacket k r s m` symbols of the helper node are accessed). -/
theorem essentialCoords_code2SumHelperMap (F : Type*) [Semiring F] [Nontrivial F]
    {k r s : ℕ} (hs : 1 ≤ s) (m : ℕ) (v : Fin (code2GroupCount k r s)) :
    essentialCoords (code2SumHelperMap F hs m v) = Set.univ := by
  ext x
  simp only [mem_essentialCoords, Set.mem_univ, iff_true]
  intro hzero
  let bp := (eBlock m (code2GridLen k r s)).symm x
  let a : Fin (code2GridLen k r s) := finReplaceDigit bp.1 v ⟨0, hs⟩
  have ha0 : sDigit s a.1 v.1 = 0 := sDigit_finReplaceDigit_self bp.1 v ⟨0, hs⟩
  let idx := (code2ZeroDigitEquiv hs m v).symm (⟨a, mem_code2ZeroDigitIndices.mpr ha0⟩, bp.2)
  have hval := congrFun hzero idx
  rw [code2SumHelperMap_apply, Equiv.apply_symm_apply] at hval
  change (∑ z : Fin s, chunk m (code2GridLen k r s) (Pi.single x (1 : F))
      (finReplaceDigit a v z) bp.2) = 0 at hval
  let z₀ : Fin s := ⟨sDigit s bp.1.1 v.1, sDigit_lt hs⟩
  have hbp1 : finReplaceDigit a v z₀ = bp.1 := by
    apply Fin.ext
    change replaceDigit s (replaceDigit s bp.1.1 v.1 0) v.1 (sDigit s bp.1.1 v.1) = bp.1.1
    rw [replaceDigit_idem hs, replaceDigit_self]
  rw [Finset.sum_eq_single z₀
    (fun z _ hzne ↦ ?_) (fun hnot ↦ (hnot (Finset.mem_univ z₀)).elim)] at hval
  · rw [hbp1, chunk_apply m (code2GridLen k r s) (Pi.single x (1 : F)) bp.1 bp.2] at hval
    have hx_eq :
        (eBlock m (code2GridLen k r s) (bp.1, bp.2) : Fin (code2Subpacket k r s m)) = x :=
      (eBlock m (code2GridLen k r s)).apply_symm_apply x
    have hsingle : (Pi.single x (1 : F) : Fin (code2Subpacket k r s m) → F) x = 0 :=
      (congrArg (Pi.single x (1 : F) : Fin (code2Subpacket k r s m) → F) hx_eq).symm.trans hval
    rw [Pi.single_eq_same] at hsingle
    exact one_ne_zero hsingle
  · rw [chunk_apply m (code2GridLen k r s) (Pi.single x (1 : F)) (finReplaceDigit a v z) bp.2]
    refine Pi.single_eq_of_ne (fun heq ↦ hzne ?_) 1
    have hpair : (finReplaceDigit a v z, bp.2) = bp := by
      have h1 := (eBlock m (code2GridLen k r s)).symm_apply_apply (finReplaceDigit a v z, bp.2)
      exact h1.symm.trans (congrArg (eBlock m (code2GridLen k r s)).symm heq)
    exact finReplaceDigit_injective a v ((congrArg Prod.fst hpair).trans hbp1.symm)

/-- Each helper under `code2SumHelperMap` reads all `code2Subpacket k r s m` coordinates. -/
theorem card_essentialCoords_code2SumHelperMap (F : Type*) [Semiring F] [Nontrivial F]
    {k r s : ℕ} (hs : 1 ≤ s) (m : ℕ) (v : Fin (code2GroupCount k r s)) :
    Nat.card (essentialCoords (code2SumHelperMap F hs m v)) = code2Subpacket k r s m := by
  rw [essentialCoords_code2SumHelperMap, Nat.card_coe_set_eq, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Canonical `k`-element subset of `code2OtherNodes k r s j` used in the single-node repair
family of Generic Construction 2. -/
noncomputable def code2DefaultFreeHelpers {k r s : ℕ} (hsr : s ≤ r)
    (hdvd : (s + 1) ∣ k + r) (j : Fin (k + r)) : Finset (Fin (k + r)) :=
  (exists_subset_code2OtherNodes_card hsr hdvd j).choose

/-- `code2DefaultFreeHelpers` is contained in `code2OtherNodes k r s j`. -/
theorem code2DefaultFreeHelpers_subset {k r s : ℕ} (hsr : s ≤ r)
    (hdvd : (s + 1) ∣ k + r) (j : Fin (k + r)) :
    code2DefaultFreeHelpers hsr hdvd j ⊆ code2OtherNodes k r s j :=
  (exists_subset_code2OtherNodes_card hsr hdvd j).choose_spec.1

/-- `code2DefaultFreeHelpers` has cardinality `k`. -/
theorem card_code2DefaultFreeHelpers {k r s : ℕ} (hsr : s ≤ r)
    (hdvd : (s + 1) ∣ k + r) (j : Fin (k + r)) :
    (code2DefaultFreeHelpers hsr hdvd j).card = k :=
  (exists_subset_code2OtherNodes_card hsr hdvd j).choose_spec.2

/-- Concrete `(k + s - 1)`-element helper node set assigned to node `j : Fin (k + r)` in the
single-node repair scheme of Generic Construction 2. -/
noncomputable def code2RepairHelperFinset {k r s : ℕ} (hsr : s ≤ r)
    (hdvd : (s + 1) ∣ k + r) (j : Fin (k + r)) : Finset (Fin (k + r)) :=
  if j.1 % (s + 1) < s then code2HelperFinsetLt k r s j (code2DefaultFreeHelpers hsr hdvd j)
  else code2HelperFinsetLast k r s j

/-- Node `j` never belongs to `code2RepairHelperFinset hsr hdvd j`. -/
theorem notMem_code2RepairHelperFinset_self {k r s : ℕ} (hsr : s ≤ r)
    (hdvd : (s + 1) ∣ k + r) (j : Fin (k + r)) :
    j ∉ code2RepairHelperFinset hsr hdvd j := by
  dsimp [code2RepairHelperFinset]
  split_ifs with hu
  · exact notMem_code2HelperFinsetLt_self hu (code2DefaultFreeHelpers_subset hsr hdvd j)
  · exact notMem_code2HelperFinsetLast_self k r s j

/-- When `1 ≤ s`, `r = 2 * s`, and `(s + 1) ∣ k + r`, `code2RepairHelperFinset` has cardinality
`k + s - 1` for every node `j : Fin (k + r)`. -/
theorem card_code2RepairHelperFinset {k r s : ℕ} (hs : 1 ≤ s) (hr : r = 2 * s)
    (hdvd : (s + 1) ∣ k + r) (j : Fin (k + r)) :
    (code2RepairHelperFinset (by omega : s ≤ r) hdvd j).card = k + s - 1 := by
  dsimp [code2RepairHelperFinset]
  split_ifs with hu
  · exact card_code2HelperFinsetLt hdvd hu
      (code2DefaultFreeHelpers_subset (by omega) hdvd j)
      (card_code2DefaultFreeHelpers (by omega) hdvd j)
  · have hlt : j.1 % (s + 1) < s + 1 := Nat.mod_lt j.1 (Nat.succ_pos s)
    exact card_code2HelperFinsetLast hs hr hdvd (by omega)

/-- Concrete `F`-linear helper map applied at helper `i ∈ code2RepairHelperFinset` to repair
node `j : Fin (k + r)`: `code2AccessHelperMap` when `j % (s + 1) < s` and `code2SumHelperMap`
when `j % (s + 1) = s`. -/
def code2RepairHelperMap (F : Type*) [Semiring F] {k r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r)
    (hdvd : (s + 1) ∣ k + r) (m : ℕ) (j : Fin (k + r))
    (_i : code2RepairHelperFinset hsr hdvd j) :
    (Fin (code2Subpacket k r s m) → F) →ₗ[F] (Fin (code2Subpacket k r s m / s) → F) :=
  if hu : j.1 % (s + 1) < s then code2AccessHelperMap F hs hdvd m hu
  else code2SumHelperMap F hs m ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩

/-- The concrete helper-map family `code2RepairHelperMap` genuinely linearly recovers `c j` for
every failed node `j : Fin (k + r)` and every codeword `c ∈ code2`. -/
theorem code2RepairHelperMap_recovers {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    (j : Fin (k + r)) :
    ∃ recover :
        ((↑(code2RepairHelperFinset (by omega : s ≤ r) hdvd j) : Set (Fin (k + r))) →
          Fin (code2Subpacket k r s m / s) → F) →ₗ[F]
        (Fin (code2Subpacket k r s m) → F),
      ∀ c ∈ code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄,
        recover (fun i ↦ code2RepairHelperMap F hs (by omega) hdvd m j i (c i.1)) = c j := by
  refine exists_linear_recover_of_helper_eq_zero (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) j
    (↑(code2RepairHelperFinset (by omega : s ≤ r) hdvd j) : Set (Fin (k + r)))
    (fun _ ↦ code2Subpacket k r s m / s)
    (fun i ↦ code2RepairHelperMap F hs (by omega) hdvd m j i) fun c hc hobs ↦ ?_
  by_cases hu : j.1 % (s + 1) < s
  · refine code2_eq_zero_of_accessedCoords_eq_zero hs (by omega) hdvd hbound hA
      hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair hu
      (code2DefaultFreeHelpers_subset (by omega) hdvd j)
      (card_code2DefaultFreeHelpers (by omega) hdvd j) hc fun t x ↦ ?_
    have ht : t.1 ∈ code2RepairHelperFinset (by omega : s ≤ r) hdvd j := by
      dsimp [code2RepairHelperFinset]; rw [ite_true_rep hu]; exact t.2
    have hmap := hobs ⟨t.1, ht⟩
    dsimp [code2RepairHelperMap] at hmap; rw [dite_true_rep hu] at hmap
    exact (code2AccessHelperMap_eq_zero_iff hs hdvd m hu (c t.1)).mp hmap x
  · have hlt : j.1 % (s + 1) < s + 1 := Nat.mod_lt j.1 (Nat.succ_pos s)
    have hu_eq : j.1 % (s + 1) = s := by omega
    refine code2_eq_zero_of_sumHelper_eq_zero hs hr hdvd hbound hA Ψ₁ Ψ₂ Ψ₃ Ψ₄ hu_eq hc fun t ↦ ?_
    have ht : t.1 ∈ code2RepairHelperFinset (by omega : s ≤ r) hdvd j := by
      dsimp [code2RepairHelperFinset]; rw [ite_false_rep hu]; exact t.2
    have hmap := hobs ⟨t.1, ht⟩
    dsimp [code2RepairHelperMap] at hmap; rwa [dite_false_rep hu] at hmap

/-- Total number of symbols accessed across all helpers when repairing node `j` under
`code2RepairHelperMap`, measured as the sum of `Nat.card (essentialCoords ...)` over all
helpers in `code2RepairHelperFinset`. -/
noncomputable def code2NodeAccessCount (F : Type*) [Semiring F] {k r s : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hdvd : (s + 1) ∣ k + r) (m : ℕ) (j : Fin (k + r)) : ℕ :=
  ∑ i : code2RepairHelperFinset hsr hdvd j,
    Nat.card (essentialCoords (code2RepairHelperMap F hs hsr hdvd m j i))

/-- Defining formula for `code2NodeAccessCount`. -/
theorem code2NodeAccessCount_def (F : Type*) [Semiring F] {k r s : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hdvd : (s + 1) ∣ k + r) (m : ℕ) (j : Fin (k + r)) :
    code2NodeAccessCount F hs hsr hdvd m j =
      ∑ i : code2RepairHelperFinset hsr hdvd j,
        Nat.card (essentialCoords (code2RepairHelperMap F hs hsr hdvd m j i)) := by rfl

/-- When `j % (s + 1) < s`, repairing node `j` accesses
`(k + s - 1) * (code2Subpacket k r s m / s)` symbols in total. -/
theorem code2NodeAccessCount_of_mod_lt (F : Type*) [Semiring F] [Nontrivial F] {k r s : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hdvd : (s + 1) ∣ k + r) (m : ℕ)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) :
    code2NodeAccessCount F hs (by omega) hdvd m j =
      (k + s - 1) * (code2Subpacket k r s m / s) := by
  rw [code2NodeAccessCount_def]
  have hterm : ∀ i : code2RepairHelperFinset (by omega : s ≤ r) hdvd j,
      Nat.card (essentialCoords (code2RepairHelperMap F hs (by omega) hdvd m j i)) =
        code2Subpacket k r s m / s := by
    intro i; dsimp [code2RepairHelperMap]; rw [dite_true_rep hu]
    exact card_essentialCoords_code2AccessHelperMap F hs hdvd m hu
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul, card_code2RepairHelperFinset hs hr hdvd j]

/-- When `j % (s + 1) = s`, repairing node `j` accesses `(k + s - 1) * code2Subpacket k r s m`
symbols in total. -/
theorem code2NodeAccessCount_of_mod_eq (F : Type*) [Semiring F] [Nontrivial F] {k r s : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hdvd : (s + 1) ∣ k + r) (m : ℕ)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) = s) :
    code2NodeAccessCount F hs (by omega) hdvd m j = (k + s - 1) * code2Subpacket k r s m := by
  have hnot : ¬ j.1 % (s + 1) < s := by omega
  rw [code2NodeAccessCount_def]
  have hterm : ∀ i : code2RepairHelperFinset (by omega : s ≤ r) hdvd j,
      Nat.card (essentialCoords (code2RepairHelperMap F hs (by omega) hdvd m j i)) =
        code2Subpacket k r s m := by
    intro i; dsimp [code2RepairHelperMap]; rw [dite_false_rep hnot]
    exact card_essentialCoords_code2SumHelperMap F hs m _
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul, card_code2RepairHelperFinset hs hr hdvd j]

/-- Exact total accessed symbol count summed across all `k + r` single-node failures, scaled by
`s + 1`. -/
theorem mul_sum_code2NodeAccessCount (F : Type*) [Semiring F] [Nontrivial F] {k r s : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hdvd : (s + 1) ∣ k + r) (m : ℕ) :
    (s + 1) * (∑ j : Fin (k + r), code2NodeAccessCount F hs (by omega) hdvd m j) =
      2 * (k + r) * (k + s - 1) * code2Subpacket k r s m := by
  have hg : 0 < code2GroupCount k r s := by
    have hmul := code2GroupCount_mul hdvd
    have hkr : 0 < k + r := by omega
    by_contra h0
    have hz : code2GroupCount k r s = 0 := by omega
    rw [hz, zero_mul] at hmul; omega
  have hmul_sub := mul_div_code2Subpacket hg m
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (k + r) ↦ j.1 % (s + 1) < s)]
  have h1 :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (k + r) ↦ j.1 % (s + 1) < s),
        code2NodeAccessCount F hs (by omega) hdvd m j) =
      code2GroupCount k r s * (k + s - 1) * code2Subpacket k r s m := by
    rw [Finset.sum_congr rfl fun j hj ↦
        code2NodeAccessCount_of_mod_lt F hs hr hdvd m (Finset.mem_filter.mp hj).2,
      Finset.sum_const, smul_eq_mul, card_filter_mod_lt_code2 hdvd]
    calc s * code2GroupCount k r s * ((k + s - 1) * (code2Subpacket k r s m / s))
        = code2GroupCount k r s * (k + s - 1) * (s * (code2Subpacket k r s m / s)) := by ring
      _ = code2GroupCount k r s * (k + s - 1) * code2Subpacket k r s m := by rw [hmul_sub]
  have hfilt_eq :
      (Finset.univ.filter fun j : Fin (k + r) ↦ ¬ j.1 % (s + 1) < s) =
      (Finset.univ.filter fun j : Fin (k + r) ↦ j.1 % (s + 1) = s) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have : j.1 % (s + 1) < s + 1 := Nat.mod_lt j.1 (Nat.succ_pos s); omega
  have h2 :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (k + r) ↦ ¬ j.1 % (s + 1) < s),
        code2NodeAccessCount F hs (by omega) hdvd m j) =
      code2GroupCount k r s * (k + s - 1) * code2Subpacket k r s m := by
    rw [hfilt_eq, Finset.sum_congr rfl fun j hj ↦
        code2NodeAccessCount_of_mod_eq F hs hr hdvd m (Finset.mem_filter.mp hj).2,
      Finset.sum_const, smul_eq_mul, card_filter_mod_eq_code2 hdvd, mul_assoc]
  rw [h1, h2]
  calc (s + 1) * (code2GroupCount k r s * (k + s - 1) * code2Subpacket k r s m +
        code2GroupCount k r s * (k + s - 1) * code2Subpacket k r s m)
      = 2 * (code2GroupCount k r s * (s + 1)) * (k + s - 1) * code2Subpacket k r s m := by ring
    _ = 2 * (k + r) * (k + s - 1) * code2Subpacket k r s m := by rw [code2GroupCount_mul hdvd]

/-- Optimal repair bandwidth `γ = d * l / s` (for `d = k + s - 1` and
`l = code2Subpacket k r s m`) of Generic Construction 2 over `ℚ`. -/
def code2OptimalBandwidth (k r s m : ℕ) : ℚ :=
  ((k + s - 1 : ℕ) : ℚ) * (code2Subpacket k r s m : ℚ) / (s : ℚ)

/-- Defining formula for `code2OptimalBandwidth`. -/
theorem code2OptimalBandwidth_def (k r s m : ℕ) :
    code2OptimalBandwidth k r s m =
      ((k + s - 1 : ℕ) : ℚ) * (code2Subpacket k r s m : ℚ) / (s : ℚ) := by rfl

/-- Equivalence of `code2OptimalBandwidth` with the general cut-set formula `d * l / (d - k + 1)`
at `d = k + s - 1`. -/
theorem code2OptimalBandwidth_eq_div_sub {k r s m : ℕ} (hs : 1 ≤ s) (_hk : 1 ≤ k) :
    code2OptimalBandwidth k r s m =
      ((k + s - 1 : ℕ) : ℚ) * (code2Subpacket k r s m : ℚ) /
        (((k + s - 1) - k + 1 : ℕ) : ℚ) := by
  rw [code2OptimalBandwidth_def]; congr 2; omega

/-- Average number of symbols accessed per single-node failure in Generic Construction 2:
over `ℚ`, the average of `code2NodeAccessCount` across all `k + r` nodes equals
`(2 * s) / (s + 1) * code2OptimalBandwidth k r s m`, which is strictly less than
`2 * code2OptimalBandwidth k r s m` whenever `1 ≤ k` and `1 ≤ m`. -/
theorem code2_average_accessed_symbols (F : Type*) [Semiring F] [Nontrivial F]
    {k r s m : ℕ} (hs : 1 ≤ s) (hr : r = 2 * s) (hdvd : (s + 1) ∣ k + r) :
    ((∑ j : Fin (k + r), (code2NodeAccessCount F hs (by omega) hdvd m j : ℚ)) /
        ((k + r : ℕ) : ℚ)) =
      (2 * (s : ℚ)) / ((s : ℚ) + 1) * code2OptimalBandwidth k r s m ∧
      (1 ≤ k → 1 ≤ m →
        ((∑ j : Fin (k + r), (code2NodeAccessCount F hs (by omega) hdvd m j : ℚ)) /
            ((k + r : ℕ) : ℚ)) <
          2 * code2OptimalBandwidth k r s m) := by
  set S : ℕ := ∑ j : Fin (k + r), code2NodeAccessCount F hs (by omega) hdvd m j
  have hS := mul_sum_code2NodeAccessCount F hs hr hdvd m
  have hs_pos : (0 : ℚ) < s := Nat.cast_pos.mpr (by omega)
  have hs1_pos : (0 : ℚ) < (s : ℚ) + 1 := by linarith
  have hkr_pos : (0 : ℚ) < ((k + r : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hSq : ((s : ℚ) + 1) * (S : ℚ) =
      2 * ((k + r : ℕ) : ℚ) * ((k + s - 1 : ℕ) : ℚ) * (code2Subpacket k r s m : ℚ) := by
    exact_mod_cast hS
  have heq : (S : ℚ) / ((k + r : ℕ) : ℚ) =
      (2 * (s : ℚ)) / ((s : ℚ) + 1) * code2OptimalBandwidth k r s m := by
    rw [code2OptimalBandwidth_def]
    have := hs_pos.ne'; have := hs1_pos.ne'; have := hkr_pos.ne'
    field_simp
    nlinarith
  have hcast :
      (∑ j : Fin (k + r), (code2NodeAccessCount F hs (by omega) hdvd m j : ℚ)) = (S : ℚ) :=
    (Nat.cast_sum _ _).symm
  rw [hcast]
  refine ⟨heq, fun hk hm ↦ ?_⟩
  have hd_pos : (0 : ℚ) < ((k + s - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℚ) < (code2Subpacket k r s m : ℚ) := by
    refine Nat.cast_pos.mpr ?_
    rw [code2Subpacket_def, code2GridLen_def]
    exact Nat.mul_pos hm (Nat.pow_pos hs)
  have hγ : 0 < code2OptimalBandwidth k r s m := by
    rw [code2OptimalBandwidth_def]
    exact div_pos (mul_pos hd_pos hl_pos) hs_pos
  have hlt : (2 * (s : ℚ)) / ((s : ℚ) + 1) < 2 := (div_lt_iff₀ hs1_pos).mpr (by linarith)
  exact heq.trans_lt (mul_lt_mul_of_pos_right hlt hγ)

end AverageAccessedSymbols

end Papers.arxiv_2511_09251
