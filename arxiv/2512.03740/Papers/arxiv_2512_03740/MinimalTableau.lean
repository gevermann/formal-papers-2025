module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tea Štrekelj, "Quantum Max Cut for complete
   tripartite graphs", arXiv:2512.03740 (v1), https://arxiv.org/abs/2512.03740. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.DominanceKostka
public import Papers.arxiv_2512_03740.Defs

import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Partitions

/-!
# Minimal Littlewood–Richardson Tableaux, Three-Row Partitions, and the Contents Formula

Combinatorial reduction tools for the tripartite Quantum Max-$d$-Cut objective $\Xi$ in *Quantum Max
Cut for complete tripartite graphs* (`arXiv:2512.03740v1`): subpartition necessity, canonical
pointwise-minimal LR tableaux and dominance maximization of total content, a three-row partition and
minimal-LR row-length API, the contents formula for $\Xi$, and worked three-row examples.

## Main declarations
- `lrTableau_content_le_outer`, `subpartitions_of_isValidLRTuple`
- `IsMinimalLRTableau`, `minimalSkewSSYT`, `minimalLRDiagram`, `minimalLRTableau`,
  `minimalLRPartition`, `minimalLRPartition_dominates`, `exists_minimal_chain_le_xiValue`
- `threeRowDiagram`, `threeRowPartition`, `eq_threeRowPartition_of_height_le_three`,
  `cliqueEigenvalue_threeRowPartition`, `cliqueEigenvalue_minimalLRPartition_threeRowPartition`
- `xiValue_eq_contents_formula`, `counterexample_prop_eq_Xi_unscaled`,
  `example_2_4_valid_indiscrete`, `example_2_4_valid_ones`

## Source correspondence
Source file: `swaps2.tex` (`arXiv:2512.03740v1`)
- Definition 2.3 (`swaps2.tex:487-490`) & WLOG reduction (`swaps2.tex:548-552`):
  `IsMinimalLRTableau`, `minimalLRTableau`, `isMinimalLRTableau_minimalLRTableau`,
  `minimalLRPartition_dominates`, `exists_minimal_chain_le_xiValue`.
- Example 2.4 (`swaps2.tex:492-514`): `example_2_4_valid_indiscrete`, `example_2_4_valid_ones`,
  `example_2_4_isEmpty_middle_skew`, `example_2_4_isEmpty_right_skew`.
- Remark 2.5 (`swaps2.tex:516-521`): `lrTableau_content_le_outer`,
  `subpartitions_of_isValidLRTuple`.
- Proposition 2.6 (`\label{eq:Xi}`, `swaps2.tex:529-546`):
  `xiValue_eq_contents_formula`, `counterexample_prop_eq_Xi_unscaled`.

## Formalization Notes
- Display `\eqref{eq:Xi}` (`swaps2.tex:530-534`) omits the factor $2$ on $\Sigma(\mu), \Sigma(\nu),
  \Sigma(\zeta)$ when substituting `\eqref{eq:eta_simplified}`; `xiValue_eq_contents_formula` gives
  the sharp identity and `counterexample_prop_eq_Xi_unscaled` shows $24 \ne 21$ at $K_{2,2,2}$.
- In Example 2.4 (`swaps2.tex:502-506`), $((3,3,2), (2,1), (2,1), (1,1))$ is valid via $\tau =
  (3,2,1)$ (`example_2_4_valid_ones`), whereas the fixed skew shape $(3,3,2)/(3,3)$ admits no LR
  tableau of content $(1, 1)$ (`example_2_4_isEmpty_middle_skew`). See
  `README.md#formalization-notes`.-/

public section
namespace Papers.arxiv_2512_03740
open scoped BigOperators

/-! ### Section 1: Subpartition necessity for LR tableaux and valid tuples -/

/-- Every LR tableau of skew shape `outer / inner` and content `sigma` satisfies `sigma ≤ outer`. -/
theorem lrTableau_content_le_outer {inner outer sigma : YoungDiagram}
    (T : TauCeti.LRTableau inner outer sigma) : sigma ≤ outer := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]; intro k
  rw [← congrFun T.2.1 k, TauCeti.SkewSemistandardYoungTableau.content_apply,
    ← Finset.card_range (outer.rowLen k)]
  refine Finset.card_le_card_of_injOn Prod.snd (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ hsnd ↦ ?_)
  · obtain ⟨hmem, hTk⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp
      (outer.up_left_mem (hTk ▸ T.entry_le c.1 c.2) le_rfl
        ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hmem).1)))
  · rcases c₁ with ⟨i₁, j₁⟩; rcases c₂ with ⟨i₂, j₂⟩; cases hsnd
    obtain ⟨hmem₁, hT₁⟩ := Finset.mem_filter.mp hc₁; obtain ⟨hmem₂, hT₂⟩ := Finset.mem_filter.mp hc₂
    obtain ⟨hout₁, hin₁⟩ := Finset.mem_sdiff.mp hmem₁
    obtain ⟨hout₂, hin₂⟩ := Finset.mem_sdiff.mp hmem₂
    rw [YoungDiagram.mem_cells] at hout₁ hin₁ hout₂ hin₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd (T.1.col_strict hlt hin₁ hout₂) (by dsimp only at hT₁ hT₂; omega)
    · rfl
    · exact absurd (T.1.col_strict hgt hin₂ hout₁) (by dsimp only at hT₁ hT₂; omega)
/-- An LR tableau on $\tau / \mu$ of content $\sigma$ gives $\mu \le \tau$ and $\sigma \le \tau$. -/
theorem isSubpartition_of_lrTableau {a b : ℕ} {mu : a.Partition} {tau : (a + b).Partition}
    {sigma : b.Partition} (T : TauCeti.LRTableau (YoungDiagram.ofPartition mu)
      (YoungDiagram.ofPartition tau) (YoungDiagram.ofPartition sigma)) :
    IsSubpartition mu tau ∧ IsSubpartition sigma tau :=
  ⟨(isSubpartition_iff _ _).mpr T.1.le, (isSubpartition_iff _ _).mpr (lrTableau_content_le_outer T)⟩
/-- Every valid LR tuple $(\lambda, \mu, \nu, \zeta)$ satisfies $\mu, \nu, \zeta \le \lambda$. -/
theorem subpartitions_of_isValidLRTuple {p q r : ℕ}
    {lam : (p + q + r).Partition} {mu : p.Partition} {nu : q.Partition} {zeta : r.Partition}
    (h : IsValidLRTuple lam mu nu zeta) :
    IsSubpartition mu lam ∧ IsSubpartition nu lam ∧ IsSubpartition zeta lam := by
  obtain ⟨tau, ⟨T₁⟩, ⟨T₂⟩⟩ := (isValidLRTuple_iff_exists lam mu nu zeta).mp h
  simp only [isSubpartition_iff]
  exact ⟨T₁.1.le.trans T₂.1.le, (lrTableau_content_le_outer T₁).trans T₂.1.le,
    lrTableau_content_le_outer T₂⟩
/-- Partition height is monotone with respect to the subpartition order. -/
theorem partitionHeight_le_of_isSubpartition {m n : ℕ} {sigma : m.Partition} {lam : n.Partition}
    (h : IsSubpartition sigma lam) : partitionHeight sigma ≤ partitionHeight lam := by
  rw [partitionHeight_def, partitionHeight_def]
  exact YoungDiagram.colLen_le_of_le ((isSubpartition_iff sigma lam).mp h) 0

/-! ### Section 2: Minimal LR tableaux and WLOG dominance reduction -/

section MinimalSkew
variable {inner outer : YoungDiagram}
/-- Pointwise minimality of an LR tableau on `outer / inner` among all LR tableaux there. -/
def IsMinimalLRTableau {sigma : YoungDiagram} (T : TauCeti.LRTableau inner outer sigma) : Prop :=
  ∀ (sigma' : YoungDiagram) (T' : TauCeti.LRTableau inner outer sigma') (i j : ℕ),
    T.1 i j ≤ T'.1 i j
@[simp] theorem isMinimalLRTableau_iff {sigma : YoungDiagram}
    (T : TauCeti.LRTableau inner outer sigma) : IsMinimalLRTableau T ↔
      ∀ (sigma' : YoungDiagram) (T' : TauCeti.LRTableau inner outer sigma') (i j : ℕ),
        T.1 i j ≤ T'.1 i j := Iff.rfl
/-- Canonical minimal skew SSYT on `outer / inner`, filling `(i, j) ∈ outer \ inner` with
`i - inner.colLen j`. -/
def minimalSkewSSYT (hle : inner ≤ outer) : TauCeti.SkewSemistandardYoungTableau inner outer where
  entry i j := if (i, j) ∈ outer.cells \ inner.cells then i - inner.colLen j else 0
  le := hle
  row_weak' {i j₁ j₂} hj h₁ h₂ := by
    have hout₁ := outer.up_left_mem le_rfl hj.le h₂
    have hin₂ : (i, j₂) ∉ inner := fun h ↦ h₁ (inner.up_left_mem le_rfl hj.le h)
    rw [ite_eq_left (by simp [hout₁, h₁]), ite_eq_left (by simp [h₂, hin₂])]
    have := inner.colLen_anti j₁ j₂ hj.le; omega
  col_strict' {i₁ i₂ j} hi h₁ h₂ := by
    have hout₁ := outer.up_left_mem hi.le le_rfl h₂
    have hin₂ : (i₂, j) ∉ inner := fun h ↦ h₁ (inner.up_left_mem hi.le le_rfl h)
    have := not_lt.mp (YoungDiagram.mem_iff_lt_colLen.not.mp h₁)
    rw [ite_eq_left (by simp [hout₁, h₁]), ite_eq_left (by simp [h₂, hin₂])]; omega
  zeros_inner' h := ite_eq_right (by simp [h])
  zeros' h := ite_eq_right (by simp [h])
@[simp] theorem minimalSkewSSYT_apply (hle : inner ≤ outer) (i j : ℕ) : minimalSkewSSYT hle i j =
    if (i, j) ∈ outer.cells \ inner.cells then i - inner.colLen j else 0 := (rfl)
theorem minimalSkewSSYT_apply_of_mem (hle : inner ≤ outer) {i j : ℕ}
    (ho : (i, j) ∈ outer) (hi : (i, j) ∉ inner) :
    minimalSkewSSYT hle i j = i - inner.colLen j := ite_eq_left (by simp [ho, hi])
private theorem rowCount_minimalSkewSSYT_zero_succ (hle : inner ≤ outer) (k : ℕ) :
    (minimalSkewSSYT hle).rowCount 0 (k + 1) = 0 := by
  rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]; intro j _ hj; by_cases hm : (0, j) ∈ outer.cells \ inner.cells
  · rw [minimalSkewSSYT_apply, ite_eq_left hm] at hj; omega
  · rw [minimalSkewSSYT_apply, ite_eq_right hm] at hj; omega
private theorem rowCount_minimalSkewSSYT_succ_le (hle : inner ≤ outer) (r k : ℕ) :
    (minimalSkewSSYT hle).rowCount (r + 1) (k + 1) ≤ (minimalSkewSSYT hle).rowCount r k := by
  rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def,
    TauCeti.SkewSemistandardYoungTableau.rowCount_def]
  refine Finset.card_le_card fun j hj ↦ ?_
  obtain ⟨hjIco, hval⟩ := Finset.mem_filter.mp hj; obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hjIco
  have hout : (r + 1, j) ∈ outer := YoungDiagram.mem_iff_lt_rowLen.mpr hhi
  have hin : (r + 1, j) ∉ inner := YoungDiagram.mem_iff_lt_rowLen.not.mpr (not_lt.mpr hlo)
  rw [minimalSkewSSYT_apply_of_mem hle hout hin] at hval
  have hin_r : (r, j) ∉ inner := YoungDiagram.mem_iff_lt_colLen.not.mpr (by omega)
  have hout_r : (r, j) ∈ outer := outer.up_left_mem (Nat.le_succ r) le_rfl hout
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨not_lt.mp (YoungDiagram.mem_iff_lt_rowLen.not.mp hin_r),
     YoungDiagram.mem_iff_lt_rowLen.mp hout_r⟩, ?_⟩
  rw [minimalSkewSSYT_apply_of_mem hle hout_r hin_r]; omega
theorem isLatticeWord_minimalSkewSSYT (hle : inner ≤ outer) :
    (minimalSkewSSYT hle).readingWord.IsLatticeWord := by
  rw [TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff]; intro k x
  rw [Finset.sum_range_succ', rowCount_minimalSkewSSYT_zero_succ, add_zero]
  exact Finset.sum_le_sum fun r _ ↦ rowCount_minimalSkewSSYT_succ_le hle r k
private theorem content_minimalSkewSSYT_antitone (hle : inner ≤ outer) :
    Antitone (fun k ↦ (minimalSkewSSYT hle).content k) := antitone_nat_of_succ_le fun k ↦ by
  rw [← TauCeti.SkewSemistandardYoungTableau.count_readingWord,
    ← TauCeti.SkewSemistandardYoungTableau.count_readingWord]
  exact List.isLatticeWord_iff.mp (isLatticeWord_minimalSkewSSYT hle) _ (List.prefix_refl _) k
private theorem content_minimalSkewSSYT_eq_zero_of_le (hle : inner ≤ outer) {k : ℕ}
    (hk : outer.colLen 0 ≤ k) : (minimalSkewSSYT hle).content k = 0 := by
  rw [TauCeti.SkewSemistandardYoungTableau.content_apply, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]; intro ⟨i, j⟩ hmem hval
  obtain ⟨hout, hin⟩ := Finset.mem_sdiff.mp hmem; rw [YoungDiagram.mem_cells] at hout hin
  have := YoungDiagram.lt_colLen_zero_of_mem hout
  rw [minimalSkewSSYT_apply_of_mem hle hout hin] at hval; omega
/-- Young diagram whose $k$-th row length equals `(minimalSkewSSYT hle).content k`. -/
noncomputable def minimalLRDiagram (hle : inner ≤ outer) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun k : Fin (outer.colLen 0) ↦ (minimalSkewSSYT hle).content k)
    (fun _ _ hij ↦ content_minimalSkewSSYT_antitone hle hij)
theorem rowLen_minimalLRDiagram (hle : inner ≤ outer) (k : ℕ) :
    (minimalLRDiagram hle).rowLen k = (minimalSkewSSYT hle).content k :=
  if hk : k < outer.colLen 0 then YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k, hk⟩
  else (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hk)).trans
    (content_minimalSkewSSYT_eq_zero_of_le hle (not_lt.mp hk)).symm
theorem colLen_zero_minimalLRDiagram_le (hle : inner ≤ outer) :
    (minimalLRDiagram hle).colLen 0 ≤ outer.colLen 0 := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
/-- Canonical minimal Littlewood–Richardson tableau on `outer / inner`. -/
noncomputable def minimalLRTableau (hle : inner ≤ outer) :
    TauCeti.LRTableau inner outer (minimalLRDiagram hle) :=
  ⟨minimalSkewSSYT hle, funext fun k ↦ (rowLen_minimalLRDiagram hle k).symm,
    isLatticeWord_minimalSkewSSYT hle⟩
@[simp] theorem coe_minimalLRTableau (hle : inner ≤ outer) :
    (minimalLRTableau hle).1 = minimalSkewSSYT hle := (rfl)
@[simp] theorem card_minimalLRDiagram (hle : inner ≤ outer) :
    (minimalLRDiagram hle).card = outer.card - inner.card := by
  have := (minimalLRTableau hle).card_eq; omega
/-- Pointwise minimality of `minimalSkewSSYT hle` among all skew SSYTs on `outer / inner`. -/
theorem minimalSkewSSYT_le (hle : inner ≤ outer)
    (T' : TauCeti.SkewSemistandardYoungTableau inner outer) (i j : ℕ) :
    minimalSkewSSYT hle i j ≤ T' i j := by
  induction i with
  | zero =>
    by_cases hm : (0, j) ∈ outer.cells \ inner.cells
    · rw [minimalSkewSSYT_apply, ite_eq_left hm]; omega
    · rw [minimalSkewSSYT_apply, ite_eq_right hm]; exact Nat.zero_le _
  | succ i ih =>
    by_cases hm : (i + 1, j) ∈ outer.cells \ inner.cells
    · obtain ⟨hout, hin⟩ := Finset.mem_sdiff.mp hm
      rw [YoungDiagram.mem_cells] at hout hin; rw [minimalSkewSSYT_apply_of_mem hle hout hin]
      rcases eq_or_lt_of_le (not_lt.mp (YoungDiagram.mem_iff_lt_colLen.not.mp hin)) with _ | hlt
      · omega
      · have hin_i : (i, j) ∉ inner := YoungDiagram.mem_iff_lt_colLen.not.mpr (by omega)
        have hout_i : (i, j) ∈ outer := outer.up_left_mem (Nat.le_succ i) le_rfl hout
        have hprev : i - inner.colLen j ≤ T' i j := by
          simpa [minimalSkewSSYT_apply_of_mem hle hout_i hin_i] using ih
        have hstr := T'.col_strict (by omega : i < i + 1) hin_i hout; omega
    · rw [minimalSkewSSYT_apply, ite_eq_right hm]; exact Nat.zero_le _
/-- `minimalLRTableau hle` is pointwise minimal among all LR tableaux on `outer / inner`. -/
theorem isMinimalLRTableau_minimalLRTableau (hle : inner ≤ outer) :
    IsMinimalLRTableau (minimalLRTableau hle) := fun _ T' i j ↦ minimalSkewSSYT_le hle T'.1 i j
theorem minimalLRDiagram_dominates {sigma : YoungDiagram} (hle : inner ≤ outer)
    (T : TauCeti.LRTableau inner outer sigma) : (minimalLRDiagram hle).Dominates sigma := by
  rw [YoungDiagram.dominates_iff]; intro K
  have hsum (S : TauCeti.SkewSemistandardYoungTableau inner outer) :
      ∑ k ∈ Finset.range K, S.content k = ∑ i ∈ Finset.range (outer.colLen 0),
        ((Finset.Ico (inner.rowLen i) (outer.rowLen i)).filter fun j ↦ S i j < K).card := by
    simp_rw [← S.sum_range_rowCount_eq_content _ le_rfl]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ S.sum_range_rowCount i K
  simp_rw [← T.2.1, rowLen_minimalLRDiagram]; rw [hsum T.1, hsum (minimalSkewSSYT hle)]
  refine Finset.sum_le_sum fun i _ ↦ Finset.card_le_card fun j hj ↦ ?_
  obtain ⟨hjIco, hjlt⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hjIco, (minimalSkewSSYT_le hle T.1 i j).trans_lt hjlt⟩
end MinimalSkew

/-- Partition-indexed minimal LR content shape for `mu ⊢ a`, `tau ⊢ a + b`, and `mu ≤ tau`. -/
noncomputable def minimalLRPartition {a b : ℕ} (mu : a.Partition) (tau : (a + b).Partition)
    (hle : YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition tau) : b.Partition :=
  (minimalLRDiagram hle).toPartition (by
    rw [card_minimalLRDiagram, YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition,
      Nat.add_sub_cancel_left])
@[simp] theorem ofPartition_minimalLRPartition {a b : ℕ} (mu : a.Partition)
    (tau : (a + b).Partition) (hle : YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition tau) :
    YoungDiagram.ofPartition (minimalLRPartition mu tau hle) = minimalLRDiagram hle :=
  YoungDiagram.ofPartition_toPartition _
/-- Dominance of partitions reverses the order on `cliqueEigenvalue`. -/
theorem cliqueEigenvalue_le_of_dominates {m : ℕ} {kap sig : m.Partition}
    (hdom : kap.Dominates sig) : cliqueEigenvalue kap ≤ cliqueEigenvalue sig := by
  have hcont : sig.totalContent ≤ kap.totalContent := by
    rw [Nat.Partition.totalContent_def, Nat.Partition.totalContent_def]
    exact YoungDiagram.contentSum_ofPartition_le_of_dominates hdom
  rw [cliqueEigenvalue_def, cliqueEigenvalue_def]; linarith

section MinimalPartition
open YoungDiagram (ofPartition)
variable {a b : ℕ} {mu : a.Partition} {tau : (a + b).Partition} {sigma : b.Partition}
  (hle : ofPartition mu ≤ ofPartition tau)
/-- Every `sigma ⊢ b` admitting an LR tableau on `tau / mu` is dominated by `minimalLRPartition`. -/
theorem minimalLRPartition_dominates
    (hT : Nonempty (TauCeti.LRTableau (ofPartition mu) (ofPartition tau) (ofPartition sigma))) :
    (minimalLRPartition mu tau hle).Dominates sigma := by
  obtain ⟨T⟩ := hT
  rw [← YoungDiagram.dominates_ofPartition_iff, ofPartition_minimalLRPartition]
  exact minimalLRDiagram_dominates hle T
theorem totalContent_le_minimalLRPartition
    (hT : Nonempty (TauCeti.LRTableau (ofPartition mu) (ofPartition tau) (ofPartition sigma))) :
    sigma.totalContent ≤ (minimalLRPartition mu tau hle).totalContent := by
  rw [Nat.Partition.totalContent_def, Nat.Partition.totalContent_def]
  exact YoungDiagram.contentSum_ofPartition_le_of_dominates (minimalLRPartition_dominates hle hT)
theorem cliqueEigenvalue_minimalLRPartition_le
    (hT : Nonempty (TauCeti.LRTableau (ofPartition mu) (ofPartition tau) (ofPartition sigma))) :
    cliqueEigenvalue (minimalLRPartition mu tau hle) ≤ cliqueEigenvalue sigma :=
  cliqueEigenvalue_le_of_dominates (minimalLRPartition_dominates hle hT)
end MinimalPartition

/-- Every chain $\mu \le \tau \le \lambda$ yields a valid LR tuple via `minimalLRPartition`. -/
theorem isValidLRTuple_minimalLRPartition {p q r : ℕ}
    (lam : (p + q + r).Partition) (mu : p.Partition) (tau : (p + q).Partition)
    (h1 : YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition tau)
    (h2 : YoungDiagram.ofPartition tau ≤ YoungDiagram.ofPartition lam) :
    IsValidLRTuple lam mu (minimalLRPartition mu tau h1) (minimalLRPartition tau lam h2) := by
  rw [isValidLRTuple_iff_exists]
  exact ⟨tau, by rw [ofPartition_minimalLRPartition]; exact ⟨minimalLRTableau h1⟩,
    by rw [ofPartition_minimalLRPartition]; exact ⟨minimalLRTableau h2⟩⟩

/-- Every valid LR tuple $(\lambda, \mu, \nu, \zeta)$ is dominated in `xiValue` by the minimal LR
tuple for some intermediate partition $\tau \vdash p + q$ with $\mu \le \tau \le \lambda$. -/
theorem exists_minimal_chain_le_xiValue {p q r : ℕ}
    {lam : (p + q + r).Partition} {mu : p.Partition} {nu : q.Partition} {zeta : r.Partition}
    (h : IsValidLRTuple lam mu nu zeta) :
    ∃ (tau : (p + q).Partition)
      (h1 : YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition tau)
      (h2 : YoungDiagram.ofPartition tau ≤ YoungDiagram.ofPartition lam),
      IsValidLRTuple lam mu (minimalLRPartition mu tau h1) (minimalLRPartition tau lam h2) ∧
      xiValue lam mu nu zeta ≤
        xiValue lam mu (minimalLRPartition mu tau h1) (minimalLRPartition tau lam h2) := by
  obtain ⟨tau, ⟨T₁⟩, ⟨T₂⟩⟩ := (isValidLRTuple_iff_exists lam mu nu zeta).mp h
  refine ⟨tau, T₁.1.le, T₂.1.le, isValidLRTuple_minimalLRPartition lam mu tau T₁.1.le T₂.1.le, ?_⟩
  have hnu := cliqueEigenvalue_minimalLRPartition_le T₁.1.le ⟨T₁⟩
  have hzeta := cliqueEigenvalue_minimalLRPartition_le T₂.1.le ⟨T₂⟩
  rw [xiValue_def, xiValue_def]; linarith

/-! ### Section 3: Explicit three-row partition and minimal-LR row-length API -/

private theorem threeRowFin_antitone {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) :
    Antitone (![a, b, c] : Fin 3 → ℕ) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; replace hij : i ≤ j := hij
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => exact le_rfl
  | 0, 1 => exact hba
  | 0, 2 => exact hcb.trans hba
  | 1, 2 => exact hcb
  | _ + 1, 0 | _ + 2, 1 | _ + 3, _ | _, _ + 3 => omega

section ThreeRowBasic
variable {m : ℕ} (a b c : ℕ) (hba : b ≤ a) (hcb : c ≤ b) (hm : a + b + c = m)
/-- Young diagram of height at most $3$ with prescribed row lengths $a \ge b \ge c$. -/
def threeRowDiagram : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![a, b, c] (threeRowFin_antitone hba hcb)
@[simp] theorem rowLen_threeRowDiagram_zero : (threeRowDiagram a b c hba hcb).rowLen 0 = a :=
  YoungDiagram.rowLen_ofRowLensFin _ _ 0
@[simp] theorem rowLen_threeRowDiagram_one : (threeRowDiagram a b c hba hcb).rowLen 1 = b :=
  YoungDiagram.rowLen_ofRowLensFin _ _ 1
@[simp] theorem rowLen_threeRowDiagram_two : (threeRowDiagram a b c hba hcb).rowLen 2 = c :=
  YoungDiagram.rowLen_ofRowLensFin _ _ 2
@[simp] theorem rowLen_threeRowDiagram_add_three (k : ℕ) :
    (threeRowDiagram a b c hba hcb).rowLen (k + 3) = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
theorem colLen_zero_threeRowDiagram_le : (threeRowDiagram a b c hba hcb).colLen 0 ≤ 3 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _
@[simp] theorem card_threeRowDiagram : (threeRowDiagram a b c hba hcb).card = a + b + c := by
  unfold threeRowDiagram; rw [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_three]
  simp [Nat.add_assoc]
/-- Partition of $m$ of height at most $3$ with row lengths $a \ge b \ge c$ and $a + b + c = m$. -/
def threeRowPartition : m.Partition :=
  (threeRowDiagram a b c hba hcb).toPartition ((card_threeRowDiagram a b c hba hcb).trans hm)
@[simp] theorem ofPartition_threeRowPartition :
    YoungDiagram.ofPartition (threeRowPartition a b c hba hcb hm) = threeRowDiagram a b c hba hcb :=
  YoungDiagram.ofPartition_toPartition _
theorem partitionHeight_threeRowPartition_le :
    partitionHeight (threeRowPartition a b c hba hcb hm) ≤ 3 := by
  rw [partitionHeight_def, ofPartition_threeRowPartition]
  exact colLen_zero_threeRowDiagram_le a b c hba hcb
@[simp] theorem partitionHeight_threeRowPartition :
    partitionHeight (threeRowPartition a b c hba hcb hm) =
      if 0 < c then 3 else if 0 < b then 2 else if 0 < a then 1 else 0 := by
  rw [partitionHeight_def, ofPartition_threeRowPartition]
  have hle3 := colLen_zero_threeRowDiagram_le a b c hba hcb
  have hmem (i : ℕ) : i < (threeRowDiagram a b c hba hcb).colLen 0 ↔
      0 < (threeRowDiagram a b c hba hcb).rowLen i := by
    rw [← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_rowLen]
  have h0 := hmem 0; have h1 := hmem 1; have h2 := hmem 2
  simp only [rowLen_threeRowDiagram_zero, rowLen_threeRowDiagram_one,
    rowLen_threeRowDiagram_two] at h0 h1 h2; split_ifs with hc hb ha <;> omega
theorem two_mul_totalContent_threeRowPartition :
    2 * (threeRowPartition a b c hba hcb hm).totalContent =
      (a : ℤ) * ((a : ℤ) - 1) + (b : ℤ) * ((b : ℤ) - 3) + (c : ℤ) * ((c : ℤ) - 5) := by
  rw [Nat.Partition.totalContent_def, ofPartition_threeRowPartition,
    YoungDiagram.two_mul_contentSum_eq_sum_range (colLen_zero_threeRowDiagram_le a b c hba hcb),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [rowLen_threeRowDiagram_zero, rowLen_threeRowDiagram_one, rowLen_threeRowDiagram_two]
  push_cast; ring
/-- Closed quadratic formula for $\eta_{(a, b, c)}$ on any three-row partition of $m$. -/
theorem cliqueEigenvalue_threeRowPartition :
    cliqueEigenvalue (threeRowPartition a b c hba hcb hm) =
      (m : ℤ) ^ 2 + 5 - ((a : ℤ) ^ 2 + ((b : ℤ) - 1) ^ 2 + ((c : ℤ) - 2) ^ 2) := by
  rw [cliqueEigenvalue_def, two_mul_totalContent_threeRowPartition]
  have hm' : (m : ℤ) = (a : ℤ) + (b : ℤ) + (c : ℤ) := by exact_mod_cast hm.symm
  rw [hm']; ring
end ThreeRowBasic

@[simp] theorem threeRowPartition_eq_iff {m a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    {hba₁ : b₁ ≤ a₁} {hcb₁ : c₁ ≤ b₁} {hm₁ : a₁ + b₁ + c₁ = m}
    {hba₂ : b₂ ≤ a₂} {hcb₂ : c₂ ≤ b₂} {hm₂ : a₂ + b₂ + c₂ = m} :
    threeRowPartition a₁ b₁ c₁ hba₁ hcb₁ hm₁ = threeRowPartition a₂ b₂ c₂ hba₂ hcb₂ hm₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun p ↦ (YoungDiagram.ofPartition p).rowLen 0) h,
    by simpa using congrArg (fun p ↦ (YoungDiagram.ofPartition p).rowLen 1) h,
    by simpa using congrArg (fun p ↦ (YoungDiagram.ofPartition p).rowLen 2) h⟩,
   by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
theorem partitionHeight_threeRowPartition_le_two {m : ℕ} (a b : ℕ) (hba : b ≤ a)
    (hm : a + b + 0 = m) :
    partitionHeight (threeRowPartition a b 0 hba (Nat.zero_le b) hm) ≤ 2 := by
  rw [partitionHeight_threeRowPartition]; split_ifs <;> omega

/-- `threeRowPartition m 0 0` coincides with the single-row partition `indiscrete m`. -/
theorem threeRowPartition_zero_zero (m : ℕ) :
    threeRowPartition m 0 0 (Nat.zero_le m) le_rfl (by omega) = Nat.Partition.indiscrete m := by
  refine YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  have hcol := YoungDiagram.colLen_ofPartition_indiscrete_le_one m
  rcases i with _ | j
  · rw [ofPartition_threeRowPartition, rowLen_threeRowDiagram_zero,
      ← YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol, YoungDiagram.card_ofPartition]
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (by omega))]
    rcases j with _ | _ | k <;> simp
@[simp] theorem partitionHeight_indiscrete (m : ℕ) :
    partitionHeight (Nat.Partition.indiscrete m) = if 0 < m then 1 else 0 := by
  rw [← threeRowPartition_zero_zero m]; simp

/-- `threeRowPartition (n - k) k 0` coincides with `Nat.Partition.twoRow n k`. -/
theorem threeRowPartition_eq_twoRow {n k : ℕ} (hk : 2 * k ≤ n) :
    threeRowPartition (n - k) k 0 (by omega) (Nat.zero_le k) (by omega) =
      Nat.Partition.twoRow n k hk := by
  refine YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  rcases i with _ | _ | j
  · rw [ofPartition_threeRowPartition, rowLen_threeRowDiagram_zero,
      YoungDiagram.rowLen_ofPartition_twoRow_zero]
  · rw [ofPartition_threeRowPartition, rowLen_threeRowDiagram_one,
      YoungDiagram.rowLen_ofPartition_twoRow_one]
  · rw [YoungDiagram.rowLen_ofPartition_twoRow_add_two]; rcases j with _ | k' <;> simp

@[simp] theorem threeRowDiagram_le_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    {hba₁ : b₁ ≤ a₁} {hcb₁ : c₁ ≤ b₁} {hba₂ : b₂ ≤ a₂} {hcb₂ : c₂ ≤ b₂} :
    threeRowDiagram a₁ b₁ c₁ hba₁ hcb₁ ≤ threeRowDiagram a₂ b₂ c₂ hba₂ hcb₂ ↔
      a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂ := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩, ?_⟩
  rintro ⟨ha, hb, hc⟩ (_ | _ | _ | k) <;> simp [ha, hb, hc]
theorem isSubpartition_threeRowPartition_iff {m₁ m₂ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    {hba₁ : b₁ ≤ a₁} {hcb₁ : c₁ ≤ b₁} {hm₁ : a₁ + b₁ + c₁ = m₁}
    {hba₂ : b₂ ≤ a₂} {hcb₂ : c₂ ≤ b₂} {hm₂ : a₂ + b₂ + c₂ = m₂} :
    IsSubpartition (threeRowPartition a₁ b₁ c₁ hba₁ hcb₁ hm₁)
        (threeRowPartition a₂ b₂ c₂ hba₂ hcb₂ hm₂) ↔
      a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂ := by simp
theorem rowLen_sum_of_height_le_three {m : ℕ} {lam : m.Partition} (h : partitionHeight lam ≤ 3) :
    (YoungDiagram.ofPartition lam).rowLen 0 + (YoungDiagram.ofPartition lam).rowLen 1 +
      (YoungDiagram.ofPartition lam).rowLen 2 = m := by
  rw [partitionHeight_def] at h
  have hc := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition lam) h
  rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hc; omega

/-- Every partition $\lambda \vdash m$ with $\mathrm{ht}(\lambda) \le 3$ equals `threeRowPartition`
on its first three row lengths. -/
theorem eq_threeRowPartition_of_height_le_three {m : ℕ} {lam : m.Partition}
    (h : partitionHeight lam ≤ 3) :
    lam = threeRowPartition ((YoungDiagram.ofPartition lam).rowLen 0)
      ((YoungDiagram.ofPartition lam).rowLen 1) ((YoungDiagram.ofPartition lam).rowLen 2)
      ((YoungDiagram.ofPartition lam).rowLen_anti 0 1 (by omega))
      ((YoungDiagram.ofPartition lam).rowLen_anti 1 2 (by omega))
      (rowLen_sum_of_height_le_three h) := by
  rw [partitionHeight_def] at h
  refine YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  match i with
  | 0 => rw [ofPartition_threeRowPartition, rowLen_threeRowDiagram_zero]
  | 1 => rw [ofPartition_threeRowPartition, rowLen_threeRowDiagram_one]
  | 2 => rw [ofPartition_threeRowPartition, rowLen_threeRowDiagram_two]
  | k + 3 => rw [ofPartition_threeRowPartition, rowLen_threeRowDiagram_add_three,
      YoungDiagram.rowLen_eq_zero_of_colLen_le (h.trans (by omega))]

/-- Every partition $\lambda \vdash m$ with $\mathrm{ht}(\lambda) \le 1$ equals `indiscrete m`. -/
theorem eq_indiscrete_of_height_le_one {m : ℕ} {lam : m.Partition} (h : partitionHeight lam ≤ 1) :
    lam = Nat.Partition.indiscrete m := by
  have hp := eq_threeRowPartition_of_height_le_three (h.trans (by omega))
  have hsum := rowLen_sum_of_height_le_three (h.trans (by omega)); rw [partitionHeight_def] at h
  have hr1 : (YoungDiagram.ofPartition lam).rowLen 1 = 0 :=
    YoungDiagram.rowLen_eq_zero_of_colLen_le h
  have hr2 : (YoungDiagram.ofPartition lam).rowLen 2 = 0 :=
    YoungDiagram.rowLen_eq_zero_of_colLen_le (h.trans (by omega))
  rw [hp, ← threeRowPartition_zero_zero m, threeRowPartition_eq_iff]; exact ⟨by omega, hr1, hr2⟩

/-- Closed formula $\eta_{(a, b, 0)} = 2 b (a + 1)$ for height-$\le 2$ partitions. -/
theorem cliqueEigenvalue_threeRowPartition_zero {m : ℕ} (a b : ℕ) (hba : b ≤ a)
    (hm : a + b + 0 = m) : cliqueEigenvalue (threeRowPartition a b 0 hba (Nat.zero_le b) hm) =
      2 * (b : ℤ) * ((a : ℤ) + 1) := by
  rw [cliqueEigenvalue_threeRowPartition]
  have hm' : (m : ℤ) = (a : ℤ) + (b : ℤ) := by omega
  rw [hm']; ring
@[simp] theorem cliqueEigenvalue_twoRow {n k : ℕ} (hk : 2 * k ≤ n) :
    cliqueEigenvalue (Nat.Partition.twoRow n k hk) = 2 * (k : ℤ) * (((n - k : ℕ) : ℤ) + 1) := by
  rw [← threeRowPartition_eq_twoRow hk, cliqueEigenvalue_threeRowPartition_zero]

private theorem colLen_eq_iff {D : YoungDiagram} {m j : ℕ} :
    D.colLen j = m ↔ D.rowLen m ≤ j ∧ (m = 0 ∨ j < D.rowLen (m - 1)) := by
  rcases m with _ | m'
  · rw [← Nat.le_zero, ← not_lt, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen, not_lt]; simp
  · simp only [Nat.succ_ne_zero, false_or, Nat.add_sub_cancel]
    rw [← not_lt, ← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]; omega

private theorem rowCount_minimalSkewSSYT_eq {inner outer : YoungDiagram} (hle : inner ≤ outer)
    (r k : ℕ) : (minimalSkewSSYT hle).rowCount r k =
      if r < k then 0
      else if r = k then outer.rowLen r - min (outer.rowLen r) (inner.rowLen 0)
      else min (outer.rowLen r) (inner.rowLen (r - k - 1)) -
        min (outer.rowLen r) (inner.rowLen (r - k)) := by
  rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def]
  have hcell {j : ℕ} (hj : j ∈ Finset.Ico (inner.rowLen r) (outer.rowLen r)) :
      minimalSkewSSYT hle r j = r - inner.colLen j ∧ inner.colLen j ≤ r := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    have hin : (r, j) ∉ inner := YoungDiagram.mem_iff_lt_rowLen.not.mpr (not_lt.mpr hlo)
    exact ⟨minimalSkewSSYT_apply_of_mem hle (YoungDiagram.mem_iff_lt_rowLen.mpr hhi) hin,
      not_lt.mp (YoungDiagram.mem_iff_lt_colLen.not.mp hin)⟩
  by_cases hrk : r < k
  · rw [ite_eq_left hrk]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun j hj heq ↦ by have := (hcell hj).1; omega)
  · rw [ite_eq_right hrk]; set m : ℕ := r - k
    have hanti_mr := inner.rowLen_anti m r (by omega)
    have hfilt : ((Finset.Ico (inner.rowLen r) (outer.rowLen r)).filter fun j ↦
        minimalSkewSSYT hle r j = k) = Finset.Ico (inner.rowLen m)
        (if m = 0 then outer.rowLen r else min (outer.rowLen r) (inner.rowLen (m - 1))) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; split_ifs with hm0
      · refine ⟨fun ⟨hj, hv⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
        · obtain ⟨heq, hcle⟩ := hcell (Finset.mem_Ico.mpr hj)
          exact ⟨hm0 ▸ (colLen_eq_iff.mp (by omega : inner.colLen j = m)).1, hj.2⟩
        · have hj := Finset.mem_Ico.mpr ⟨hanti_mr.trans hlo, hhi⟩
          have hc0 := colLen_eq_iff.mpr ⟨hm0 ▸ hlo, Or.inl rfl⟩
          exact ⟨⟨hanti_mr.trans hlo, hhi⟩, by rw [(hcell hj).1, hc0]; omega⟩
      · simp only [lt_min_iff]; refine ⟨fun ⟨hj, hv⟩ ↦ ?_, fun ⟨hlo, hhi, hhim1⟩ ↦ ?_⟩
        · obtain ⟨heq, hcle⟩ := hcell (Finset.mem_Ico.mpr hj)
          obtain ⟨hm_lo, hm_hi⟩ := colLen_eq_iff.mp (by omega : inner.colLen j = m)
          exact ⟨hm_lo, hj.2, hm_hi.resolve_left hm0⟩
        · have hj := Finset.mem_Ico.mpr ⟨hanti_mr.trans hlo, hhi⟩
          have hcm := colLen_eq_iff.mpr ⟨hlo, Or.inr hhim1⟩
          exact ⟨⟨hanti_mr.trans hlo, hhi⟩, by rw [(hcell hj).1, hcm]; omega⟩
    have hanti_m := inner.rowLen_anti (m - 1) m (by omega); rw [hfilt, Nat.card_Ico]
    rcases eq_or_ne r k with rfl | hrek
    · simp only [m, Nat.sub_self, ↓reduceIte]; omega
    · have hm0 : m ≠ 0 := by omega
      rw [ite_eq_right hm0, ite_eq_right hrek]; dsimp only [m] at hanti_m ⊢; omega

section MinimalRowLens
variable {inner outer : YoungDiagram} (hle : inner ≤ outer)
/-- Closed formula for row $0$ of `minimalLRDiagram hle` when `outer.colLen 0 ≤ 3`. -/
theorem rowLen_minimalLRDiagram_zero_of_colLen_le_three (hcol : outer.colLen 0 ≤ 3) :
    (minimalLRDiagram hle).rowLen 0 = (outer.rowLen 0 - inner.rowLen 0) +
      (min (outer.rowLen 1) (inner.rowLen 0) - inner.rowLen 1) +
      (min (outer.rowLen 2) (inner.rowLen 1) - inner.rowLen 2) := by
  rw [rowLen_minimalLRDiagram, ← (minimalSkewSSYT hle).sum_range_rowCount_eq_content 0 hcol,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    rowCount_minimalSkewSSYT_eq, rowCount_minimalSkewSSYT_eq, rowCount_minimalSkewSSYT_eq]
  have h0 := YoungDiagram.rowLen_le_of_le hle 0; have h1 := YoungDiagram.rowLen_le_of_le hle 1
  have h2 := YoungDiagram.rowLen_le_of_le hle 2
  simp only [Nat.lt_irrefl, Nat.sub_zero, ↓reduceIte, show ¬ (1 < 0) by decide,
    show (1 : ℕ) ≠ 0 by decide, show ¬ (2 < 0) by decide, show (2 : ℕ) ≠ 0 by decide,
    show 2 - 1 = 1 from rfl, show 1 - 1 = 0 from rfl]; omega
/-- Closed formula for row $1$ of `minimalLRDiagram hle` when `outer.colLen 0 ≤ 3`. -/
theorem rowLen_minimalLRDiagram_one_of_colLen_le_three (hcol : outer.colLen 0 ≤ 3) :
    (minimalLRDiagram hle).rowLen 1 = (outer.rowLen 1 - min (outer.rowLen 1) (inner.rowLen 0)) +
      (min (outer.rowLen 2) (inner.rowLen 0) - min (outer.rowLen 2) (inner.rowLen 1)) := by
  rw [rowLen_minimalLRDiagram, ← (minimalSkewSSYT hle).sum_range_rowCount_eq_content 1 hcol,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    rowCount_minimalSkewSSYT_eq, rowCount_minimalSkewSSYT_eq, rowCount_minimalSkewSSYT_eq]; simp
/-- Closed formula for row $2$ of `minimalLRDiagram hle` when `outer.colLen 0 ≤ 3`. -/
theorem rowLen_minimalLRDiagram_two_of_colLen_le_three (hcol : outer.colLen 0 ≤ 3) :
    (minimalLRDiagram hle).rowLen 2 = outer.rowLen 2 - min (outer.rowLen 2) (inner.rowLen 0) := by
  rw [rowLen_minimalLRDiagram, ← (minimalSkewSSYT hle).sum_range_rowCount_eq_content 2 hcol,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    rowCount_minimalSkewSSYT_eq, rowCount_minimalSkewSSYT_eq, rowCount_minimalSkewSSYT_eq]; simp
end MinimalRowLens

theorem partitionHeight_minimalLRPartition_le {a b : ℕ} {mu : a.Partition}
    {tau : (a + b).Partition} (hle : YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition tau) :
    partitionHeight (minimalLRPartition mu tau hle) ≤ partitionHeight tau := by
  rw [partitionHeight_def, partitionHeight_def, ofPartition_minimalLRPartition]
  exact colLen_zero_minimalLRDiagram_le hle

/-- Closed identification of `minimalLRPartition` between two `threeRowPartition`s. -/
theorem minimalLRPartition_threeRowPartition_eq {a b a₁ b₁ c₁ a₂ b₂ c₂ r₀ r₁ r₂ : ℕ}
    {hba₁ : b₁ ≤ a₁} {hcb₁ : c₁ ≤ b₁} {hm₁ : a₁ + b₁ + c₁ = a}
    {hba₂ : b₂ ≤ a₂} {hcb₂ : c₂ ≤ b₂} {hm₂ : a₂ + b₂ + c₂ = a + b}
    {hr₁₀ : r₁ ≤ r₀} {hr₂₁ : r₂ ≤ r₁} {hrsum : r₀ + r₁ + r₂ = b}
    (hle : YoungDiagram.ofPartition (threeRowPartition a₁ b₁ c₁ hba₁ hcb₁ hm₁) ≤
      YoungDiagram.ofPartition (threeRowPartition a₂ b₂ c₂ hba₂ hcb₂ hm₂))
    (h0 : (a₂ - a₁) + (min b₂ a₁ - b₁) + (min c₂ b₁ - c₁) = r₀)
    (h1 : (b₂ - min b₂ a₁) + (min c₂ a₁ - min c₂ b₁) = r₁) (h2 : c₂ - min c₂ a₁ = r₂) :
    minimalLRPartition (threeRowPartition a₁ b₁ c₁ hba₁ hcb₁ hm₁)
        (threeRowPartition a₂ b₂ c₂ hba₂ hcb₂ hm₂) hle =
      threeRowPartition r₀ r₁ r₂ hr₁₀ hr₂₁ hrsum := by
  have hcol : (YoungDiagram.ofPartition
      (threeRowPartition a₂ b₂ c₂ hba₂ hcb₂ hm₂)).colLen 0 ≤ 3 := by
    rw [ofPartition_threeRowPartition]; exact colLen_zero_threeRowDiagram_le a₂ b₂ c₂ hba₂ hcb₂
  have hp := eq_threeRowPartition_of_height_le_three
    ((partitionHeight_minimalLRPartition_le hle).trans
      (partitionHeight_threeRowPartition_le a₂ b₂ c₂ hba₂ hcb₂ hm₂))
  rw [hp, threeRowPartition_eq_iff, ofPartition_minimalLRPartition,
    rowLen_minimalLRDiagram_zero_of_colLen_le_three hle hcol,
    rowLen_minimalLRDiagram_one_of_colLen_le_three hle hcol,
    rowLen_minimalLRDiagram_two_of_colLen_le_three hle hcol]; simpa using ⟨h0, h1, h2⟩

/-- Closed quadratic formula for `cliqueEigenvalue` of `minimalLRPartition` between two
`threeRowPartition`s. -/
theorem cliqueEigenvalue_minimalLRPartition_threeRowPartition {a b a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    {hba₁ : b₁ ≤ a₁} {hcb₁ : c₁ ≤ b₁} {hm₁ : a₁ + b₁ + c₁ = a}
    {hba₂ : b₂ ≤ a₂} {hcb₂ : c₂ ≤ b₂} {hm₂ : a₂ + b₂ + c₂ = a + b}
    (hle : YoungDiagram.ofPartition (threeRowPartition a₁ b₁ c₁ hba₁ hcb₁ hm₁) ≤
      YoungDiagram.ofPartition (threeRowPartition a₂ b₂ c₂ hba₂ hcb₂ hm₂)) :
    cliqueEigenvalue (minimalLRPartition (threeRowPartition a₁ b₁ c₁ hba₁ hcb₁ hm₁)
        (threeRowPartition a₂ b₂ c₂ hba₂ hcb₂ hm₂) hle) =
      (b : ℤ) ^ 2 + 5 -
        ((((a₂ - a₁) + (min b₂ a₁ - b₁) + (min c₂ b₁ - c₁) : ℕ) : ℤ) ^ 2 +
         ((((b₂ - min b₂ a₁) + (min c₂ a₁ - min c₂ b₁) : ℕ) : ℤ) - 1) ^ 2 +
         (((c₂ - min c₂ a₁ : ℕ) : ℤ) - 2) ^ 2) := by
  have hcol : (YoungDiagram.ofPartition
      (threeRowPartition a₂ b₂ c₂ hba₂ hcb₂ hm₂)).colLen 0 ≤ 3 := by
    rw [ofPartition_threeRowPartition]; exact colLen_zero_threeRowDiagram_le a₂ b₂ c₂ hba₂ hcb₂
  have hp := eq_threeRowPartition_of_height_le_three
    ((partitionHeight_minimalLRPartition_le hle).trans
      (partitionHeight_threeRowPartition_le a₂ b₂ c₂ hba₂ hcb₂ hm₂))
  conv_lhs => rw [hp]
  rw [cliqueEigenvalue_threeRowPartition, ofPartition_minimalLRPartition,
    rowLen_minimalLRDiagram_zero_of_colLen_le_three hle hcol,
    rowLen_minimalLRDiagram_one_of_colLen_le_three hle hcol,
    rowLen_minimalLRDiagram_two_of_colLen_le_three hle hcol]; simp

/-! ### Section 4: Contents formula and unscaled-display counterexample -/

/-- Contents formula for $\Xi(\lambda, \mu, \nu, \zeta)$ when $p + q + r = n$:
$\Xi(\lambda, \mu, \nu, \zeta) = 2(n(p+q) - p^2 - pq - q^2) - 2\Sigma(\lambda) + 2\Sigma(\mu) +
2\Sigma(\nu) + 2\Sigma(\zeta)$. -/
theorem xiValue_eq_contents_formula {n p q r : ℕ} (hn : p + q + r = n)
    (lam : n.Partition) (mu : p.Partition) (nu : q.Partition) (zeta : r.Partition) :
    xiValue lam mu nu zeta =
      2 * ((n : ℤ) * ((p : ℤ) + (q : ℤ)) - (p : ℤ) ^ 2 - (p : ℤ) * (q : ℤ) - (q : ℤ) ^ 2) -
        2 * lam.totalContent + 2 * mu.totalContent + 2 * nu.totalContent +
        2 * zeta.totalContent := by
  rw [xiValue_def, cliqueEigenvalue_def, cliqueEigenvalue_def, cliqueEigenvalue_def,
    cliqueEigenvalue_def]
  have hn' : (n : ℤ) = (p : ℤ) + (q : ℤ) + (r : ℤ) := by exact_mod_cast hn.symm
  rw [hn']; ring

/-- At $p = q = r = 2$ ($n = 6$), $\lambda = (3, 3)$, and $\mu = \nu = \zeta = (2)$, the tuple is
valid and $\Xi = 24$, whereas omitting the factor $2$ on $\Sigma(\mu) + \Sigma(\nu) + \Sigma(\zeta)$
yields $21 \ne 24$. -/
theorem counterexample_prop_eq_Xi_unscaled :
    let lam : (2 + 2 + 2).Partition := Nat.Partition.twoRow 6 3 (by decide)
    let mu : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
    let rhs : ℤ := 2 * ((6 : ℤ) * ((2 : ℤ) + 2) - 2 ^ 2 - 2 * 2 - 2 ^ 2) - 2 * lam.totalContent +
      mu.totalContent + mu.totalContent + mu.totalContent
    IsValidLRTuple lam mu mu mu ∧
      (IsSubpartition mu lam ∧ IsSubpartition mu lam ∧ IsSubpartition mu lam) ∧
      xiValue lam mu mu mu = 24 ∧ rhs = 21 ∧ xiValue lam mu mu mu ≠ rhs := by
  intro lam mu rhs
  let lam3 : (2 + 2 + 2).Partition := threeRowPartition 3 3 0 (by decide) (by decide) rfl
  let mu3 : (2 : ℕ).Partition := threeRowPartition 2 0 0 (by decide) (by decide) rfl
  let tau : (2 + 2).Partition := threeRowPartition 3 1 0 (by decide) (by decide) rfl
  have h1 : YoungDiagram.ofPartition mu3 ≤ YoungDiagram.ofPartition tau := by simp [mu3, tau]
  have h2 : YoungDiagram.ofPartition tau ≤ YoungDiagram.ofPartition lam3 := by simp [tau, lam3]
  have hmin1 : minimalLRPartition mu3 tau h1 = mu3 :=
    minimalLRPartition_threeRowPartition_eq h1 rfl rfl rfl
  have hmin2 : minimalLRPartition tau lam3 h2 = mu3 :=
    minimalLRPartition_threeRowPartition_eq h2 rfl rfl rfl
  have hvalid : IsValidLRTuple lam mu mu mu := by
    rw [show lam = lam3 from (threeRowPartition_eq_twoRow (n := 6) (k := 3) (by decide)).symm,
      show mu = mu3 from (threeRowPartition_zero_zero 2).symm]
    simpa [hmin1, hmin2] using isValidLRTuple_minimalLRPartition lam3 mu3 tau h1 h2
  have hxi : xiValue lam mu mu mu = 24 := by rw [xiValue_indiscrete, cliqueEigenvalue_twoRow]; rfl
  have hcont_lam : lam.totalContent = 3 := by
    have hcli : cliqueEigenvalue lam = 24 := by rw [cliqueEigenvalue_twoRow]; rfl
    rw [cliqueEigenvalue_def] at hcli; norm_num at hcli; linarith
  have hcont_mu : mu.totalContent = 1 := by simp [mu]
  have hrhs : rhs = 21 := by simp only [rhs, hcont_lam, hcont_mu]; decide
  exact ⟨hvalid, subpartitions_of_isValidLRTuple hvalid, hxi, hrhs, by omega⟩

/-! ### Section 5: Worked three-row LR examples and fixed-skew non-existence checks -/

/-- For $\lambda = (3, 3, 2)$ and $\mu = \nu = (2, 1)$, choosing $\zeta = (2)$ yields a valid LR
tuple via $\tau = (3, 3)$. -/
theorem example_2_4_valid_indiscrete :
    IsValidLRTuple (threeRowPartition (m := 3 + 3 + 2) 3 3 2 (by decide) (by decide) rfl)
      (threeRowPartition (m := 3) 2 1 0 (by decide) (by decide) rfl)
      (threeRowPartition (m := 3) 2 1 0 (by decide) (by decide) rfl)
      (Nat.Partition.indiscrete 2) := by
  let lam : (3 + 3 + 2).Partition := threeRowPartition 3 3 2 (by decide) (by decide) rfl
  let mu : (3 : ℕ).Partition := threeRowPartition 2 1 0 (by decide) (by decide) rfl
  let tau : (3 + 3).Partition := threeRowPartition 3 3 0 (by decide) (by decide) rfl
  have h1 : YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition tau := by simp [mu, tau]
  have h2 : YoungDiagram.ofPartition tau ≤ YoungDiagram.ofPartition lam := by simp [tau, lam]
  have hmin1 : minimalLRPartition mu tau h1 = mu :=
    minimalLRPartition_threeRowPartition_eq h1 rfl rfl rfl
  have hmin2 : minimalLRPartition tau lam h2 = Nat.Partition.indiscrete 2 :=
    (threeRowPartition_zero_zero 2) ▸ minimalLRPartition_threeRowPartition_eq h2 rfl rfl rfl
  simpa [hmin1, hmin2] using isValidLRTuple_minimalLRPartition lam mu tau h1 h2

private theorem sum_range_eq_of_ge {f : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n)
    (hz : ∀ i, m ≤ i → f i = 0) : ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range m, f i :=
  (Finset.sum_subset (Finset.range_mono hmn) fun i _ hi ↦
    hz i (not_lt.mp (Finset.mem_range.not.mp hi))).symm
private def example24Counts (i l : ℕ) : ℕ :=
  if (i = 0 ∧ l = 0) ∨ (i = 1 ∧ l = 0) ∨ (i = 2 ∧ l = 1) then 1 else 0
private theorem example24Counts_col_ge (i l : ℕ) (hl : 2 ≤ l) : example24Counts i l = 0 :=
  ite_eq_right (by omega)
private theorem example24Counts_row_ge (i l : ℕ) (hi : 3 ≤ i) : example24Counts i l = 0 :=
  ite_eq_right (by omega)
private theorem example24Counts_zero_ge (r : ℕ) (hr : 2 ≤ r) : example24Counts r 0 = 0 :=
  ite_eq_right (by omega)

private def example24Skew321 : TauCeti.SkewSemistandardYoungTableau
    (threeRowDiagram 2 1 0 (by decide) (by decide))
    (threeRowDiagram 3 2 1 (by decide) (by decide)) :=
  TauCeti.SkewSemistandardYoungTableau.ofRowCount (by simp) 2 example24Counts
    (by rintro (_ | _ | _ | i) <;> simp [example24Counts])
    (by
      have hbd (i x : ℕ) := sum_range_eq_of_ge (m := 2) (n := x + 2) (by omega)
        (example24Counts_col_ge i)
      rintro i (_ | _ | x')
      · rcases i with _ | _ | _ | i' <;> simp [example24Counts]
      · rcases i with _ | _ | _ | i' <;> simp [example24Counts]
      · rw [show x' + 2 + 1 = (x' + 1) + 2 by omega, hbd, hbd]
        rcases i with _ | _ | _ | i' <;> simp [example24Counts])
private theorem ones_two_eq_threeRowPartition :
    TauCeti.Nat.Partition.ones 2 = threeRowPartition 1 1 0 (by decide) (by decide) rfl :=
  (threeRowPartition_eq_twoRow (n := 2) (k := 1) (by decide)).symm ▸ Nat.Partition.ext
    (by rw [TauCeti.Nat.Partition.ones_parts, Nat.Partition.twoRow_parts]; decide)

/-- For $\lambda = (3, 3, 2)$ and $\mu = \nu = (2, 1)$, choosing $\zeta = (1, 1)$ yields a valid LR
tuple via $\tau = (3, 2, 1)$. -/
theorem example_2_4_valid_ones :
    IsValidLRTuple (threeRowPartition (m := 3 + 3 + 2) 3 3 2 (by decide) (by decide) rfl)
      (threeRowPartition (m := 3) 2 1 0 (by decide) (by decide) rfl)
      (threeRowPartition (m := 3) 2 1 0 (by decide) (by decide) rfl)
      (TauCeti.Nat.Partition.ones 2) := by
  let lam : (3 + 3 + 2).Partition := threeRowPartition 3 3 2 (by decide) (by decide) rfl
  let tau : (3 + 3).Partition := threeRowPartition 3 2 1 (by decide) (by decide) rfl
  have hrc (r k : ℕ) : example24Skew321.rowCount r k = example24Counts r k :=
    TauCeti.SkewSemistandardYoungTableau.rowCount_ofRowCount _ _ _ example24Counts_col_ge r k
  rw [isValidLRTuple_iff_exists]; refine ⟨tau, ?_, ?_⟩
  · simp only [tau, ofPartition_threeRowPartition]
    refine ⟨⟨example24Skew321, funext fun k ↦ ?_, ?_⟩⟩
    · rw [← example24Skew321.sum_range_rowCount_eq_content k
        (colLen_zero_threeRowDiagram_le 3 2 1 _ _)]; simp only [Finset.sum_range_succ, hrc]
      rcases k with _ | _ | _ | k' <;> simp [example24Counts]
    · rw [TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff]; intro k x
      simp_rw [hrc]; rcases k with _ | k'
      · rcases x with _ | _ | x'
        · simp [example24Counts]
        · simp [example24Counts]
        · rw [sum_range_eq_of_ge (m := 3) (n := x' + 3) (by omega)
              (fun r hr ↦ example24Counts_row_ge r 1 hr),
            sum_range_eq_of_ge (m := 2) (n := x' + 2) (by omega) example24Counts_zero_ge]; decide
      · exact (Finset.sum_eq_zero fun r _ ↦
          example24Counts_col_ge r (k' + 2) (by omega)).le.trans (Nat.zero_le _)
  · have hcoeff : TauCeti.littlewoodRichardsonCoeff tau (TauCeti.Nat.Partition.ones 2) lam = 1 := by
      rw [← TauCeti.finrank_hom_spechtModule_outerTensorInd,
        TauCeti.finrank_hom_spechtModule_outerTensorInd_ones, ite_eq_left]
      rw [YoungDiagram.isVerticalStrip_iff]; rintro (_ | _ | _ | k) <;> simp [lam, tau]
    rw [TauCeti.littlewoodRichardsonCoeff_def] at hcoeff
    exact (Nat.card_ne_zero.mp (by rw [hcoeff]; decide)).1

/-- The single-row skew shape $(3, 3, 2) / (3, 3)$ admits no LR tableau of content $(1, 1)$. -/
theorem example_2_4_isEmpty_middle_skew :
    IsEmpty (TauCeti.LRTableau
      (YoungDiagram.ofPartition (threeRowPartition (m := 6) 3 3 0 (by decide) (by decide) rfl))
      (YoungDiagram.ofPartition (threeRowPartition (m := 8) 3 3 2 (by decide) (by decide) rfl))
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2))) := ⟨fun T ↦ by
  have hlat := (TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff T.1).mp T.2.2 0 2
  have hcol : (YoungDiagram.ofPartition
      (threeRowPartition (m := 8) 3 3 2 (by decide) (by decide) rfl)).colLen 0 ≤ 3 := by
    rw [ofPartition_threeRowPartition]; exact colLen_zero_threeRowDiagram_le 3 3 2 _ _
  rw [T.1.sum_range_rowCount_eq_content 1 hcol, T.2.1] at hlat
  have hr0 : T.1.rowCount 0 0 = 0 := by rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def]; simp
  have hr1 : T.1.rowCount 1 0 = 0 := by rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def]; simp
  have hones : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).rowLen 1 = 1 := by
    rw [ones_two_eq_threeRowPartition]; simp
  rw [Finset.sum_range_succ, Finset.sum_range_one, hr0, hr1, hones] at hlat; omega⟩

/-- The skew shape $(3, 3) / (2, 1)$ admits no LR tableau of content $(3)$. -/
theorem example_2_4_isEmpty_right_skew :
    IsEmpty (TauCeti.LRTableau
      (YoungDiagram.ofPartition (threeRowPartition (m := 3) 2 1 0 (by decide) (by decide) rfl))
      (YoungDiagram.ofPartition (threeRowPartition (m := 6) 3 3 0 (by decide) (by decide) rfl))
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3))) := ⟨fun T ↦ by
  let inner := YoungDiagram.ofPartition
    (threeRowPartition (m := 3) 2 1 0 (by decide) (by decide) rfl)
  let outer := YoungDiagram.ofPartition
    (threeRowPartition (m := 6) 3 3 0 (by decide) (by decide) rfl)
  have hin0 : (0, 2) ∉ inner := by simp [inner, YoungDiagram.mem_iff_lt_rowLen]
  have hout1 : (1, 2) ∈ outer := by simp [outer, YoungDiagram.mem_iff_lt_rowLen]
  have hin1 : (1, 2) ∉ inner := by simp [inner, YoungDiagram.mem_iff_lt_rowLen]
  have hlt : 0 < T.1 1 2 :=
    (Nat.zero_le (T.1 0 2)).trans_lt (T.1.col_strict (by decide : 0 < 1) hin0 hout1)
  have hpos : 0 < T.1.content (T.1 1 2) := by
    rw [TauCeti.SkewSemistandardYoungTableau.content_apply]
    exact Finset.card_pos.mpr ⟨(1, 2), Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hout1,
        (YoungDiagram.mem_cells _).not.mpr hin1⟩, rfl⟩⟩
  rw [T.2.1] at hpos
  have := YoungDiagram.rowLen_eq_zero_of_colLen_le
    ((YoungDiagram.colLen_ofPartition_indiscrete_le_one 3).trans hlt); omega⟩

end Papers.arxiv_2512_03740
