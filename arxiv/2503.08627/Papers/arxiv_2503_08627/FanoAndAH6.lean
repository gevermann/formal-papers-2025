module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08627.Aggregation
public import Papers.arxiv_2503_08627.InfiniteFamilyDistinguishing
public import Papers.arxiv_2503_08627.SporadicSwitchings
import Mathlib.Tactic.FinCases

/-!
# Sporadic Switching Asymptotics: `AH_6` and Fano

This module formalizes the `AH_6`-switching and Fano-switching enumerations from Section 4.3
(`sec:consequences`) of Abiad, van de Berg, and Simoens, *Counting cospectral graphs obtained via
switching* (`arXiv:2503.08627`), under standard Lean axioms:

1. **Complement invariance helper for `autQ`**: `autQ_compl_equiv` and `card_autQ_compl`.
2. **`AH_6`-switching asymptotic (Corollary 21, third item, lines 834–926) and line 929 remark**:
   identifies `qAH6 = qInfFam 2 3 1` (`qAH6_eq_qInfFam`), proves `|𝒱_{qAH6}| = 16`,
   distinguishing and switching-distinguishing properties (`distinguishing_qAH6`),
   `ah6Graph ≇ ah6Graphᶜ`, `|Aut_{qAH6}(ah6Graph)| = |Aut_{qAH6}(ah6Graphᶜ)| = 3`,
   `ah6_method_asymptotic`, and the sharp `n^4 * g_{n-2}` equivalents `ah6_base_asymptotic_sharp`
   and `ah6_method_asymptotic_n4`.
3. **Fano switching (Lemma 23 `\label{lem:Fanoapplicationmainmethod}` & Corollary 24,
   lines 947–1026)**: proves `|𝒱_{qFano}| = 16`, `isDistinguishing_qFano`,
   `isSwitchingDistinguishing_qFano`, pairwise non-isomorphism of the four graphs in
   `fanoIrredGraphs`, `|Aut_{qFano}| = 7` for `fanoGraphA` / `fanoGraphAᶜ` and `1` for
   `fanoGraphB` / `fanoGraphBᶜ`, and `fano_method_asymptotic`.

## Main declarations

- `Papers.«arxiv-2503.08627».autQ_compl_equiv`, `Papers.«arxiv-2503.08627».card_autQ_compl`
- `Papers.«arxiv-2503.08627».qAH6_eq_qInfFam`,
  `Papers.«arxiv-2503.08627».card_respectingVecs_qAH6`,
  `Papers.«arxiv-2503.08627».distinguishing_qAH6`,
  `Papers.«arxiv-2503.08627».isEmpty_iso_ah6Graph_compl`,
  `Papers.«arxiv-2503.08627».card_autQ_ah6Graph`,
  `Papers.«arxiv-2503.08627».card_autQ_ah6Graph_compl`,
  `Papers.«arxiv-2503.08627».ah6IrredGraphs`,
  `Papers.«arxiv-2503.08627».ah6_method_asymptotic`,
  `Papers.«arxiv-2503.08627».ah6_base_asymptotic_sharp`,
  `Papers.«arxiv-2503.08627».ah6_method_asymptotic_n4`
- `Papers.«arxiv-2503.08627».card_respectingVecs_qFano`,
  `Papers.«arxiv-2503.08627».isDistinguishing_qFano`,
  `Papers.«arxiv-2503.08627».isSwitchingDistinguishing_qFano`,
  `Papers.«arxiv-2503.08627».fanoIrredGraphs`,
  `Papers.«arxiv-2503.08627».card_autQ_fanoGraphA`,
  `Papers.«arxiv-2503.08627».card_autQ_fanoGraphA_compl`,
  `Papers.«arxiv-2503.08627».card_autQ_fanoGraphB`,
  `Papers.«arxiv-2503.08627».card_autQ_fanoGraphB_compl`,
  `Papers.«arxiv-2503.08627».fano_method_asymptotic`

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`):
- Section 4.3, `AH_6` item of Corollary 21 and remark (lines 834–929).
- Section 4.3, Lemma 23 (`\label{lem:Fanoapplicationmainmethod}`) and Corollary 24 (lines 947–1026).

## Formalization notes

Line 929 writes `16^{n-6} g_{n-6} = n^6 g_{n-2} (1 + o(1))`; Oberschelp's formula gives
`(1 / 64) * n^4 * g_{n-2} (1 + o(1))` (`ah6_base_asymptotic_sharp`).
-/

public section

namespace Papers.arxiv_2503_08627

open Filter Asymptotics
open scoped Topology Finset Matrix

/-! ### 1. Complement Invariance Helper and General Utilities -/

/-- Graph complementation induces a bijection between `Γ.autQ Q` and `Γᶜ.autQ Q`. -/
def autQ_compl_equiv {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m)) :
    Γ.autQ Q ≃ Γᶜ.autQ Q :=
  (SimpleGraph.autQComplEquiv Q Γ).toEquiv

/-- Definitional characterization of `autQ_compl_equiv`. -/
theorem autQ_compl_equiv_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m)) :
    autQ_compl_equiv Q Γ = (SimpleGraph.autQComplEquiv Q Γ).toEquiv := by rfl

/-- `Γᶜ.autQ Q` and `Γ.autQ Q` have the same cardinality. -/
theorem card_autQ_compl {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m)) :
    Nat.card (Γᶜ.autQ Q) = Nat.card (Γ.autQ Q) :=
  (Nat.card_congr (autQ_compl_equiv Q Γ)).symm

private lemma adj_sum_eq_of_iso {m : ℕ} {G H : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (∑ u : Fin m, ∑ v : Fin m, if G.Adj u v then (1 : ℕ) else 0) =
      ∑ u : Fin m, ∑ v : Fin m, if H.Adj u v then (1 : ℕ) else 0 := by
  rw [← Equiv.sum_comp e.symm.toEquiv]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Equiv.sum_comp e.symm.toEquiv]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [e.symm.map_rel_iff]

private lemma isEmpty_iso_of_adj_sum_ne {m : ℕ} {G H : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hne : (∑ u : Fin m, ∑ v : Fin m, if G.Adj u v then (1 : ℕ) else 0) ≠
      ∑ u : Fin m, ∑ v : Fin m, if H.Adj u v then (1 : ℕ) else 0) :
    IsEmpty (G ≃g H) :=
  ⟨fun e ↦ hne (adj_sum_eq_of_iso e)⟩

private lemma permMatrix_conj_entry {m : ℕ} (σ : Equiv.Perm (Fin m))
    (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    ((σ.permMatrix ℝ)ᵀ * M * σ.permMatrix ℝ) (σ i) (σ j) = M i j := by
  rw [Matrix.transpose_permMatrix, Matrix.mul_apply, Finset.sum_eq_single j]
  · have h1 : (σ⁻¹.permMatrix ℝ * M) (σ i) j = M i j := by
      change (σ⁻¹.permMatrix ℝ).mulVec (fun k ↦ M k j) (σ i) = M i j
      rw [Matrix.permMatrix_mulVec]
      simp
    rw [h1]
    simp [Equiv.Perm.permMatrix]
  · intro k _ hk
    simp [Equiv.Perm.permMatrix, hk]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))

private lemma mem_autQ_halfInt_of_entry_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {QRat : Matrix (Fin n) (Fin n) ℚ} {QInt : Matrix (Fin n) (Fin n) ℤ}
    (hQ : Q = QRat.map (Rat.castHom ℝ))
    (hRat : ∀ i j : Fin n, QRat i j = (1 / 2 : ℚ) * (QInt i j : ℚ))
    {Γ : SimpleGraph (Fin n)} {φ : Γ ≃g Γ}
    (h : ∀ i j : Fin n, QInt (φ.toEquiv i) (φ.toEquiv j) = QInt i j) :
    φ ∈ Γ.autQ Q := by
  refine SimpleGraph.mem_autQ_of_permMatrix_conj ?_
  ext x y
  obtain ⟨i, rfl⟩ := φ.toEquiv.surjective x
  obtain ⟨j, rfl⟩ := φ.toEquiv.surjective y
  rw [permMatrix_conj_entry, hQ, Matrix.map_apply, Matrix.map_apply, hRat i j,
    hRat (φ.toEquiv i) (φ.toEquiv j), h i j]

private noncomputable def finsetVec {m : ℕ} (S : Finset (Fin m)) : Fin m → ℝ :=
  fun k ↦ if k ∈ S then 1 else 0

private lemma permVecAct_finsetVec {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) :
    SimpleGraph.permVecAct σ (finsetVec S) = finsetVec (S.map σ.toEmbedding) := by
  ext i
  simp only [SimpleGraph.permVecAct_apply, finsetVec, Finset.mem_map, Equiv.coe_toEmbedding]
  by_cases hi : σ⁻¹ i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [ite_eq_left_iff.mpr]
    intro hne
    exact False.elim (hne ⟨σ⁻¹ i, hi, σ.apply_symm_apply i⟩)
  · simp only [hi, ↓reduceIte]
    rw [ite_eq_right_iff.mpr]
    rintro ⟨k, hk, hki⟩
    exact False.elim (hi (by simpa [← hki] using hk))

private lemma halfInt_transpose_mulVec_finset_apply {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {QRat : Matrix (Fin n) (Fin n) ℚ} {QInt : Matrix (Fin n) (Fin n) ℤ}
    (hQ : Q = QRat.map (Rat.castHom ℝ))
    (hRat : ∀ i j : Fin n, QRat i j = (1 / 2 : ℚ) * (QInt i j : ℚ))
    (S : Finset (Fin n)) (j : Fin n) :
    (Qᵀ *ᵥ finsetVec S) j =
      (1 / 2 : ℝ) * ((QIntᵀ *ᵥ fun k ↦ if k ∈ S then (1 : ℤ) else 0) j : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hQ, Matrix.map_apply, hRat,
    finsetVec]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    by_cases hk : k ∈ S <;> simp [hk, mul_comm]

private lemma finsetVec_mem_respectingVecs_halfInt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {QRat : Matrix (Fin n) (Fin n) ℚ} {QInt : Matrix (Fin n) (Fin n) ℤ}
    (hQ : Q = QRat.map (Rat.castHom ℝ))
    (hRat : ∀ i j : Fin n, QRat i j = (1 / 2 : ℚ) * (QInt i j : ℚ))
    (S : Finset (Fin n)) :
    finsetVec S ∈ Q.respectingVecs ↔
      ∀ j : Fin n,
        (QIntᵀ *ᵥ fun k ↦ if k ∈ S then (1 : ℤ) else 0) j = 0 ∨
        (QIntᵀ *ᵥ fun k ↦ if k ∈ S then (1 : ℤ) else 0) j = 2 := by
  rw [Matrix.mem_respectingVecs]
  have hbin : Matrix.IsBinaryVec (finsetVec S) := fun k ↦ by
    dsimp [finsetVec]; split_ifs <;> simp
  refine ⟨fun h j ↦ ?_, fun h ↦ ⟨hbin, fun j ↦ ?_⟩⟩
  · have hj := h.2 j
    rw [halfInt_transpose_mulVec_finset_apply hQ hRat] at hj
    rcases hj with h0 | h1
    · left
      exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
    · right
      exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
  · rw [halfInt_transpose_mulVec_finset_apply hQ hRat]
    rcases h j with h0 | h2
    · left; rw [h0]; norm_num
    · right; rw [h2]; norm_num

/-! ### 2. `AH_6`-Switching Asymptotic and Sharp `n^4 * g_{n-2}` Remark -/

private def ah6IntMat : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 1,  1,  0,  0,  1, -1; 1,  1,  0,  0, -1,  1;
      1, -1,  1,  1,  0,  0; -1,  1,  1,  1,  0,  0;
      0,  0,  1, -1,  1,  1; 0,  0, -1,  1,  1,  1]

private lemma qAH6Rat_entry (i j : Fin 6) :
    qAH6Rat i j = (1 / 2 : ℚ) * (ah6IntMat i j : ℚ) :=
  qAH6Rat_entry_eq i j

private lemma ah6IntMat_blockEquiv_eq (r₁ r₂ : Fin 3) (s₁ s₂ : Fin 2) :
    ah6IntMat (blockEquiv 2 3 (r₁, s₁)) (blockEquiv 2 3 (r₂, s₂)) =
      if r₁ = r₂ then 1
      else if r₂ = cycPrev r₁ then (if s₁ = s₂ then 1 else -1)
      else 0 := by
  have h1 : blockEquiv 2 3 (r₁, s₁) = ⟨2 * r₁.1 + s₁.1, by omega⟩ :=
    Fin.ext (blockEquiv_apply 2 3 r₁ s₁)
  have h2 : blockEquiv 2 3 (r₂, s₂) = ⟨2 * r₂.1 + s₂.1, by omega⟩ :=
    Fin.ext (blockEquiv_apply 2 3 r₂ s₂)
  rw [h1, h2]
  fin_cases r₁ <;> fin_cases r₂ <;> fin_cases s₁ <;> fin_cases s₂ <;>
    simp only [cycPrev_def] <;> decide

/-- Exact matrix identity `qAH6 = Q(2, 3, 1)`. -/
theorem qAH6_eq_qInfFam : qAH6 = qInfFam 2 3 1 := by
  ext i j
  rw [qAH6_def, Matrix.map_apply]
  obtain ⟨⟨r₁, s₁⟩, rfl⟩ := (blockEquiv 2 3).surjective i
  obtain ⟨⟨r₂, s₂⟩, rfl⟩ := (blockEquiv 2 3).surjective j
  rw [qInfFam_apply_blockEquiv, qInfFamProd_apply, qAH6Rat_entry,
    ah6IntMat_blockEquiv_eq r₁ r₂ s₁ s₂]
  by_cases h12 : r₁ = r₂
  · simp [h12]
  · by_cases hp : r₂ = cycPrev r₁
    · have hne : r₁ ≠ cycPrev r₁ := fun h ↦ h12 (h.trans hp.symm)
      by_cases hs : s₁ = s₂ <;> simp [hp, hs, hne] <;> norm_num
    · simp [h12, hp]

/-- Number of `qAH6`-respecting binary vectors is `16`. -/
theorem card_respectingVecs_qAH6 : Nat.card qAH6.respectingVecs = 16 := by
  rw [qAH6_eq_qInfFam, card_respectingVecs_qInfFam (by decide) (by decide) (Or.inl rfl)]
  decide

/-- Every `(qAH6, Γ)`-switching method on `6` vertices is distinguishing and
switching-distinguishing. -/
theorem distinguishing_qAH6 (Γ : SimpleGraph (Fin 6)) [DecidableRel Γ.Adj] :
    SimpleGraph.IsDistinguishing qAH6 Γ ∧ SimpleGraph.IsSwitchingDistinguishing qAH6 Γ := by
  rw [qAH6_eq_qInfFam]
  exact distinguishing_qInfFam (a := 2) (b := 3) (by decide) (by decide) (Or.inl rfl)
    (by decide) Γ

/-- `ah6Graph` is not isomorphic to its complement `ah6Graphᶜ` (`12 ≠ 18` directed edges). -/
theorem isEmpty_iso_ah6Graph_compl : IsEmpty (ah6Graph ≃g ah6Graphᶜ) :=
  isEmpty_iso_of_adj_sum_ne (by decide)

private lemma ah6Graph_shift_adj (u v : Fin 6) :
    ah6Graph.Adj (u - 2) (v - 2) ↔ ah6Graph.Adj u v := by
  revert u v; decide

private def ah6ShiftAut : ah6Graph ≃g ah6Graph where
  toEquiv := ah6ShiftPerm
  map_rel_iff' := fun {u v} ↦ by
    simp only [ah6ShiftPerm_apply]
    exact ah6Graph_shift_adj u v

private lemma ah6IntMat_shift (i j : Fin 6) :
    ah6IntMat (i - 2) (j - 2) = ah6IntMat i j := by
  revert j; fin_cases i <;> decide

private lemma ah6ShiftAut_mem_autQ : ah6ShiftAut ∈ ah6Graph.autQ qAH6 :=
  mem_autQ_halfInt_of_entry_eq qAH6_def qAH6Rat_entry fun i j ↦ by
    change ah6IntMat (ah6ShiftPerm i) (ah6ShiftPerm j) = ah6IntMat i j
    rw [ah6ShiftPerm_apply, ah6ShiftPerm_apply]
    exact ah6IntMat_shift i j

private def ah6ShiftAutQ : ah6Graph.autQ qAH6 := ⟨ah6ShiftAut, ah6ShiftAut_mem_autQ⟩

private lemma ah6_pair_respecting_cases :
    ∀ a b : Fin 6, a ≠ b →
      (∀ j : Fin 6,
        (ah6IntMatᵀ *ᵥ fun k ↦ if k = a ∨ k = b then (1 : ℤ) else 0) j = 0 ∨
        (ah6IntMatᵀ *ᵥ fun k ↦ if k = a ∨ k = b then (1 : ℤ) else 0) j = 2) →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
      (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := by decide

private lemma ah6_pair_mem_respecting (a b : Fin 6)
    (h : (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 5)) :
    finsetVec ({a, b} : Finset (Fin 6)) ∈ qAH6.respectingVecs := by
  rw [finsetVec_mem_respectingVecs_halfInt qAH6_def qAH6Rat_entry]
  have hdec : ∀ x y : Fin 6, (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3) ∨ (x = 4 ∧ y = 5) →
      ∀ j : Fin 6,
        (ah6IntMatᵀ *ᵥ fun k ↦ if k = x ∨ k = y then (1 : ℤ) else 0) j = 0 ∨
        (ah6IntMatᵀ *ᵥ fun k ↦ if k = x ∨ k = y then (1 : ℤ) else 0) j = 2 := by decide
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hdec a b h

private lemma ah6_deg1_cases :
    ∀ v : Fin 6, ah6Graph.degree v = 1 → v = 0 ∨ v = 2 ∨ v = 4 := by decide

private lemma ah6_deg1_adj_1 :
    ∀ v : Fin 6, ah6Graph.Adj 1 v → ah6Graph.degree v = 1 → v = 2 := by decide

private lemma ah6_deg1_adj_3 :
    ∀ v : Fin 6, ah6Graph.Adj 3 v → ah6Graph.degree v = 1 → v = 4 := by decide

private lemma ah6_autQ_pair_eq (φ : ah6Graph.autQ qAH6) {a b : Fin 6}
    (h : (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 5)) :
    (φ.1 a = 0 ∧ φ.1 b = 1) ∨ (φ.1 a = 1 ∧ φ.1 b = 0) ∨
    (φ.1 a = 2 ∧ φ.1 b = 3) ∨ (φ.1 a = 3 ∧ φ.1 b = 2) ∨
    (φ.1 a = 4 ∧ φ.1 b = 5) ∨ (φ.1 a = 5 ∧ φ.1 b = 4) := by
  have hab : a ≠ b := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hmem := φ.2 (ah6_pair_mem_respecting a b h)
  rw [permVecAct_finsetVec, Finset.map_insert, Finset.map_singleton,
    finsetVec_mem_respectingVecs_halfInt qAH6_def qAH6Rat_entry] at hmem
  refine ah6_pair_respecting_cases (φ.1 a) (φ.1 b) (φ.1.injective.ne hab) fun j ↦ ?_
  convert hmem j using 2 <;> simp

private lemma ah6_autQ_eq_one_of_zero {φ : ah6Graph.autQ qAH6} (h0 : φ.1 0 = 0) : φ = 1 := by
  have h1 : φ.1 1 = 1 := by
    rcases ah6_autQ_pair_eq φ (Or.inl ⟨rfl, rfl⟩) with
      ⟨_, h⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      first | exact h | exact absurd (h0.symm.trans ha) (by decide)
  have h2 : φ.1 2 = 2 := by
    refine ah6_deg1_adj_1 (φ.1 2) ?_ ?_
    · rw [← h1]; exact φ.1.map_rel_iff.mpr (by decide)
    · rw [φ.1.degree_eq 2]; decide
  have h3 : φ.1 3 = 3 := by
    rcases ah6_autQ_pair_eq φ (Or.inr (Or.inl ⟨rfl, rfl⟩)) with
      ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, h⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      first | exact h | exact absurd (h2.symm.trans ha) (by decide)
  have h4 : φ.1 4 = 4 := by
    refine ah6_deg1_adj_3 (φ.1 4) ?_ ?_
    · rw [← h3]; exact φ.1.map_rel_iff.mpr (by decide)
    · rw [φ.1.degree_eq 4]; decide
  have h5 : φ.1 5 = 5 := by
    rcases ah6_autQ_pair_eq φ (Or.inr (Or.inr ⟨rfl, rfl⟩)) with
      ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, h⟩ | ⟨ha, _⟩ <;>
      first | exact h | exact absurd (h4.symm.trans ha) (by decide)
  exact Subtype.ext (RelIso.ext fun i ↦ by fin_cases i <;> assumption)

/-- `|Aut_{qAH6}(ah6Graph)| = 3`. -/
theorem card_autQ_ah6Graph : Nat.card (ah6Graph.autQ qAH6) = 3 := by
  have hchar : ∀ φ : ah6Graph.autQ qAH6,
      φ = 1 ∨ φ = ah6ShiftAutQ ∨ φ = ah6ShiftAutQ⁻¹ := fun φ ↦ by
    have hdeg : ah6Graph.degree (φ.1 0) = 1 := by rw [φ.1.degree_eq 0]; decide
    rcases ah6_deg1_cases (φ.1 0) hdeg with h0 | h2 | h4
    · exact Or.inl (ah6_autQ_eq_one_of_zero h0)
    · right; right
      exact eq_inv_of_mul_eq_one_right (ah6_autQ_eq_one_of_zero (by
        change ah6ShiftPerm (φ.1 0) = 0; rw [h2, ah6ShiftPerm_apply]; decide))
    · right; left
      exact (eq_inv_of_mul_eq_one_right (ah6_autQ_eq_one_of_zero (by
        change ah6ShiftPerm.symm (φ.1 0) = 0; rw [h4, ah6ShiftPerm_symm_apply]; decide))).trans
        (inv_inv ah6ShiftAutQ)
  have h1 : (1 : ah6Graph.autQ qAH6).1 0 = 0 := rfl
  have h4 : ah6ShiftAutQ.1 0 = 4 := by
    change ah6ShiftPerm 0 = 4; rw [ah6ShiftPerm_apply]; decide
  have h2 : (ah6ShiftAutQ⁻¹).1 0 = 2 := by
    change ah6ShiftPerm.symm 0 = 2; rw [ah6ShiftPerm_symm_apply]; decide
  let e : Fin 3 ≃ ah6Graph.autQ qAH6 :=
    { toFun := fun k ↦ match k with | 0 => 1 | 1 => ah6ShiftAutQ | 2 => ah6ShiftAutQ⁻¹
      invFun := fun φ ↦ if φ.1 0 = 0 then 0 else if φ.1 0 = 4 then 1 else 2
      left_inv := fun k ↦ by
        fin_cases k
        · change (if (1 : ah6Graph.autQ qAH6).1 0 = 0 then 0 else
            if (1 : ah6Graph.autQ qAH6).1 0 = 4 then 1 else 2) = (0 : Fin 3)
          rw [h1]; decide
        · change (if ah6ShiftAutQ.1 0 = 0 then 0 else
            if ah6ShiftAutQ.1 0 = 4 then 1 else 2) = (1 : Fin 3)
          rw [h4]; decide
        · change (if (ah6ShiftAutQ⁻¹).1 0 = 0 then 0 else
            if (ah6ShiftAutQ⁻¹).1 0 = 4 then 1 else 2) = (2 : Fin 3)
          rw [h2]; decide
      right_inv := fun φ ↦ by
        rcases hchar φ with rfl | rfl | rfl
        · dsimp only; rw [ite_eq_left h1]
        · dsimp only; rw [ite_eq_right (by rw [h4]; decide), ite_eq_left h4]
        · dsimp only; rw [ite_eq_right (by rw [h2]; decide), ite_eq_right (by rw [h2]; decide)] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `|Aut_{qAH6}(ah6Graphᶜ)| = 3`. -/
theorem card_autQ_ah6Graph_compl : Nat.card (ah6Graphᶜ.autQ qAH6) = 3 :=
  (card_autQ_compl qAH6 ah6Graph).trans card_autQ_ah6Graph

/-- Irreducible `qAH6`-switching graphs `{ah6Graph, ah6Graphᶜ}`. -/
def ah6IrredGraphs : Set (SimpleGraph (Fin 6)) := {ah6Graph, ah6Graphᶜ}

/-- Definitional unfolding lemma for `ah6IrredGraphs`. -/
theorem ah6IrredGraphs_def : ah6IrredGraphs = {ah6Graph, ah6Graphᶜ} := by rfl

@[simp, grind =]
theorem mem_ah6IrredGraphs_iff (Γ : SimpleGraph (Fin 6)) :
    Γ ∈ ah6IrredGraphs ↔ Γ = ah6Graph ∨ Γ = ah6Graphᶜ := by
  simp [ah6IrredGraphs_def]

/-- **Corollary 21 (3rd item)**: asymptotic count of unlabeled `n`-vertex graphs admitting a
cospectral mate via `AH_6`-switching. -/
theorem ah6_method_asymptotic :
    (fun n ↦ (qMethodMateCount qAH6 ah6IrredGraphs n : ℝ)) ~[atTop]
      fun n ↦ (2 / 3 : ℝ) * (16 : ℝ) ^ (n - 6) *
        (SimpleGraph.unlabeledGraphCount (n - 6) : ℝ) := by
  have hprod1 : ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G qAH6 ah6Graph :=
    (exists_mate_iff_isSwitchingDistinguishing qAH6_isQSwitchingMatrix
      ah6Graph_mem_switchingGraphs_qAH6).mpr (distinguishing_qAH6 ah6Graph).2
  have hprod2 : ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
      HasCospectralMateViaQGamma G qAH6 ah6Graphᶜ :=
    (exists_mate_iff_isSwitchingDistinguishing qAH6_isQSwitchingMatrix
      ah6Graph_compl_mem_switchingGraphs_qAH6).mpr (distinguishing_qAH6 ah6Graphᶜ).2
  have hasym := qMethodMateCount_pair_asymptotic_of_nonIso qAH6_isQSwitchingMatrix
    ah6Graph_mem_switchingGraphs_qAH6 ah6Graph_compl_mem_switchingGraphs_qAH6
    (distinguishing_qAH6 ah6Graph).1 (distinguishing_qAH6 ah6Graphᶜ).1
    hprod1 hprod2 isEmpty_iso_ah6Graph_compl
  rw [card_autQ_ah6Graph, card_autQ_ah6Graph_compl, card_respectingVecs_qAH6] at hasym
  rw [ah6IrredGraphs_def]
  norm_num at hasym ⊢
  exact hasym

private lemma choose_two_add_four (k : ℕ) : (k + 4).choose 2 = k.choose 2 + 4 * k + 6 := by
  have hstep : ∀ m : ℕ, (m + 1).choose 2 = m.choose 2 + m := fun m ↦ by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl, add_comm]
  linarith [hstep k, hstep (k + 1), hstep (k + 2), hstep (k + 3)]

/-- Sharp base asymptotic (remark at line 929): `16^{n-6} g_{n-6} ~ (1 / 64) n^4 g_{n-2}`. -/
theorem ah6_base_asymptotic_sharp :
    (fun n ↦ (16 : ℝ) ^ (n - 6) * (SimpleGraph.unlabeledGraphCount (n - 6) : ℝ)) ~[atTop]
      fun n ↦ (1 / 64 : ℝ) * (n : ℝ) ^ 4 * (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ) := by
  let ob : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k.choose 2 / (k.factorial : ℝ)
  have h6 := nonisomorphic_graphs_asymptotic.comp_tendsto (Filter.tendsto_sub_atTop_nat 6)
  have h2 := nonisomorphic_graphs_asymptotic.comp_tendsto (Filter.tendsto_sub_atTop_nat 2)
  have hfac : ∀ c : ℝ, Tendsto (fun n : ℕ ↦ 1 - c / (n : ℝ)) atTop (nhds 1) := fun c ↦ by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (nhds 0))
  have hratio : Tendsto
      (fun n : ℕ ↦ ((n - 2 : ℝ) * (n - 3) * (n - 4) * (n - 5)) / (n : ℝ) ^ 4)
      atTop (nhds 1) := by
    have hp := (((hfac 2).mul (hfac 3)).mul (hfac 4)).mul (hfac 5)
    norm_num at hp
    refine hp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hob_equiv : (fun n : ℕ ↦ (16 : ℝ) ^ (n - 6) * ob (n - 6)) ~[atTop]
      fun n ↦ (1 / 64 : ℝ) * (n : ℝ) ^ 4 * ob (n - 2) := by
    refine Asymptotics.isEquivalent_of_tendsto_one (hratio.congr' ?_)
    filter_upwards [eventually_ge_atTop 6] with n hn
    set k := n - 6
    have hn2 : n - 2 = k + 4 := by omega
    have hn6 : n - 6 = k := rfl
    have hkr : (k : ℝ) = (n : ℝ) - 6 := by rw [Nat.cast_sub hn]; norm_num
    have hfact_eq : ((k + 4).factorial : ℝ) =
        ((n - 2 : ℝ) * (n - 3) * (n - 4) * (n - 5)) * (k.factorial : ℝ) := by
      have hnat : (k + 4).factorial = (k + 4) * (k + 3) * (k + 2) * (k + 1) * k.factorial := by
        simp only [Nat.factorial_succ]; ring
      have hcast : ((k + 4).factorial : ℝ) =
          ((k + 4 : ℝ) * (k + 3) * (k + 2) * (k + 1)) * (k.factorial : ℝ) := by
        exact_mod_cast hnat
      rw [hcast, hkr]; ring
    have hpow_eq : (2 : ℝ) ^ (k + 4).choose 2 = 64 * (16 : ℝ) ^ k * (2 : ℝ) ^ k.choose 2 := by
      rw [choose_two_add_four k, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
      simp only [pow_add]
      norm_num; ring
    have hr : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hkf0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2c : (2 : ℝ) ^ k.choose 2 ≠ 0 := by positivity
    have h16 : (16 : ℝ) ^ k ≠ 0 := by positivity
    dsimp [ob]
    rw [hn2, hn6, hfact_eq, hpow_eq]
    field_simp [hn0, hkf0, h2c, h16]
  have hlhs := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (16 : ℝ) ^ (n - 6))).mul h6
  have hrhs := (Asymptotics.IsEquivalent.refl
    (u := fun n : ℕ ↦ (1 / 64 : ℝ) * (n : ℝ) ^ 4)).mul h2
  exact (hlhs.trans hob_equiv).trans hrhs.symm

/-- Sharp `n^4 * g_{n-2}` form of the `AH_6`-switching asymptotic:
`qMethodMateCount qAH6 ah6IrredGraphs n ~ (1 / 96) * n^4 * g_{n-2}`. -/
theorem ah6_method_asymptotic_n4 :
    (fun n ↦ (qMethodMateCount qAH6 ah6IrredGraphs n : ℝ)) ~[atTop]
      fun n ↦ (1 / 96 : ℝ) * (n : ℝ) ^ 4 * (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ) := by
  have h1 : (fun n : ℕ ↦ (2 / 3 : ℝ) * ((16 : ℝ) ^ (n - 6) *
      (SimpleGraph.unlabeledGraphCount (n - 6) : ℝ))) ~[atTop]
      fun n : ℕ ↦ (2 / 3 : ℝ) * ((1 / 64 : ℝ) * (n : ℝ) ^ 4 *
        (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ)) :=
    (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (2 / 3 : ℝ))).mul
      ah6_base_asymptotic_sharp
  have heq1 : (fun n : ℕ ↦ (2 / 3 : ℝ) * (16 : ℝ) ^ (n - 6) *
      (SimpleGraph.unlabeledGraphCount (n - 6) : ℝ)) =
      fun n : ℕ ↦ (2 / 3 : ℝ) * ((16 : ℝ) ^ (n - 6) *
        (SimpleGraph.unlabeledGraphCount (n - 6) : ℝ)) := funext fun n ↦ by ring
  have heq2 : (fun n : ℕ ↦ (2 / 3 : ℝ) * ((1 / 64 : ℝ) * (n : ℝ) ^ 4 *
      (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ))) =
      fun n : ℕ ↦ (1 / 96 : ℝ) * (n : ℝ) ^ 4 *
        (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ) := funext fun n ↦ by ring
  rw [← heq2]
  exact ah6_method_asymptotic.trans (by rwa [heq1])

/-! ### 3. Fano Switching (`lem:Fanoapplicationmainmethod` and Corollary 24) -/

private def fanoIntMat : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1,  1,  1,  0,  1,  0,  0; 0, -1,  1,  1,  0,  1,  0; 0,  0, -1,  1,  1,  0,  1;
      1,  0,  0, -1,  1,  1,  0; 0,  1,  0,  0, -1,  1,  1; 1,  0,  1,  0,  0, -1,  1;
      1,  1,  0,  1,  0,  0, -1]

private lemma qFanoRat_entry (i j : Fin 7) :
    qFanoRat i j = (1 / 2 : ℚ) * (fanoIntMat i j : ℚ) :=
  qFanoRat_entry_eq i j

private abbrev Bool7 := Bool × Bool × Bool × Bool × Bool × Bool × Bool

private def bool7ToFun (t : Bool7) : Fin 7 → Bool
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2.1
  | 4 => t.2.2.2.2.1
  | 5 => t.2.2.2.2.2.1
  | 6 => t.2.2.2.2.2.2

private def bool7Equiv : (Fin 7 → Bool) ≃ Bool7 where
  toFun b := (b 0, b 1, b 2, b 3, b 4, b 5, b 6)
  invFun := bool7ToFun
  left_inv b := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma fanoIntMat_bool7_card :
    (Finset.univ.filter fun t : Bool7 ↦
      ∀ j : Fin 7,
        (fanoIntMatᵀ *ᵥ fun k ↦ if bool7ToFun t k then (1 : ℤ) else 0) j = 0 ∨
        (fanoIntMatᵀ *ᵥ fun k ↦ if bool7ToFun t k then (1 : ℤ) else 0) j = 2).card = 16 := by
  decide

/-- Number of `qFano`-respecting binary vectors is `16`. -/
theorem card_respectingVecs_qFano : Nat.card qFano.respectingVecs = 16 := by
  rw [qFano_def, Matrix.card_respectingVecs_map_ratCast]
  let T : Finset Bool7 := Finset.univ.filter fun t : Bool7 ↦
    ∀ j : Fin 7,
      (fanoIntMatᵀ *ᵥ fun k ↦ if bool7ToFun t k then (1 : ℤ) else 0) j = 0 ∨
      (fanoIntMatᵀ *ᵥ fun k ↦ if bool7ToFun t k then (1 : ℤ) else 0) j = 2
  have himg : qFanoRat.ratRespectingBools.map bool7Equiv.toEmbedding = T := by
    ext t
    rw [Finset.mem_map_equiv, Matrix.mem_ratRespectingBools]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    change (∀ j : Fin 7,
        (qFanoRatᵀ *ᵥ fun k ↦ if bool7ToFun t k then (1 : ℚ) else 0) j = 0 ∨
        (qFanoRatᵀ *ᵥ fun k ↦ if bool7ToFun t k then (1 : ℚ) else 0) j = 1) ↔ _
    refine forall_congr' fun j ↦ ?_
    have hmul : (qFanoRatᵀ *ᵥ fun k ↦ if bool7ToFun t k then (1 : ℚ) else 0) j =
        (1 / 2 : ℚ) * ((fanoIntMatᵀ *ᵥ fun k ↦ if bool7ToFun t k then (1 : ℤ) else 0) j : ℚ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, qFanoRat_entry]
      push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by cases bool7ToFun t k <;> simp [mul_comm]
    rw [hmul]
    constructor
    · rintro (h0 | h1)
      · left; exact Int.cast_injective (α := ℚ) (by push_cast; linarith)
      · right; exact Int.cast_injective (α := ℚ) (by push_cast; linarith)
    · rintro (h0 | h2)
      · left; rw [h0]; norm_num
      · right; rw [h2]; norm_num
  rw [← Finset.card_map bool7Equiv.toEmbedding, himg]
  exact fanoIntMat_bool7_card

private noncomputable def fanoLineVec (i : Fin 7) : Fin 7 → ℝ :=
  finsetVec (fanoLine i)

private lemma fanoIntMat_mulVec_line :
    ∀ i j : Fin 7,
      (fanoIntMatᵀ *ᵥ fun k ↦ if k = i ∨ k = i + 1 ∨ k = i + 3 then (1 : ℤ) else 0) j =
        if (j = i + 2 ∨ j = i + 4 ∨ j = i + 5) then 2 else 0 := by decide

private lemma transpose_qFano_mulVec_fanoLineVec (i j : Fin 7) :
    (qFanoᵀ *ᵥ fanoLineVec i) j = if j ∈ fanoOval i then 1 else 0 := by
  dsimp only [fanoLineVec]
  rw [halfInt_transpose_mulVec_finset_apply qFano_def qFanoRat_entry]
  have heq : (fun k : Fin 7 ↦ if k ∈ fanoLine i then (1 : ℤ) else 0) =
      fun k : Fin 7 ↦ if k = i ∨ k = i + 1 ∨ k = i + 3 then (1 : ℤ) else 0 := by
    ext k; simp only [mem_fanoLine_iff]
  rw [heq, fanoIntMat_mulVec_line i j]
  simp only [mem_fanoOval_iff]
  split_ifs <;> norm_num

private lemma fanoLineVec_mem_respectingVecs (i : Fin 7) :
    fanoLineVec i ∈ qFano.respectingVecs := by
  rw [Matrix.mem_respectingVecs]
  refine ⟨fun k ↦ by dsimp [fanoLineVec, finsetVec]; split_ifs <;> simp, fun j ↦ ?_⟩
  rw [transpose_qFano_mulVec_fanoLineVec]
  split_ifs <;> simp

private lemma fanoLine_triple_inter_unique :
    ∀ k j : Fin 7,
      (j = k ∨ j = k + 1 ∨ j = k + 3) →
      (j = k + 4 ∨ j = k + 4 + 1 ∨ j = k + 4 + 3) →
      (j = k + 6 ∨ j = k + 6 + 1 ∨ j = k + 6 + 3) → j = k := by decide

private lemma fanoOval_triple_inter_empty :
    ∀ j : Fin 7,
      ¬ ((j = 0 + 2 ∨ j = 0 + 4 ∨ j = 0 + 5) ∧
         (j = 4 + 2 ∨ j = 4 + 4 ∨ j = 4 + 5) ∧
         (j = 6 + 2 ∨ j = 6 + 4 ∨ j = 6 + 5)) := by decide

/-- **Lemma 23 (`\label{lem:Fanoapplicationmainmethod}`, distinguishing part)**: every
`(qFano, Γ)`-switching method on `7` vertices is distinguishing. -/
theorem isDistinguishing_qFano (Γ : SimpleGraph (Fin 7)) :
    SimpleGraph.IsDistinguishing qFano Γ := by
  intro φ _ hfix
  ext k
  have hk_mem : ∀ i : Fin 7, k ∈ fanoLine i → φ.toEquiv⁻¹ k ∈ fanoLine i := fun i hi ↦ by
    have h1 := congrFun (hfix (fanoLineVec i) (fanoLineVec_mem_respectingVecs i)) k
    simp only [SimpleGraph.permVecAct_apply, fanoLineVec, finsetVec, hi, ↓reduceIte] at h1
    by_contra hnot
    simp only [hnot, ↓reduceIte] at h1
    norm_num at h1
  have h1 := hk_mem k (by simp)
  have h2 := hk_mem (k + 4) ((mem_fanoLine_iff _ _).mpr
    (Or.inr (Or.inr (by rw [add_assoc, show (4 + 3 : Fin 7) = 0 by decide, add_zero]))))
  have h3 := hk_mem (k + 6) ((mem_fanoLine_iff _ _).mpr
    (Or.inr (Or.inl (by rw [add_assoc, show (6 + 1 : Fin 7) = 0 by decide, add_zero]))))
  simp only [mem_fanoLine_iff] at h1 h2 h3
  have hinv : φ.toEquiv⁻¹ k = k := fanoLine_triple_inter_unique k (φ.toEquiv⁻¹ k) h1 h2 h3
  have hfw : φ.toEquiv (φ.toEquiv.symm k) = φ.toEquiv k := congrArg φ.toEquiv hinv
  rw [φ.toEquiv.apply_symm_apply] at hfw
  exact congrArg Fin.val hfw.symm

/-- **Lemma 23 (`\label{lem:Fanoapplicationmainmethod}`, switching-distinguishing part)**:
every `(qFano, Γ)`-switching method on `7` vertices is switching-distinguishing. -/
theorem isSwitchingDistinguishing_qFano (Γ : SimpleGraph (Fin 7)) [DecidableRel Γ.Adj] :
    SimpleGraph.IsSwitchingDistinguishing qFano Γ := by
  rintro ⟨φ, _, hvec⟩
  have hmem_oval : ∀ i : Fin 7, 0 ∈ fanoLine i → φ 0 ∈ fanoOval i := fun i hi ↦ by
    have h1 := hvec (fanoLineVec i) (fanoLineVec_mem_respectingVecs i) 0
    rw [transpose_qFano_mulVec_fanoLineVec] at h1
    simp only [fanoLineVec, finsetVec, hi, ↓reduceIte] at h1
    by_contra hnot
    simp only [hnot, ↓reduceIte] at h1
    norm_num at h1
  have h0 := hmem_oval 0 (by simp)
  have h4 := hmem_oval 4 (by simp)
  have h6 := hmem_oval 6 (by simp)
  simp only [mem_fanoOval_iff] at h0 h4 h6
  exact fanoOval_triple_inter_empty (φ 0) ⟨h0, h4, h6⟩

/-- Irreducible `qFano`-switching graphs `{fanoGraphA, fanoGraphAᶜ, fanoGraphB, fanoGraphBᶜ}`. -/
def fanoIrredGraphs : Set (SimpleGraph (Fin 7)) :=
  {fanoGraphA, fanoGraphAᶜ, fanoGraphB, fanoGraphBᶜ}

/-- Definitional unfolding lemma for `fanoIrredGraphs`. -/
theorem fanoIrredGraphs_def :
    fanoIrredGraphs = {fanoGraphA, fanoGraphAᶜ, fanoGraphB, fanoGraphBᶜ} := by rfl

@[simp, grind =]
theorem mem_fanoIrredGraphs_iff (Γ : SimpleGraph (Fin 7)) :
    Γ ∈ fanoIrredGraphs ↔
      Γ = fanoGraphA ∨ Γ = fanoGraphAᶜ ∨ Γ = fanoGraphB ∨ Γ = fanoGraphBᶜ := by
  simp [fanoIrredGraphs_def]

/-- `fanoGraphA` and `fanoGraphAᶜ` are non-isomorphic (`14 ≠ 28`). -/
theorem isEmpty_iso_fanoGraphA_compl : IsEmpty (fanoGraphA ≃g fanoGraphAᶜ) :=
  isEmpty_iso_of_adj_sum_ne (by decide)

/-- `fanoGraphA` and `fanoGraphB` are non-isomorphic (`14 ≠ 20`). -/
theorem isEmpty_iso_fanoGraphA_fanoGraphB : IsEmpty (fanoGraphA ≃g fanoGraphB) :=
  isEmpty_iso_of_adj_sum_ne (by decide)

/-- `fanoGraphA` and `fanoGraphBᶜ` are non-isomorphic (`14 ≠ 22`). -/
theorem isEmpty_iso_fanoGraphA_fanoGraphB_compl : IsEmpty (fanoGraphA ≃g fanoGraphBᶜ) :=
  isEmpty_iso_of_adj_sum_ne (by decide)

/-- `fanoGraphAᶜ` and `fanoGraphB` are non-isomorphic (`28 ≠ 20`). -/
theorem isEmpty_iso_fanoGraphA_compl_fanoGraphB : IsEmpty (fanoGraphAᶜ ≃g fanoGraphB) :=
  isEmpty_iso_of_adj_sum_ne (by decide)

/-- `fanoGraphAᶜ` and `fanoGraphBᶜ` are non-isomorphic (`28 ≠ 22`). -/
theorem isEmpty_iso_fanoGraphA_compl_fanoGraphB_compl : IsEmpty (fanoGraphAᶜ ≃g fanoGraphBᶜ) :=
  isEmpty_iso_of_adj_sum_ne (by decide)

/-- `fanoGraphB` and `fanoGraphBᶜ` are non-isomorphic (`20 ≠ 22`). -/
theorem isEmpty_iso_fanoGraphB_compl : IsEmpty (fanoGraphB ≃g fanoGraphBᶜ) :=
  isEmpty_iso_of_adj_sum_ne (by decide)

private lemma fanoGraphA_shift_adj (u v : Fin 7) :
    fanoGraphA.Adj (u + 1) (v + 1) ↔ fanoGraphA.Adj u v := by
  revert u v; decide

private def fanoShiftAut : fanoGraphA ≃g fanoGraphA where
  toEquiv := fanoShift
  map_rel_iff' := fun {u v} ↦ by
    simp only [fanoShift_apply]
    exact fanoGraphA_shift_adj u v

private lemma fanoIntMat_shift (i j : Fin 7) :
    fanoIntMat (i + 1) (j + 1) = fanoIntMat i j := by
  revert j; fin_cases i <;> decide

private lemma fanoShiftAut_mem_autQ : fanoShiftAut ∈ fanoGraphA.autQ qFano :=
  mem_autQ_halfInt_of_entry_eq qFano_def qFanoRat_entry fun i j ↦ by
    change fanoIntMat (fanoShift i) (fanoShift j) = fanoIntMat i j
    rw [fanoShift_apply, fanoShift_apply]
    exact fanoIntMat_shift i j

private def fanoShiftAutQ : fanoGraphA.autQ qFano := ⟨fanoShiftAut, fanoShiftAut_mem_autQ⟩

private lemma fanoShiftAutQ_pow_apply (n : ℕ) (x : Fin 7) :
    (fanoShiftAutQ ^ n).1 x = x + Fin.ofNat 7 n := by
  induction n with
  | zero => simp [Fin.ofNat]
  | succ k ih =>
    rw [pow_succ', Subgroup.coe_mul, RelIso.coe_mul, Function.comp_apply, ih]
    change fanoShift (x + Fin.ofNat 7 k) = _
    rw [fanoShift_apply, add_assoc]
    congr 1; apply Fin.ext; simp [Fin.val_add, Fin.ofNat]

private lemma fanoGraphA_adj_iff (u v : Fin 7) :
    fanoGraphA.Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
  revert u v; decide

private lemma fanoIntMat_neg_line0_col1 :
    (fanoIntMatᵀ *ᵥ fun k : Fin 7 ↦ if k = 0 ∨ k = 4 ∨ k = 6 then (1 : ℤ) else 0) 1 = 3 := by
  decide

private lemma fanoGraphA_step {ψ : fanoGraphA ≃g fanoGraphA} {u c d : Fin 7}
    (hprev : ψ u = c) (hcur : ψ (u + 1) = c + d) (hd : d = 1 ∨ d = -1) :
    ψ (u + 2) = c + d + d := by
  have hadj : fanoGraphA.Adj (ψ (u + 1)) (ψ (u + 2)) :=
    ψ.map_rel_iff.mpr ((fanoGraphA_adj_iff (u + 1) (u + 2)).mpr (Or.inl (by
      rw [add_assoc]; rfl)))
  have hne : u + 2 ≠ u := fun h ↦ by
    have h2 := congrArg (· - u) h
    rw [add_sub_cancel_left, sub_self] at h2
    exact absurd h2 (by decide)
  rcases (fanoGraphA_adj_iff _ _).mp hadj with h | h <;> rw [hcur] at h
  · rcases hd with rfl | rfl
    · exact h
    · exfalso; exact ψ.injective.ne hne (h.trans (by rw [hprev, neg_add_cancel_right]))
  · rcases hd with rfl | rfl
    · exfalso; exact ψ.injective.ne hne (h.trans (by rw [hprev, add_sub_cancel_right]))
    · rw [h, sub_eq_add_neg]

private lemma fanoGraphA_aut_dir {ψ : fanoGraphA ≃g fanoGraphA} {d : Fin 7}
    (hd : d = 1 ∨ d = -1) (h0 : ψ 0 = 0) (h1 : ψ 1 = d) (i : Fin 7) :
    ψ i = i * d := by
  have st : ∀ u : Fin 7, ψ u = u * d → ψ (u + 1) = (u + 1) * d →
      ψ (u + 2) = (u + 2) * d := fun u hu1 hu2 ↦ by
    have hs := fanoGraphA_step hu1 (by rw [hu2, add_mul, one_mul]) hd
    rw [hs, show (u + 2 : Fin 7) = u + 1 + 1 from (add_assoc u 1 1).symm, add_mul, add_mul,
      one_mul]
  have h2 : ψ 2 = 2 * d := st 0 (by simpa using h0) (by simpa using h1)
  have h3 : ψ 3 = 3 * d := st 1 (by simpa using h1) h2
  have h4 : ψ 4 = 4 * d := st 2 h2 h3
  have h5 : ψ 5 = 5 * d := st 3 h3 h4
  have h6 : ψ 6 = 6 * d := st 4 h4 h5
  fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6]

private lemma fanoGraphA_aut_zero_cases {ψ : fanoGraphA ≃g fanoGraphA} (h0 : ψ 0 = 0) :
    (∀ i : Fin 7, ψ i = i) ∨ (∀ i : Fin 7, ψ i = -i) := by
  have hadj := ψ.map_rel_iff.mpr ((fanoGraphA_adj_iff 0 1).mpr (Or.inl rfl))
  rcases (fanoGraphA_adj_iff (ψ 0) (ψ 1)).mp hadj with h | h <;> rw [h0] at h
  · exact Or.inl fun i ↦ by simpa using fanoGraphA_aut_dir (Or.inl rfl) h0 (by simpa using h) i
  · exact Or.inr fun i ↦ by
      simpa using fanoGraphA_aut_dir (Or.inr rfl) h0 (by simpa [sub_eq_add_neg] using h) i

private lemma fanoGraphA_autQ_eq_one_of_zero {ψ : fanoGraphA.autQ qFano} (h0 : ψ.1 0 = 0) :
    ψ = 1 := by
  rcases fanoGraphA_aut_zero_cases h0 with hid | hneg
  · ext i; exact congrArg Fin.val (hid i)
  · exfalso
    have hmem := ψ.2 (fanoLineVec_mem_respectingVecs 0)
    have hsym : ∀ k : Fin 7, ψ.1.toEquiv⁻¹ k = -k := fun k ↦ by
      apply ψ.1.injective
      change ψ.1.toEquiv (ψ.1.toEquiv.symm k) = ψ.1 (-k)
      rw [ψ.1.toEquiv.apply_symm_apply, hneg (-k), neg_neg]
    have hiff : ∀ k : Fin 7, (-k = 0 ∨ -k = 0 + 1 ∨ -k = 0 + 3) ↔ (k = 0 ∨ k = 4 ∨ k = 6) :=
      fun k ↦ by fin_cases k <;> decide
    have hvec : SimpleGraph.permVecAct ψ.1.toEquiv (fanoLineVec 0) =
        finsetVec ({0, 4, 6} : Finset (Fin 7)) := by
      ext k
      simp only [SimpleGraph.permVecAct_apply, fanoLineVec, finsetVec, hsym k, mem_fanoLine_iff,
        Finset.mem_insert, Finset.mem_singleton, hiff k]
    rw [hvec, finsetVec_mem_respectingVecs_halfInt qFano_def qFanoRat_entry] at hmem
    have hj := hmem 1
    have hset : (fun k : Fin 7 ↦ if k ∈ ({0, 4, 6} : Finset (Fin 7)) then (1 : ℤ) else 0) =
        fun k : Fin 7 ↦ if k = 0 ∨ k = 4 ∨ k = 6 then (1 : ℤ) else 0 := by
      ext k; simp
    rw [hset, fanoIntMat_neg_line0_col1] at hj
    omega

/-- `|Aut_{qFano}(fanoGraphA)| = 7`. -/
theorem card_autQ_fanoGraphA : Nat.card (fanoGraphA.autQ qFano) = 7 := by
  have hchar : ∀ φ : fanoGraphA.autQ qFano, φ = fanoShiftAutQ ^ (φ.1 0).1 := fun φ ↦ by
    have h0 : ((fanoShiftAutQ ^ (φ.1 0).1)⁻¹ * φ).1 0 = 0 := by
      change (fanoShiftAutQ ^ (φ.1 0).1).1.symm (φ.1 0) = 0
      apply (fanoShiftAutQ ^ (φ.1 0).1).1.injective
      rw [(fanoShiftAutQ ^ (φ.1 0).1).1.apply_symm_apply, fanoShiftAutQ_pow_apply, zero_add]
      exact (Fin.ext (Nat.mod_eq_of_lt (φ.1 0).2)).symm
    have h1 := fanoGraphA_autQ_eq_one_of_zero h0
    exact (eq_inv_of_mul_eq_one_right h1).trans (inv_inv _)
  let e : Fin 7 ≃ fanoGraphA.autQ qFano :=
    { toFun := fun c ↦ fanoShiftAutQ ^ c.1
      invFun := fun φ ↦ φ.1 0
      left_inv := fun c ↦ by
        change (fanoShiftAutQ ^ c.1).1 0 = c
        rw [fanoShiftAutQ_pow_apply, zero_add]
        exact Fin.ext (Nat.mod_eq_of_lt c.2)
      right_inv := fun φ ↦ (hchar φ).symm }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `|Aut_{qFano}(fanoGraphAᶜ)| = 7`. -/
theorem card_autQ_fanoGraphA_compl : Nat.card (fanoGraphAᶜ.autQ qFano) = 7 :=
  (card_autQ_compl qFano fanoGraphA).trans card_autQ_fanoGraphA

private lemma fanoGraphB_deg4_eq : ∀ y : Fin 7, fanoGraphB.degree y = 4 → y = 5 := by decide

private lemma fanoGraphB_deg5_eq : ∀ y : Fin 7, fanoGraphB.degree y = 5 → y = 6 := by decide

private lemma fanoGraphB_rigid_step :
    ∀ x y : Fin 7, fanoGraphB.degree x = fanoGraphB.degree y →
      (fanoGraphB.Adj x 6 ↔ fanoGraphB.Adj y 6) →
      (fanoGraphB.Adj x 5 ↔ fanoGraphB.Adj y 5) → x = y := by decide

/-- `|Aut_{qFano}(fanoGraphB)| = 1`. -/
theorem card_autQ_fanoGraphB : Nat.card (fanoGraphB.autQ qFano) = 1 := by
  have hsub : ∀ φ : fanoGraphB.autQ qFano, φ = 1 := fun φ ↦ by
    have h5 : φ.1 5 = 5 := fanoGraphB_deg4_eq (φ.1 5) (by rw [φ.1.degree_eq 5]; decide)
    have h6 : φ.1 6 = 6 := fanoGraphB_deg5_eq (φ.1 6) (by rw [φ.1.degree_eq 6]; decide)
    ext x
    have hx := fanoGraphB_rigid_step (φ.1 x) x (φ.1.degree_eq x)
      (by simpa [h6] using φ.1.map_rel_iff (a := x) (b := 6))
      (by simpa [h5] using φ.1.map_rel_iff (a := x) (b := 5))
    exact congrArg Fin.val hx
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ (hsub a).trans (hsub b).symm⟩, ⟨1⟩⟩

/-- `|Aut_{qFano}(fanoGraphBᶜ)| = 1`. -/
theorem card_autQ_fanoGraphB_compl : Nat.card (fanoGraphBᶜ.autQ qFano) = 1 :=
  (card_autQ_compl qFano fanoGraphB).trans card_autQ_fanoGraphB

/-- **Corollary 24**: asymptotic count of unlabeled `n`-vertex graphs admitting a cospectral mate
via Fano switching (`(16 / 7) * 16^(n - 7) * g_{n - 7}`). -/
theorem fano_method_asymptotic :
    (fun n ↦ (qMethodMateCount qFano fanoIrredGraphs n : ℝ)) ~[atTop]
      fun n ↦ (16 / 7 : ℝ) * (16 : ℝ) ^ (n - 7) *
        (SimpleGraph.unlabeledGraphCount (n - 7) : ℝ) := by
  let L : List (SimpleGraph (Fin 7)) := [fanoGraphA, fanoGraphAᶜ, fanoGraphB, fanoGraphBᶜ]
  have hset : {Γ | Γ ∈ L} = fanoIrredGraphs := by
    ext Γ; simp [L, fanoIrredGraphs_def]
  have hmem : ∀ Γ ∈ L, Γ ∈ switchingGraphs qFano := by
    intro Γ hΓ
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hΓ
    rcases hΓ with rfl | rfl | rfl | rfl
    · exact fanoGraphA_mem_switchingGraphs_qFano
    · exact fanoGraphA_compl_mem_switchingGraphs_qFano
    · exact fanoGraphB_mem_switchingGraphs_qFano
    · exact fanoGraphB_compl_mem_switchingGraphs_qFano
  have hdist : ∀ Γ ∈ L, SimpleGraph.IsDistinguishing qFano Γ := fun Γ _ ↦ isDistinguishing_qFano Γ
  have hprod : ∀ Γ ∈ L, ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
      HasCospectralMateViaQGamma G qFano Γ := fun Γ hΓ ↦ by
    classical
    exact (exists_mate_iff_isSwitchingDistinguishing qFano_isQSwitchingMatrix
      (hmem Γ hΓ)).mpr (isSwitchingDistinguishing_qFano Γ)
  have hpair : L.Pairwise (fun Γ₁ Γ₂ ↦ ¬ AreStabQEquivalent qFano Γ₁ Γ₂) := by
    dsimp [L]
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩⟩
    · intro Γ hΓ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hΓ
      rcases hΓ with rfl | rfl | rfl
      · exact AreStabQEquivalent.not_of_isEmpty_iso qFano isEmpty_iso_fanoGraphA_compl
      · exact AreStabQEquivalent.not_of_isEmpty_iso qFano isEmpty_iso_fanoGraphA_fanoGraphB
      · exact AreStabQEquivalent.not_of_isEmpty_iso qFano isEmpty_iso_fanoGraphA_fanoGraphB_compl
    · intro Γ hΓ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hΓ
      rcases hΓ with rfl | rfl
      · exact AreStabQEquivalent.not_of_isEmpty_iso qFano isEmpty_iso_fanoGraphA_compl_fanoGraphB
      · exact AreStabQEquivalent.not_of_isEmpty_iso qFano
          isEmpty_iso_fanoGraphA_compl_fanoGraphB_compl
    · intro Γ hΓ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hΓ
      rcases hΓ with rfl
      exact AreStabQEquivalent.not_of_isEmpty_iso qFano isEmpty_iso_fanoGraphB_compl
  have hasym := qMethodMateCount_asymptotic_of_pairwise_not_stabQEquiv
    qFano_isQSwitchingMatrix L hmem hdist hprod hpair
  have hsum : (L.map fun Γ ↦ (1 : ℝ) / (Nat.card (Γ.autQ qFano) : ℝ)).sum = 16 / 7 := by
    simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [card_autQ_fanoGraphA, card_autQ_fanoGraphA_compl,
      card_autQ_fanoGraphB, card_autQ_fanoGraphB_compl]
    norm_num
  rw [hset, hsum, card_respectingVecs_qFano] at hasym
  exact hasym

end Papers.arxiv_2503_08627
