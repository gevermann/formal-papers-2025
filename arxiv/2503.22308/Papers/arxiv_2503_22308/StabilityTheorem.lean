module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Persistent homology of
   Morse decomposition in Markov chains based on combinatorial multivector fields",
   arXiv:2503.22308 (v1), https://arxiv.org/abs/2503.22308v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2503_22308.MorsePersistence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Stability of Morse Set Persistence Diagrams for Markov Chains

Formalizes Section 1.2 (`Theorem 1`) and Section 4.2.3 (`Lemma 1`, `Theorem 4`, and the stepwise
single-entry perturbation proof) of Donald Woukeng, *Persistent homology of Morse decomposition in
Markov chains based on combinatorial multivector fields* (`arXiv:2503.22308v1`), under standard
Lean axioms.

Because zero-to-positive off-diagonal entry creation can add new 1-cells and essential features,
and off-diagonal threshold order-reversals or tie collisions can jump persistence coordinates or
alter topological indices across bifurcations, the unconditional claims in `arXiv:2503.22308v1`
require support preservation (`P i j ≠ 0 ↔ P' i j ≠ 0` for `i ≠ j`) together with off-diagonal
threshold order preservation (automatically ensured for generic matrices when
`‖P - P'‖ < minOffDiagThresholdGap P / 2`). We formalize both the sharp repaired local and global
stability theorems via the paper's exact stepwise decomposition and triangle inequality, the
improved `C = 1` generic bound, and non-vacuity joint-satisfiability witnesses on `Fin 3`.

## Main declarations
- `Papers.arxiv_2503_22308.matrix_entry_abs_le_norm`,
  `Papers.arxiv_2503_22308.matrix_entry_abs_lt_norm`,
  `Papers.arxiv_2503_22308.matrix_norm_le_iff`, `Papers.arxiv_2503_22308.matrix_norm_lt_iff`.
- `Papers.arxiv_2503_22308.minOffDiagThresholdGap`,
  `Papers.arxiv_2503_22308.minOffDiagThresholdGap_pos`,
  `Papers.arxiv_2503_22308.HasDistinctPosOffDiag`,
  `Papers.arxiv_2503_22308.thresholdOrderPreserved_of_norm_lt_half_gap`.
- `Papers.arxiv_2503_22308.morsePersistenceDiagram_eq_of_offDiag_eq`,
  `Papers.arxiv_2503_22308.local_stability_diag_entry`,
  `Papers.arxiv_2503_22308.local_stability_single_entry`,
  `Papers.arxiv_2503_22308.local_stability_single_entry_of_lt_gap`.
- `Papers.arxiv_2503_22308.stepMatrix`, `Papers.arxiv_2503_22308.diffCoords`,
  `Papers.arxiv_2503_22308.stepMatrix_zero`, `Papers.arxiv_2503_22308.stepMatrix_length`,
  `Papers.arxiv_2503_22308.stepMatrix_diff_at_most_one`,
  `Papers.arxiv_2503_22308.stepMatrix_norm_le`,
  `Papers.arxiv_2503_22308.stepMatrix_orderPreserving`.
- `Papers.arxiv_2503_22308.stability_of_stepwise_decomposition`,
  `Papers.arxiv_2503_22308.stability_of_stepwise_decomposition_of_distinct`,
  `Papers.arxiv_2503_22308.stability_of_generic_perturbation`,
  `Papers.arxiv_2503_22308.stability_of_generic_perturbation_of_distinct`.
- `Papers.arxiv_2503_22308.prelimPerturbedMatrix`,
  `Papers.arxiv_2503_22308.stability_witness_prelim`,
  `Papers.arxiv_2503_22308.genericMarkovMatrix`,
  `Papers.arxiv_2503_22308.genericPerturbedMatrix`,
  `Papers.arxiv_2503_22308.stability_witness_generic`.

## Source correspondence
- Section 1.2 (`main.tex:224–240`): `Theorem 1` (global stability overview).
- Section 4.2.3 (`main.tex:750–857`): `Theorem 4`, `Lemma 1`, and the stepwise perturbation
  decomposition proof (`Step 1` and `Step 2`).
- Section 5 (`main.tex:875`): diagonal-entry invariance remark.

## Formalization Notes
Repairs `Lemma 1`, `Theorem 1`, and `Theorem 4` by adding off-diagonal support preservation and
threshold order preservation (or `‖P - P'‖ < minOffDiagThresholdGap P / 2` with non-split ties /
distinct positive off-diagonal entries); see `README.md#formalization-notes`,
`Papers/arxiv_2503_22308/StabilityCounterexamples.lean`, and
`Papers/arxiv_2503_22308/ThresholdCounterexamples.lean`.
-/

public section
namespace Papers.arxiv_2503_22308
open scoped Matrix.Norms.Elementwise

/-! ### Entrywise supremum norm bridge and row-stochastic support helpers -/

section EntrywiseSupNormBridge
variable {S : Type*} [Fintype S]

/-- Entrywise bound `|A i j| ≤ δ` from the entrywise sup-norm bound `‖A‖ ≤ δ`. -/
theorem matrix_entry_abs_le_norm {A : Matrix S S ℝ} {δ : ℝ} (h : ‖A‖ ≤ δ) (i j : S) :
    |A i j| ≤ δ := (Real.norm_eq_abs (A i j) ▸ Matrix.norm_apply_le_norm A).trans h

/-- Strict entrywise bound `|A i j| < δ` from `‖A‖ < δ`. -/
theorem matrix_entry_abs_lt_norm {A : Matrix S S ℝ} {δ : ℝ} (h : ‖A‖ < δ) (i j : S) :
    |A i j| < δ := (Real.norm_eq_abs (A i j) ▸ Matrix.norm_apply_le_norm A).trans_lt h

/-- Characterization of `‖A‖ ≤ δ` (`0 ≤ δ`) as `∀ i j, |A i j| ≤ δ`. -/
theorem matrix_norm_le_iff {A : Matrix S S ℝ} {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖A‖ ≤ δ ↔ ∀ i j : S, |A i j| ≤ δ := by
  simpa [Real.norm_eq_abs] using Matrix.norm_le_iff (A := A) hδ

/-- Characterization of `‖A‖ < δ` (`0 < δ`) as `∀ i j, |A i j| < δ`. -/
theorem matrix_norm_lt_iff {A : Matrix S S ℝ} {δ : ℝ} (hδ : 0 < δ) :
    ‖A‖ < δ ↔ ∀ i j : S, |A i j| < δ := by
  simpa [Real.norm_eq_abs] using Matrix.norm_lt_iff (A := A) hδ

/-- For a row-stochastic matrix, positivity of an entry is equivalent to non-vanishing. -/
theorem pos_iff_ne_zero_of_mem_rowStochastic [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {i j : S} : 0 < P i j ↔ P i j ≠ 0 :=
  ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne ((Matrix.mem_rowStochastic_iff_sum.mp hP).1 i j) hne.symm⟩

/-- Matching nonzero off-diagonal support between row-stochastic matrices yields matching
positive off-diagonal support. -/
theorem mem_rowStochastic_offDiag_pos_iff [DecidableEq S] {P P' : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hP' : P' ∈ Matrix.rowStochastic ℝ S)
    (hsupp : ∀ i j : S, i ≠ j → (P i j ≠ 0 ↔ P' i j ≠ 0)) :
    ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j) := fun i j hne ↦
  (pos_iff_ne_zero_of_mem_rowStochastic hP).trans
    ((hsupp i j hne).trans (pos_iff_ne_zero_of_mem_rowStochastic hP').symm)

end EntrywiseSupNormBridge

/-! ### Minimum threshold gap and off-diagonal order preservation -/

section ThresholdGapAndOrderPreservation
variable {S : Type*} [Fintype S]

/-- Strictly positive differences between elements of `{0} ∪ posOffDiagFinset P`. -/
noncomputable def offDiagThresholdGaps (P : Matrix S S ℝ) : Finset ℝ := by
  classical
  let T := insert (0 : ℝ) (posOffDiagFinset P)
  exact ((T ×ˢ T).filter fun p : ℝ × ℝ ↦ p.1 < p.2).image fun p ↦ p.2 - p.1

theorem offDiagThresholdGaps_def (P : Matrix S S ℝ) :
    offDiagThresholdGaps P = by
      classical
      let T := insert (0 : ℝ) (posOffDiagFinset P)
      exact ((T ×ˢ T).filter fun p : ℝ × ℝ ↦ p.1 < p.2).image fun p ↦ p.2 - p.1 := by rfl

@[simp, grind =] theorem mem_offDiagThresholdGaps_iff {P : Matrix S S ℝ} {d : ℝ} :
    d ∈ offDiagThresholdGaps P ↔
      ∃ a ∈ insert (0 : ℝ) (posOffDiagFinset P),
        ∃ b ∈ insert (0 : ℝ) (posOffDiagFinset P), a < b ∧ b - a = d := by
  classical
  simp only [offDiagThresholdGaps_def, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  exact ⟨fun ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, heq⟩ ↦ ⟨a, ha, b, hb, hlt, heq⟩,
    fun ⟨a, ha, b, hb, hlt, heq⟩ ↦ ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, heq⟩⟩

/-- Minimum separation among `0` and distinct positive off-diagonal entries of `P` (or `1` when
no positive off-diagonal entries exist). -/
noncomputable def minOffDiagThresholdGap (P : Matrix S S ℝ) : ℝ := by
  classical
  exact if h : (offDiagThresholdGaps P).Nonempty then (offDiagThresholdGaps P).min' h else 1

theorem minOffDiagThresholdGap_def (P : Matrix S S ℝ) :
    minOffDiagThresholdGap P = by
      classical
      exact if h : (offDiagThresholdGaps P).Nonempty then
        (offDiagThresholdGaps P).min' h else 1 := by rfl

/-- The minimum off-diagonal threshold gap is always strictly positive. -/
theorem minOffDiagThresholdGap_pos (P : Matrix S S ℝ) : 0 < minOffDiagThresholdGap P := by
  classical
  rw [minOffDiagThresholdGap_def]; split_ifs with h
  · obtain ⟨_, _, _, _, hlt, heq⟩ := mem_offDiagThresholdGaps_iff.mp (Finset.min'_mem _ h)
    linarith
  · exact zero_lt_one

/-- Every positive off-diagonal entry of `P` is at least `minOffDiagThresholdGap P`. -/
theorem minOffDiagThresholdGap_le_pos {P : Matrix S S ℝ} {i j : S} (hne : i ≠ j)
    (hp : 0 < P i j) : minOffDiagThresholdGap P ≤ P i j := by
  classical
  have hmem : P i j ∈ offDiagThresholdGaps P := mem_offDiagThresholdGaps_iff.mpr
    ⟨0, Finset.mem_insert_self _ _, P i j,
      Finset.mem_insert_of_mem (mem_posOffDiagFinset_iff.mpr ⟨i, j, hne, hp, rfl⟩), hp, sub_zero _⟩
  rw [minOffDiagThresholdGap_def]; split_ifs with h
  · exact Finset.min'_le _ _ hmem
  · exact (h ⟨_, hmem⟩).elim

/-- Strictly ordered positive off-diagonal entries are separated by `minOffDiagThresholdGap P`. -/
theorem minOffDiagThresholdGap_le_sub {P : Matrix S S ℝ} {i j k l : S} (hij : i ≠ j)
    (hkl : k ≠ l) (hpij : 0 < P i j) (hpkl : 0 < P k l) (hlt : P i j < P k l) :
    minOffDiagThresholdGap P ≤ P k l - P i j := by
  classical
  have hmem : P k l - P i j ∈ offDiagThresholdGaps P := mem_offDiagThresholdGaps_iff.mpr
    ⟨P i j, Finset.mem_insert_of_mem (mem_posOffDiagFinset_iff.mpr ⟨i, j, hij, hpij, rfl⟩),
      P k l, Finset.mem_insert_of_mem (mem_posOffDiagFinset_iff.mpr ⟨k, l, hkl, hpkl, rfl⟩),
      hlt, rfl⟩
  rw [minOffDiagThresholdGap_def]; split_ifs with h
  · exact Finset.min'_le _ _ hmem
  · exact (h ⟨_, hmem⟩).elim

/-- Distinct positive off-diagonal entries satisfy `minOffDiagThresholdGap P ≤ |P i j - P k l|`. -/
theorem minOffDiagThresholdGap_le_abs_sub {P : Matrix S S ℝ} {i j k l : S} (hij : i ≠ j)
    (hkl : k ≠ l) (hpij : 0 < P i j) (hpkl : 0 < P k l) (hne : P i j ≠ P k l) :
    minOffDiagThresholdGap P ≤ |P i j - P k l| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    exact minOffDiagThresholdGap_le_sub hij hkl hpij hpkl hlt
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact minOffDiagThresholdGap_le_sub hkl hij hpkl hpij hgt

/-- Lower-bound criterion for `minOffDiagThresholdGap P`. -/
theorem le_minOffDiagThresholdGap_of_forall {P : Matrix S S ℝ} {c : ℝ} (hc : c ≤ 1)
    (h0 : ∀ i j : S, i ≠ j → 0 < P i j → c ≤ P i j)
    (hsub : ∀ i j k l : S, i ≠ j → k ≠ l → 0 < P i j → 0 < P k l →
      P i j < P k l → c ≤ P k l - P i j) :
    c ≤ minOffDiagThresholdGap P := by
  classical
  rw [minOffDiagThresholdGap_def]; split_ifs with h
  · refine Finset.le_min' _ _ _ fun d hd ↦ ?_
    obtain ⟨a, ha, b, hb, hlt, rfl⟩ := mem_offDiagThresholdGaps_iff.mp hd
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (lt_irrefl _ hlt).elim
    · obtain ⟨k, l, hkl, hpkl, rfl⟩ := mem_posOffDiagFinset_iff.mp hb'
      simpa using h0 k l hkl hpkl
    · obtain ⟨i, j, _, hpij, rfl⟩ := mem_posOffDiagFinset_iff.mp ha'; linarith
    · obtain ⟨i, j, hij, hpij, rfl⟩ := mem_posOffDiagFinset_iff.mp ha'
      obtain ⟨k, l, hkl, hpkl, rfl⟩ := mem_posOffDiagFinset_iff.mp hb'
      exact hsub i j k l hij hkl hpij hpkl hlt
  · exact hc

/-- When `P` has no positive off-diagonal entries, `minOffDiagThresholdGap P = 1`. -/
theorem minOffDiagThresholdGap_eq_one_of_no_pos {P : Matrix S S ℝ}
    (hno : ∀ i j : S, i ≠ j → P i j ≤ 0) : minOffDiagThresholdGap P = 1 := by
  classical
  have h0 : posOffDiagFinset P = ∅ := Finset.eq_empty_of_forall_notMem fun r hr ↦ by
    obtain ⟨i, j, hne, hp, rfl⟩ := mem_posOffDiagFinset_iff.mp hr
    exact not_lt_of_ge (hno i j hne) hp
  have hem : offDiagThresholdGaps P = ∅ := Finset.eq_empty_of_forall_notMem fun d hd ↦ by
    obtain ⟨a, ha, b, hb, hlt, _⟩ := mem_offDiagThresholdGaps_iff.mp hd
    simp only [h0, Finset.mem_insert, Finset.notMem_empty, or_false] at ha hb; linarith
  rw [minOffDiagThresholdGap_def, hem]; simp

/-- Genericity predicate: all positive off-diagonal entries of `P` are pairwise distinct. -/
def HasDistinctPosOffDiag {S : Type*} (P : Matrix S S ℝ) : Prop :=
  ∀ i j k l : S, i ≠ j → k ≠ l → 0 < P i j → P i j = P k l → i = k ∧ j = l

theorem hasDistinctPosOffDiag_def {S : Type*} (P : Matrix S S ℝ) :
    HasDistinctPosOffDiag P =
      (∀ i j k l : S, i ≠ j → k ≠ l → 0 < P i j → P i j = P k l → i = k ∧ j = l) := by rfl

@[simp, grind =] theorem hasDistinctPosOffDiag_iff {S : Type*} {P : Matrix S S ℝ} :
    HasDistinctPosOffDiag P ↔
      ∀ i j k l : S, i ≠ j → k ≠ l → 0 < P i j → P i j = P k l → i = k ∧ j = l := Iff.rfl

/-- Under `‖P - P'‖ < minOffDiagThresholdGap P / 2`, positive off-diagonal entries of `P` remain
positive in `P'`. -/
theorem pos_of_norm_lt_half_gap {P P' : Matrix S S ℝ}
    (hgap : ‖P - P'‖ < minOffDiagThresholdGap P / 2) {i j : S} (hij : i ≠ j)
    (hp : 0 < P i j) : 0 < P' i j := by
  have hg := minOffDiagThresholdGap_le_pos hij hp
  have habs : |P i j - P' i j| < minOffDiagThresholdGap P / 2 := by
    simpa using matrix_entry_abs_lt_norm hgap i j
  linarith [(abs_lt.mp habs).2, minOffDiagThresholdGap_pos P]

/-- Under `‖P - P'‖ < minOffDiagThresholdGap P / 2`, strict off-diagonal inequalities are
preserved in `P'`. -/
theorem thresholdStrictOrderPreserved_of_norm_lt_half_gap {P P' : Matrix S S ℝ}
    (hgap : ‖P - P'‖ < minOffDiagThresholdGap P / 2) :
    ∀ i j k l : S, i ≠ j → k ≠ l → 0 < P i j → 0 < P k l → P i j < P k l → P' i j < P' k l := by
  intro i j k l hij hkl hpij hpkl hlt
  have hsub := minOffDiagThresholdGap_le_sub hij hkl hpij hpkl hlt
  have h1 : |P i j - P' i j| < minOffDiagThresholdGap P / 2 := by
    simpa using matrix_entry_abs_lt_norm hgap i j
  have h2 : |P k l - P' k l| < minOffDiagThresholdGap P / 2 := by
    simpa using matrix_entry_abs_lt_norm hgap k l
  linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2]

/-- Under `‖P - P'‖ < minOffDiagThresholdGap P / 2` and tie preservation, weak order on positive
off-diagonal entries is preserved between `P` and `P'`. -/
theorem thresholdOrderPreserved_of_norm_lt_half_gap {P P' : Matrix S S ℝ}
    (hgap : ‖P - P'‖ < minOffDiagThresholdGap P / 2)
    (htie : ∀ i j k l : S, i ≠ j → k ≠ l → 0 < P i j → P i j = P k l → P' i j = P' k l) :
    ∀ i j k l : S, i ≠ j → k ≠ l → 0 < P i j → 0 < P k l →
      (P i j ≤ P k l ↔ P' i j ≤ P' k l) := by
  intro i j k l hij hkl hpij hpkl
  have hstrict := thresholdStrictOrderPreserved_of_norm_lt_half_gap hgap
  refine ⟨fun hle ↦ (eq_or_lt_of_le hle).elim (fun heq ↦ (htie i j k l hij hkl hpij heq).le)
    fun hlt ↦ (hstrict i j k l hij hkl hpij hpkl hlt).le, fun hle' ↦ ?_⟩
  by_contra hnot
  exact not_lt_of_ge hle' (hstrict k l i j hkl hij hpkl hpij (lt_of_not_ge hnot))

/-- Under `HasDistinctPosOffDiag P`, `‖P - P'‖ < minOffDiagThresholdGap P / 2` automatically
preserves weak off-diagonal threshold order. -/
theorem thresholdOrderPreserved_of_distinct_of_norm_lt_half_gap {P P' : Matrix S S ℝ}
    (hdist : HasDistinctPosOffDiag P) (hgap : ‖P - P'‖ < minOffDiagThresholdGap P / 2) :
    ∀ i j k l : S, i ≠ j → k ≠ l → 0 < P i j → 0 < P k l →
      (P i j ≤ P k l ↔ P' i j ≤ P' k l) :=
  thresholdOrderPreserved_of_norm_lt_half_gap hgap fun i j k l hij hkl hpij heq ↦ by
    obtain ⟨rfl, rfl⟩ := hdist i j k l hij hkl hpij heq; rfl

end ThresholdGapAndOrderPreservation

/-! ### Diagonal-entry invariance and repaired Lemma 1 (local single-entry stability) -/

section LocalStabilitySingleEntry
variable {S : Type*} [Fintype S] [LinearOrder S]

private lemma finset_min'_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) (heq : s₁ = s₂) : s₁.min' h₁ = s₂.min' h₂ := by
  subst heq; rfl

private lemma morsePersistenceAux_eq_of_offDiag_eq {P P' : Matrix S S ℝ}
    (hoff : ∀ i j : S, i ≠ j → P i j = P' i j) (γs : List ℝ) (γ_prev : ℝ)
    (b : Set (MarkovCell P) → ℝ) (b' : Set (MarkovCell P') → ℝ)
    (hb : ∀ M ∈ morseSets P γ_prev,
      b' (markovCellCongr (fun i j hne ↦ by rw [hoff i j hne]) '' M) = b M) :
    morsePersistenceAux P' b' γ_prev γs = morsePersistenceAux P b γ_prev γs := by
  classical
  let hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j) := fun i j hne ↦ by rw [hoff i j hne]
  let f := markovCellCongr hsupp
  have hinj_img : Function.Injective fun M : Set (MarkovCell P) ↦ f '' M :=
    fun _ _ h ↦ Set.image_injective.mpr f.injective h
  have himg : ∀ γ, (fun M ↦ f '' M) '' morseSets P γ = morseSets P' γ := fun γ ↦
    markovCellCongr_image_morseSets hsupp fun i j hne ↦ by rw [hoff i j hne]
  induction γs generalizing γ_prev b b' with
  | nil =>
    simp only [morsePersistenceAux_nil, morseImmortalPoints_def]
    have hsf : morseSetsFinset P' γ_prev = (morseSetsFinset P γ_prev).image (fun M ↦ f '' M) := by
      ext M'; simp [f, ← himg γ_prev]
    rw [hsf, Finset.image_val_of_injOn hinj_img.injOn, Multiset.map_map]
    refine Multiset.map_congr rfl fun M hM ↦ ?_; dsimp only [Function.comp_apply]
    rw [hb M (mem_morseSetsFinset.mp hM), morseTopologicalIndex_image_markovCellCongr]
  | cons γ rest ih =>
    have hfilt_img : ∀ (M' : Set (MarkovCell P)) (p : ℕ × ℕ → Prop),
        (morsePredecessors P' γ_prev (f '' M')).filter
          (fun N ↦ p (morseTopologicalIndex P' N)) =
        ((morsePredecessors P γ_prev M').filter
          (fun M ↦ p (morseTopologicalIndex P M))).image (fun M ↦ f '' M) := fun M' p ↦ by
      ext N'; simp only [Finset.mem_filter, Finset.mem_image, mem_morsePredecessors_iff,
        ← himg γ_prev, Set.mem_image, f]
      exact ⟨by rintro ⟨⟨⟨M, hM, rfl⟩, hsub⟩, hp⟩
                simp only [morseTopologicalIndex_image_markovCellCongr] at hp
                exact ⟨M, ⟨⟨hM, fun x hx ↦ (markovCellCongr hsupp).injective.mem_set_image.mp
                  (hsub ⟨x, hx, rfl⟩)⟩, hp⟩, rfl⟩,
             by rintro ⟨M, ⟨⟨hM, hsub⟩, hp⟩, rfl⟩
                exact ⟨⟨⟨M, hM, rfl⟩, Set.image_mono hsub⟩, by simpa using hp⟩⟩
    have hsame_eq : ∀ M' : Set (MarkovCell P),
        (morsePredecessors P' γ_prev (f '' M')).filter
          (fun N ↦ morseTopologicalIndex P' N = morseTopologicalIndex P' (f '' M')) =
        ((morsePredecessors P γ_prev M').filter fun M ↦
          morseTopologicalIndex P M = morseTopologicalIndex P M').image (fun M ↦ f '' M) := by
      intro M'; ext N
      simpa [morseTopologicalIndex_image_markovCellCongr, f] using
        Finset.ext_iff.mp (hfilt_img M' (· = morseTopologicalIndex P M')) N
    have hnb : ∀ M' : Set (MarkovCell P),
        morseNextBirth P' b' γ_prev γ (f '' M') = morseNextBirth P b γ_prev γ M' := fun M' ↦ by
      rw [morseNextBirth_def, morseNextBirth_def]; dsimp only; rw [hsame_eq M']
      split_ifs with h1 h2 h2
      · refine finset_min'_congr _ _ (Finset.image_image.trans ?_)
        exact Finset.image_congr fun M hM ↦
          hb M (mem_morsePredecessors_iff.mp (Finset.mem_of_mem_filter M hM)).1
      · obtain ⟨_, hm⟩ := h1; obtain ⟨M, hM, _⟩ := Finset.mem_image.mp hm
        exact (h2 ⟨M, hM⟩).elim
      · exact (h1 (h2.image _)).elim
      · rfl
    have hcd : ∀ M' : Set (MarkovCell P),
        morseClusterDeaths P' b' γ_prev γ (f '' M') = morseClusterDeaths P b γ_prev γ M' := by
      intro M'
      have hdiff_img : (morsePredecessors P' γ_prev (f '' M')).filter
          (fun N ↦ morseTopologicalIndex P' N ≠ morseTopologicalIndex P' (f '' M')) =
          ((morsePredecessors P γ_prev M').filter fun M ↦
            morseTopologicalIndex P M ≠ morseTopologicalIndex P M').image (fun M ↦ f '' M) := by
        ext N; simpa [morseTopologicalIndex_image_markovCellCongr, f] using
          Finset.ext_iff.mp (hfilt_img M' (· ≠ morseTopologicalIndex P M')) N
      rw [morseClusterDeaths_def, morseClusterDeaths_def]
      dsimp only; rw [hsame_eq M', hdiff_img, hnb M', morseTopologicalIndex_image_markovCellCongr]
      congr 1
      · rw [Finset.image_val_of_injOn hinj_img.injOn, Multiset.map_map]
        refine Multiset.map_congr rfl fun M hM ↦ ?_; dsimp only [Function.comp_apply]
        rw [hb M (mem_morsePredecessors_iff.mp (Finset.mem_of_mem_filter M hM)).1,
          morseTopologicalIndex_image_markovCellCongr]
      · congr 2; rw [Finset.image_val_of_injOn hinj_img.injOn, Multiset.map_map]
        exact Multiset.map_congr rfl fun M hM ↦
          hb M (mem_morsePredecessors_iff.mp (Finset.mem_of_mem_filter M hM)).1
    have hsf_γ : morseSetsFinset P' γ = (morseSetsFinset P γ).image (fun M ↦ f '' M) := by
      ext M'; simp [f, ← himg γ]
    simp only [morsePersistenceAux_cons, morseStepDeaths_def]
    rw [hsf_γ, Finset.image_val_of_injOn hinj_img.injOn, Multiset.bind_map,
      Multiset.bind_congr fun M' _ ↦ hcd M', ih γ _ _ fun M' _ ↦ hnb M']

/-- Matrices with identical off-diagonal entries have identical Morse persistence diagrams. -/
theorem morsePersistenceDiagram_eq_of_offDiag_eq {P P' : Matrix S S ℝ}
    (hoff : ∀ i j : S, i ≠ j → P i j = P' i j) :
    morsePersistenceDiagram P' = morsePersistenceDiagram P := by
  have hfin : posOffDiagFinset P' = posOffDiagFinset P := by
    ext r; simp only [mem_posOffDiagFinset_iff]
    exact ⟨fun ⟨i, j, hne, hp, heq⟩ ↦ ⟨i, j, hne, hoff i j hne ▸ hp, hoff i j hne ▸ heq⟩,
      fun ⟨i, j, hne, hp, heq⟩ ↦ ⟨i, j, hne, hoff i j hne ▸ hp, hoff i j hne ▸ heq⟩⟩
  have hthr : posOffDiagThresholds P' = posOffDiagThresholds P := by
    rw [posOffDiagThresholds_def, posOffDiagThresholds_def, hfin]
  rw [morsePersistenceDiagram_def, morsePersistenceDiagram_def,
    morsePersistenceDiagramFromList_def, morsePersistenceDiagramFromList_def, hthr]
  exact morsePersistenceAux_eq_of_offDiag_eq hoff (posOffDiagThresholds P) 0
    (fun _ ↦ 0) (fun _ ↦ 0) fun _ _ ↦ rfl

/-- Diagonal-entry invariance (Section 5 remark): perturbing only a diagonal entry `i₀ = j₀`
leaves the Morse persistence diagram unchanged and yields bottleneck distance `0`. -/
theorem local_stability_diag_entry {P P' : Matrix S S ℝ} {i₀ j₀ : S} {ε : ℝ}
    (hε : 0 < ε) (hdiag : i₀ = j₀)
    (hdiff_other : ∀ i j : S, (i, j) ≠ (i₀, j₀) → P i j = P' i j) :
    morsePersistenceDiagram P' = morsePersistenceDiagram P ∧
      Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') = 0 ∧
      Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') <
        ENNReal.ofReal ε := by
  have hoff : ∀ i j : S, i ≠ j → P i j = P' i j := fun i j hne ↦
    hdiff_other i j fun heq ↦ by
      cases hdiag; rw [Prod.ext_iff] at heq; exact hne (heq.1.trans heq.2.symm)
  have heq := morsePersistenceDiagram_eq_of_offDiag_eq hoff
  have hzero : Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') = 0 :=
    by rw [heq, Metric.bottleneckDist_self]
  exact ⟨heq, hzero, hzero ▸ ENNReal.ofReal_pos.mpr hε⟩

/-- Tight single-entry local stability bound `d_B(D(P), D(P')) ≤ |P' i₀ j₀ - P i₀ j₀|`. -/
theorem local_stability_single_entry_le {P P' : Matrix S S ℝ} {i₀ j₀ : S}
    (hdiff_other : ∀ i j : S, (i, j) ≠ (i₀, j₀) → P i j = P' i j)
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j))
    (hord : ∀ i j k l : S, i ≠ j → k ≠ l → 0 < P i j → 0 < P k l →
      (P i j ≤ P k l ↔ P' i j ≤ P' k l)) :
    Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') ≤
      ENNReal.ofReal |P' i₀ j₀ - P i₀ j₀| :=
  bottleneckDist_morsePersistenceDiagram_le_of_orderPreserving (abs_nonneg _) hsupp hord
    fun i j _ _ ↦ by
      by_cases hij : (i, j) = (i₀, j₀)
      · cases hij; rw [abs_sub_comm]
      · rw [hdiff_other i j hij, sub_self, abs_zero]; exact abs_nonneg _

/-- Repaired Lemma 1 (Section 4.2.3): local bottleneck stability under a single-entry transition
perturbation preserving off-diagonal support and threshold weak order. -/
theorem local_stability_single_entry {P P' : Matrix S S ℝ} {i₀ j₀ : S} {ε : ℝ}
    (hε : 0 < ε) (hdiff_other : ∀ i j : S, (i, j) ≠ (i₀, j₀) → P i j = P' i j)
    (hbound : |P' i₀ j₀ - P i₀ j₀| < ε)
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j))
    (hord : ∀ i j k l : S, i ≠ j → k ≠ l → 0 < P i j → 0 < P k l →
      (P i j ≤ P k l ↔ P' i j ≤ P' k l)) :
    Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') <
      ENNReal.ofReal ε :=
  (local_stability_single_entry_le hdiff_other hsupp hord).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hbound)

/-- Small-perturbation single-entry local stability when `(i₀, j₀)` is diagonal or moves by less
than `minOffDiagThresholdGap P` without colliding with an existing equal off-diagonal entry. -/
theorem local_stability_single_entry_of_lt_gap {P P' : Matrix S S ℝ} {i₀ j₀ : S} {ε : ℝ}
    (hε : 0 < ε) (hdiff_other : ∀ i j : S, (i, j) ≠ (i₀, j₀) → P i j = P' i j)
    (hbound : |P' i₀ j₀ - P i₀ j₀| < ε)
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j))
    (hgap : i₀ = j₀ ∨
      (|P' i₀ j₀ - P i₀ j₀| < minOffDiagThresholdGap P ∧
        ∀ k l : S, k ≠ l → (k, l) ≠ (i₀, j₀) → 0 < P k l → P k l ≠ P i₀ j₀)) :
    Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') <
      ENNReal.ofReal ε := by
  rcases hgap with hdiag | ⟨hlt_gap, hntie⟩
  · exact (local_stability_diag_entry hε hdiag hdiff_other).2.2
  · refine local_stability_single_entry hε hdiff_other hbound hsupp
      fun i j k l hij hkl hpij hpkl ↦ ?_
    have hlt_imp : ∀ a b c d : S, a ≠ b → c ≠ d → 0 < P a b → 0 < P c d →
        P a b < P c d → P' a b < P' c d := fun a b c d hab hcd hpab hpcd hlt ↦ by
      by_cases ha : (a, b) = (i₀, j₀) <;> by_cases hc : (c, d) = (i₀, j₀)
      · cases ha; cases hc; exact (lt_irrefl _ hlt).elim
      · cases ha; have := minOffDiagThresholdGap_le_sub hab hcd hpab hpcd hlt
        rw [← hdiff_other c d hc]; linarith [(abs_lt.mp hlt_gap).2]
      · cases hc; have := minOffDiagThresholdGap_le_sub hab hcd hpab hpcd hlt
        rw [← hdiff_other a b ha]; linarith [(abs_lt.mp hlt_gap).1]
      · rw [← hdiff_other a b ha, ← hdiff_other c d hc]; exact hlt
    refine ⟨fun hle ↦ ?_, fun hle' ↦ ?_⟩
    · rcases eq_or_lt_of_le hle with heq | hlt
      · by_cases ha : (i, j) = (i₀, j₀) <;> by_cases hc : (k, l) = (i₀, j₀)
        · cases ha; cases hc; rfl
        · cases ha; exact (hntie k l hkl hc hpkl heq.symm).elim
        · cases hc; exact (hntie i j hij ha hpij heq).elim
        · rw [← hdiff_other i j ha, ← hdiff_other k l hc, heq]
      · exact (hlt_imp i j k l hij hkl hpij hpkl hlt).le
    · by_contra hnot
      exact not_lt_of_ge hle' (hlt_imp k l i j hkl hij hpkl hpij (lt_of_not_ge hnot))

/-- Generic single-entry local stability under `HasDistinctPosOffDiag P`. -/
theorem local_stability_single_entry_of_distinct {P P' : Matrix S S ℝ} {i₀ j₀ : S} {ε : ℝ}
    (hε : 0 < ε) (hdist : HasDistinctPosOffDiag P)
    (hdiff_other : ∀ i j : S, (i, j) ≠ (i₀, j₀) → P i j = P' i j)
    (hbound : |P' i₀ j₀ - P i₀ j₀| < ε)
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j))
    (hgap : i₀ = j₀ ∨ |P' i₀ j₀ - P i₀ j₀| < minOffDiagThresholdGap P) :
    Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') <
      ENNReal.ofReal ε := by
  by_cases h0 : i₀ = j₀
  · exact (local_stability_diag_entry hε h0 hdiff_other).2.2
  · refine local_stability_single_entry_of_lt_gap hε hdiff_other hbound hsupp (Or.inr ?_)
    refine ⟨hgap.resolve_left h0, fun k l hkl hne hpkl heq ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := hdist k l i₀ j₀ hkl h0 hpkl heq; exact hne rfl

end LocalStabilitySingleEntry

/-! ### Stepwise matrix perturbation decomposition (`Step 1` of Section 4.2.3) -/

section StepwiseMatrixDecomposition
variable {S : Type*}

/-- Intermediate matrix after applying the first `k` coordinate updates from `coords` replacing
`P` by `P'`. -/
noncomputable def stepMatrix (P P' : Matrix S S ℝ) (coords : List (S × S)) (k : ℕ) :
    Matrix S S ℝ := by
  classical exact fun i j ↦ if (i, j) ∈ coords.take k then P' i j else P i j

theorem stepMatrix_def (P P' : Matrix S S ℝ) (coords : List (S × S)) (k : ℕ) :
    stepMatrix P P' coords k = by
      classical exact fun i j ↦ if (i, j) ∈ coords.take k then P' i j else P i j := by rfl

theorem stepMatrix_apply_of_mem {P P' : Matrix S S ℝ} {coords : List (S × S)} {k : ℕ} {i j : S}
    (h : (i, j) ∈ coords.take k) : stepMatrix P P' coords k i j = P' i j := by
  classical simp [stepMatrix_def, h]

theorem stepMatrix_apply_of_notMem {P P' : Matrix S S ℝ} {coords : List (S × S)} {k : ℕ}
    {i j : S} (h : (i, j) ∉ coords.take k) : stepMatrix P P' coords k i j = P i j := by
  classical simp [stepMatrix_def, h]

theorem stepMatrix_apply_eq_or (P P' : Matrix S S ℝ) (coords : List (S × S)) (k : ℕ) (i j : S) :
    stepMatrix P P' coords k i j = P' i j ∨ stepMatrix P P' coords k i j = P i j := by
  classical
  exact if h : (i, j) ∈ coords.take k then Or.inl (stepMatrix_apply_of_mem h)
    else Or.inr (stepMatrix_apply_of_notMem h)

@[simp] theorem stepMatrix_zero (P P' : Matrix S S ℝ) (coords : List (S × S)) :
    stepMatrix P P' coords 0 = P := by
  ext i j; exact stepMatrix_apply_of_notMem (by simp)

theorem stepMatrix_length {P P' : Matrix S S ℝ} {coords : List (S × S)}
    (hcov : ∀ i j : S, P i j ≠ P' i j → (i, j) ∈ coords) :
    stepMatrix P P' coords coords.length = P' := by
  ext i j; by_cases h : (i, j) ∈ coords
  · exact stepMatrix_apply_of_mem (by simpa using h)
  · rw [stepMatrix_apply_of_notMem (by simpa using h)]
    by_contra hne; exact h (hcov i j hne)

theorem stepMatrix_diff_at_most_one (P P' : Matrix S S ℝ) (coords : List (S × S)) {k : ℕ}
    (hk : k < coords.length) (i j : S) (hij : (i, j) ≠ coords[k]) :
    stepMatrix P P' coords k i j = stepMatrix P P' coords (k + 1) i j := by
  have hmem : ((i, j) ∈ coords.take (k + 1)) ↔ ((i, j) ∈ coords.take k) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
      List.mem_append, List.mem_singleton]
    exact ⟨fun h ↦ h.resolve_right hij, Or.inl⟩
  by_cases h : (i, j) ∈ coords.take k
  · rw [stepMatrix_apply_of_mem h, stepMatrix_apply_of_mem (hmem.mpr h)]
  · rw [stepMatrix_apply_of_notMem h, stepMatrix_apply_of_notMem (fun h' ↦ h (hmem.mp h'))]

theorem stepMatrix_norm_le [Fintype S] (P P' : Matrix S S ℝ) (coords : List (S × S)) (k : ℕ) :
    ‖stepMatrix P P' coords k - P‖ ≤ ‖P - P'‖ := by
  rw [matrix_norm_le_iff (norm_nonneg (P - P'))]; intro i j
  rcases stepMatrix_apply_eq_or P P' coords k i j with h | h <;> rw [Matrix.sub_apply, h]
  · rw [abs_sub_comm]; simpa using matrix_entry_abs_le_norm (le_refl ‖P - P'‖) i j
  · rw [sub_self, abs_zero]; exact norm_nonneg _

theorem stepMatrix_step_norm_le [Fintype S] (P P' : Matrix S S ℝ) (coords : List (S × S))
    (k : ℕ) : ‖stepMatrix P P' coords (k + 1) - stepMatrix P P' coords k‖ ≤ ‖P - P'‖ := by
  rw [matrix_norm_le_iff (norm_nonneg (P - P'))]; intro i j
  have hle : |P' i j - P i j| ≤ ‖P - P'‖ := by
    rw [abs_sub_comm]; simpa using matrix_entry_abs_le_norm (le_refl ‖P - P'‖) i j
  rcases stepMatrix_apply_eq_or P P' coords (k + 1) i j with h1 | h1 <;>
    rcases stepMatrix_apply_eq_or P P' coords k i j with h2 | h2 <;>
    rw [Matrix.sub_apply, h1, h2]
  · rw [sub_self, abs_zero]; exact norm_nonneg _
  · exact hle
  · rw [abs_sub_comm]; exact hle
  · rw [sub_self, abs_zero]; exact norm_nonneg _

theorem stepMatrix_support_iff {P P' : Matrix S S ℝ} (coords : List (S × S)) (k : ℕ)
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j)) :
    ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < stepMatrix P P' coords k i j) := fun i j hij ↦ by
  rcases stepMatrix_apply_eq_or P P' coords k i j with h | h <;> rw [h]
  exact hsupp i j hij

theorem stepMatrix_orderPreserving [Fintype S] {P P' : Matrix S S ℝ} (coords : List (S × S))
    (k : ℕ) (hgap : ‖P - P'‖ < minOffDiagThresholdGap P / 2)
    (htie : ∀ i j r s : S, i ≠ j → r ≠ s → 0 < P i j → P i j = P r s →
      (i, j) ≠ (r, s) → P' i j = P i j) :
    ∀ i j r s : S, i ≠ j → r ≠ s → 0 < P i j → 0 < P r s →
      (P i j ≤ P r s ↔ stepMatrix P P' coords k i j ≤ stepMatrix P P' coords k r s) := by
  have hnorm : ‖P - stepMatrix P P' coords k‖ < minOffDiagThresholdGap P / 2 := by
    rw [← neg_sub, norm_neg]; exact (stepMatrix_norm_le P P' coords k).trans_lt hgap
  refine thresholdOrderPreserved_of_norm_lt_half_gap hnorm fun i j r s hij hrs hpij heq ↦ ?_
  by_cases hpair : (i, j) = (r, s)
  · cases hpair; rfl
  · have h1 := htie i j r s hij hrs hpij heq hpair
    have h2 := htie r s i j hrs hij (heq ▸ hpij) heq.symm (Ne.symm hpair)
    have hki : stepMatrix P P' coords k i j = P i j :=
      (stepMatrix_apply_eq_or P P' coords k i j).elim (·.trans h1) id
    have hkr : stepMatrix P P' coords k r s = P r s :=
      (stepMatrix_apply_eq_or P P' coords k r s).elim (·.trans h2) id
    rw [hki, hkr, heq]

/-- Canonical deduplicated list of coordinates where `P` and `P'` differ. -/
noncomputable def diffCoords [Fintype S] (P P' : Matrix S S ℝ) : List (S × S) := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦ P p.1 p.2 ≠ P' p.1 p.2).toList

theorem diffCoords_def [Fintype S] (P P' : Matrix S S ℝ) :
    diffCoords P P' = by
      classical
      exact ((Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦
        P p.1 p.2 ≠ P' p.1 p.2).toList := by rfl

theorem diffCoords_nodup [Fintype S] (P P' : Matrix S S ℝ) : (diffCoords P P').Nodup := by
  classical rw [diffCoords_def]; exact Finset.nodup_toList _

@[simp, grind =] theorem mem_diffCoords_iff [Fintype S] {P P' : Matrix S S ℝ} {p : S × S} :
    p ∈ diffCoords P P' ↔ P p.1 p.2 ≠ P' p.1 p.2 := by
  classical simp [diffCoords_def]

theorem diffCoords_length_le [Fintype S] (P P' : Matrix S S ℝ) :
    (diffCoords P P').length ≤ Fintype.card S ^ 2 := by
  classical
  rw [diffCoords_def, Finset.length_toList]
  exact (Finset.card_filter_le (Finset.univ ×ˢ Finset.univ) _).trans_eq (by simp [sq])

theorem diffCoords_pos_of_ne [Fintype S] {P P' : Matrix S S ℝ} (hne : P ≠ P') :
    0 < (diffCoords P P').length := by
  classical
  rw [List.length_pos_iff]; intro hnil; apply hne; ext i j; by_contra hij
  have hmem : (i, j) ∈ diffCoords P P' := mem_diffCoords_iff.mpr hij
  rw [hnil] at hmem; simp at hmem

@[simp] theorem stepMatrix_diffCoords_length [Fintype S] (P P' : Matrix S S ℝ) :
    stepMatrix P P' (diffCoords P P') (diffCoords P P').length = P' :=
  stepMatrix_length fun _ _ hij ↦ mem_diffCoords_iff.mpr hij

end StepwiseMatrixDecomposition

/-! ### Repaired Theorem 1 and Theorem 4 (global stability theorems) -/

section GlobalStabilityTheorems
variable {S : Type*} [Fintype S] [LinearOrder S]

/-- Stepwise triangle-inequality bottleneck bound along `coords`: decomposing `P` into `P'`
through `stepMatrix P P' coords` yields `d_B(D(P), D(P')) ≤ coords.length • ‖P - P'‖`. -/
theorem bottleneckDist_morsePersistenceDiagram_stepwise_le {P P' : Matrix S S ℝ}
    (coords : List (S × S)) (hcov : ∀ i j : S, P i j ≠ P' i j → (i, j) ∈ coords)
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j))
    (hgap : ‖P - P'‖ < minOffDiagThresholdGap P / 2)
    (htie : ∀ i j r s : S, i ≠ j → r ≠ s → 0 < P i j → P i j = P r s →
      (i, j) ≠ (r, s) → P' i j = P i j) :
    Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') ≤
      coords.length • ENNReal.ofReal ‖P - P'‖ := by
  have hstep_pos : ∀ k i j, i ≠ j → (0 < stepMatrix P P' coords k i j ↔ 0 < P i j) :=
    fun k i j hij ↦ (stepMatrix_support_iff coords k hsupp i j hij).symm
  have hstep_supp : ∀ k i j, i ≠ j →
      (0 < stepMatrix P P' coords k i j ↔ 0 < stepMatrix P P' coords (k + 1) i j) :=
    fun k i j hij ↦ (hstep_pos k i j hij).trans (hstep_pos (k + 1) i j hij).symm
  have hstep_ord : ∀ k i j r s, i ≠ j → r ≠ s →
      0 < stepMatrix P P' coords k i j → 0 < stepMatrix P P' coords k r s →
      (stepMatrix P P' coords k i j ≤ stepMatrix P P' coords k r s ↔
        stepMatrix P P' coords (k + 1) i j ≤ stepMatrix P P' coords (k + 1) r s) := by
    intro k i j r s hij hrs hpkij hpkrs
    have hpij : 0 < P i j := (hstep_pos k i j hij).mp hpkij
    have hprs : 0 < P r s := (hstep_pos k r s hrs).mp hpkrs
    exact (stepMatrix_orderPreserving coords k hgap htie i j r s hij hrs hpij hprs).symm.trans
      (stepMatrix_orderPreserving coords (k + 1) hgap htie i j r s hij hrs hpij hprs)
  have hrec : ∀ m : ℕ, m ≤ coords.length →
      Metric.bottleneckDist (morsePersistenceDiagram P)
        (morsePersistenceDiagram (stepMatrix P P' coords m)) ≤
        m • ENNReal.ofReal ‖P - P'‖ := by
    intro m hm; induction m with
    | zero => simp
    | succ k ih =>
      have hk : k < coords.length := Nat.lt_of_succ_le hm
      refine (Metric.bottleneckDist_triangle (morsePersistenceDiagram P)
        (morsePersistenceDiagram (stepMatrix P P' coords k))
        (morsePersistenceDiagram (stepMatrix P P' coords (k + 1)))).trans ?_
      rw [succ_nsmul]; refine add_le_add (ih (Nat.le_of_lt hk)) ?_
      let c := coords[k]
      by_cases hdiag : c.1 = c.2
      · have hoff : ∀ i j : S, i ≠ j →
            stepMatrix P P' coords k i j = stepMatrix P P' coords (k + 1) i j := fun i j hne ↦
          stepMatrix_diff_at_most_one P P' coords hk i j fun heq ↦ by
            rw [Prod.ext_iff] at heq; exact hne (heq.1.trans (hdiag.trans heq.2.symm))
        rw [morsePersistenceDiagram_eq_of_offDiag_eq hoff, Metric.bottleneckDist_self]; exact bot_le
      · have hdiff_other : ∀ i j : S, (i, j) ≠ c →
            stepMatrix P P' coords k i j = stepMatrix P P' coords (k + 1) i j :=
          fun i j hij ↦ stepMatrix_diff_at_most_one P P' coords hk i j hij
        refine (local_stability_single_entry_le hdiff_other (hstep_supp k) (hstep_ord k)).trans
          (ENNReal.ofReal_le_ofReal ?_)
        simpa [Matrix.sub_apply] using
          matrix_entry_abs_le_norm (stepMatrix_step_norm_le P P' coords k) c.1 c.2
  simpa [stepMatrix_length hcov] using hrec coords.length le_rfl

/-- Repaired Theorem 1 & Theorem 4 via the paper's exact stepwise decomposition (`Step 1` and
`Step 2` of Section 4.2.3): for row-stochastic matrices `P, P'` with matching off-diagonal
support, `‖P - P'‖ < minOffDiagThresholdGap P / 2`, `‖P - P'‖ < δ`, and no split off-diagonal
ties, both the `l`-step bound and the global `< C * δ` bound (`C = max 1 n²`) hold. -/
theorem stability_of_stepwise_decomposition {P P' : Matrix S S ℝ} {δ : ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hP' : P' ∈ Matrix.rowStochastic ℝ S)
    (hδ : 0 < δ) (hnorm : ‖P - P'‖ < δ) (hgap : ‖P - P'‖ < minOffDiagThresholdGap P / 2)
    (hsupp : ∀ i j : S, i ≠ j → (P i j ≠ 0 ↔ P' i j ≠ 0))
    (htie : ∀ i j r s : S, i ≠ j → r ≠ s → 0 < P i j → P i j = P r s →
      (i, j) ≠ (r, s) → P' i j = P i j) :
    Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') ≤
        (diffCoords P P').length • ENNReal.ofReal ‖P - P'‖ ∧
      Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') <
        ENNReal.ofReal ((max 1 (Fintype.card S ^ 2) : ℕ) * δ) := by
  have hpos_supp := mem_rowStochastic_offDiag_pos_iff hP hP' hsupp
  have hle := bottleneckDist_morsePersistenceDiagram_stepwise_le (diffCoords P P')
    (fun _ _ hij ↦ mem_diffCoords_iff.mpr hij) hpos_supp hgap htie
  refine ⟨hle, ?_⟩
  by_cases hzero : (diffCoords P P').length = 0
  · have hzero_eq :
        Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') = 0 := by
      simpa [hzero] using hle
    rw [hzero_eq]; refine ENNReal.ofReal_pos.mpr (mul_pos ?_ hδ)
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (Fintype.card S ^ 2)))
  · have hpos_len : 0 < (diffCoords P P').length := Nat.pos_of_ne_zero hzero
    have hlen_le : (diffCoords P P').length ≤ max 1 (Fintype.card S ^ 2) :=
      (diffCoords_length_le P P').trans (le_max_right 1 _)
    have hreal_lt : ((diffCoords P P').length : ℝ) * ‖P - P'‖ <
        ((max 1 (Fintype.card S ^ 2) : ℕ) : ℝ) * δ :=
      (mul_lt_mul_of_pos_left hnorm (Nat.cast_pos.mpr hpos_len)).trans_le
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen_le) hδ.le)
    refine hle.trans_lt ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by exact_mod_cast
      (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (Fintype.card S ^ 2)))) hδ)).mpr hreal_lt

/-- Stepwise global stability for distinct positive off-diagonal entries (`HasDistinctPosOffDiag`)
and nonzero perturbation (`P ≠ P'`), yielding `d_B < l * δ ≤ n² * δ` literally. -/
theorem stability_of_stepwise_decomposition_of_distinct {P P' : Matrix S S ℝ}
    {δ : ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (hP' : P' ∈ Matrix.rowStochastic ℝ S)
    (hdist : HasDistinctPosOffDiag P) (hne : P ≠ P') (hδ : 0 < δ)
    (hnorm : ‖P - P'‖ < δ) (hgap : ‖P - P'‖ < minOffDiagThresholdGap P / 2)
    (hsupp : ∀ i j : S, i ≠ j → (P i j ≠ 0 ↔ P' i j ≠ 0)) :
    Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') <
        ENNReal.ofReal ((diffCoords P P').length * δ) ∧
      Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') <
        ENNReal.ofReal ((Fintype.card S ^ 2 : ℕ) * δ) := by
  have htie : ∀ i j r s : S, i ≠ j → r ≠ s → 0 < P i j → P i j = P r s →
      (i, j) ≠ (r, s) → P' i j = P i j := fun i j r s hij hrs hpij heq hpair ↦ by
    obtain ⟨rfl, rfl⟩ := hdist i j r s hij hrs hpij heq; exact (hpair rfl).elim
  have hle := (stability_of_stepwise_decomposition hP hP' hδ hnorm hgap hsupp htie).1
  have hpos_len : 0 < (diffCoords P P').length := diffCoords_pos_of_ne hne
  have h1 : Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') <
      ENNReal.ofReal ((diffCoords P P').length * δ) := by
    refine hle.trans_lt ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (Nat.cast_pos.mpr hpos_len) hδ)).mpr
      (mul_lt_mul_of_pos_left hnorm (Nat.cast_pos.mpr hpos_len))
  exact ⟨h1, h1.trans_le (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (diffCoords_length_le P P')) hδ.le))⟩

/-- Sharp global stability bound (`C = 1`): under the repaired assumptions of `Theorem 1` /
`Theorem 4` (with tie preservation), `d_B(D(P), D(P')) ≤ ‖P - P'‖ < δ`. -/
theorem stability_of_generic_perturbation {P P' : Matrix S S ℝ} {δ : ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hP' : P' ∈ Matrix.rowStochastic ℝ S)
    (hδ : 0 < δ) (hnorm : ‖P - P'‖ < δ) (hgap : ‖P - P'‖ < minOffDiagThresholdGap P / 2)
    (hsupp : ∀ i j : S, i ≠ j → (P i j ≠ 0 ↔ P' i j ≠ 0))
    (htie : ∀ i j k l : S, i ≠ j → k ≠ l → 0 < P i j → P i j = P k l → P' i j = P' k l) :
    Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') ≤
        ENNReal.ofReal ‖P - P'‖ ∧
      Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') <
        ENNReal.ofReal δ := by
  have hle : Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') ≤
      ENNReal.ofReal ‖P - P'‖ :=
    bottleneckDist_morsePersistenceDiagram_le_of_orderPreserving (norm_nonneg (P - P'))
      (mem_rowStochastic_offDiag_pos_iff hP hP' hsupp)
      (thresholdOrderPreserved_of_norm_lt_half_gap hgap htie)
      fun i j _ _ ↦ by
        simpa [Matrix.sub_apply] using matrix_entry_abs_le_norm (le_refl ‖P - P'‖) i j
  exact ⟨hle, hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hnorm)⟩

/-- Generic `C = 1` global stability corollary when `P` has distinct positive off-diagonal
entries (`HasDistinctPosOffDiag P`). -/
theorem stability_of_generic_perturbation_of_distinct {P P' : Matrix S S ℝ} {δ : ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hP' : P' ∈ Matrix.rowStochastic ℝ S)
    (hdist : HasDistinctPosOffDiag P) (hδ : 0 < δ) (hnorm : ‖P - P'‖ < δ)
    (hgap : ‖P - P'‖ < minOffDiagThresholdGap P / 2)
    (hsupp : ∀ i j : S, i ≠ j → (P i j ≠ 0 ↔ P' i j ≠ 0)) :
    Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') ≤
        ENNReal.ofReal ‖P - P'‖ ∧
      Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') <
        ENNReal.ofReal δ :=
  stability_of_generic_perturbation hP hP' hδ hnorm hgap hsupp fun i j k l hij hkl hpij heq ↦ by
    obtain ⟨rfl, rfl⟩ := hdist i j k l hij hkl hpij heq; rfl

end GlobalStabilityTheorems

/-! ### Non-vacuity joint-satisfiability witnesses on `Fin 3` -/

section NonVacuityWitness

/-- Concrete nontrivial perturbation of `prelimMarkovMatrix` shifting `(1, 0)` and `(1, 1)` by
`1 / 1000` while preserving off-diagonal support and all threshold ties. -/
noncomputable def prelimPerturbedMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 3, 1 / 3, 1 / 3], ![1 / 2 + 1 / 1000, 1 / 2 - 1 / 1000, 0], ![1, 0, 0]]

theorem prelimPerturbedMatrix_def :
    prelimPerturbedMatrix =
      Matrix.of ![![1 / 3, 1 / 3, 1 / 3], ![1 / 2 + 1 / 1000, 1 / 2 - 1 / 1000, 0],
        ![1, 0, 0]] := by rfl

theorem prelimPerturbedMatrix_mem_rowStochastic :
    prelimPerturbedMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [prelimPerturbedMatrix_def],
      fun i ↦ by fin_cases i <;> norm_num [prelimPerturbedMatrix_def, Fin.sum_univ_three]⟩

/-- Joint-satisfiability witness: `prelimMarkovMatrix` and `prelimPerturbedMatrix` are distinct
row-stochastic matrices satisfying every hypothesis of both `stability_of_stepwise_decomposition`
and `stability_of_generic_perturbation` for `δ = 1 / 100`. -/
theorem stability_witness_prelim :
    prelimMarkovMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      prelimPerturbedMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      prelimMarkovMatrix ≠ prelimPerturbedMatrix ∧
      ‖prelimMarkovMatrix - prelimPerturbedMatrix‖ < (1 / 100 : ℝ) ∧
      ‖prelimMarkovMatrix - prelimPerturbedMatrix‖ <
        minOffDiagThresholdGap prelimMarkovMatrix / 2 ∧
      Metric.bottleneckDist (morsePersistenceDiagram prelimMarkovMatrix)
        (morsePersistenceDiagram prelimPerturbedMatrix) ≤
        ENNReal.ofReal ‖prelimMarkovMatrix - prelimPerturbedMatrix‖ ∧
      Metric.bottleneckDist (morsePersistenceDiagram prelimMarkovMatrix)
        (morsePersistenceDiagram prelimPerturbedMatrix) <
        ENNReal.ofReal (max 1 (Fintype.card (Fin 3) ^ 2) * (1 / 100 : ℝ)) ∧
      Metric.bottleneckDist (morsePersistenceDiagram prelimMarkovMatrix)
        (morsePersistenceDiagram prelimPerturbedMatrix) <
        ENNReal.ofReal (1 / 100 : ℝ) := by
  have hne : prelimMarkovMatrix ≠ prelimPerturbedMatrix := fun h ↦ by
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 0) h
    norm_num [prelimMarkovMatrix_def, prelimPerturbedMatrix_def] at h10
  have hnorm_le : ‖prelimMarkovMatrix - prelimPerturbedMatrix‖ ≤ (1 / 1000 : ℝ) :=
    (matrix_norm_le_iff (by norm_num)).mpr fun i j ↦ by
      rw [Matrix.sub_apply]
      fin_cases i <;> fin_cases j <;> norm_num [prelimMarkovMatrix_def, prelimPerturbedMatrix_def]
  have hgap_ge : (1 / 6 : ℝ) ≤ minOffDiagThresholdGap prelimMarkovMatrix :=
    le_minOffDiagThresholdGap_of_forall (by norm_num)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [prelimMarkovMatrix_def])
      (fun i j k l ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          norm_num [prelimMarkovMatrix_def])
  have hnorm : ‖prelimMarkovMatrix - prelimPerturbedMatrix‖ < (1 / 100 : ℝ) := by linarith
  have hgap : ‖prelimMarkovMatrix - prelimPerturbedMatrix‖ <
      minOffDiagThresholdGap prelimMarkovMatrix / 2 := by linarith
  have hsupp : ∀ i j : Fin 3, i ≠ j →
      (prelimMarkovMatrix i j ≠ 0 ↔ prelimPerturbedMatrix i j ≠ 0) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [prelimMarkovMatrix_def, prelimPerturbedMatrix_def]
  have htie : ∀ i j r s : Fin 3, i ≠ j → r ≠ s → 0 < prelimMarkovMatrix i j →
      prelimMarkovMatrix i j = prelimMarkovMatrix r s → (i, j) ≠ (r, s) →
      prelimPerturbedMatrix i j = prelimMarkovMatrix i j := fun i j r s ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
      norm_num [prelimMarkovMatrix_def, prelimPerturbedMatrix_def]
  have htie' : ∀ i j r s : Fin 3, i ≠ j → r ≠ s → 0 < prelimMarkovMatrix i j →
      prelimMarkovMatrix i j = prelimMarkovMatrix r s →
      prelimPerturbedMatrix i j = prelimPerturbedMatrix r s := fun i j r s hij hrs hp heq ↦ by
    by_cases hpair : (i, j) = (r, s)
    · cases hpair; rfl
    · rw [htie i j r s hij hrs hp heq hpair,
        htie r s i j hrs hij (heq ▸ hp) heq.symm (Ne.symm hpair), heq]
  have hgen := stability_of_generic_perturbation prelimMarkovMatrix_mem_rowStochastic
    prelimPerturbedMatrix_mem_rowStochastic (by norm_num) hnorm hgap hsupp htie'
  have hstep := stability_of_stepwise_decomposition prelimMarkovMatrix_mem_rowStochastic
    prelimPerturbedMatrix_mem_rowStochastic (by norm_num) hnorm hgap hsupp htie
  exact ⟨prelimMarkovMatrix_mem_rowStochastic, prelimPerturbedMatrix_mem_rowStochastic,
    hne, hnorm, hgap, hgen.1, hstep.2, hgen.2⟩

/-- Concrete three-state row-stochastic matrix with pairwise distinct positive off-diagonal
entries (`1 / 3, 5 / 12, 1 / 2, 1`). -/
noncomputable def genericMarkovMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 4, 1 / 3, 5 / 12], ![1 / 2, 1 / 2, 0], ![1, 0, 0]]

theorem genericMarkovMatrix_def :
    genericMarkovMatrix = Matrix.of ![![1 / 4, 1 / 3, 5 / 12], ![1 / 2, 1 / 2, 0], ![1, 0, 0]] :=
  by rfl

/-- Concrete nonzero perturbation of `genericMarkovMatrix` modifying both off-diagonal and
diagonal entries by `1 / 1000`. -/
noncomputable def genericPerturbedMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 4 + 1 / 1000, 1 / 3 - 1 / 1000, 5 / 12],
    ![1 / 2 + 1 / 1000, 1 / 2 - 1 / 1000, 0], ![1, 0, 0]]

theorem genericPerturbedMatrix_def :
    genericPerturbedMatrix = Matrix.of ![![1 / 4 + 1 / 1000, 1 / 3 - 1 / 1000, 5 / 12],
      ![1 / 2 + 1 / 1000, 1 / 2 - 1 / 1000, 0], ![1, 0, 0]] := by rfl

theorem genericMarkovMatrix_mem_rowStochastic :
    genericMarkovMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [genericMarkovMatrix_def],
      fun i ↦ by fin_cases i <;> norm_num [genericMarkovMatrix_def, Fin.sum_univ_three]⟩

theorem genericPerturbedMatrix_mem_rowStochastic :
    genericPerturbedMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [genericPerturbedMatrix_def],
      fun i ↦ by fin_cases i <;> norm_num [genericPerturbedMatrix_def, Fin.sum_univ_three]⟩

theorem hasDistinctPosOffDiag_genericMarkovMatrix :
    HasDistinctPosOffDiag genericMarkovMatrix := fun i j k l ↦ by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [genericMarkovMatrix_def]

/-- Joint-satisfiability witness for the `HasDistinctPosOffDiag` stepwise and generic stability
theorems on `Fin 3`. -/
theorem stability_witness_generic :
    genericMarkovMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      genericPerturbedMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      HasDistinctPosOffDiag genericMarkovMatrix ∧
      genericMarkovMatrix ≠ genericPerturbedMatrix ∧
      ‖genericMarkovMatrix - genericPerturbedMatrix‖ <
        minOffDiagThresholdGap genericMarkovMatrix / 2 ∧
      Metric.bottleneckDist (morsePersistenceDiagram genericMarkovMatrix)
        (morsePersistenceDiagram genericPerturbedMatrix) <
        ENNReal.ofReal ((Fintype.card (Fin 3) ^ 2 : ℕ) * (1 / 100 : ℝ)) ∧
      Metric.bottleneckDist (morsePersistenceDiagram genericMarkovMatrix)
        (morsePersistenceDiagram genericPerturbedMatrix) <
        ENNReal.ofReal (1 / 100 : ℝ) := by
  have hne : genericMarkovMatrix ≠ genericPerturbedMatrix := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) h
    norm_num [genericMarkovMatrix_def, genericPerturbedMatrix_def] at h01
  have hnorm_le : ‖genericMarkovMatrix - genericPerturbedMatrix‖ ≤ (1 / 1000 : ℝ) :=
    (matrix_norm_le_iff (by norm_num)).mpr fun i j ↦ by
      rw [Matrix.sub_apply]
      fin_cases i <;> fin_cases j <;> norm_num [genericMarkovMatrix_def, genericPerturbedMatrix_def]
  have hgap_ge : (1 / 12 : ℝ) ≤ minOffDiagThresholdGap genericMarkovMatrix :=
    le_minOffDiagThresholdGap_of_forall (by norm_num)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [genericMarkovMatrix_def])
      (fun i j k l ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          norm_num [genericMarkovMatrix_def])
  have hnorm : ‖genericMarkovMatrix - genericPerturbedMatrix‖ < (1 / 100 : ℝ) := by linarith
  have hgap : ‖genericMarkovMatrix - genericPerturbedMatrix‖ <
      minOffDiagThresholdGap genericMarkovMatrix / 2 := by linarith
  have hsupp : ∀ i j : Fin 3, i ≠ j →
      (genericMarkovMatrix i j ≠ 0 ↔ genericPerturbedMatrix i j ≠ 0) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [genericMarkovMatrix_def, genericPerturbedMatrix_def]
  have hstep :=
    stability_of_stepwise_decomposition_of_distinct genericMarkovMatrix_mem_rowStochastic
      genericPerturbedMatrix_mem_rowStochastic hasDistinctPosOffDiag_genericMarkovMatrix hne
      (by norm_num) hnorm hgap hsupp
  have hgen :=
    stability_of_generic_perturbation_of_distinct genericMarkovMatrix_mem_rowStochastic
      genericPerturbedMatrix_mem_rowStochastic hasDistinctPosOffDiag_genericMarkovMatrix
      (by norm_num) hnorm hgap hsupp
  exact ⟨genericMarkovMatrix_mem_rowStochastic, genericPerturbedMatrix_mem_rowStochastic,
    hasDistinctPosOffDiag_genericMarkovMatrix, hne, hgap, hstep.2, hgen.2⟩

end NonVacuityWitness

end Papers.arxiv_2503_22308
