module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James C. Hateley, "Segmentation-Based
   Regression for Quantum Neural Networks", arXiv:2507.00065 (v1),
   https://arxiv.org/abs/2507.00065. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2507_00065.ConvergenceBounds

/-!
# Annealed Softmax Kernels, Gibbs Distribution, and Markov Chain Conditions

Formalizes the annealed softmax transition rule (`eq:annealed-sampling`, `3.tex:266-268`), the
Gibbs distribution (`eq:gibb_dist`, `3.tex:280-282`), and Lemma 2 (`lemma:annealing_conditions`,
`3.tex:273-298`) of *Segmentation-Based Regression for Quantum Neural Networks* (James C. Hateley,
`arXiv:2507.00065v1`), proved under standard Lean axioms.

## Main declarations & source correspondence

* `3.tex:266-268` (`eq:annealed-sampling`): `DigitTable`, `digitCoordSchedule`,
  `annealedSoftmaxProb`, `annealedDigitProb`, `annealedDigitProb_eq_annealedSoftmaxProb`.
* `3.tex:273-298` (`lemma:annealing_conditions`, `eq:gibb_dist`): `gibbsDist`,
  `isProbDist_gibbsDist`, `sum_gibbsDist_sublevel_complement_le`, `singleCoordGibbsMatrix`,
  `randomScanGibbsMatrix`, `sweepGibbsMatrix`, `isReversibleMeasure_singleCoordGibbsMatrix`,
  `isReversibleMeasure_randomScanGibbsMatrix`, `isStationaryMeasure_sweepGibbsMatrix`,
  `sweepGibbsMatrix_entry_ge`, `randomScanBlock_entry_ge`, `isPrimitive_randomScanGibbsMatrix`,
  `isPrimitive_sweepGibbsMatrix`, `annealing_conditions_satisfied`.

## Mathematical notes

* `3.tex:279, 295` (Lemma 2): Single-coordinate Gibbs updates and the
  random-scan Gibbs kernel satisfy detailed balance (`IsReversibleMeasure`) wrt `gibbsDist`, whereas
  a deterministic multi-coordinate sweep `sweepGibbsMatrix` is stochastic, primitive, and
  Gibbs-stationary (`IsStationaryMeasure`) yet fails reversibility in general
  (`sweepGibbsMatrix_not_reversible_counterexample`).
-/

public section

namespace Papers.arxiv_2507_00065

open ProbabilityTheory Matrix

/-! ### 1. Finite Digit-Table State Space and Coordinate Perturbations -/

/-- Finite carrier of valid base-`b` digit tables for `M` components and resolution `(n, m)`. -/
abbrev DigitTable (M b n m : ℕ) : Type := Fin M → ↥(digitIndices n m) → Fin b

theorem nonempty_digitTable {M b n m : ℕ} (hb : 0 < b) : Nonempty (DigitTable M b n m) :=
  ⟨fun _ _ ↦ ⟨0, hb⟩⟩

theorem card_digitTable (M b n m : ℕ) :
    Fintype.card (DigitTable M b n m) = b ^ (M * digitDepth n m) := by
  simp [DigitTable, card_digitIndices, ← pow_mul, mul_comm]

/-- Zero-padded extension of `y : DigitTable M b n m` to `Fin M → ℤ → ℕ`. -/
def toVecDigits {M b n m : ℕ} (y : DigitTable M b n m) : Fin M → ℤ → ℕ :=
  fun k i ↦ if hi : i ∈ digitIndices n m then (y k ⟨i, hi⟩).1 else 0

theorem toVecDigits_def {M b n m : ℕ} (y : DigitTable M b n m) :
    toVecDigits y = fun k i ↦ if hi : i ∈ digitIndices n m then (y k ⟨i, hi⟩).1 else 0 := by
  rfl

@[simp, grind =]
theorem toVecDigits_apply_mem {M b n m : ℕ} (y : DigitTable M b n m) (k : Fin M) {i : ℤ}
    (hi : i ∈ digitIndices n m) : toVecDigits y k i = (y k ⟨i, hi⟩).1 := by
  simp [toVecDigits, hi]

@[simp, grind =]
theorem toVecDigits_apply_notMem {M b n m : ℕ} (y : DigitTable M b n m) (k : Fin M) {i : ℤ}
    (hi : i ∉ digitIndices n m) : toVecDigits y k i = 0 := by
  simp [toVecDigits, hi]

theorem isValidVecDigits_toVecDigits {M b n m : ℕ} (y : DigitTable M b n m) :
    IsValidVecDigits M b n m (toVecDigits y) :=
  isValidVecDigits_iff.mpr fun _ ↦ isValidScalarDigits_iff.mpr
    ⟨fun _ hi ↦ by simp [hi], fun _ hi ↦ by simp [hi]⟩

theorem toVecDigits_mem_validVecDigitFinset {M b n m : ℕ} (y : DigitTable M b n m) :
    toVecDigits y ∈ validVecDigitFinset M b n m :=
  mem_validVecDigitFinset.mpr (isValidVecDigits_toVecDigits y)

theorem toVecDigits_injective {M b n m : ℕ} :
    Function.Injective (toVecDigits (M := M) (b := b) (n := n) (m := m)) := by
  intro _ _ h_eq; funext k ⟨i, hi⟩; apply Fin.ext
  simpa [hi] using congr_fun (congr_fun h_eq k) i

/-- Canonical bijection between `DigitTable M b n m` and `↥(validVecDigitFinset M b n m)`. -/
noncomputable def digitTableEquivValid (M b n m : ℕ) :
    DigitTable M b n m ≃ ↥(validVecDigitFinset M b n m) where
  toFun y := ⟨toVecDigits y, toVecDigits_mem_validVecDigitFinset y⟩
  invFun v k i :=
    ⟨v.1 k i.1,
      (isValidScalarDigits_iff.mp (isValidVecDigits_iff.mp
        (mem_validVecDigitFinset.mp v.2) k)).1 i.1 i.2⟩
  left_inv y := by funext k ⟨i, hi⟩; apply Fin.ext; simp [hi]
  right_inv v := by
    apply Subtype.ext; funext k i
    by_cases hi : i ∈ digitIndices n m
    · simp [hi]
    · simp [hi, (isValidScalarDigits_iff.mp (isValidVecDigits_iff.mp
        (mem_validVecDigitFinset.mp v.2) k)).2 i hi]

/-- Single-coordinate perturbation of `y : DigitTable M b n m` at `c = (k, i)` to digit `j`. -/
def perturbDigit {M b n m : ℕ} (c : Fin M × ↥(digitIndices n m)) (j : Fin b)
    (y : DigitTable M b n m) : DigitTable M b n m :=
  Function.update y c.1 (Function.update (y c.1) c.2 j)

theorem perturbDigit_def {M b n m : ℕ} (c : Fin M × ↥(digitIndices n m)) (j : Fin b)
    (y : DigitTable M b n m) :
    perturbDigit c j y = Function.update y c.1 (Function.update (y c.1) c.2 j) := by rfl

@[simp, grind =]
theorem perturbDigit_same {M b n m : ℕ} (c : Fin M × ↥(digitIndices n m)) (j : Fin b)
    (y : DigitTable M b n m) : perturbDigit c j y c.1 c.2 = j := by simp [perturbDigit]

@[simp, grind =]
theorem perturbDigit_of_ne_comp {M b n m : ℕ} {c : Fin M × ↥(digitIndices n m)} {k' : Fin M}
    (hk : k' ≠ c.1) (i' : ↥(digitIndices n m)) (j : Fin b) (y : DigitTable M b n m) :
    perturbDigit c j y k' i' = y k' i' := by simp [perturbDigit, hk]

@[simp, grind =]
theorem perturbDigit_of_ne_idx {M b n m : ℕ} (c : Fin M × ↥(digitIndices n m))
    {i' : ↥(digitIndices n m)} (hi : i' ≠ c.2) (j : Fin b) (y : DigitTable M b n m) :
    perturbDigit c j y c.1 i' = y c.1 i' := by simp [perturbDigit, hi]

theorem perturbDigit_of_ne {M b n m : ℕ} {c c' : Fin M × ↥(digitIndices n m)} (hne : c' ≠ c)
    (j : Fin b) (y : DigitTable M b n m) : perturbDigit c j y c'.1 c'.2 = y c'.1 c'.2 := by
  by_cases hk : c'.1 = c.1
  · rw [hk, perturbDigit_of_ne_idx _ (fun h ↦ hne (Prod.ext hk h))]
  · exact perturbDigit_of_ne_comp hk _ j y

@[simp, grind =]
theorem perturbDigit_idem {M b n m : ℕ} (c : Fin M × ↥(digitIndices n m)) (j₁ j₂ : Fin b)
    (y : DigitTable M b n m) :
    perturbDigit c j₂ (perturbDigit c j₁ y) = perturbDigit c j₂ y := by simp [perturbDigit]

@[simp, grind =]
theorem perturbDigit_self {M b n m : ℕ} (c : Fin M × ↥(digitIndices n m))
    (y : DigitTable M b n m) : perturbDigit c (y c.1 c.2) y = y := by simp [perturbDigit]

theorem perturbDigit_apply {M b n m : ℕ} (c : Fin M × ↥(digitIndices n m)) (j : Fin b)
    (y : DigitTable M b n m) (k' : Fin M) (i' : ↥(digitIndices n m)) :
    perturbDigit c j y k' i' = if (k', i') = c then j else y k' i' := by
  by_cases h : (k', i') = c
  · have hk : k' = c.1 := (Prod.ext_iff.mp h).1
    have hi : i' = c.2 := (Prod.ext_iff.mp h).2
    simp only [↓reduceIte, hk, hi, perturbDigit_same]
  · simp only [h, ↓reduceIte]; exact perturbDigit_of_ne h j y

theorem perturbDigit_injective {M b n m : ℕ} (c : Fin M × ↥(digitIndices n m))
    (y : DigitTable M b n m) : Function.Injective (fun j : Fin b ↦ perturbDigit c j y) := by
  intro j₁ j₂ h; simpa using congr_arg (fun z : DigitTable M b n m ↦ z c.1 c.2) h

theorem toVecDigits_perturbDigit {M b n m : ℕ} (c : Fin M × ↥(digitIndices n m)) (j : Fin b)
    (y : DigitTable M b n m) :
    toVecDigits (perturbDigit c j y) = perturbDigitTable c.1 c.2.1 j.1 (toVecDigits y) := by
  funext k i; by_cases hk : k = c.1
  · subst hk; by_cases hi : i = c.2.1
    · subst hi; simp [c.2.2]
    · by_cases him : i ∈ digitIndices n m
      · have hne : (⟨i, him⟩ : ↥(digitIndices n m)) ≠ c.2 := fun h ↦ hi (congr_arg Subtype.val h)
        simp [him, hne, hi]
      · simp [him, hi]
  · by_cases him : i ∈ digitIndices n m <;> simp [hk, him]

/-- Euclidean evaluation `vecDigitEval M b n m (toVecDigits y)` of `y : DigitTable M b n m`. -/
noncomputable def evalTable (M b n m : ℕ) (y : DigitTable M b n m) :
    EuclideanSpace ℝ (Fin M) :=
  vecDigitEval M b n m (toVecDigits y)

theorem evalTable_def (M b n m : ℕ) (y : DigitTable M b n m) :
    evalTable M b n m y = vecDigitEval M b n m (toVecDigits y) := by rfl

theorem evalTable_mem_segmentedSpace {M b n m : ℕ} (y : DigitTable M b n m) :
    evalTable M b n m y ∈ segmentedSpace M b n m := by
  rw [evalTable_def, segmentedSpace_def, Finset.mem_image]
  exact ⟨toVecDigits y, toVecDigits_mem_validVecDigitFinset y, rfl⟩

theorem evalTable_injective {M b n m : ℕ} (hb : 2 ≤ b) :
    Function.Injective (evalTable M b n m) := fun _ _ h ↦
  toVecDigits_injective (vecDigitEval_injective hb (isValidVecDigits_toVecDigits _)
    (isValidVecDigits_toVecDigits _) h)

/-- Coarse-to-fine list of digit layer indices `n, n - 1, ..., -m`. -/
def digitLayerOrder (n m : ℕ) : List ↥(digitIndices n m) :=
  (List.range (digitDepth n m)).attach.map fun x ↦
    ⟨layerOfStep n x.1, layerOfStep_mem_digitIndices (List.mem_range.mp x.2)⟩

theorem mem_digitLayerOrder (n m : ℕ) (i : ↥(digitIndices n m)) :
    i ∈ digitLayerOrder n m := by
  have hi := mem_digitIndices.mp i.2
  have hℓ : ((n : ℤ) - i.1).toNat < digitDepth n m := by rw [digitDepth_def]; omega
  rw [digitLayerOrder, List.mem_map]
  refine ⟨⟨((n : ℤ) - i.1).toNat, List.mem_range.mpr hℓ⟩, List.mem_attach _ _, ?_⟩
  apply Subtype.ext; dsimp only; rw [layerOfStep_def]; omega

theorem digitLayerOrder_nodup (n m : ℕ) : (digitLayerOrder n m).Nodup := by
  rw [digitLayerOrder]
  refine (List.Nodup.attach List.nodup_range).map ?_
  intro x y hab
  have hval : layerOfStep n x.1 = layerOfStep n y.1 := congr_arg Subtype.val hab
  rw [layerOfStep_def, layerOfStep_def] at hval; exact Subtype.ext (by omega)

@[simp, grind =]
theorem length_digitLayerOrder (n m : ℕ) : (digitLayerOrder n m).length = digitDepth n m := by
  simp [digitLayerOrder]

/-- Coarse-to-fine componentwise coordinate sweep schedule of length `M * digitDepth n m`. -/
def digitCoordSchedule (M n m : ℕ) : List (Fin M × ↥(digitIndices n m)) :=
  (digitLayerOrder n m).flatMap fun i ↦ (List.finRange M).map fun k ↦ (k, i)

theorem mem_digitCoordSchedule (M n m : ℕ) (c : Fin M × ↥(digitIndices n m)) :
    c ∈ digitCoordSchedule M n m := by
  rw [digitCoordSchedule, List.mem_flatMap]
  exact ⟨c.2, mem_digitLayerOrder n m c.2,
    List.mem_map.mpr ⟨c.1, List.mem_finRange c.1, by simp⟩⟩

theorem digitCoordSchedule_nodup (M n m : ℕ) : (digitCoordSchedule M n m).Nodup := by
  rw [digitCoordSchedule, List.nodup_flatMap]
  refine ⟨fun i _ ↦ (List.nodup_finRange M).map (fun _ _ h ↦ (Prod.ext_iff.mp h).1), ?_⟩
  exact (digitLayerOrder_nodup n m).imp fun hne ↦ List.disjoint_left.mpr fun c hc₁ hc₂ ↦ by
    rw [List.mem_map] at hc₁ hc₂; rcases hc₁ with ⟨k₁, _, rfl⟩; rcases hc₂ with ⟨k₂, _, heq⟩
    exact hne (congr_arg Prod.snd heq).symm

@[simp, grind =]
theorem length_digitCoordSchedule (M n m : ℕ) :
    (digitCoordSchedule M n m).length = M * digitDepth n m := by
  simp [digitCoordSchedule, List.length_flatMap, mul_comm]

/-! ### 2. Annealed Softmax Rule (`eq:annealed-sampling`) and Gibbs Distribution (`eq:gibb_dist`) -/

/-- Annealed softmax selection probability `P^{(ℓ)}_{k,i}(j)` (`eq:annealed-sampling`,
`3.tex:266-268`). -/
noncomputable def annealedSoftmaxProb {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ) (T : ℝ)
    (k : Fin M) (i : ℤ) (C : Finset ℕ) (y : Fin M → ℤ → ℕ) (j : ℕ) : ℝ :=
  C.softmax (fun j' ↦ -(L_obj (perturbDigitTable k i j' y) / T)) j

theorem annealedSoftmaxProb_def {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ) (T : ℝ)
    (k : Fin M) (i : ℤ) (C : Finset ℕ) (y : Fin M → ℤ → ℕ) (j : ℕ) :
    annealedSoftmaxProb L_obj T k i C y j =
      C.softmax (fun j' ↦ -(L_obj (perturbDigitTable k i j' y) / T)) j := by rfl

theorem annealedSoftmaxProb_nonneg {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ) (T : ℝ)
    (k : Fin M) (i : ℤ) (C : Finset ℕ) (y : Fin M → ℤ → ℕ) (j : ℕ) :
    0 ≤ annealedSoftmaxProb L_obj T k i C y j :=
  Finset.softmax_nonneg C _ j

theorem annealedSoftmaxProb_pos {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ) (T : ℝ)
    (k : Fin M) (i : ℤ) {C : Finset ℕ} (hC : C.Nonempty) (y : Fin M → ℤ → ℕ) (j : ℕ) :
    0 < annealedSoftmaxProb L_obj T k i C y j :=
  Finset.softmax_pos hC _ j

theorem sum_annealedSoftmaxProb {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ) (T : ℝ)
    (k : Fin M) (i : ℤ) {C : Finset ℕ} (hC : C.Nonempty) (y : Fin M → ℤ → ℕ) :
    ∑ j ∈ C, annealedSoftmaxProb L_obj T k i C y j = 1 :=
  Finset.sum_softmax hC _

/-- Single-digit annealed softmax conditional probability on `DigitTable M b n m` over `Fin b`. -/
noncomputable def annealedDigitProb {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ)
    (c : Fin M × ↥(digitIndices n m)) (y : DigitTable M b n m) (j : Fin b) : ℝ :=
  (Finset.univ : Finset (Fin b)).softmax (fun j' ↦ -(L_table (perturbDigit c j' y) / T)) j

theorem annealedDigitProb_def {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ)
    (c : Fin M × ↥(digitIndices n m)) (y : DigitTable M b n m) (j : Fin b) :
    annealedDigitProb L_table T c y j =
      (Finset.univ : Finset (Fin b)).softmax
        (fun j' ↦ -(L_table (perturbDigit c j' y) / T)) j := by rfl

theorem annealedDigitProb_nonneg {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ)
    (c : Fin M × ↥(digitIndices n m)) (y : DigitTable M b n m) (j : Fin b) :
    0 ≤ annealedDigitProb L_table T c y j :=
  Finset.softmax_nonneg _ _ j

theorem annealedDigitProb_pos {M b n m : ℕ} (hb : 0 < b) (L_table : DigitTable M b n m → ℝ)
    (T : ℝ) (c : Fin M × ↥(digitIndices n m)) (y : DigitTable M b n m) (j : Fin b) :
    0 < annealedDigitProb L_table T c y j := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩; exact Finset.softmax_pos Finset.univ_nonempty _ j

@[simp, grind =]
theorem sum_annealedDigitProb {M b n m : ℕ} (hb : 0 < b) (L_table : DigitTable M b n m → ℝ)
    (T : ℝ) (c : Fin M × ↥(digitIndices n m)) (y : DigitTable M b n m) :
    ∑ j : Fin b, annealedDigitProb L_table T c y j = 1 := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩; exact Finset.sum_softmax Finset.univ_nonempty _

/-- Bridge connecting `annealedDigitProb` to `annealedSoftmaxProb` over `Finset.range b`. -/
theorem annealedDigitProb_eq_annealedSoftmaxProb {M b n m : ℕ}
    (L_obj : (Fin M → ℤ → ℕ) → ℝ) (L_table : DigitTable M b n m → ℝ)
    (hL : ∀ z, L_table z = L_obj (toVecDigits z)) (T : ℝ)
    (c : Fin M × ↥(digitIndices n m)) (y : DigitTable M b n m) (j : Fin b) :
    annealedDigitProb L_table T c y j =
      annealedSoftmaxProb L_obj T c.1 c.2.1 (Finset.range b) (toVecDigits y) j.1 := by
  rw [annealedDigitProb_def, annealedSoftmaxProb_def, Finset.softmax_apply, Finset.softmax_apply,
    hL, toVecDigits_perturbDigit]
  congr 1
  refine Finset.sum_bij (fun (j' : Fin b) _ ↦ j'.1) (fun j' _ ↦ Finset.mem_range.mpr j'.2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j' hj' ↦ ⟨⟨j', Finset.mem_range.mp hj'⟩, Finset.mem_univ _, rfl⟩)
    (fun j' _ ↦ by rw [hL, toVecDigits_perturbDigit])

/-- Single-digit oscillation bound `L(δ_c^{(j₁)} u) - L(δ_c^{(j₂)} u) ≤ Δ`. -/
def IsDigitOscillationBound {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (Δ : ℝ) : Prop :=
  ∀ c (u : DigitTable M b n m) (j₁ j₂ : Fin b),
    L_table (perturbDigit c j₁ u) - L_table (perturbDigit c j₂ u) ≤ Δ

theorem isDigitOscillationBound_iff {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (Δ : ℝ) :
    IsDigitOscillationBound L_table Δ ↔ ∀ c (u : DigitTable M b n m) (j₁ j₂ : Fin b),
      L_table (perturbDigit c j₁ u) - L_table (perturbDigit c j₂ u) ≤ Δ := Iff.rfl

theorem isDigitOscillationBound_nonneg {M b n m : ℕ} (hM : 0 < M) (hb : 0 < b)
    {L_table : DigitTable M b n m → ℝ} {Δ : ℝ} (hΔ : IsDigitOscillationBound L_table Δ) :
    0 ≤ Δ := by
  let c : Fin M × ↥(digitIndices n m) := (⟨0, hM⟩, ⟨0, zero_mem_digitIndices n m⟩)
  let u : DigitTable M b n m := fun _ _ ↦ ⟨0, hb⟩
  simpa using hΔ c u ⟨0, hb⟩ ⟨0, hb⟩

theorem isDigitOscillationBound_of_global {M b n m : ℕ} {L_table : DigitTable M b n m → ℝ}
    {Δ : ℝ} (hΔ : ∀ u v : DigitTable M b n m, L_table u - L_table v ≤ Δ) :
    IsDigitOscillationBound L_table Δ := fun _ _ _ _ ↦ hΔ _ _

theorem annealedDigitProb_ge_inv_mul_exp {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T Δ : ℝ} (hT : 0 < T)
    (hΔ : IsDigitOscillationBound L_table Δ) (c : Fin M × ↥(digitIndices n m))
    (y : DigitTable M b n m) (j : Fin b) :
    (b : ℝ)⁻¹ * Real.exp (-(Δ / T)) ≤ annealedDigitProb L_table T c y j := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  set u := L_table (perturbDigit c j y)
  have h_term : ∀ j' : Fin b,
      Real.exp (-(L_table (perturbDigit c j' y) / T)) ≤
        Real.exp (-(u / T)) * Real.exp (Δ / T) := fun j' ↦ by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 : (u - L_table (perturbDigit c j' y)) / T ≤ Δ / T :=
      div_le_div_of_nonneg_right (hΔ c y j j') hT.le
    linarith [show (u - L_table (perturbDigit c j' y)) / T = u / T -
      L_table (perturbDigit c j' y) / T by ring]
  have h_sum : ∑ j' : Fin b, Real.exp (-(L_table (perturbDigit c j' y) / T)) ≤
      (b : ℝ) * (Real.exp (-(u / T)) * Real.exp (Δ / T)) := by
    calc ∑ j' : Fin b, Real.exp (-(L_table (perturbDigit c j' y) / T))
        ≤ ∑ _j' : Fin b, Real.exp (-(u / T)) * Real.exp (Δ / T) :=
          Finset.sum_le_sum fun j' _ ↦ h_term j'
      _ = (b : ℝ) * (Real.exp (-(u / T)) * Real.exp (Δ / T)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_pos_sum : 0 < ∑ j' : Fin b, Real.exp (-(L_table (perturbDigit c j' y) / T)) :=
    Finset.sum_exp_pos Finset.univ_nonempty _
  rw [annealedDigitProb_def, Finset.softmax_apply]
  refine le_trans ?_ (div_le_div_of_nonneg_left (Real.exp_nonneg _) h_pos_sum h_sum)
  rw [Real.exp_neg, show Real.exp (-(u / T)) / ((b : ℝ) * (Real.exp (-(u / T)) *
    Real.exp (Δ / T))) = (b : ℝ)⁻¹ * (Real.exp (Δ / T))⁻¹ by
    field_simp [Real.exp_ne_zero, (Nat.cast_pos.mpr hb).ne']]

/-- Boltzmann / Gibbs distribution `π^{(ℓ)}(y) ∝ exp(-L(y) / T)` (`eq:gibb_dist`,
`3.tex:280-282`). -/
noncomputable def gibbsDist {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ)
    (y : DigitTable M b n m) : ℝ :=
  (Finset.univ : Finset (DigitTable M b n m)).softmax (fun z ↦ -(L_table z / T)) y

theorem gibbsDist_def {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ) :
    gibbsDist L_table T =
      (Finset.univ : Finset (DigitTable M b n m)).softmax (fun z ↦ -(L_table z / T)) := by rfl

theorem gibbsDist_apply {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ)
    (y : DigitTable M b n m) :
    gibbsDist L_table T y =
      Real.exp (-(L_table y / T)) / ∑ z : DigitTable M b n m, Real.exp (-(L_table z / T)) := by
  rfl

theorem gibbsDist_nonneg {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ)
    (y : DigitTable M b n m) : 0 ≤ gibbsDist L_table T y :=
  Finset.softmax_nonneg _ _ y

theorem gibbsDist_pos {M b n m : ℕ} (hb : 0 < b) (L_table : DigitTable M b n m → ℝ) (T : ℝ)
    (y : DigitTable M b n m) : 0 < gibbsDist L_table T y := by
  have := nonempty_digitTable (M := M) (n := n) (m := m) hb
  exact Finset.softmax_pos Finset.univ_nonempty _ y

theorem isProbDist_gibbsDist {M b n m : ℕ} (hb : 0 < b) (L_table : DigitTable M b n m → ℝ)
    (T : ℝ) : IsProbDist (gibbsDist L_table T) := by
  have := nonempty_digitTable (M := M) (n := n) (m := m) hb
  exact isProbDist_iff.mpr ⟨gibbsDist_nonneg L_table T, Finset.sum_softmax Finset.univ_nonempty _⟩

theorem gibbsDist_eq_softmax_inv {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ) :
    gibbsDist L_table T =
      (Finset.univ : Finset (DigitTable M b n m)).softmax (fun z ↦ -(T⁻¹ * L_table z)) := by
  funext y; simp [gibbsDist_def, Finset.softmax_apply, div_eq_inv_mul]

/-- Tail bound for Gibbs mass above `min L_table + ε` (`3.tex:315`). -/
theorem sum_gibbsDist_sublevel_complement_le {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T : ℝ} (hT : 0 < T) (ε : ℝ) :
    let m_star := (Finset.univ : Finset (DigitTable M b n m)).inf'
      (Finset.univ_nonempty_iff.mpr (nonempty_digitTable hb)) L_table
    ∑ y ∈ Finset.univ.filter (fun z ↦ m_star + ε < L_table z), gibbsDist L_table T y ≤
      ((b : ℝ) ^ (M * digitDepth n m)) * Real.exp (-(ε / T)) := by
  have := nonempty_digitTable (M := M) (b := b) (n := n) (m := m) hb
  dsimp only; set m_star := (Finset.univ : Finset (DigitTable M b n m)).inf'
    (Finset.univ_nonempty_iff.mpr (nonempty_digitTable hb)) L_table
  rw [gibbsDist_eq_softmax_inv]
  have hbound := Finset.sum_softmax_neg_mul_le_card_mul_exp
    (s := (Finset.univ : Finset (DigitTable M b n m))) Finset.univ_nonempty (β := T⁻¹)
    (by positivity) L_table (Finset.univ.filter (fun z ↦ m_star + ε < L_table z)) (Δ := ε)
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.le)
  have hcard :
      ((Finset.univ.filter (fun z : DigitTable M b n m ↦ m_star + ε < L_table z)).card : ℝ) ≤
      (b : ℝ) ^ (M * digitDepth n m) := by
    have hle : (Finset.univ.filter (fun z : DigitTable M b n m ↦ m_star + ε < L_table z)).card ≤
        Fintype.card (DigitTable M b n m) := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (DigitTable M b n m))
        (fun z ↦ m_star + ε < L_table z)
    rw [card_digitTable] at hle; exact_mod_cast hle
  rw [show -(T⁻¹ * ε) = -(ε / T) by ring] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _))

/-! ### 3. Single-Coordinate, Random-Scan, and Systematic-Sweep Gibbs Kernels -/

/-- Single-coordinate Gibbs transition kernel `K_c` resampling digit `c = (k, i)` from
`annealedDigitProb` while holding all other coordinates fixed. -/
noncomputable def singleCoordGibbsMatrix {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ)
    (T : ℝ) (c : Fin M × ↥(digitIndices n m)) :
    Matrix (DigitTable M b n m) (DigitTable M b n m) ℝ :=
  Matrix.of fun y z ↦
    if ∀ c' : Fin M × ↥(digitIndices n m), c' ≠ c → z c'.1 c'.2 = y c'.1 c'.2 then
      annealedDigitProb L_table T c y (z c.1 c.2)
    else 0

theorem singleCoordGibbsMatrix_def {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ)
    (c : Fin M × ↥(digitIndices n m)) :
    singleCoordGibbsMatrix L_table T c = Matrix.of fun y z ↦
      if ∀ c' : Fin M × ↥(digitIndices n m), c' ≠ c → z c'.1 c'.2 = y c'.1 c'.2 then
        annealedDigitProb L_table T c y (z c.1 c.2)
      else 0 := by rfl

theorem singleCoordGibbsMatrix_apply {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ)
    (c : Fin M × ↥(digitIndices n m)) (y z : DigitTable M b n m) :
    singleCoordGibbsMatrix L_table T c y z =
      if ∀ c' : Fin M × ↥(digitIndices n m), c' ≠ c → z c'.1 c'.2 = y c'.1 c'.2 then
        annealedDigitProb L_table T c y (z c.1 c.2)
      else 0 := by rfl

@[simp, grind =]
theorem singleCoordGibbsMatrix_perturbDigit {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ)
    (T : ℝ) (c : Fin M × ↥(digitIndices n m)) (y : DigitTable M b n m) (j : Fin b) :
    singleCoordGibbsMatrix L_table T c y (perturbDigit c j y) =
      annealedDigitProb L_table T c y j := by
  rw [singleCoordGibbsMatrix_apply]
  split_ifs with h
  · rw [perturbDigit_same]
  · exfalso; exact h (fun c' hc' ↦ perturbDigit_of_ne hc' j y)

theorem isStochasticMatrix_singleCoordGibbsMatrix {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) (T : ℝ) (c : Fin M × ↥(digitIndices n m)) :
    IsStochasticMatrix (singleCoordGibbsMatrix L_table T c) := by
  refine ⟨fun y z ↦ ?_, fun y ↦ ?_⟩
  · rw [singleCoordGibbsMatrix_apply]; split_ifs
    · exact annealedDigitProb_nonneg L_table T c y _
    · exact le_rfl
  · let S_y := (Finset.univ : Finset (Fin b)).image (fun j ↦ perturbDigit c j y)
    have h_zero : ∀ z ∈ (Finset.univ : Finset (DigitTable M b n m)), z ∉ S_y →
        singleCoordGibbsMatrix L_table T c y z = 0 := fun z _ hz ↦ by
      rw [singleCoordGibbsMatrix_apply]; split_ifs with h_off
      · exfalso; apply hz; rw [Finset.mem_image]
        refine ⟨z c.1 c.2, Finset.mem_univ _, ?_⟩
        funext k' i'; by_cases hc : (k', i') = c
        · obtain ⟨rfl, rfl⟩ := hc; exact perturbDigit_same (k', i') (z k' i') y
        · exact (perturbDigit_of_ne hc (z c.1 c.2) y).trans (h_off (k', i') hc).symm
      · rfl
    rw [← Finset.sum_subset (Finset.subset_univ S_y) h_zero,
      Finset.sum_image (fun _ _ _ _ h ↦ perturbDigit_injective c y h)]
    simpa [singleCoordGibbsMatrix_perturbDigit] using sum_annealedDigitProb hb L_table T c y

/-- Detailed balance (`IsReversibleMeasure`) for every single-coordinate Gibbs kernel `K_c` wrt
`gibbsDist` (`3.tex:279, 295`). -/
theorem isReversibleMeasure_singleCoordGibbsMatrix {M b n m : ℕ}
    (L_table : DigitTable M b n m → ℝ) (T : ℝ) (c : Fin M × ↥(digitIndices n m)) :
    IsReversibleMeasure (singleCoordGibbsMatrix L_table T c) (gibbsDist L_table T) := by
  intro y z
  by_cases h_off : ∀ c' : Fin M × ↥(digitIndices n m), c' ≠ c → z c'.1 c'.2 = y c'.1 c'.2
  · have h_symm : ∀ c' : Fin M × ↥(digitIndices n m), c' ≠ c → y c'.1 c'.2 = z c'.1 c'.2 :=
      fun c' hc' ↦ (h_off c' hc').symm
    have h_pert : ∀ j : Fin b, perturbDigit c j y = perturbDigit c j z := fun j ↦ by
      funext k' i'; by_cases hc : (k', i') = c
      · obtain ⟨rfl, rfl⟩ := hc; rw [perturbDigit_same, perturbDigit_same]
      · rw [perturbDigit_of_ne hc, perturbDigit_of_ne hc, h_symm (k', i') hc]
    have hy_eq : perturbDigit c (y c.1 c.2) z = y := by rw [← h_pert, perturbDigit_self]
    have hz_eq : perturbDigit c (z c.1 c.2) y = z := by rw [h_pert, perturbDigit_self]
    have hsum : ∑ x : Fin b, Real.exp (-(L_table (perturbDigit c x y) / T)) =
        ∑ x : Fin b, Real.exp (-(L_table (perturbDigit c x z) / T)) := by simp_rw [h_pert]
    rw [singleCoordGibbsMatrix_apply, singleCoordGibbsMatrix_apply]
    split_ifs
    simp only [gibbsDist_apply, annealedDigitProb_def, Finset.softmax_apply, hz_eq, hy_eq, hsum]
    ring
  · have h_nsymm : ¬ ∀ c' : Fin M × ↥(digitIndices n m), c' ≠ c → y c'.1 c'.2 = z c'.1 c'.2 :=
      fun h ↦ h_off fun c' hc' ↦ (h c' hc').symm
    rw [singleCoordGibbsMatrix_apply, singleCoordGibbsMatrix_apply]
    split_ifs
    ring

theorem isStationaryMeasure_singleCoordGibbsMatrix {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) (T : ℝ) (c : Fin M × ↥(digitIndices n m)) :
    IsStationaryMeasure (singleCoordGibbsMatrix L_table T c) (gibbsDist L_table T) :=
  (isReversibleMeasure_singleCoordGibbsMatrix L_table T c).isStationaryMeasure
    (isStochasticMatrix_singleCoordGibbsMatrix hb L_table T c)

/-- Random-scan Gibbs transition kernel uniformly averaging `singleCoordGibbsMatrix` over all
`M * digitDepth n m` digit coordinates (defaulting to `1` when `M = 0`). -/
noncomputable def randomScanGibbsMatrix {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ)
    (T : ℝ) : Matrix (DigitTable M b n m) (DigitTable M b n m) ℝ :=
  if M = 0 then 1
  else ((M * digitDepth n m : ℝ)⁻¹) • ∑ c : Fin M × ↥(digitIndices n m),
    singleCoordGibbsMatrix L_table T c

theorem randomScanGibbsMatrix_def {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ) :
    randomScanGibbsMatrix L_table T = if M = 0 then 1 else ((M * digitDepth n m : ℝ)⁻¹) •
      ∑ c : Fin M × ↥(digitIndices n m), singleCoordGibbsMatrix L_table T c := by rfl

theorem randomScanGibbsMatrix_of_pos {M b n m : ℕ} (hM : 0 < M)
    (L_table : DigitTable M b n m → ℝ) (T : ℝ) :
    randomScanGibbsMatrix L_table T = ((M * digitDepth n m : ℝ)⁻¹) •
      ∑ c : Fin M × ↥(digitIndices n m), singleCoordGibbsMatrix L_table T c := by
  simp [randomScanGibbsMatrix_def, hM.ne']

theorem isStochasticMatrix_randomScanGibbsMatrix {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) (T : ℝ) :
    IsStochasticMatrix (randomScanGibbsMatrix L_table T) := by
  by_cases hM : M = 0
  · subst hM
    have h1 : randomScanGibbsMatrix L_table T = 1 := by rw [randomScanGibbsMatrix_def]; simp
    rw [h1]; exact isStochasticMatrix_one
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    rw [randomScanGibbsMatrix_of_pos hM_pos]
    have h_card : Fintype.card (Fin M × ↥(digitIndices n m)) = M * digitDepth n m := by
      simp [Fintype.card_prod, Fintype.card_coe, card_digitIndices]
    have hN_pos : (0 : ℝ) < (M * digitDepth n m : ℝ) := by
      exact_mod_cast mul_pos hM_pos (digitDepth_pos n m)
    refine ⟨fun y z ↦ ?_, fun y ↦ ?_⟩
    · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun c _ ↦
        (isStochasticMatrix_singleCoordGibbsMatrix hb L_table T c).nonneg y z)
    · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h_inner : ∑ c : Fin M × ↥(digitIndices n m),
          ∑ z : DigitTable M b n m, singleCoordGibbsMatrix L_table T c y z =
          (M * digitDepth n m : ℝ) := by
        calc ∑ c : Fin M × ↥(digitIndices n m),
              ∑ z : DigitTable M b n m, singleCoordGibbsMatrix L_table T c y z
            = ∑ _c : Fin M × ↥(digitIndices n m), (1 : ℝ) := Finset.sum_congr rfl fun c _ ↦
                (isStochasticMatrix_singleCoordGibbsMatrix hb L_table T c).row_sum y
          _ = (M * digitDepth n m : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, h_card, nsmul_eq_mul, mul_one]; norm_cast
      rw [h_inner, inv_mul_cancel₀ hN_pos.ne']

theorem isReversibleMeasure_randomScanGibbsMatrix {M b n m : ℕ}
    (L_table : DigitTable M b n m → ℝ) (T : ℝ) :
    IsReversibleMeasure (randomScanGibbsMatrix L_table T) (gibbsDist L_table T) := by
  by_cases hM : M = 0
  · subst hM; intro x y; by_cases hxy : x = y
    · subst hxy; rfl
    · simp [randomScanGibbsMatrix_def, Matrix.one_apply_ne hxy, Matrix.one_apply_ne (Ne.symm hxy)]
  · rw [randomScanGibbsMatrix_of_pos (Nat.pos_of_ne_zero hM)]
    intro y z; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    simp_rw [mul_left_comm _ ((M * digitDepth n m : ℝ)⁻¹), ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦
      isReversibleMeasure_singleCoordGibbsMatrix L_table T c y z

theorem isStationaryMeasure_randomScanGibbsMatrix {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) (T : ℝ) :
    IsStationaryMeasure (randomScanGibbsMatrix L_table T) (gibbsDist L_table T) :=
  (isReversibleMeasure_randomScanGibbsMatrix L_table T).isStationaryMeasure
    (isStochasticMatrix_randomScanGibbsMatrix hb L_table T)

theorem randomScanGibbsMatrix_perturbDigit_ge {M b n m : ℕ} (hM : 0 < M) (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) (T : ℝ) (c : Fin M × ↥(digitIndices n m))
    (y : DigitTable M b n m) (j : Fin b) :
    ((M * digitDepth n m : ℝ)⁻¹) * annealedDigitProb L_table T c y j ≤
      randomScanGibbsMatrix L_table T y (perturbDigit c j y) := by
  rw [randomScanGibbsMatrix_of_pos hM, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using Finset.single_le_sum (f := fun c' ↦ singleCoordGibbsMatrix L_table T c' y
    (perturbDigit c j y)) (fun c' _ ↦
      (isStochasticMatrix_singleCoordGibbsMatrix hb L_table T c').nonneg _ _) (Finset.mem_univ c)

theorem randomScanGibbsMatrix_self_pos {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) (T : ℝ) (y : DigitTable M b n m) :
    0 < randomScanGibbsMatrix L_table T y y := by
  by_cases hM : M = 0
  · subst hM; simp [randomScanGibbsMatrix_def]
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    let c₀ : Fin M × ↥(digitIndices n m) := (⟨0, hM_pos⟩, ⟨0, zero_mem_digitIndices n m⟩)
    have h_step := randomScanGibbsMatrix_perturbDigit_ge hM_pos hb L_table T c₀ y (y c₀.1 c₀.2)
    rw [perturbDigit_self] at h_step
    have hN_pos : (0 : ℝ) < (M * digitDepth n m : ℝ) := by
      exact_mod_cast mul_pos hM_pos (digitDepth_pos n m)
    exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hN_pos)
      (annealedDigitProb_pos hb L_table T c₀ y (y c₀.1 c₀.2))) h_step

/-- Systematic coarse-to-fine coordinate-sweep Gibbs kernel `∏_{c ∈ schedule} K_c`. -/
noncomputable def sweepGibbsMatrix {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ) :
    Matrix (DigitTable M b n m) (DigitTable M b n m) ℝ :=
  ((digitCoordSchedule M n m).map (singleCoordGibbsMatrix L_table T)).prod

theorem sweepGibbsMatrix_def {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ) (T : ℝ) :
    sweepGibbsMatrix L_table T =
      ((digitCoordSchedule M n m).map (singleCoordGibbsMatrix L_table T)).prod := by rfl

private theorem isStochasticMatrix_listProd {S : Type*} [Fintype S] [DecidableEq S] :
    ∀ {Ps : List (Matrix S S ℝ)}, (∀ P ∈ Ps, IsStochasticMatrix P) → IsStochasticMatrix Ps.prod
  | [], _ => by simpa using isStochasticMatrix_one
  | P :: Ps, hPs => by
    rw [List.prod_cons]
    exact (hPs P List.mem_cons_self).mul
      (isStochasticMatrix_listProd fun Q hQ ↦ hPs Q (List.mem_cons_of_mem P hQ))

private theorem isStationaryMeasure_listProd {S : Type*} [Fintype S] [DecidableEq S]
    {π : S → ℝ} : ∀ {Ps : List (Matrix S S ℝ)}, (∀ P ∈ Ps, IsStationaryMeasure P π) →
      IsStationaryMeasure Ps.prod π
  | [], _ => by simp [isStationaryMeasure_iff]
  | P :: Ps, hPs => by
    rw [List.prod_cons, isStationaryMeasure_iff, ← Matrix.vecMul_vecMul,
      (isStationaryMeasure_iff P π).mp (hPs P List.mem_cons_self)]
    exact isStationaryMeasure_listProd fun Q hQ ↦ hPs Q (List.mem_cons_of_mem P hQ)

theorem isStochasticMatrix_sweepGibbsMatrix {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) (T : ℝ) :
    IsStochasticMatrix (sweepGibbsMatrix L_table T) := by
  rw [sweepGibbsMatrix_def]
  refine isStochasticMatrix_listProd fun P hP ↦ ?_
  rcases List.mem_map.mp hP with ⟨c, _, rfl⟩
  exact isStochasticMatrix_singleCoordGibbsMatrix hb L_table T c

theorem isStationaryMeasure_sweepGibbsMatrix {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) (T : ℝ) :
    IsStationaryMeasure (sweepGibbsMatrix L_table T) (gibbsDist L_table T) := by
  rw [sweepGibbsMatrix_def]
  refine isStationaryMeasure_listProd fun P hP ↦ ?_
  rcases List.mem_map.mp hP with ⟨c, _, rfl⟩
  exact isStationaryMeasure_singleCoordGibbsMatrix hb L_table T c

private theorem listProd_nonneg {S : Type*} [Fintype S] [DecidableEq S] :
    ∀ {Ps : List (Matrix S S ℝ)}, (∀ P ∈ Ps, ∀ u v, 0 ≤ P u v) → ∀ u v, 0 ≤ Ps.prod u v
  | [], _, u, v => by by_cases h : u = v <;> simp [h]
  | P :: Ps, hPs, u, v => by
    rw [List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (hPs P List.mem_cons_self u w)
      (listProd_nonneg (fun Q hQ ↦ hPs Q (List.mem_cons_of_mem P hQ)) w v)

private theorem listProd_coord_entry_ge {M b n m : ℕ}
    (Ps : List ((Fin M × ↥(digitIndices n m)) × Matrix (DigitTable M b n m) (DigitTable M b n m) ℝ))
    (h_nonneg : ∀ p ∈ Ps, ∀ u v, 0 ≤ p.2 u v) (α : ℕ → ℝ) (hα_nn : ∀ t, 0 ≤ α t)
    (h_step : ∀ (k : Fin Ps.length) (u : DigitTable M b n m) (j : Fin b),
      α k.1 ≤ Ps[k].2 u (perturbDigit Ps[k].1 j u))
    (y y' : DigitTable M b n m) (h_agree : ∀ c, c ∉ Ps.map Prod.fst → y c.1 c.2 = y' c.1 c.2) :
    (∏ k : Fin Ps.length, α k.1) ≤ (Ps.map Prod.snd).prod y y' := by
  induction Ps generalizing α y with
  | nil =>
    have hy : y = y' := by funext k i; exact h_agree (k, i) (by simp)
    subst hy; simp
  | cons p Ps ih =>
    rcases p with ⟨c, P⟩
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ]
    set z := perturbDigit c (y' c.1 c.2) y
    have hP_ge : α 0 ≤ P y z := by simpa using h_step ⟨0, Nat.succ_pos _⟩ y (y' c.1 c.2)
    have hz_agree : ∀ c', c' ∉ Ps.map Prod.fst → z c'.1 c'.2 = y' c'.1 c'.2 := fun c' hc' ↦ by
      by_cases hc : c' = c
      · subst hc; simp [z]
      · dsimp only [z]; rw [perturbDigit_of_ne hc]; exact h_agree c' (by simp [hc, hc'])
    have h_tail : (∏ k : Fin Ps.length, α (k.1 + 1)) ≤ (Ps.map Prod.snd).prod z y' := by
      refine ih (fun q hq ↦ h_nonneg q (List.mem_cons_of_mem _ hq))
        (fun t ↦ α (t + 1)) (fun t ↦ hα_nn (t + 1)) (fun k u j ↦ ?_) z hz_agree
      simpa using h_step ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ u j
    refine (mul_le_mul hP_ge h_tail (Finset.prod_nonneg fun k _ ↦ hα_nn (k.1 + 1))
      ((hα_nn 0).trans hP_ge)).trans ?_
    rw [Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun w ↦ P y w * (Ps.map Prod.snd).prod w y')
      (fun w _ ↦ mul_nonneg (h_nonneg (c, P) List.mem_cons_self y w) (listProd_nonneg
        (fun Q hQ ↦ by rcases List.mem_map.mp hQ with ⟨q, hq, rfl⟩
                       exact h_nonneg q (List.mem_cons_of_mem _ hq)) w y'))
      (Finset.mem_univ z)

/-- Uniform positive lower bound on every entry of `sweepGibbsMatrix` at temperature `T > 0`. -/
theorem sweepGibbsMatrix_entry_ge {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T Δ : ℝ} (hT : 0 < T)
    (hΔ : IsDigitOscillationBound L_table Δ) (y y' : DigitTable M b n m) :
    ((b : ℝ) ^ (M * digitDepth n m))⁻¹ *
        Real.exp (-(((M * digitDepth n m : ℕ) : ℝ) * Δ / T)) ≤
      sweepGibbsMatrix L_table T y y' := by
  let α₀ : ℝ := (b : ℝ)⁻¹ * Real.exp (-(Δ / T))
  let Ps := (digitCoordSchedule M n m).map (fun c ↦ (c, singleCoordGibbsMatrix L_table T c))
  have hPs_fst : Ps.map Prod.fst = digitCoordSchedule M n m := by simp [Ps, Function.comp_def]
  have hPs_snd : Ps.map Prod.snd =
      (digitCoordSchedule M n m).map (singleCoordGibbsMatrix L_table T) := by
    simp [Ps, Function.comp_def]
  have hPs_len : Ps.length = M * digitDepth n m := by simp [Ps]
  have h_bound := listProd_coord_entry_ge Ps
    (fun p hp u v ↦ by
      rcases List.mem_map.mp hp with ⟨c, _, rfl⟩
      exact (isStochasticMatrix_singleCoordGibbsMatrix hb L_table T c).nonneg u v)
    (fun _ ↦ α₀) (fun _ ↦ by dsimp [α₀]; positivity)
    (fun k u j ↦ by
      simp only [Fin.getElem_fin, Ps, List.getElem_map]
      rw [singleCoordGibbsMatrix_perturbDigit]
      exact annealedDigitProb_ge_inv_mul_exp hb L_table hT hΔ _ u j)
    y y' (fun c hc ↦ absurd (hPs_fst ▸ mem_digitCoordSchedule M n m c) hc)
  rw [hPs_snd, ← sweepGibbsMatrix_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hPs_len] at h_bound
  refine le_trans (le_of_eq ?_) h_bound
  dsimp [α₀]; rw [mul_pow, inv_pow, ← Real.exp_nat_mul]; congr 2; ring

theorem sweepGibbsMatrix_pos {M b n m : ℕ} (hb : 0 < b) (L_table : DigitTable M b n m → ℝ)
    {T : ℝ} (hT : 0 < T) (y y' : DigitTable M b n m) : 0 < sweepGibbsMatrix L_table T y y' := by
  let Δ := (Finset.univ : Finset (DigitTable M b n m × DigitTable M b n m)).sup'
    (by have := nonempty_digitTable (M := M) (n := n) (m := m) hb; exact Finset.univ_nonempty)
    (fun p ↦ L_table p.1 - L_table p.2)
  have hΔ : IsDigitOscillationBound L_table Δ := fun _ u j₁ j₂ ↦
    Finset.le_sup'
      (f := fun p : DigitTable M b n m × DigitTable M b n m ↦ L_table p.1 - L_table p.2)
      (Finset.mem_univ (perturbDigit _ j₁ u, perturbDigit _ j₂ u))
  exact lt_of_lt_of_le (by positivity) (sweepGibbsMatrix_entry_ge hb L_table hT hΔ y y')

theorem isPrimitive_sweepGibbsMatrix {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T : ℝ} (hT : 0 < T) :
    (sweepGibbsMatrix L_table T).IsPrimitive :=
  ⟨(isStochasticMatrix_sweepGibbsMatrix hb L_table T).nonneg, 1, zero_lt_one, fun y y' ↦ by
    simpa using sweepGibbsMatrix_pos hb L_table hT y y'⟩

theorem isIrreducible_sweepGibbsMatrix {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T : ℝ} (hT : 0 < T) :
    (sweepGibbsMatrix L_table T).IsIrreducible :=
  ((isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_sweepGibbsMatrix hb L_table hT)).1

theorem isAperiodic_sweepGibbsMatrix {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T : ℝ} (hT : 0 < T) :
    (sweepGibbsMatrix L_table T).IsAperiodic :=
  ((isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_sweepGibbsMatrix hb L_table hT)).2

/-- Uniform entrywise lower bound for an inhomogeneous block of `N = M * digitDepth n m`
random-scan Gibbs steps when all block temperatures satisfy `T_min ≤ T_seq (t₀ + idx)`. -/
theorem randomScanBlock_entry_ge {M b n m : ℕ} (hM : 0 < M) (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) (T_seq : ℕ → ℝ) (t₀ : ℕ) {T_min Δ : ℝ}
    (hT_min : 0 < T_min)
    (hT_le : ∀ idx < M * digitDepth n m, T_min ≤ T_seq (t₀ + idx))
    (hΔ : IsDigitOscillationBound L_table Δ) (y y' : DigitTable M b n m) :
    (((M * digitDepth n m * b : ℕ) : ℝ) ^ (M * digitDepth n m))⁻¹ *
        Real.exp (-(((M * digitDepth n m : ℕ) : ℝ) * Δ / T_min)) ≤
      ((List.range (M * digitDepth n m)).map
        (fun idx ↦ randomScanGibbsMatrix L_table (T_seq (t₀ + idx)))).prod y y' := by
  let N := M * digitDepth n m
  let α₀ : ℝ := (N : ℝ)⁻¹ * ((b : ℝ)⁻¹ * Real.exp (-(Δ / T_min)))
  let Ps := List.zipWith (fun c idx ↦ (c, randomScanGibbsMatrix L_table (T_seq (t₀ + idx))))
    (digitCoordSchedule M n m) (List.range N)
  have h_len : (digitCoordSchedule M n m).length = (List.range N).length := by simp [N]
  have hPs_len : Ps.length = N := by simp [Ps, N]
  have hPs_fst : Ps.map Prod.fst = digitCoordSchedule M n m := by
    refine List.ext_getElem (by simp [Ps, h_len]) fun idx h₁ h₂ ↦ by simp [Ps]
  have hPs_snd : Ps.map Prod.snd =
      (List.range N).map (fun idx ↦ randomScanGibbsMatrix L_table (T_seq (t₀ + idx))) := by
    refine List.ext_getElem (by simp [Ps, h_len]) fun idx h₁ h₂ ↦ by simp [Ps]
  have h_nonneg_Δ : 0 ≤ Δ := isDigitOscillationBound_nonneg hM hb hΔ
  have h_bound := listProd_coord_entry_ge Ps
    (fun p hp u v ↦ by
      rcases List.mem_iff_getElem.mp hp with ⟨idx, _, rfl⟩
      simp only [Ps, List.getElem_zipWith]
      exact (isStochasticMatrix_randomScanGibbsMatrix hb L_table _).nonneg u v)
    (fun _ ↦ α₀) (fun _ ↦ by dsimp [α₀]; positivity)
    (fun k u j ↦ by
      have hk : k.1 < N := hPs_len ▸ k.2
      have hk_sched : k.1 < (digitCoordSchedule M n m).length := by simpa [N] using hk
      simp only [Fin.getElem_fin, Ps, List.getElem_zipWith, List.getElem_range]
      have h_step := randomScanGibbsMatrix_perturbDigit_ge hM hb L_table (T_seq (t₀ + k.1))
        ((digitCoordSchedule M n m)[k.1]'hk_sched) u j
      have hT_k : 0 < T_seq (t₀ + k.1) := lt_of_lt_of_le hT_min (hT_le k.1 hk)
      have h_prob := annealedDigitProb_ge_inv_mul_exp hb L_table hT_k hΔ
        ((digitCoordSchedule M n m)[k.1]'hk_sched) u j
      have h_exp : Real.exp (-(Δ / T_min)) ≤ Real.exp (-(Δ / T_seq (t₀ + k.1))) :=
        Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left h_nonneg_Δ hT_min
          (hT_le k.1 hk)))
      have h_prob' : (b : ℝ)⁻¹ * Real.exp (-(Δ / T_min)) ≤
          annealedDigitProb L_table (T_seq (t₀ + k.1))
            ((digitCoordSchedule M n m)[k.1]'hk_sched) u j :=
        (mul_le_mul_of_nonneg_left h_exp (by positivity)).trans h_prob
      have hN_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
      have h_step' : (N : ℝ)⁻¹ * annealedDigitProb L_table (T_seq (t₀ + k.1))
          ((digitCoordSchedule M n m)[k.1]'hk_sched) u j ≤
          randomScanGibbsMatrix L_table (T_seq (t₀ + k.1)) u
            (perturbDigit ((digitCoordSchedule M n m)[k.1]'hk_sched) j u) := by
        simpa [N, Nat.cast_mul] using h_step
      exact (mul_le_mul_of_nonneg_left h_prob' hN_nn).trans h_step')
    y y' (fun c hc ↦ absurd (hPs_fst ▸ mem_digitCoordSchedule M n m c) hc)
  rw [hPs_snd, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hPs_len] at h_bound
  refine le_trans (le_of_eq ?_) h_bound
  dsimp [α₀, N]
  rw [mul_pow, mul_pow, inv_pow, inv_pow, ← Real.exp_nat_mul]
  push_cast; rw [mul_pow, mul_inv, mul_assoc]; congr 2; ring

theorem pow_randomScanGibbsMatrix_pos {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T : ℝ} (hT : 0 < T) (y y' : DigitTable M b n m) :
    0 < (randomScanGibbsMatrix L_table T ^ (max 1 (M * digitDepth n m))) y y' := by
  by_cases hM : M = 0
  · subst hM; have hy : y = y' := by funext k; exact Fin.elim0 k
    subst hy; simp [randomScanGibbsMatrix_def]
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have hN_pos : 1 ≤ M * digitDepth n m := Nat.mul_pos hM_pos (digitDepth_pos n m)
    rw [max_eq_right hN_pos]
    let Δ := (Finset.univ : Finset (DigitTable M b n m × DigitTable M b n m)).sup'
      (by have := nonempty_digitTable (M := M) (n := n) (m := m) hb; exact Finset.univ_nonempty)
      (fun p ↦ L_table p.1 - L_table p.2)
    have hΔ : IsDigitOscillationBound L_table Δ := fun _ u j₁ j₂ ↦
      Finset.le_sup'
        (f := fun p : DigitTable M b n m × DigitTable M b n m ↦ L_table p.1 - L_table p.2)
        (Finset.mem_univ (perturbDigit _ j₁ u, perturbDigit _ j₂ u))
    have h_prod := randomScanBlock_entry_ge hM_pos hb L_table (fun _ ↦ T) 0 hT (fun _ _ ↦ le_rfl)
      hΔ y y'
    have h_eq : ((List.range (M * digitDepth n m)).map
        (fun _ ↦ randomScanGibbsMatrix L_table T)).prod =
        randomScanGibbsMatrix L_table T ^ (M * digitDepth n m) := by
      simp [List.map_const', List.prod_replicate]
    rw [h_eq] at h_prod
    have hN_real : (0 : ℝ) < ((M * digitDepth n m * b : ℕ) : ℝ) := by
      exact_mod_cast mul_pos (mul_pos hM_pos (digitDepth_pos n m)) hb
    exact lt_of_lt_of_le (by positivity) h_prod

theorem isPrimitive_randomScanGibbsMatrix {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T : ℝ} (hT : 0 < T) :
    (randomScanGibbsMatrix L_table T).IsPrimitive :=
  ⟨(isStochasticMatrix_randomScanGibbsMatrix hb L_table T).nonneg, max 1 (M * digitDepth n m),
    Nat.succ_le_iff.mp (le_max_left 1 _), pow_randomScanGibbsMatrix_pos hb L_table hT⟩

theorem isIrreducible_randomScanGibbsMatrix {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T : ℝ} (hT : 0 < T) :
    (randomScanGibbsMatrix L_table T).IsIrreducible :=
  ((isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_randomScanGibbsMatrix hb L_table hT)).1

theorem isAperiodic_randomScanGibbsMatrix {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T : ℝ} (hT : 0 < T) :
    (randomScanGibbsMatrix L_table T).IsAperiodic :=
  ((isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_randomScanGibbsMatrix hb L_table hT)).2

/-- Lemma 2 (`lemma:annealing_conditions`, `3.tex:273-298`): finite state space of cardinality
`b^{M(n+m+1)}`, strictly positive softmax candidate probabilities, irreducibility, aperiodicity,
primitivity, Gibbs stationarity, and single-coordinate / random-scan detailed balance. -/
theorem annealing_conditions_satisfied {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T : ℝ} (hT : 0 < T) :
    Fintype.card (DigitTable M b n m) = b ^ (M * digitDepth n m) ∧
      (∀ c y j, 0 < annealedDigitProb L_table T c y j) ∧
      IsStochasticMatrix (randomScanGibbsMatrix L_table T) ∧
      (randomScanGibbsMatrix L_table T).IsIrreducible ∧
      (randomScanGibbsMatrix L_table T).IsAperiodic ∧
      (randomScanGibbsMatrix L_table T).IsPrimitive ∧
      IsReversibleMeasure (randomScanGibbsMatrix L_table T) (gibbsDist L_table T) ∧
      IsStationaryMeasure (randomScanGibbsMatrix L_table T) (gibbsDist L_table T) ∧
      IsStochasticMatrix (sweepGibbsMatrix L_table T) ∧
      (sweepGibbsMatrix L_table T).IsIrreducible ∧
      (sweepGibbsMatrix L_table T).IsAperiodic ∧
      (sweepGibbsMatrix L_table T).IsPrimitive ∧
      IsStationaryMeasure (sweepGibbsMatrix L_table T) (gibbsDist L_table T) :=
  ⟨card_digitTable M b n m, fun c y j ↦ annealedDigitProb_pos hb L_table T c y j,
    isStochasticMatrix_randomScanGibbsMatrix hb L_table T,
    isIrreducible_randomScanGibbsMatrix hb L_table hT,
    isAperiodic_randomScanGibbsMatrix hb L_table hT,
    isPrimitive_randomScanGibbsMatrix hb L_table hT,
    isReversibleMeasure_randomScanGibbsMatrix L_table T,
    isStationaryMeasure_randomScanGibbsMatrix hb L_table T,
    isStochasticMatrix_sweepGibbsMatrix hb L_table T,
    isIrreducible_sweepGibbsMatrix hb L_table hT,
    isAperiodic_sweepGibbsMatrix hb L_table hT,
    isPrimitive_sweepGibbsMatrix hb L_table hT,
    isStationaryMeasure_sweepGibbsMatrix hb L_table T⟩

/-- Counterexample (`3.tex:279, 295`, Lemma 2): although each
single-coordinate kernel is reversible wrt `gibbsDist`, the systematic coordinate sweep
`sweepGibbsMatrix` is Gibbs-stationary yet fails detailed balance in general. -/
theorem sweepGibbsMatrix_not_reversible_counterexample :
    let i₁ : ↥(digitIndices 1 0) := ⟨1, by rw [mem_digitIndices]; omega⟩
    let i₀ : ↥(digitIndices 1 0) := ⟨0, by rw [mem_digitIndices]; omega⟩
    let L_table : DigitTable 1 2 1 0 → ℝ := fun y ↦ if y 0 i₁ = 1 ∧ y 0 i₀ = 0 then 1 else 0
    IsStochasticMatrix (sweepGibbsMatrix L_table 1) ∧
      IsStationaryMeasure (sweepGibbsMatrix L_table 1) (gibbsDist L_table 1) ∧
      ¬ IsReversibleMeasure (sweepGibbsMatrix L_table 1) (gibbsDist L_table 1) := by
  intro i₁ i₀ L_table
  refine ⟨isStochasticMatrix_sweepGibbsMatrix (by decide) L_table 1,
    isStationaryMeasure_sweepGibbsMatrix (by decide) L_table 1, fun hrev ↦ ?_⟩
  let y₀₀ : DigitTable 1 2 1 0 := fun _ _ ↦ 0
  let y₁₀ : DigitTable 1 2 1 0 := perturbDigit (0, i₁) 1 y₀₀
  let y₀₁ : DigitTable 1 2 1 0 := perturbDigit (0, i₀) 1 y₀₀
  let y₁₁ : DigitTable 1 2 1 0 := perturbDigit (0, i₀) 1 y₁₀
  have h_ne_i : i₀ ≠ i₁ := fun h ↦ by have := congr_arg Subtype.val h; norm_num [i₀, i₁] at this
  have h_cases : ∀ j : ↥(digitIndices 1 0), j = i₁ ∨ j = i₀ := fun j ↦ by
    rcases j with ⟨z, hz⟩; rw [mem_digitIndices] at hz
    rcases (by omega : z = 1 ∨ z = 0) with rfl | rfl
    · left; apply Subtype.ext; rfl
    · right; apply Subtype.ext; rfl
  have hsched : digitCoordSchedule 1 1 0 = [(0, i₁), (0, i₀)] := by
    have hd : digitDepth 1 0 = 2 := by rw [digitDepth_def]
    have hfr : List.finRange 1 = [0] := rfl
    have hlo : digitLayerOrder 1 0 = [i₁, i₀] := by
      refine List.ext_getElem (by simp [digitLayerOrder, hd]) fun idx h₁ h₂ ↦ ?_
      have hidx : idx < 2 := by simpa [digitLayerOrder, hd] using h₁
      rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl <;>
        apply Subtype.ext <;> simp [digitLayerOrder, layerOfStep_def, i₁, i₀]
    rw [digitCoordSchedule, hlo, hfr]; rfl
  have hsweep : sweepGibbsMatrix L_table 1 =
      singleCoordGibbsMatrix L_table 1 (0, i₁) * singleCoordGibbsMatrix L_table 1 (0, i₀) := by
    rw [sweepGibbsMatrix_def, hsched, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one]
  have hL₀₀ : L_table y₀₀ = 0 := by simp [L_table, y₀₀]
  have hL₀₁ : L_table y₀₁ = 0 := by simp [L_table, y₀₁, y₀₀, perturbDigit_apply, h_ne_i.symm]
  have hL₁₀ : L_table y₁₀ = 1 := by simp [L_table, y₁₀, y₀₀, perturbDigit_apply, h_ne_i]
  have hL₁₁ : L_table y₁₁ = 0 := by simp [L_table, y₁₁, y₁₀, perturbDigit_apply]
  have hg_eq : gibbsDist L_table 1 y₀₀ = gibbsDist L_table 1 y₁₁ := by
    simp only [gibbsDist_apply, hL₀₀, hL₁₁]
  have hK₀₁_zero : ∀ w : DigitTable 1 2 1 0, w ≠ y₁₀ →
      singleCoordGibbsMatrix L_table 1 (0, i₁) y₀₀ w *
        singleCoordGibbsMatrix L_table 1 (0, i₀) w y₁₁ = 0 := fun w hw ↦ by
    rw [singleCoordGibbsMatrix_apply, singleCoordGibbsMatrix_apply]
    split_ifs with h1 h2
    · exfalso; apply hw; funext k j; fin_cases k
      rcases h_cases j with rfl | rfl
      · have := h2 (0, i₁) (fun h ↦ h_ne_i.symm (Prod.ext_iff.mp h).2)
        simpa [y₁₀, y₁₁, y₀₀, perturbDigit_apply, h_ne_i] using this.symm
      · have := h1 (0, i₀) (fun h ↦ h_ne_i (Prod.ext_iff.mp h).2)
        simpa [y₁₀, y₀₀, perturbDigit_apply, h_ne_i] using this
    all_goals ring
  have hK₁₀_zero : ∀ w : DigitTable 1 2 1 0, w ≠ y₀₁ →
      singleCoordGibbsMatrix L_table 1 (0, i₁) y₁₁ w *
        singleCoordGibbsMatrix L_table 1 (0, i₀) w y₀₀ = 0 := fun w hw ↦ by
    rw [singleCoordGibbsMatrix_apply, singleCoordGibbsMatrix_apply]
    split_ifs with h1 h2
    · exfalso; apply hw; funext k j; fin_cases k
      rcases h_cases j with rfl | rfl
      · have := h2 (0, i₁) (fun h ↦ h_ne_i.symm (Prod.ext_iff.mp h).2)
        simpa [y₀₁, y₀₀, perturbDigit_apply, h_ne_i.symm] using this.symm
      · have := h1 (0, i₀) (fun h ↦ h_ne_i (Prod.ext_iff.mp h).2)
        simpa [y₀₁, y₁₁, y₁₀, y₀₀, perturbDigit_apply, h_ne_i] using this
    all_goals ring
  have h_fwd : sweepGibbsMatrix L_table 1 y₀₀ y₁₁ =
      Real.exp (-1) / (1 + Real.exp (-1)) ^ 2 := by
    rw [hsweep, Matrix.mul_apply, Finset.sum_eq_single y₁₀ (fun w _ hw ↦ hK₀₁_zero w hw)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hy₁₁_eq : y₁₁ = perturbDigit (0, i₀) 1 y₁₀ := rfl
    have h₁ : singleCoordGibbsMatrix L_table 1 (0, i₁) y₀₀ y₁₀ =
        Real.exp (-1) / (1 + Real.exp (-1)) := by
      rw [show y₁₀ = perturbDigit (0, i₁) 1 y₀₀ from rfl, singleCoordGibbsMatrix_perturbDigit,
        annealedDigitProb_def, Finset.softmax_apply, Fin.sum_univ_two]
      have hp0 : perturbDigit (0, i₁) 0 y₀₀ = y₀₀ := by
        funext k j; fin_cases k; simp [y₀₀, perturbDigit_apply]
      have hp1 : perturbDigit (0, i₁) 1 y₀₀ = y₁₀ := rfl
      simp [hp0, hp1, hL₀₀, hL₁₀]
    have h₂ : singleCoordGibbsMatrix L_table 1 (0, i₀) y₁₀ y₁₁ = 1 / (1 + Real.exp (-1)) := by
      rw [hy₁₁_eq, singleCoordGibbsMatrix_perturbDigit, annealedDigitProb_def, Finset.softmax_apply,
        Fin.sum_univ_two]
      have hp0 : perturbDigit (0, i₀) 0 y₁₀ = y₁₀ := by
        funext k j; fin_cases k; rcases h_cases j with rfl | rfl <;>
          simp [y₁₀, y₀₀, perturbDigit_apply, h_ne_i, h_ne_i.symm]
      have hp1 : perturbDigit (0, i₀) 1 y₁₀ = y₁₁ := hy₁₁_eq.symm
      simp [hp0, hp1, hL₁₀, hL₁₁]; ring
    rw [h₁, h₂]; field_simp
  have h_bwd : sweepGibbsMatrix L_table 1 y₁₁ y₀₀ = 1 / 4 := by
    rw [hsweep, Matrix.mul_apply, Finset.sum_eq_single y₀₁ (fun w _ hw ↦ hK₁₀_zero w hw)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hy₀₁_eq : y₀₁ = perturbDigit (0, i₁) 0 y₁₁ := by
      funext k j; fin_cases k; rcases h_cases j with rfl | rfl <;>
        simp [y₀₁, y₁₁, y₁₀, y₀₀, perturbDigit_apply, h_ne_i, h_ne_i.symm]
    have hy₀₀_eq : y₀₀ = perturbDigit (0, i₀) 0 y₀₁ := by
      funext k j; fin_cases k; rcases h_cases j with rfl | rfl <;>
        simp [y₀₁, y₀₀, perturbDigit_apply, h_ne_i.symm]
    have h₁ : singleCoordGibbsMatrix L_table 1 (0, i₁) y₁₁ y₀₁ = 1 / 2 := by
      rw [hy₀₁_eq, singleCoordGibbsMatrix_perturbDigit, annealedDigitProb_def, Finset.softmax_apply,
        Fin.sum_univ_two]
      have hp0 : perturbDigit (0, i₁) 0 y₁₁ = y₀₁ := hy₀₁_eq.symm
      have hp1 : perturbDigit (0, i₁) 1 y₁₁ = y₁₁ := by
        funext k j; fin_cases k; rcases h_cases j with rfl | rfl <;>
          simp [y₁₁, y₁₀, perturbDigit_apply, h_ne_i, h_ne_i.symm]
      simp [hp0, hp1, hL₀₁, hL₁₁]; norm_num
    have h₂ : singleCoordGibbsMatrix L_table 1 (0, i₀) y₀₁ y₀₀ = 1 / 2 := by
      rw [hy₀₀_eq, singleCoordGibbsMatrix_perturbDigit, annealedDigitProb_def, Finset.softmax_apply,
        Fin.sum_univ_two]
      have hp0 : perturbDigit (0, i₀) 0 y₀₁ = y₀₀ := hy₀₀_eq.symm
      have hp1 : perturbDigit (0, i₀) 1 y₀₁ = y₀₁ := by
        funext k j; fin_cases k; rcases h_cases j with rfl | rfl <;>
          simp [y₀₁, perturbDigit_apply, h_ne_i.symm]
      simp [hp0, hp1, hL₀₀, hL₀₁]; norm_num
    rw [h₁, h₂]; norm_num
  have h_bal := hrev y₀₀ y₁₁
  rw [← hg_eq] at h_bal
  have hg_pos : 0 < gibbsDist L_table 1 y₀₀ := gibbsDist_pos (by decide) L_table 1 y₀₀
  have h_eq := mul_left_cancel₀ hg_pos.ne' h_bal
  rw [h_fwd, h_bwd] at h_eq
  have h_pos_den : 0 < (1 + Real.exp (-1)) ^ 2 := by positivity
  have h_exp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h_sq : 0 < (1 - Real.exp (-1)) ^ 2 := sq_pos_of_pos (sub_pos.mpr h_exp_lt)
  field_simp at h_eq; linarith

end Papers.arxiv_2507_00065
