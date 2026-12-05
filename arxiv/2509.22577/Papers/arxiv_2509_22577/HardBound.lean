module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Matthew Kwan, Lisa Sauermann,
   "Exponential anticoncentration of the permanent", arXiv:2509.22577,
   https://arxiv.org/abs/2509.22577. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22577.EasyBounds
public import Papers.arxiv_2509_22577.RelativeAnticoncentration

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hard Anticoncentration Bound (`lem:hard-bound`)

Formalizes Section 4 (`claim:step-2`, `lem:hard-bound`) of `arXiv:2509.22577`:
1. Monotonicity (`hard_bound_mono`), row measures (`topLaw`, `midLaw`, `botLaw`), and the
   star-matrix `A^*` construction (`starRow`, `starMat`, `starMat_permanent_eq`).
2. Step 1: bipartite pruning and parental bound (`bonus_2s`, `comb_of_first_two`).
3. Step 2: application of `relative_assumption_avg` (`claim_step_two`).
4. Step 3: recursive bound on `starMat` (`starMat_prob_le`).
5. Main lemma `lem:hard-bound` (`hard_bound`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_22577

/-! ### 1. Monotonicity, Row Measures, and Star-Matrix Construction (`A^*`) -/

section StarMatrix

/-- First inequality of `lem:hard-bound`: decreasing `α` from `α / (4 * s)` to `0` enlarges
`eventGoodZ Afix z (s - 1)`, hence shrinks its intersection with `eventGoodZ Afix 0 s α`. -/
theorem hard_bound_mono {p : ℝ} {n T : ℕ} (s : ℕ) {α : ℝ} (hα : 0 < α) (z : ℝ)
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) {μ : Fin n → Fin (n + T) → Measure ℝ}
    (hμ : IsValidEntryLaws p μ) :
    (matLaw μ).real ((eventGoodZ Afix z (s - 1) 0)ᶜ ∩ eventGoodZ Afix 0 s α) ≤
      (matLaw μ).real ((eventGoodZ Afix z (s - 1) (α / (4 * s)))ᶜ ∩ eventGoodZ Afix 0 s α) := by
  have := isProbabilityMeasure_matLaw hμ
  exact measureReal_mono (Set.inter_subset_inter_left _ (Set.compl_subset_compl.mpr
    (eventGoodZ_mono_alpha Afix z (s - 1) (div_nonneg hα.le (by positivity)))))

/-- Order embedding of `Fin (n - J.card)` onto the remaining columns `Finset.univ \ J`. -/
def complColEmb {n : ℕ} (J : Finset (Fin n)) : Fin (n - J.card) ↪o Fin n :=
  (Finset.univ \ J).orderEmbOfFin (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin])

/-- Definitional unfolding of `complColEmb`. -/
theorem complColEmb_def {n : ℕ} (J : Finset (Fin n)) :
    complColEmb J = (Finset.univ \ J).orderEmbOfFin (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]) := by rfl

/-- Values of `complColEmb J` lie in `Finset.univ \ J`. -/
theorem complColEmb_mem_sdiff {n : ℕ} (J : Finset (Fin n)) (r : Fin (n - J.card)) :
    complColEmb J r ∈ Finset.univ \ J := by
  rw [complColEmb_def]; exact Finset.orderEmbOfFin_mem _ _ r

/-- Values of `complColEmb J` do not lie in `J`. -/
theorem complColEmb_notMem {n : ℕ} (J : Finset (Fin n)) (r : Fin (n - J.card)) :
    complColEmb J r ∉ J := (Finset.mem_sdiff.mp (complColEmb_mem_sdiff J r)).2

/-- The image of `Finset.univ` under `complColEmb J` is `Finset.univ \ J`. -/
theorem image_complColEmb {n : ℕ} (J : Finset (Fin n)) :
    Finset.univ.image (complColEmb J) = Finset.univ \ J := by
  rw [complColEmb_def]; exact Finset.image_orderEmbOfFin_univ _ _

/-- Product law on the first `n - s` rows of `Arand`. -/
def topLaw {n T : ℕ} (s : ℕ) (μ : Fin n → Fin (n + T) → Measure ℝ) :
    Measure (Fin (n - s) → Fin (n + T) → ℝ) := Measure.pi fun i : Fin (n - s) ↦
  Measure.pi fun j ↦ μ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n s)⟩ j

/-- Definitional unfolding of `topLaw`. -/
theorem topLaw_def {n T : ℕ} (s : ℕ) (μ : Fin n → Fin (n + T) → Measure ℝ) :
    topLaw s μ = Measure.pi fun i : Fin (n - s) ↦
      Measure.pi fun j ↦ μ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n s)⟩ j := by rfl

/-- `topLaw s μ` is a probability measure under `IsValidEntryLaws p μ`. -/
theorem isProbabilityMeasure_topLaw {p : ℝ} {n T : ℕ} (s : ℕ)
    {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ) :
    IsProbabilityMeasure (topLaw s μ) := by
  have := ((isValidEntryLaws_iff p μ).mp hμ).1; rw [topLaw_def]; infer_instance

/-- Product law on the `(n - s)`-th row of `Arand`. -/
def midLaw {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    (μ : Fin n → Fin (n + T) → Measure ℝ) : Measure (Fin (n + T) → ℝ) :=
  Measure.pi fun j ↦ μ ⟨n - s, by omega⟩ j

/-- Definitional unfolding of `midLaw`. -/
theorem midLaw_def {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    (μ : Fin n → Fin (n + T) → Measure ℝ) :
    midLaw s hs hsn μ = Measure.pi fun j ↦ μ ⟨n - s, by omega⟩ j := by rfl

/-- `midLaw s hs hsn μ` is a probability measure under `IsValidEntryLaws p μ`. -/
theorem isProbabilityMeasure_midLaw {p : ℝ} {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ) :
    IsProbabilityMeasure (midLaw s hs hsn μ) := by
  have := ((isValidEntryLaws_iff p μ).mp hμ).1; rw [midLaw_def]; infer_instance

/-- Product law on the trailing `s - 1` rows of `Arand`. -/
def botLaw {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    (μ : Fin n → Fin (n + T) → Measure ℝ) : Measure (Fin (s - 1) → Fin (n + T) → ℝ) :=
  Measure.pi fun k : Fin (s - 1) ↦ Measure.pi fun j ↦ μ ⟨n - s + 1 + k.1, by omega⟩ j

/-- Definitional unfolding of `botLaw`. -/
theorem botLaw_def {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    (μ : Fin n → Fin (n + T) → Measure ℝ) :
    botLaw s hs hsn μ = Measure.pi fun k : Fin (s - 1) ↦
      Measure.pi fun j ↦ μ ⟨n - s + 1 + k.1, by omega⟩ j := by rfl

/-- `botLaw s hs hsn μ` is a probability measure under `IsValidEntryLaws p μ`. -/
theorem isProbabilityMeasure_botLaw {p : ℝ} {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ) :
    IsProbabilityMeasure (botLaw s hs hsn μ) := by
  have := ((isValidEntryLaws_iff p μ).mp hμ).1; rw [botLaw_def]; infer_instance

/-- Pushing `matLaw μ` forward along `splitMatEquiv` gives
`(topLaw s μ).prod ((midLaw s hs hsn μ).prod (botLaw s hs hsn μ))`. -/
theorem map_splitMatEquiv_matLaw_eq {n T : ℕ} (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    (μ : Fin n → Fin (n + T) → Measure ℝ) (hprob : ∀ i j, IsProbabilityMeasure (μ i j)) :
    (matLaw μ).map (splitMatEquiv s hs hsn) =
      (topLaw s μ).prod ((midLaw s hs hsn μ).prod (botLaw s hs hsn μ)) := by
  rw [map_splitMatEquiv_matLaw s hs hsn μ hprob, topLaw_def, midLaw_def, botLaw_def]

/-- The modified `(n - s)`-th row of `A^*`: `ξ c - ξ' c` on `(K₀.map (complColEmb J)).map
(Fin.castAddEmb T)` and `0` elsewhere (in particular on all trailing `T` columns). -/
def starRow {n T : ℕ} (J : Finset (Fin n)) (K₀ : Finset (Fin (n - J.card)))
    (ξ ξ' : Fin (n + T) → ℝ) : Fin (n + T) → ℝ := fun c ↦
  if c ∈ (K₀.map (complColEmb J).toEmbedding).map (Fin.castAddEmb T) then ξ c - ξ' c else 0

/-- Definitional unfolding of `starRow`. -/
theorem starRow_def {n T : ℕ} (J : Finset (Fin n)) (K₀ : Finset (Fin (n - J.card)))
    (ξ ξ' : Fin (n + T) → ℝ) : starRow J K₀ ξ ξ' = fun c ↦
      if c ∈ (K₀.map (complColEmb J).toEmbedding).map (Fin.castAddEmb T) then ξ c - ξ' c else 0 :=
  by rfl

/-- Entrywise evaluation of `starRow`. -/
@[simp] theorem starRow_apply {n T : ℕ} (J : Finset (Fin n)) (K₀ : Finset (Fin (n - J.card)))
    (ξ ξ' : Fin (n + T) → ℝ) (c : Fin (n + T)) : starRow J K₀ ξ ξ' c =
      if c ∈ (K₀.map (complColEmb J).toEmbedding).map (Fin.castAddEmb T) then ξ c - ξ' c else 0 :=
  by rfl

/-- `starRow` vanishes on all trailing `T` columns `Fin.natAdd n k`. -/
theorem starRow_natAdd {n T : ℕ} (J : Finset (Fin n)) (K₀ : Finset (Fin (n - J.card)))
    (ξ ξ' : Fin (n + T) → ℝ) (k : Fin T) : starRow J K₀ ξ ξ' (Fin.natAdd n k) = 0 := by
  rw [starRow_apply, ite_eq_right_iff]; intro hm
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Fin.castAddEmb_apply] at hm
  rcases hm with ⟨_, _, hc⟩
  have hv := congr_arg Fin.val hc; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

/-- `starRow` evaluated at `Fin.castAddEmb T (complColEmb J r)` equals `ξ - ξ'` iff `r ∈ K₀`. -/
theorem starRow_castAdd_compl {n T : ℕ} (J : Finset (Fin n))
    (K₀ : Finset (Fin (n - J.card))) (ξ ξ' : Fin (n + T) → ℝ) (r : Fin (n - J.card)) :
    starRow J K₀ ξ ξ' (Fin.castAddEmb T (complColEmb J r)) = if r ∈ K₀ then
      ξ (Fin.castAddEmb T (complColEmb J r)) - ξ' (Fin.castAddEmb T (complColEmb J r))
    else 0 := by
  rw [starRow_apply]
  have hm : Fin.castAddEmb T (complColEmb J r) ∈
      (K₀.map (complColEmb J).toEmbedding).map (Fin.castAddEmb T) ↔ r ∈ K₀ := by
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨_, hb, hab⟩, ha⟩ ↦
      ((complColEmb J).injective (hab.trans ((Fin.castAddEmb T).injective ha))) ▸ hb,
      fun hr ↦ ⟨complColEmb J r, ⟨r, hr, rfl⟩, rfl⟩⟩
  simp_rw [hm]

/-- The matrix `A^*` obtained from `minorMat_colSubset (concatMat Afix ...) J` by replacing row
`n - s` with `starRow J K₀ ξ ξ'` (and rows `> n - s` with `0`). -/
def starMat {n T : ℕ} (s : ℕ)
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (top : Fin (n - s) → Fin (n + T) → ℝ)
    (J : Finset (Fin n)) (K₀ : Finset (Fin (n - J.card))) (ξ ξ' : Fin (n + T) → ℝ) :
    Matrix (Fin (n + T - (J.map (Fin.castAddEmb T)).card))
      (Fin (n + T - (J.map (Fin.castAddEmb T)).card)) ℝ :=
  minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top (starRow J K₀ ξ ξ') 0))) J

/-- Definitional unfolding of `starMat`. -/
theorem starMat_def {n T : ℕ} (s : ℕ)
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (top : Fin (n - s) → Fin (n + T) → ℝ)
    (J : Finset (Fin n)) (K₀ : Finset (Fin (n - J.card))) (ξ ξ' : Fin (n + T) → ℝ) :
    starMat s Afix top J K₀ ξ ξ' = minorMat_colSubset
      (concatMat Afix (Matrix.of (joinRows s top (starRow J K₀ ξ ξ') 0))) J := by rfl

private lemma matrix_of_joinRows_eq_updateRow {n T : ℕ} {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    (top : Fin (n - s) → Fin (n + T) → ℝ) (ξ : Fin (n + T) → ℝ) :
    Matrix.of (joinRows s top ξ 0) =
      (Matrix.of (joinRows s top 0 0)).updateRow ⟨n - s, by omega⟩ ξ := by
  ext r c; rw [Matrix.of_apply, Matrix.updateRow_apply]
  by_cases hr : r = ⟨n - s, by omega⟩
  · subst hr; simp [joinRows_mid]
  · simp only [hr, ↓reduceIte, Matrix.of_apply]
    have h := congr_fun (congr_fun (update_joinRows_mid hs hsn top 0 ξ 0) r) c
    rw [Function.update_of_ne hr ξ (joinRows s top 0 0)] at h; exact h.symm

/-- Expansion of `(starMat ...).permanent` as the linear combination over `r ∈ K₀` of
`(minorMat_colSubset A₀ (insert (complColEmb J r) J)).permanent * (ξ - ξ')`. -/
theorem starMat_permanent_eq {n T s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (top : Fin (n - s) → Fin (n + T) → ℝ)
    {J : Finset (Fin n)} (hJcard : J.card = s - 1) (K₀ : Finset (Fin (n - J.card)))
    (ξ ξ' : Fin (n + T) → ℝ) :
    (starMat s Afix top J K₀ ξ ξ').permanent =
      ∑ r ∈ K₀, (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top 0 0)))
        (insert (complColEmb J r) J)).permanent *
        (ξ (Fin.castAddEmb T (complColEmb J r)) - ξ' (Fin.castAddEmb T (complColEmb J r))) := by
  let A₀ := concatMat Afix (Matrix.of (joinRows s top 0 0))
  have hrow : (⟨T + (n - J.card - 1), by omega⟩ : Fin (n + T)) = ⟨T + (n - s), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [starMat_def, matrix_of_joinRows_eq_updateRow hs hsn top (starRow J K₀ ξ ξ'),
    concatMat_updateRow_rand, ← hrow, minorMat_colSubset_updateRow_permanent A₀ (by omega)]
  let S₀ := (K₀.map (complColEmb J).toEmbedding).map (Fin.castAddEmb T)
  have hS₀ : S₀ ⊆ Finset.univ \ (J.map (Fin.castAddEmb T)) := by
    intro col hc; simp only [S₀, Finset.mem_map, RelEmbedding.coe_toEmbedding] at hc
    rcases hc with ⟨_, ⟨r, _, rfl⟩, rfl⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩
    rcases Finset.mem_map.mp hm with ⟨j', hj', heq⟩
    exact complColEmb_notMem J r ((Fin.castAddEmb T).injective heq ▸ hj')
  rw [← Finset.sum_subset hS₀ (fun col _ hn ↦ by
      rw [starRow_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hn), zero_mul]),
    Finset.sum_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; simp only [RelEmbedding.coe_toEmbedding]
  have hm : Fin.castAddEmb T (complColEmb J r) ∈ S₀ :=
    Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ hr)
  rw [starRow_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hm h), mul_comm,
    minorMat_colSubset_def, Finset.map_insert]

end StarMatrix

/-! ### 2. Step 1: Bipartite Pruning and Parental Bound -/

section StepOne

private lemma measurable_joinRows_mid {n T s : ℕ}
    (top : Fin (n - s) → Fin (n + T) → ℝ) :
    Measurable (fun ξ : Fin (n + T) → ℝ ↦ joinRows s top ξ 0) :=
  Measurable.of_eval fun r ↦ by
    change Measurable fun ξ : Fin (n + T) → ℝ ↦ joinRows s top ξ 0 r
    simp only [joinRows_def]; split_ifs <;>
      [exact measurable_const; exact measurable_id; exact measurable_const]

private lemma measurableSet_nonpar {n T s : ℕ}
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (top : Fin (n - s) → Fin (n + T) → ℝ)
    (z : ℝ) (I : Finset (Fin n)) :
    MeasurableSet {ξ : Fin (n + T) → ℝ | ¬ ∃ I' ⊆ I, I'.card = s - 1 ∧
      (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top ξ 0)))
        I').permanent ≠ z} := by
  rw [show {ξ : Fin (n + T) → ℝ | ¬ ∃ I' ⊆ I, I'.card = s - 1 ∧ (minorMat_colSubset (concatMat
      Afix (Matrix.of (joinRows s top ξ 0))) I').permanent ≠ z} =
      ⋂ I' ∈ I.powersetCard (s - 1), {ξ | (minorMat_colSubset (concatMat Afix
        (Matrix.of (joinRows s top ξ 0))) I').permanent = z} from by
    ext ξ; simp only [mem_ofPred_eq, mem_iInter, Finset.mem_powersetCard, not_exists, not_and,
      not_not, and_imp]]
  exact Finset.measurableSet_biInter _ fun I' _ ↦
    ((measurable_minorMat_colSubset_permanent Afix I').comp (measurable_joinRows_mid top))
      (measurableSet_singleton z)

private lemma minorMat_colSubset_erase_expansion {n T s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (Arand₀ : Fin n → Fin (n + T) → ℝ)
    {I : Finset (Fin n)} (hI : I ∈ (Finset.univ : Finset (Fin n)).powersetCard s)
    {i : Fin n} (hi : i ∈ I) (ξ : Fin (n + T) → ℝ) :
    (minorMat_colSubset (concatMat Afix
      (Matrix.of (Function.update Arand₀ ⟨n - s, by omega⟩ ξ))) (I.erase i)).permanent =
      ξ (Fin.castAddEmb T i) *
        (minorMat_colSubset (concatMat Afix (Matrix.of Arand₀)) I).permanent +
      ∑ col ∈ Finset.univ \ (I.map (Fin.castAddEmb T)), ξ col * (minorMat (concatMat Afix
        (Matrix.of Arand₀)) (insert col ((I.erase i).map (Fin.castAddEmb T)))).permanent := by
  let row : Fin n := ⟨n - s, by omega⟩; let A₀ := concatMat Afix (Matrix.of Arand₀)
  let Aξ := concatMat Afix (Matrix.of (Function.update Arand₀ row ξ))
  let J := (I.erase i).map (Fin.castAddEmb T)
  have hIc : (I.erase i).card = s - 1 := by
    rw [Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.mp hI).2]
  have hsum : ∑ col ∈ Finset.univ \ J, Aξ ⟨T + (n - (I.erase i).card - 1), by omega⟩ col *
        (minorMat Aξ (insert col J)).permanent =
      ∑ col ∈ Finset.univ \ J, ξ col * (minorMat A₀ (insert col J)).permanent :=
    Finset.sum_congr rfl fun col hcol ↦ by
      congr 1
      · rw [show (⟨T + (n - (I.erase i).card - 1), by omega⟩ : Fin (n + T)) =
          ⟨T + row.1, by omega⟩ from Fin.ext (by dsimp [row]; omega)]
        exact (concatMat_randRow Afix (Matrix.of _) row col).trans (by simp)
      · refine congrArg Matrix.permanent (minorMat_eq_of_rows_lt fun r c hr ↦ ?_)
        have hr' : r.1 < n + T - s := by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hcol).2,
            Finset.card_map, hIc] at hr; omega
        simp only [Aξ, A₀, concatMat_def, Matrix.of_apply]; split_ifs with hT; · rfl
        exact congr_fun (Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [row]; omega) :
          (⟨r.1 - T, by omega⟩ : Fin n) ≠ row) ξ Arand₀) c
  rw [minorMat_colSubset_expansion Aξ (by omega), hsum, ← Finset.add_sum_erase _ _
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ (Finset.mem_map.mp hm).elim fun j hj ↦
      (Finset.mem_erase.mp hj.1).1 ((Fin.castAddEmb T).injective hj.2)⟩)]
  congr 1 <;> [rw [← Finset.map_insert, Finset.insert_erase hi, ← minorMat_colSubset_def];
    rw [← Finset.sdiff_insert, ← Finset.map_insert, Finset.insert_erase hi]]

/-- Parental bound (`eq:bonus-2s`): for `I` of size `s` with nonzero `minorMat_colSubset ... I`
permanent and `J ⊆ I` of size `s - 1`, the probability that `I` is not parental (no size-`(s-1)`
subset of `I` has permanent `≠ z`) is at most `p ^ (s - 1) * P[per(A[-J]) = z]`. -/
theorem bonus_2s {p : ℝ} {n T s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (top : Fin (n - s) → Fin (n + T) → ℝ)
    (z : ℝ) {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ)
    {I J : Finset (Fin n)} (hI : I ∈ (Finset.univ : Finset (Fin n)).powersetCard s)
    (hI_nz : (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top 0 0)))
      I).permanent ≠ 0)
    (hJI : J ⊆ I) (hJcard : J.card = s - 1) :
    (midLaw s hs hsn μ).real {ξ | ¬ ∃ I' ⊆ I, I'.card = s - 1 ∧
      (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top ξ 0)))
        I').permanent ≠ z} ≤
      p ^ (s - 1) * (midLaw s hs hsn μ).real
        {ξ | (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top ξ 0)))
          J).permanent = z} := by
  classical
  have hvalid := (isValidEntryLaws_iff p μ).mp hμ
  have hp₀ : 0 ≤ p := (ProbabilityTheory.levyConc_nonneg id (μ ⟨0, by omega⟩ ⟨0, by omega⟩)
    0).trans (hvalid.2 ⟨0, by omega⟩ ⟨0, by omega⟩)
  let Arand₀ := joinRows s top 0 0; let A₀ := concatMat Afix (Matrix.of Arand₀)
  let c := (minorMat_colSubset A₀ I).permanent; have hc_ne : c ≠ 0 := hI_nz
  let SJ := J.map (Fin.castAddEmb T)
  let pSJ : Fin (n + T) → Prop := fun j ↦ decide (j ∈ SJ) = true
  have (j : Fin (n + T)) : IsProbabilityMeasure (μ ⟨n - s, by omega⟩ j) := hvalid.1 _ j
  have := isProbabilityMeasure_midLaw s hs hsn hμ
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + T) ↦ ℝ) pSJ
  let P_in := Measure.pi fun j : {j : Fin (n + T) // pSJ j} ↦ μ ⟨n - s, by omega⟩ j.1
  let P_out := Measure.pi fun j : {j : Fin (n + T) // ¬ pSJ j} ↦ μ ⟨n - s, by omega⟩ j.1
  let E : Set (Fin (n + T) → ℝ) := {ξ | ¬ ∃ I' ⊆ I, I'.card = s - 1 ∧ (minorMat_colSubset
    (concatMat Afix (Matrix.of (joinRows s top ξ 0))) I').permanent ≠ z}
  let g_out (ξ_out : {j : Fin (n + T) // ¬ pSJ j} → ℝ) : ℝ := ∑ col ∈ Finset.univ \ SJ,
    (if h : pSJ col then 0 else ξ_out ⟨col, h⟩) * (minorMat A₀ (insert col SJ)).permanent
  let B_out : Set ({j : Fin (n + T) // ¬ pSJ j} → ℝ) := {ξ_out | g_out ξ_out = z}
  have hperm_J (ξ_in : {j // pSJ j} → ℝ) (ξ_out : {j // ¬ pSJ j} → ℝ) :
      (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top
        (e.symm (ξ_in, ξ_out)) 0))) J).permanent = g_out ξ_out := by
    let ξ := e.symm (ξ_in, ξ_out)
    have hr : (⟨T + (n - J.card - 1), by omega⟩ : Fin (n + T)) = ⟨T + (n - s), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [matrix_of_joinRows_eq_updateRow hs hsn top ξ, concatMat_updateRow_rand, ← hr,
      minorMat_colSubset_updateRow_permanent A₀ (by omega)]
    refine Finset.sum_congr rfl fun col hcol ↦ ?_
    have hnot : ¬ pSJ col := by simpa [pSJ] using (Finset.mem_sdiff.mp hcol).2
    rw [show ξ col = if h : pSJ col then 0 else ξ_out ⟨col, h⟩ by simp [ξ, e, hnot]]
  let idxOf (j : {j : Fin (n + T) // pSJ j}) : Fin n := ⟨j.1.1, by
    rcases Finset.mem_map.mp (by simpa [pSJ] using j.2 : j.1 ∈ SJ) with ⟨i, _, hi⟩
    rw [← hi]; simp⟩
  have hidx_memI (j : {j : Fin (n + T) // pSJ j}) : idxOf j ∈ I := by
    rcases Finset.mem_map.mp (by simpa [pSJ] using j.2 : j.1 ∈ SJ) with ⟨i, hi, hij⟩
    exact hJI ((Fin.ext (by simp [idxOf, ← hij]) : idxOf j = i) ▸ hi)
  let target (ξ_out : {j // ¬ pSJ j} → ℝ) (j : {j // pSJ j}) : ℝ :=
    (z - ∑ col ∈ Finset.univ \ (I.map (Fin.castAddEmb T)), (if h : pSJ col then 0 else
      ξ_out ⟨col, h⟩) * (minorMat A₀ (insert col ((I.erase (idxOf j)).map
        (Fin.castAddEmb T)))).permanent) / c
  have hsec_le (ξ_out : {j : Fin (n + T) // ¬ pSJ j} → ℝ) :
      P_in ((fun ξ_in ↦ (ξ_in, ξ_out)) ⁻¹' (e.symm ⁻¹' E)) ≤
        B_out.indicator (fun _ ↦ ENNReal.ofReal (p ^ (s - 1))) ξ_out := by
    by_cases hout : ξ_out ∈ B_out
    · rw [Set.indicator_of_mem hout]
      have hsub : (fun ξ_in ↦ (ξ_in, ξ_out)) ⁻¹' (e.symm ⁻¹' E) ⊆
          Set.univ.pi fun j ↦ {target ξ_out j} := fun ξ_in hξ j _ ↦ by
        simp only [E, mem_preimage, mem_ofPred_eq, not_exists, not_and, not_not] at hξ
        have hperm : (minorMat_colSubset (concatMat Afix (Matrix.of (Function.update Arand₀
            ⟨n - s, by omega⟩ (e.symm (ξ_in, ξ_out))))) (I.erase (idxOf j))).permanent = z := by
          dsimp only [Arand₀]; rw [update_joinRows_mid hs hsn top 0 (e.symm (ξ_in, ξ_out)) 0]
          exact hξ (I.erase (idxOf j)) (Finset.erase_subset _ _)
            (by rw [Finset.card_erase_of_mem (hidx_memI j), (Finset.mem_powersetCard.mp hI).2])
        have hexp := minorMat_colSubset_erase_expansion hs hsn Afix Arand₀ hI (hidx_memI j)
          (e.symm (ξ_in, ξ_out))
        rw [hperm, show Fin.castAddEmb T (idxOf j) = j.1 from Fin.ext rfl,
          show e.symm (ξ_in, ξ_out) j.1 = ξ_in j by simp [e, j.2],
          Finset.sum_congr rfl fun col hc ↦ by
            have hnot_J : ¬ pSJ col := by
              simp only [pSJ, decide_eq_true_eq]
              exact fun hm ↦ (Finset.mem_sdiff.mp hc).2 (Finset.map_subset_map.mpr hJI hm)
            rw [show e.symm (ξ_in, ξ_out) col = if h : pSJ col then 0 else ξ_out ⟨col, h⟩ by
              simp [e, hnot_J]]] at hexp
        exact eq_div_of_mul_eq hc_ne (by linarith)
      refine (measure_mono hsub).trans ?_; rw [Measure.pi_pi]
      refine (Finset.prod_le_prod fun j _ ↦ ?_).trans_eq (by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype,
          congr_arg Finset.card (by ext j; simp [pSJ] : Finset.univ.filter pSJ = SJ),
          Finset.card_map, hJcard, ← ENNReal.ofReal_pow hp₀])
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ ⟨n - s, by omega⟩ j.1) _), ← measureReal_def,
        show {target ξ_out j} = {x : ℝ | |id x - target ξ_out j| ≤ 0} by ext; simp [sub_eq_zero]]
      exact ENNReal.ofReal_le_ofReal ((ProbabilityTheory.measureReal_abs_sub_le_levyConc
        id (μ ⟨n - s, by omega⟩ j.1) 0 (target ξ_out j)).trans (hvalid.2 ⟨n - s, by omega⟩ j.1))
    · rw [Set.indicator_of_notMem hout, show (fun ξ_in ↦ (ξ_in, ξ_out)) ⁻¹' (e.symm ⁻¹' E) = ∅
        from by ext ξ_in; simp only [E, mem_preimage, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_not]; exact ⟨J, hJI, hJcard, (hperm_J ξ_in ξ_out).symm ▸ hout⟩,
        measure_empty]
  have hBout_meas : MeasurableSet B_out := (Finset.measurable_sum _ fun col _ ↦ by
    by_cases h : pSJ col <;> simp [h, measurable_const, (measurable_pi_apply _).mul_const])
    (measurableSet_singleton z)
  have hmap_eq : (midLaw s hs hsn μ).map e = P_in.prod P_out := by
    dsimp only [e, P_in, P_out]; rw [midLaw_def]
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd _ pSJ).map_eq
  have hEJ_eq : P_out B_out = midLaw s hs hsn μ {ξ | (minorMat_colSubset (concatMat Afix
      (Matrix.of (joinRows s top ξ 0))) J).permanent = z} := by
    let EJ : Set (Fin (n + T) → ℝ) := {ξ | (minorMat_colSubset (concatMat Afix
      (Matrix.of (joinRows s top ξ 0))) J).permanent = z}
    have h1 : (midLaw s hs hsn μ) EJ = ((midLaw s hs hsn μ).map e) (e.symm ⁻¹' EJ) := by
      rw [MeasurableEquiv.map_apply]; congr 1; ext ξ; simp
    rw [h1, hmap_eq, show e.symm ⁻¹' EJ = Set.univ ×ˢ B_out from by
        ext ⟨ξ_in, ξ_out⟩; simp [EJ, B_out, hperm_J ξ_in ξ_out],
      Measure.prod_prod, measure_univ, one_mul]
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal (pow_nonneg hp₀ (s - 1)),
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_
  have hE_map : (midLaw s hs hsn μ) E = ((midLaw s hs hsn μ).map e) (e.symm ⁻¹' E) := by
    rw [MeasurableEquiv.map_apply]; congr 1; ext ξ; simp
  rw [hE_map, hmap_eq, Measure.prod_apply_symm
    ((measurableSet_nonpar Afix top z I).preimage e.symm.measurable)]
  exact (lintegral_mono hsec_le).trans_eq
    (by rw [lintegral_indicator hBout_meas, setLIntegral_const, hEJ_eq])

/-- Step 1 combined bound (`eq:tricky-markov` + `eq:comb-of-first-two`): for any `top` and
pruned pair family `H` from `dense_set_family_pairs`, the `midLaw`-probability that
`joinRows s top ξ 0` fails `eventGoodZ Afix z (s - 1) (α / (4 * s))` is at most
`(2 * p ^ (s - 1) / H.card) * ∑ q ∈ H, Pmid{per(A[-q.2]) = z}`, and at most `2 * p ^ (s - 1)`. -/
theorem comb_of_first_two {p : ℝ} {n T s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    {α : ℝ} (hα : 0 < α) (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (z : ℝ)
    {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ)
    (top : Fin (n - s) → Fin (n + T) → ℝ)
    {H : Finset (Finset (Fin n) × Finset (Fin n))}
    (hH_sub : ∀ q ∈ H,
      q.1 ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun I ↦
        (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top 0 0)))
          I).permanent ≠ 0) ∧
      q.2 ⊆ q.1 ∧ q.2.card = s - 1)
    (hH_card : (α / 2) * (s : ℝ) * (n.choose s : ℝ) ≤ (H.card : ℝ)) :
    (midLaw s hs hsn μ).real
        {ξ | joinRows s top ξ 0 ∉ eventGoodZ Afix z (s - 1) (α / (4 * s))} ≤
      (2 * p ^ (s - 1) / (H.card : ℝ)) * ∑ q ∈ H, (midLaw s hs hsn μ).real
        {ξ | (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top ξ 0)))
          q.2).permanent = z} ∧
    (midLaw s hs hsn μ).real
        {ξ | joinRows s top ξ 0 ∉ eventGoodZ Afix z (s - 1) (α / (4 * s))} ≤
      2 * p ^ (s - 1) := by
  classical
  have hvalid := (isValidEntryLaws_iff p μ).mp hμ
  have hp₀ : 0 ≤ p := (ProbabilityTheory.levyConc_nonneg id (μ ⟨0, by omega⟩ ⟨0, by omega⟩)
    0).trans (hvalid.2 ⟨0, by omega⟩ ⟨0, by omega⟩)
  have := isProbabilityMeasure_midLaw s hs hsn hμ
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hchoose_pos : (0 : ℝ) < n.choose s := Nat.cast_pos.mpr (Nat.choose_pos hsn)
  have hH_pos : (0 : ℝ) < H.card :=
    (by positivity : 0 < (α / 2) * (s : ℝ) * (n.choose s : ℝ)).trans_le hH_card
  let Ebad : Set (Fin (n + T) → ℝ) :=
    {ξ | joinRows s top ξ 0 ∉ eventGoodZ Afix z (s - 1) (α / (4 * s))}
  let Enonpar (I : Finset (Fin n)) : Set (Fin (n + T) → ℝ) := {ξ | ¬ ∃ I' ⊆ I, I'.card = s - 1 ∧
    (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top ξ 0)))
      I').permanent ≠ z}
  have hEbad_meas : MeasurableSet Ebad := (measurableSet_eventGoodZ Afix z (s - 1)
    (α / (4 * s))).compl.preimage (measurable_joinRows_mid top)
  have hEnonpar_meas (I : Finset (Fin n)) : MeasurableSet (Enonpar I) :=
    measurableSet_nonpar Afix top z I
  have hpw (ξ : Fin (n + T) → ℝ) : ENNReal.ofReal ((H.card : ℝ) / 2) *
      Ebad.indicator (fun _ ↦ 1) ξ ≤ ∑ q ∈ H, (Enonpar q.1).indicator (fun _ ↦ 1) ξ := by
    by_cases hξ : ξ ∈ Ebad
    · rw [Set.indicator_of_mem hξ, mul_one]
      let C := ((Finset.univ : Finset (Fin n)).powersetCard (s - 1)).filter fun I' ↦
        (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top ξ 0)))
          I').permanent ≠ z
      let Hpar := H.filter fun q ↦ ¬ ξ ∈ Enonpar q.1
      let Hnon := H.filter fun q ↦ ξ ∈ Enonpar q.1
      have hC_card : (C.card : ℝ) ≤ (α / (4 * s)) * (n.choose (s - 1) : ℝ) := by
        simpa [Ebad, mem_eventGoodZ_iff, not_lt] using hξ
      have hHpar_sub : Hpar ⊆ C.biUnion fun I' ↦ (Finset.univ \ I').biUnion fun x ↦
          ((insert x I').powersetCard (s - 1)).image fun J ↦ (insert x I', J) := by
        intro q hq; rcases Finset.mem_filter.mp hq with ⟨hqH, hpar⟩
        rcases hH_sub q hqH with ⟨hqF, hq21, hq2c⟩
        have hq1c : q.1.card = s := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hqF).1).2
        simp only [Enonpar, mem_ofPred_eq, not_not] at hpar
        rcases hpar with ⟨I', hI'q, hI'c, hI'nz⟩
        rcases show (q.1 \ I').Nonempty from by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset hI'q, hq1c, hI'c]; omega with ⟨x, hx⟩
        rcases Finset.mem_sdiff.mp hx with ⟨hxq, hxI'⟩
        have hq1_eq : insert x I' = q.1 := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hxq, hI'q⟩)
          (by rw [Finset.card_insert_of_notMem hxI', hI'c, hq1c]; omega)
        exact Finset.mem_biUnion.mpr ⟨I', Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI'c⟩, hI'nz⟩,
          Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxI'⟩,
          Finset.mem_image.mpr ⟨q.2, hq1_eq ▸ Finset.mem_powersetCard.mpr ⟨hq21, hq2c⟩,
            Prod.ext hq1_eq rfl⟩⟩⟩
      have hHpar_card_nat : Hpar.card ≤ C.card * ((n - s + 1) * s) := by
        refine (Finset.card_le_card hHpar_sub).trans (Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul C _ ((n - s + 1) * s) fun I' hI' ↦ ?_).trans_eq
            (smul_eq_mul _ _)))
        have hI'c : I'.card = s - 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI').1).2
        refine Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul (Finset.univ \ I') _ s fun x hx ↦ ?_).trans_eq ?_)
        · refine Finset.card_image_le.trans ?_
          rw [Finset.card_powersetCard, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2,
            hI'c, show s - 1 + 1 = s by omega]
          simpa [show s - 1 + 1 = s by omega] using (Nat.choose_succ_self_right (s - 1)).le
        · rw [smul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hI'c, show n - (s - 1) = n - s + 1 by omega]
      have hchoose_eq : (n.choose (s - 1) : ℝ) * ((n - s + 1 : ℕ) : ℝ) =
          (s : ℝ) * (n.choose s : ℝ) := by
        have h := Nat.choose_succ_right_eq n (s - 1)
        rw [show s - 1 + 1 = s by omega, show n - (s - 1) = n - s + 1 by omega, mul_comm _ s] at h
        exact_mod_cast h.symm
      have hHpar_le : (Hpar.card : ℝ) ≤ (H.card : ℝ) / 2 := calc (Hpar.card : ℝ)
          ≤ (C.card : ℝ) * (((n - s + 1 : ℕ) : ℝ) * (s : ℝ)) := by exact_mod_cast hHpar_card_nat
        _ ≤ ((α / (4 * s)) * (n.choose (s - 1) : ℝ)) * (((n - s + 1 : ℕ) : ℝ) * (s : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_card (by positivity)
        _ = (α / (4 * (s : ℝ))) * ((n.choose (s - 1) : ℝ) * ((n - s + 1 : ℕ) : ℝ)) *
              (s : ℝ) := by ring
        _ = ((α / 2) * (s : ℝ) * (n.choose s : ℝ)) / 2 := by
            rw [hchoose_eq]; field_simp [hs_pos.ne']; ring
        _ ≤ (H.card : ℝ) / 2 := by linarith [hH_card]
      have hH_split : (Hpar.card : ℝ) + (Hnon.card : ℝ) = (H.card : ℝ) := by
        exact_mod_cast show Hpar.card + Hnon.card = H.card from by
          simpa [Hpar, Hnon] using
            Finset.card_filter_add_card_filter_not (s := H) fun q ↦ ¬ ξ ∈ Enonpar q.1
      rw [show ∑ q ∈ H, (Enonpar q.1).indicator (fun _ ↦ (1 : ENNReal)) ξ =
          (Hnon.card : ENNReal) from by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by by_cases hq : ξ ∈ Enonpar q.1 <;> simp [hq]]
      exact (ENNReal.ofReal_le_ofReal (by linarith : (H.card : ℝ) / 2 ≤ (Hnon.card : ℝ))).trans_eq
        (ENNReal.ofReal_natCast _)
    · simp [hξ]
  have hlint := lintegral_mono hpw (μ := midLaw s hs hsn μ)
  rw [lintegral_const_mul _ (measurable_const.indicator hEbad_meas),
    lintegral_indicator hEbad_meas, setLIntegral_one, lintegral_finsetSum H fun q _ ↦
      measurable_const.indicator (hEnonpar_meas q.1)] at hlint
  have hsum_le :
      (∑ q ∈ H, ∫⁻ ξ, (Enonpar q.1).indicator (fun _ ↦ (1 : ENNReal)) ξ ∂(midLaw s hs hsn μ)) ≤
        ENNReal.ofReal (p ^ (s - 1) * ∑ q ∈ H, (midLaw s hs hsn μ).real
          {ξ | (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top ξ 0)))
            q.2).permanent = z}) := by
    simp_rw [lintegral_indicator (hEnonpar_meas _), setLIntegral_one, Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (pow_nonneg hp₀ _) measureReal_nonneg)]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    rcases hH_sub q hq with ⟨hqF, hq21, hq2c⟩
    rcases Finset.mem_filter.mp hqF with ⟨hq1_mem, hq1_nz⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top (midLaw s hs hsn μ) (Enonpar q.1)),
      ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (bonus_2s hs hsn Afix top z hμ hq1_mem hq1_nz hq21 hq2c)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlint.trans hsum_le)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal
    (mul_nonneg (pow_nonneg hp₀ _) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)),
    ← measureReal_def] at hto
  have hbound1 : (midLaw s hs hsn μ).real Ebad ≤ (2 * p ^ (s - 1) / (H.card : ℝ)) *
      ∑ q ∈ H, (midLaw s hs hsn μ).real {ξ | (minorMat_colSubset (concatMat Afix
        (Matrix.of (joinRows s top ξ 0))) q.2).permanent = z} :=
    calc (midLaw s hs hsn μ).real Ebad
        = ((H.card : ℝ) / 2)⁻¹ * ((H.card : ℝ) / 2 * (midLaw s hs hsn μ).real Ebad) := by
            field_simp [hH_pos.ne']
      _ ≤ ((H.card : ℝ) / 2)⁻¹ * (p ^ (s - 1) * ∑ q ∈ H, (midLaw s hs hsn μ).real
            {ξ | (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top ξ 0)))
              q.2).permanent = z}) := mul_le_mul_of_nonneg_left hto (by positivity)
      _ = _ := by ring
  refine ⟨hbound1, hbound1.trans ?_⟩
  have hsum_card : ∑ q ∈ H, (midLaw s hs hsn μ).real {ξ | (minorMat_colSubset (concatMat Afix
      (Matrix.of (joinRows s top ξ 0))) q.2).permanent = z} ≤ (H.card : ℝ) :=
    (Finset.sum_le_card_nsmul H _ 1 fun _ _ ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum_card (by positivity)).trans_eq
    (by field_simp [hH_pos.ne'])

end StepOne

/-! ### 3. Step 2: Relative Anticoncentration on `minorMat_colSubset ... J` -/

section StepTwo

private lemma iIndepFun_prod_pi_coords {n T : ℕ} (ν : Fin (n + T) → Measure ℝ)
    (hν : ∀ j, IsProbabilityMeasure (ν j)) :
    ProbabilityTheory.iIndepFun
      (Sum.elim (fun (j : Fin (n + T)) (p : (Fin (n + T) → ℝ) × (Fin (n + T) → ℝ)) ↦ p.1 j)
        (fun (j : Fin (n + T)) (p : (Fin (n + T) → ℝ) × (Fin (n + T) → ℝ)) ↦ p.2 j))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let P := (Measure.pi ν).prod (Measure.pi ν)
  let Z : Fin (n + T) ⊕ Fin (n + T) → ((Fin (n + T) → ℝ) × (Fin (n + T) → ℝ)) → ℝ :=
    Sum.elim (fun j p ↦ p.1 j) (fun j p ↦ p.2 j)
  have hZ : ∀ z, Measurable (Z z) := by
    rintro (j | j) <;> [exact (measurable_pi_apply j).comp measurable_fst;
      exact (measurable_pi_apply j).comp measurable_snd]
  have (z : Fin (n + T) ⊕ Fin (n + T)) : IsProbabilityMeasure (Sum.elim ν ν z) :=
    Sum.casesOn z hν hν
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun z ↦ (hZ z).aemeasurable)]
  have hmarg : (fun z ↦ P.map (Z z)) = Sum.elim ν ν := by
    funext z; rcases z with j | j
    · change P.map ((fun ξ : Fin (n + T) → ℝ ↦ ξ j) ∘ Prod.fst) = ν j
      rw [← Measure.map_map (measurable_pi_apply j) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, (MeasureTheory.measurePreserving_eval ν j).map_eq]
    · change P.map ((fun ξ : Fin (n + T) → ℝ ↦ ξ j) ∘ Prod.snd) = ν j
      rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, (MeasureTheory.measurePreserving_eval ν j).map_eq]
  rw [hmarg]; refine (Measure.pi_eq fun S hS ↦ ?_).symm
  rw [Measure.map_apply (Measurable.of_eval fun z ↦ hZ z)
    (MeasurableSet.pi Set.countable_univ fun i _ ↦ hS i),
    show (fun p z ↦ Z z p) ⁻¹' (Set.univ.pi S) =
      (Set.univ.pi (fun j ↦ S (.inl j))) ×ˢ (Set.univ.pi (fun j ↦ S (.inr j))) from by
      ext ⟨ξ, ξ'⟩; simp only [mem_preimage, mem_univ_pi, mem_prod, Z]
      exact ⟨fun h ↦ ⟨fun j ↦ h (.inl j), fun j ↦ h (.inr j)⟩,
        fun ⟨h1, h2⟩ z ↦ Sum.casesOn z h1 h2⟩,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]; rfl

/-- Step 2 (`claim:step-2`): for fixed `top`, `(I, J) ∈ H`, `0 < ν < (1 - p) / 8`, and
`4 / α ≤ k = ⌊ν (n - s + 1)⌋`, the `midLaw`-probability that `per(A[-J]) = z` is bounded by
`(2 * relHalaszConst / (1 - p)) * √ν` times the average of `P(per(A^*) = 0)` over `k`-subsets
`K₀ ⊆ Fin (n - J.card)`. -/
theorem claim_step_two {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {α : ℝ} (hα : 0 < α)
    {n T s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (top : Fin (n - s) → Fin (n + T) → ℝ) (z : ℝ)
    {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ)
    {H : Finset (Finset (Fin n) × Finset (Fin n))}
    (hH_sub : ∀ q ∈ H,
      q.1 ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun I ↦
        (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top 0 0)))
          I).permanent ≠ 0) ∧
      q.2 ⊆ q.1 ∧ q.2.card = s - 1)
    (hH_deg : ∀ q ∈ H, (α / 2) * ((n - s + 1 : ℕ) : ℝ) ≤
      (((((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun I ↦
        (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top 0 0)))
          I).permanent ≠ 0)).filter fun F' ↦ (F', q.2) ∈ H).card : ℝ))
    {I J : Finset (Fin n)} (hIJ : (I, J) ∈ H)
    {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < (1 - p) / 8)
    (hk : 4 / α ≤ (Nat.floor (ν * ((n - s + 1 : ℕ) : ℝ)) : ℝ)) :
    (midLaw s hs hsn μ).real
        {ξ | (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top ξ 0)))
          J).permanent = z} ≤
      (2 * relHalaszConst / (1 - p)) * Real.sqrt ν *
        ((∑ K₀ ∈ (Finset.univ : Finset (Fin (n - J.card))).powersetCard
            (Nat.floor (ν * ((n - s + 1 : ℕ) : ℝ))),
          ((midLaw s hs hsn μ).prod (midLaw s hs hsn μ)).real
            {u | (starMat s Afix top J K₀ u.1 u.2).permanent = 0}) /
          ((n - J.card).choose (Nat.floor (ν * ((n - s + 1 : ℕ) : ℝ))) : ℝ)) := by
  classical
  have hvalid := (isValidEntryLaws_iff p μ).mp hμ
  have hJcard : J.card = s - 1 := (hH_sub (I, J) hIJ).2.2
  let Pmid := midLaw s hs hsn μ
  have : IsProbabilityMeasure Pmid := isProbabilityMeasure_midLaw s hs hsn hμ
  let P := Pmid.prod Pmid; let m := n - J.card
  have hm_eq : m = n - s + 1 := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let k := Nat.floor (ν * ((n - s + 1 : ℕ) : ℝ))
  let A₀ := concatMat Afix (Matrix.of (joinRows s top 0 0)); let colJ := complColEmb J
  let coeff (r : Fin m) : ℝ := (minorMat_colSubset A₀ (insert (colJ r) J)).permanent
  let coeffT (j : Fin T) : ℝ :=
    (minorMat A₀ (insert (Fin.natAdd n j) (J.map (Fin.castAddEmb T)))).permanent
  let X (r : Fin m) (u : (Fin (n + T) → ℝ) × (Fin (n + T) → ℝ)) : ℝ :=
    coeff r * u.1 (Fin.castAddEmb T (colJ r))
  let X' (r : Fin m) (u : (Fin (n + T) → ℝ) × (Fin (n + T) → ℝ)) : ℝ :=
    coeff r * u.2 (Fin.castAddEmb T (colJ r))
  let Y_T (u : (Fin (n + T) → ℝ) × (Fin (n + T) → ℝ)) : ℝ :=
    ∑ j : Fin T, coeffT j * u.1 (Fin.natAdd n j)
  have hperm_split (ξ : Fin (n + T) → ℝ) :
      (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top ξ 0))) J).permanent =
        (∑ r : Fin m, coeff r * ξ (Fin.castAddEmb T (colJ r))) +
          ∑ j : Fin T, coeffT j * ξ (Fin.natAdd n j) := by
    let Aξ := concatMat Afix (Matrix.of (joinRows s top ξ 0))
    have hrow : (⟨T + (n - J.card - 1), by omega⟩ : Fin (n + T)) = ⟨T + (n - s), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hAξ_row (col : Fin (n + T)) : Aξ ⟨T + (n - J.card - 1), by omega⟩ col = ξ col := by
      rw [hrow]; exact (concatMat_randRow Afix (Matrix.of _) ⟨n - s, by omega⟩ col).trans
        (by simp [joinRows_mid])
    have hAξ_minor (S : Finset (Fin (n + T))) (hS : S.card = s) :
        minorMat Aξ S = minorMat A₀ S := by
      refine minorMat_eq_of_rows_lt fun r c hr ↦ ?_
      have hr' : r.1 < n + T - s := hS ▸ hr
      simp only [Aξ, A₀, concatMat_def, Matrix.of_apply]; split_ifs with hT; · rfl
      have hr1 : r.1 - T < n - s := by omega
      exact congr_fun ((joinRows_rows_lt top ξ 0 hr1).trans
        (joinRows_rows_lt top 0 0 hr1).symm) c
    rw [minorMat_colSubset_expansion_split Aξ (by omega)]; congr 1
    · rw [← image_complColEmb J, Finset.sum_image (fun r₁ _ r₂ _ h ↦ colJ.injective h)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hc : ((insert (colJ r) J).map (Fin.castAddEmb T)).card = s := by
        rw [Finset.card_map, Finset.card_insert_of_notMem (complColEmb_notMem J r), hJcard]; omega
      dsimp only [coeff, A₀]
      rw [hAξ_row, mul_comm, minorMat_colSubset_def, hAξ_minor _ hc, ← minorMat_colSubset_def]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hn : Fin.natAdd n j ∉ J.map (Fin.castAddEmb T) := fun hm ↦ by
        rcases Finset.mem_map.mp hm with ⟨_, _, ha⟩
        have hv := congr_arg Fin.val ha
        simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
      have hc : (insert (Fin.natAdd n j) (J.map (Fin.castAddEmb T))).card = s := by
        rw [Finset.card_insert_of_notMem hn, Finset.card_map, hJcard]; omega
      rw [hAξ_row, mul_comm, hAξ_minor _ hc]
  let νrow : Fin (n + T) → Measure ℝ := fun j ↦ μ ⟨n - s, by omega⟩ j
  have hν_prob (j : Fin (n + T)) : IsProbabilityMeasure (νrow j) := hvalid.1 ⟨n - s, by omega⟩ j
  have hP_eq : P = (Measure.pi νrow).prod (Measure.pi νrow) := by
    simp only [P, Pmid, midLaw_def, νrow]
  have hind_coords := iIndepFun_prod_pi_coords νrow hν_prob
  let Z : Fin (n + T) ⊕ Fin (n + T) → ((Fin (n + T) → ℝ) × (Fin (n + T) → ℝ)) → ℝ :=
    Sum.elim (fun j u ↦ u.1 j) (fun j u ↦ u.2 j)
  have hZ_meas : ∀ w, Measurable (Z w) := fun w ↦ Sum.casesOn w
    (fun j ↦ (measurable_pi_apply j).comp measurable_fst)
    (fun j ↦ (measurable_pi_apply j).comp measurable_snd)
  have hι_inj : Function.Injective
      (Sum.map (Fin.castAddEmb T ∘ colJ) (Fin.castAddEmb T ∘ colJ)) :=
    Sum.map_injective.mpr ⟨(Fin.castAddEmb T).injective.comp colJ.injective,
      (Fin.castAddEmb T).injective.comp colJ.injective⟩
  have hXX'_indep : ProbabilityTheory.iIndepFun (Sum.elim X X') P := by
    rw [hP_eq]
    have h2 := (hind_coords.precomp hι_inj).comp
      (Sum.elim (fun r x ↦ coeff r * x) (fun r x ↦ coeff r * x))
      (fun w ↦ Sum.casesOn w (fun _ ↦ measurable_const_mul _) (fun _ ↦ measurable_const_mul _))
    convert h2 using 1; ext w u; rcases w with r | r <;> rfl
  have hX_meas : ∀ r, Measurable (X r) :=
    fun r ↦ (measurable_const_mul _).comp ((measurable_pi_apply _).comp measurable_fst)
  have hX'_meas : ∀ r, Measurable (X' r) :=
    fun r ↦ (measurable_const_mul _).comp ((measurable_pi_apply _).comp measurable_snd)
  have hYT_meas : Measurable Y_T := Finset.measurable_sum _ fun j _ ↦
    (measurable_const_mul _).comp ((measurable_pi_apply _).comp measurable_fst)
  have hsumX_meas : Measurable (fun u ↦ ∑ r : Fin m, X r u) :=
    Finset.measurable_sum _ fun r _ ↦ hX_meas r
  have hid : ∀ r, ProbabilityTheory.IdentDistrib (X r) (X' r) P P := fun r ↦
    (⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by
      simp [P, Measure.map_fst_prod, Measure.map_snd_prod]⟩ :
      ProbabilityTheory.IdentDistrib Prod.fst Prod.snd P P).comp
      ((measurable_const_mul _).comp (measurable_pi_apply _))
  have hS_indep : ProbabilityTheory.IndepFun (fun u ↦ ∑ r : Fin m, X r u) Y_T P := by
    let S₁ : Finset (Fin (n + T) ⊕ Fin (n + T)) :=
      Finset.univ.image (fun r : Fin m ↦ Sum.inl (Fin.castAddEmb T (colJ r)))
    let S₂ : Finset (Fin (n + T) ⊕ Fin (n + T)) :=
      Finset.univ.image (fun k : Fin T ↦ Sum.inl (Fin.natAdd n k))
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨r, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨k, _, hk_eq⟩
      have hv := congr_arg Fin.val (Sum.inl.inj hk_eq)
      simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    let idx₁ (r : Fin m) : S₁ :=
      ⟨Sum.inl (Fin.castAddEmb T (colJ r)), Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
    let idx₂ (k : Fin T) : S₂ :=
      ⟨Sum.inl (Fin.natAdd n k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    let φ₁ (f : S₁ → ℝ) : ℝ := ∑ r : Fin m, coeff r * f (idx₁ r)
    let φ₂ (f : S₂ → ℝ) : ℝ := ∑ k : Fin T, coeffT k * f (idx₂ k)
    have hφ₁ : Measurable φ₁ :=
      Finset.measurable_sum _ fun _ _ ↦ (measurable_const_mul _).comp (measurable_pi_apply _)
    have hφ₂ : Measurable φ₂ :=
      Finset.measurable_sum _ fun _ _ ↦ (measurable_const_mul _).comp (measurable_pi_apply _)
    rw [hP_eq]; exact (hind_coords.indepFun_finset S₁ S₂ hdisj hZ_meas).comp hφ₁ hφ₂
  have hgood_count : (α / 2) * (m : ℝ) ≤ ((Finset.univ.filter fun r : Fin m ↦
      ProbabilityTheory.levyConc (X r) P 0 ≤ p).card : ℝ) := by
    let F := ((Finset.univ : Finset (Fin n)).powersetCard s).filter fun I' ↦
      (minorMat_colSubset A₀ I').permanent ≠ 0
    have hcard_le : (F.filter fun F' ↦ (F', J) ∈ H).card ≤
        (Finset.univ.filter fun r : Fin m ↦ coeff r ≠ 0).card := by
      have himg : F.filter (fun F' ↦ (F', J) ∈ H) ⊆
          (Finset.univ.filter fun r : Fin m ↦ coeff r ≠ 0).image (fun r ↦ insert (colJ r) J) := by
        intro F' hF'; rcases Finset.mem_filter.mp hF' with ⟨hF'F, hF'H⟩
        have hF'c : F'.card = s := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF'F).1).2
        have hF'nz : (minorMat_colSubset A₀ F').permanent ≠ 0 := (Finset.mem_filter.mp hF'F).2
        have hJF' : J ⊆ F' := (hH_sub (F', J) hF'H).2.1
        obtain ⟨x, hx⟩ : (F' \ J).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset hJF', hF'c, hJcard]; omega
        rcases Finset.mem_sdiff.mp hx with ⟨hxF', hxJ⟩
        have hx_img : x ∈ Finset.univ.image colJ := by
          rw [image_complColEmb J]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxJ⟩
        rcases Finset.mem_image.mp hx_img with ⟨r, _, rfl⟩
        have hF'_eq : insert (colJ r) J = F' := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hxF', hJF'⟩)
          (by rw [Finset.card_insert_of_notMem hxJ, hJcard, hF'c]; omega)
        refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hF'_eq⟩
        dsimp only [coeff]; rw [hF'_eq]; exact hF'nz
      exact (Finset.card_le_card himg).trans Finset.card_image_le
    have hcoeff_sub : Finset.univ.filter (fun r : Fin m ↦ coeff r ≠ 0) ⊆
        Finset.univ.filter (fun r : Fin m ↦ ProbabilityTheory.levyConc (X r) P 0 ≤ p) := by
      intro r hr; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmap : P.map (fun u : (Fin (n + T) → ℝ) × (Fin (n + T) → ℝ) ↦
          u.1 (Fin.castAddEmb T (colJ r))) = νrow (Fin.castAddEmb T (colJ r)) := by
        change P.map ((fun ξ : Fin (n + T) → ℝ ↦ ξ (Fin.castAddEmb T (colJ r))) ∘ Prod.fst) = _
        rw [← Measure.map_map (measurable_pi_apply _) measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul, show Pmid = Measure.pi νrow from midLaw_def s hs hsn μ,
          (MeasureTheory.measurePreserving_eval νrow (Fin.castAddEmb T (colJ r))).map_eq]
      rw [ProbabilityTheory.levyConc_zero_const_mul _ P (Finset.mem_filter.mp hr).2,
        ← ProbabilityTheory.levyConc_zero_id_map
          (((measurable_pi_apply _).comp measurable_fst).aemeasurable), hmap]
      exact hvalid.2 ⟨n - s, by omega⟩ (Fin.castAddEmb T (colJ r))
    rw [show (m : ℝ) = ((n - s + 1 : ℕ) : ℝ) from by rw [hm_eq]]
    exact (hH_deg (I, J) hIJ).trans
      (by exact_mod_cast hcard_le.trans (Finset.card_le_card hcoeff_sub))
  have hk_lo : 2 / (α / 2) ≤ (k : ℝ) := by rw [show (2 / (α / 2) : ℝ) = 4 / α by ring]; exact hk
  have hk_hi : (k : ℝ) < (1 - p) * (m : ℝ) / 8 := by
    have hk_le : (k : ℝ) ≤ ν * (m : ℝ) := by rw [hm_eq]; exact Nat.floor_le (by positivity)
    linarith [mul_lt_mul_of_pos_right hν₁ hm_pos]
  have hrel := (relative_assumption_avg (half_pos hα) hp₀ hp₁ hk_lo hk_hi hXX'_indep
    hX_meas hX'_meas hid hgood_count).2.2.2
  have hprob_eq : Pmid.real {ξ | (minorMat_colSubset (concatMat Afix
      (Matrix.of (joinRows s top ξ 0))) J).permanent = z} =
      P.real {u | (∑ r : Fin m, X r u) + Y_T u = z} := by
    rw [show {u : (Fin (n + T) → ℝ) × (Fin (n + T) → ℝ) | (∑ r : Fin m, X r u) + Y_T u = z} =
        {ξ | (minorMat_colSubset (concatMat Afix (Matrix.of (joinRows s top ξ 0)))
          J).permanent = z} ×ˢ Set.univ from by
        ext ⟨ξ, ξ'⟩; simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true, X, Y_T]
        rw [hperm_split ξ],
      show P = Pmid.prod Pmid from rfl, measureReal_def, measureReal_def, Measure.prod_prod,
      measure_univ, mul_one]
  have hsqrt_le : Real.sqrt ((k : ℝ) / (m : ℝ)) ≤ Real.sqrt ν :=
    Real.sqrt_le_sqrt (by rw [div_le_iff₀ hm_pos, hm_eq]; exact Nat.floor_le (by positivity))
  have havg_eq : subsetDiffCollisionAvg P k X X' =
      (∑ K₀ ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        P.real {u | (starMat s Afix top J K₀ u.1 u.2).permanent = 0}) /
        (m.choose k : ℝ) := by
    rw [subsetDiffCollisionAvg_def]; congr 1
    refine Finset.sum_congr rfl fun K₀ _ ↦ ?_; congr 1; ext ⟨ξ, ξ'⟩
    simp only [mem_ofPred_eq, X, X', coeff, colJ, A₀]
    rw [starMat_permanent_eq hs hsn Afix top hJcard K₀ ξ ξ']; simp_rw [mul_sub]; rfl
  have hcoeff_nonneg : 0 ≤ 2 * relHalaszConst / (1 - p) :=
    div_nonneg (mul_nonneg (by norm_num) relHalaszConst_pos.le) (sub_nonneg.mpr hp₁.le)
  calc Pmid.real {ξ | (minorMat_colSubset (concatMat Afix
        (Matrix.of (joinRows s top ξ 0))) J).permanent = z}
      = P.real {u | (∑ r : Fin m, X r u) + Y_T u = z} := hprob_eq
    _ ≤ ProbabilityTheory.levyConc (fun u ↦ (∑ r : Fin m, X r u) + Y_T u) P 0 :=
        ProbabilityTheory.measureReal_eq_le_levyConc_zero _ P z
    _ ≤ ProbabilityTheory.levyConc (fun u ↦ ∑ r : Fin m, X r u) P 0 :=
        anticoncentration_monotonicity hsumX_meas hYT_meas hS_indep
    _ ≤ (2 * relHalaszConst / (1 - p)) * Real.sqrt ((k : ℝ) / (m : ℝ)) *
          subsetDiffCollisionAvg P k X X' := hrel
    _ ≤ (2 * relHalaszConst / (1 - p)) * Real.sqrt ν * subsetDiffCollisionAvg P k X X' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hcoeff_nonneg)
          (subsetDiffCollisionAvg_nonneg P k X X')
    _ = _ := by rw [havg_eq]

end StepTwo

/-! ### 4. Step 3: Recursive Bound on `starMat` -/

section StepThree

private lemma continuous_starMat_permanent {n T s : ℕ}
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (J : Finset (Fin n))
    (K₀ : Finset (Fin (n - J.card))) :
    Continuous fun x : (Fin (n - s) → Fin (n + T) → ℝ) ×
        ((Fin (n + T) → ℝ) × (Fin (n + T) → ℝ)) ↦
      (starMat s Afix x.1 J K₀ x.2.1 x.2.2).permanent := by
  simp only [Matrix.permanent]
  refine continuous_finsetSum _ fun σ _ ↦ continuous_finsetProd _ fun i _ ↦ ?_
  simp only [starMat_def, minorMat_colSubset_def, minorMat_apply, concatMat_def, Matrix.of_apply]
  split_ifs with hT
  · exact continuous_const
  · simp only [joinRows_def]; split_ifs
    · fun_prop
    · simp only [starRow_def]; split_ifs <;> fun_prop
    · exact continuous_const

private lemma permanent_submatrix_equiv_left_right {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R] (M : Matrix β β R) (ρ γ : α ≃ β) :
    (M.submatrix ρ γ).permanent = M.permanent := by
  have hsub : M.submatrix ρ γ = (M.submatrix γ γ).submatrix (ρ.trans γ.symm) id := by
    ext i j; simp
  have heq : (M.submatrix γ γ).permanent = M.permanent := by
    simp only [Matrix.permanent]
    refine Finset.sum_bijective (fun σ : Equiv.Perm α ↦ γ.symm.trans (σ.trans γ))
      ⟨fun _ _ h ↦ by ext a; exact γ.injective (by simpa using Equiv.congr_fun h (γ a)),
        fun τ ↦ ⟨γ.trans (τ.trans γ.symm), by ext b; simp⟩⟩
      (fun _ ↦ by simp) fun σ _ ↦ Fintype.prod_equiv γ _ _ fun a ↦ by simp
  rw [hsub, Matrix.permanent_permute_cols (ρ.trans γ.symm) (M.submatrix γ γ), heq]

private lemma permanent_fin_succ_last_row_eq_zero {T : ℕ}
    (M : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ)
    (hlast : ∀ j : Fin T, M (Fin.last T) j.castSucc = 0) :
    M.permanent =
      M (Fin.last T) (Fin.last T) * (M.submatrix Fin.castSucc Fin.castSucc).permanent := by
  classical
  let extPerm (τ : Equiv.Perm (Fin T)) : Equiv.Perm (Fin (T + 1)) :=
    { toFun := Fin.lastCases (Fin.last T) (fun j ↦ (τ j).castSucc)
      invFun := Fin.lastCases (Fin.last T) (fun j ↦ (τ.symm j).castSucc)
      left_inv := Fin.lastCases (by simp) (fun j ↦ by simp)
      right_inv := Fin.lastCases (by simp) (fun j ↦ by simp) }
  let pS : Equiv.Perm (Fin (T + 1)) → Prop := fun σ ↦ σ (Fin.last T) = Fin.last T
  have hsum_sub : M.permanent = ∑ σ ∈ Finset.univ.filter pS, ∏ i : Fin (T + 1), M (σ i) i := by
    simp only [Matrix.permanent]
    refine (Finset.sum_subset (Finset.filter_subset pS Finset.univ) fun σ _ hnot ↦ ?_).symm
    have hne : σ.symm (Fin.last T) ≠ Fin.last T := fun h ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using congr_arg σ h.symm⟩)
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne
    exact Finset.prod_eq_zero (Finset.mem_univ j.castSucc)
      (by rw [hj, Equiv.apply_symm_apply, ← hj, hlast j])
  rw [hsum_sub, Matrix.permanent, Finset.mul_sum]; symm
  refine Finset.sum_bij (fun τ _ ↦ extPerm τ)
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pS, extPerm]⟩)
    (fun τ₁ _ τ₂ _ h ↦ by
      ext j; exact congr_arg Fin.val (by simpa [extPerm] using Equiv.congr_fun h j.castSucc))
    (fun σ hσ ↦ ?_) (fun τ _ ↦ by rw [Fin.prod_univ_castSucc, mul_comm]; simp [extPerm])
  have hfix : σ (Fin.last T) = Fin.last T := (Finset.mem_filter.mp hσ).2
  have h_ne (j : Fin T) : σ j.castSucc ≠ Fin.last T :=
    fun h ↦ j.castSucc_lt_last.ne (σ.injective (h.trans hfix.symm))
  have hs_ne (j : Fin T) : σ.symm j.castSucc ≠ Fin.last T :=
    fun h ↦ by have := congr_arg σ h; simp [hfix] at this
  let f (j : Fin T) := (Fin.exists_castSucc_eq.mpr (h_ne j)).choose
  let g (j : Fin T) := (Fin.exists_castSucc_eq.mpr (hs_ne j)).choose
  have hf (j : Fin T) : (f j).castSucc = σ j.castSucc :=
    (Fin.exists_castSucc_eq.mpr (h_ne j)).choose_spec
  have hg (j : Fin T) : (g j).castSucc = σ.symm j.castSucc :=
    (Fin.exists_castSucc_eq.mpr (hs_ne j)).choose_spec
  refine ⟨⟨f, g, fun j ↦ Fin.castSucc_injective _ (by rw [hg, hf, σ.symm_apply_apply]),
    fun j ↦ Fin.castSucc_injective _ (by rw [hf, hg, σ.apply_symm_apply])⟩, Finset.mem_univ _, ?_⟩
  ext i; exact Fin.lastCases (by simp [extPerm, hfix]) (fun j ↦ by simp [extPerm, hf j]) i

private lemma pi_map_comp_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : Type*} [MeasurableSpace α] (ν : κ → Measure α) [∀ k, IsProbabilityMeasure (ν k)]
    {f : ι → κ} (hf : Function.Injective f) :
    (Measure.pi ν).map (fun (x : κ → α) i ↦ x (f i)) = Measure.pi (fun i ↦ ν (f i)) := by
  classical
  refine (Measure.pi_eq fun S hS ↦ ?_).symm
  let S' : κ → Set α := fun k ↦ if hk : ∃ i, f i = k then S hk.choose else Set.univ
  have hS'_eq (i : ι) : S' (f i) = S i := by
    have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
    simp only [S', hex, ↓reduceDIte, hf hex.choose_spec]
  rw [Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply (f i))
      (MeasurableSet.pi Set.countable_univ fun i _ ↦ hS i),
    show (fun (x : κ → α) i ↦ x (f i)) ⁻¹' (Set.univ.pi S) = Set.univ.pi S' from by
      ext x; simp only [mem_preimage, mem_univ_pi]; refine ⟨fun h k ↦ ?_, fun h i ↦ by
        simpa [hS'_eq i] using h (f i)⟩
      by_cases hk : ∃ i, f i = k
      · exact hk.choose_spec ▸ hS'_eq hk.choose ▸ h hk.choose
      · simp [S', hk],
    Measure.pi_pi, ← Finset.prod_mul_prod_compl (Finset.univ.image f),
    Finset.prod_eq_one (s := (Finset.univ.image f)ᶜ) (fun k hk ↦ by simp [S',
      show ¬ ∃ i, f i = k from fun ⟨i, hi⟩ ↦ (Finset.mem_compl.mp hk)
        (hi ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)), measure_univ]),
    mul_one, Finset.prod_image fun _ _ _ _ h ↦ hf h]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hS'_eq i]

/-- Step 3 (`main.tex:665-681`): for fixed `J` (`J.card = s - 1`) and
`K₀ : Finset (Fin (n - J.card))`, the joint probability that
`(starMat s Afix top J K₀ ξ ξ').permanent = 0` is at most
`p ^ K₀.card + permMaxConc p (n - s)`. -/
theorem starMat_prob_le {p : ℝ} {n T s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    {Afix : Matrix (Fin T) (Fin (n + T)) ℝ} (hA : hasTrailingNonzeroPerm Afix)
    {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ)
    {J : Finset (Fin n)} (hJcard : J.card = s - 1) (K₀ : Finset (Fin (n - J.card))) :
    ((topLaw s μ).prod ((midLaw s hs hsn μ).prod (midLaw s hs hsn μ))).real
        {x | (starMat s Afix x.1 J K₀ x.2.1 x.2.2).permanent = 0} ≤
      p ^ K₀.card + permMaxConc p (n - s) := by
  classical
  have hvalid := (isValidEntryLaws_iff p μ).mp hμ
  have (i : Fin n) (j : Fin (n + T)) : IsProbabilityMeasure (μ i j) := hvalid.1 i j
  have hp₀ : 0 ≤ p := (ProbabilityTheory.levyConc_nonneg id (μ ⟨0, by omega⟩ ⟨0, by omega⟩)
    0).trans (hvalid.2 ⟨0, by omega⟩ ⟨0, by omega⟩)
  let Ptop := topLaw s μ; let Pmid := midLaw s hs hsn μ
  have : IsProbabilityMeasure Ptop := isProbabilityMeasure_topLaw s hμ
  have : IsProbabilityMeasure Pmid := isProbabilityMeasure_midLaw s hs hsn hμ
  let colJ := complColEmb J; let c_r (r : Fin (n - J.card)) := Fin.castAddEmb T (colJ r)
  have hc_inj : Function.Injective c_r := (Fin.castAddEmb T).injective.comp colJ.injective
  let Z_row : Set ((Fin (n + T) → ℝ) × (Fin (n + T) → ℝ)) :=
    {u | ∀ r ∈ K₀, u.1 (c_r r) = u.2 (c_r r)}
  have hZrow_meas : MeasurableSet Z_row := by
    rw [show Z_row = ⋂ r ∈ K₀, {u : (Fin (n + T) → ℝ) × (Fin (n + T) → ℝ) |
        u.1 (c_r r) - u.2 (c_r r) = 0} from by ext ⟨ξ, ξ'⟩; simp [Z_row, sub_eq_zero]]
    exact Finset.measurableSet_biInter _ fun r _ ↦ (((measurable_pi_apply _).comp
      measurable_fst).sub ((measurable_pi_apply _).comp measurable_snd))
      (measurableSet_singleton 0)
  let νrow : Fin (n + T) → Measure ℝ := fun j ↦ μ ⟨n - s, by omega⟩ j
  have hZrow_le : (Pmid.prod Pmid) Z_row ≤ ENNReal.ofReal (p ^ K₀.card) := by
    rw [Measure.prod_apply hZrow_meas]
    refine (lintegral_mono (μ := Pmid) fun ξ ↦ ?_).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    let S : Fin (n + T) → Set ℝ := fun j ↦ if j ∈ K₀.image c_r then {ξ j} else Set.univ
    have hpre : Prod.mk ξ ⁻¹' Z_row = Set.univ.pi S := by
      ext ξ'; simp only [mem_preimage, mem_ofPred_eq, Z_row, mem_univ_pi, S]; constructor
      · intro h j; split_ifs with hj
        · rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩; exact (h r hr).symm
        · trivial
      · intro h r hr; have h1 := h (c_r r)
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_image_of_mem _ hr) hn)] at h1
        exact h1.symm
    rw [hpre, show Pmid = Measure.pi νrow from midLaw_def s hs hsn μ, Measure.pi_pi,
      ← Finset.prod_mul_prod_compl (K₀.image c_r),
      Finset.prod_eq_one (s := (K₀.image c_r)ᶜ) (fun j hj ↦ by
        dsimp only [S]; rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm (Finset.mem_compl.mp hj)),
          measure_univ]),
      mul_one]
    refine (Finset.prod_le_prod fun j hj ↦ ?_).trans_eq (by
      rw [Finset.prod_const, Finset.card_image_of_injective K₀ hc_inj, ← ENNReal.ofReal_pow hp₀])
    simp only [S, ite_eq_left_iff.mpr (fun hn ↦ absurd hj hn)]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (νrow j) _), ← measureReal_def,
      show {ξ j} = {x : ℝ | |id x - ξ j| ≤ 0} by ext; simp [sub_eq_zero]]
    exact ENNReal.ofReal_le_ofReal ((ProbabilityTheory.measureReal_abs_sub_le_levyConc
      id (νrow j) 0 (ξ j)).trans (hvalid.2 ⟨n - s, by omega⟩ j))
  let SJ := J.map (Fin.castAddEmb T)
  have hSJ_card : SJ.card = s - 1 := by rw [Finset.card_map, hJcard]
  have heq_dim : (n - s) + (T + 1) = n + T - SJ.card := by omega
  let eCol : Fin ((n - s) + (T + 1)) ≃ Fin (n + T - SJ.card) :=
    (Fin.castOrderIso heq_dim).toEquiv
  let col' : Fin ((n - s) + (T + 1)) → Fin (n + T) := fun c ↦
    if hc : c.1 < n - s + 1 then Fin.castAddEmb T (colJ ⟨c.1, by omega⟩)
    else Fin.natAdd n ⟨c.1 - (n - s + 1), by omega⟩
  have hcol'_strict : StrictMono col' := fun c₁ c₂ hc ↦ by
    by_cases h1 : c₁.1 < n - s + 1 <;> by_cases h2 : c₂.1 < n - s + 1 <;>
      simp only [col', h1, h2, ↓reduceDIte, Fin.lt_def]
    · exact colJ.strictMono (Fin.mk_lt_mk.mpr hc)
    · exact (colJ ⟨c₁.1, by omega⟩).isLt.trans_le (by simp)
    · omega
    · dsimp; omega
  have hcol'_mem (c : Fin ((n - s) + (T + 1))) : col' c ∈ Finset.univ \ SJ := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, SJ, Finset.mem_map]
    rintro ⟨i, hi, hij⟩
    by_cases hc : c.1 < n - s + 1 <;> simp only [col', hc, ↓reduceDIte] at hij
    · exact complColEmb_notMem J ⟨c.1, by omega⟩ ((Fin.castAddEmb T).injective hij ▸ hi)
    · have hv := congr_arg Fin.val hij
      simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  have hScard : (Finset.univ \ SJ).card = n + T - SJ.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hcol_eq : (fun r : Fin (n + T - SJ.card) ↦ col' (eCol.symm r)) =
      (Finset.univ \ SJ).orderEmbOfFin hScard :=
    Finset.orderEmbOfFin_unique hScard (fun r ↦ hcol'_mem (eCol.symm r))
      fun _ _ hr ↦ hcol'_strict ((Fin.castOrderIso heq_dim).symm.strictMono hr)
  let rowPermFun (r : Fin ((n - s) + (T + 1))) : Fin (n + T - SJ.card) :=
    if h1 : r.1 < T then ⟨r.1, by omega⟩
    else if h2 : r.1 = T then ⟨T + (n - s), by omega⟩ else ⟨T + (r.1 - (T + 1)), by omega⟩
  have hrowPerm_inj : Function.Injective rowPermFun := fun r₁ r₂ hr ↦ by
    dsimp only [rowPermFun] at hr; split_ifs at hr <;>
      have hv := congr_arg Fin.val hr <;> dsimp at hv <;> exact Fin.ext (by omega)
  let eRow : Fin ((n - s) + (T + 1)) ≃ Fin (n + T - SJ.card) := Equiv.ofBijective rowPermFun
    ((Fintype.bijective_iff_injective_and_card rowPermFun).mpr ⟨hrowPerm_inj, by simp [heq_dim]⟩)
  let projTop : (Fin (n - s) → Fin (n + T) → ℝ) → (Fin (n - s) → Fin ((n - s) + (T + 1)) → ℝ) :=
    fun top i c ↦ top i (col' c)
  have hprojTop_meas : Measurable projTop := Measurable.of_eval fun i ↦ Measurable.of_eval fun c ↦
    (measurable_pi_apply (col' c)).comp (measurable_pi_apply i)
  let μ' : Fin (n - s) → Fin ((n - s) + (T + 1)) → Measure ℝ :=
    fun i c ↦ μ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n s)⟩ (col' c)
  have hμ' : IsValidEntryLaws p μ' := (isValidEntryLaws_iff p μ').mpr
    ⟨fun i c ↦ hvalid.1 _ (col' c), fun i c ↦ hvalid.2 _ (col' c)⟩
  have := isProbabilityMeasure_matLaw hμ'
  have hmapTop : Ptop.map projTop = matLaw μ' := by
    let πC : (Fin (n + T) → ℝ) → (Fin ((n - s) + (T + 1)) → ℝ) := fun row c ↦ row (col' c)
    have hC : Measurable πC := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    rw [show Ptop = Measure.pi fun i : Fin (n - s) ↦ Measure.pi fun j ↦
          μ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n s)⟩ j from topLaw_def s μ,
      show projTop = fun top i ↦ πC (top i) from rfl,
      Measure.pi_map_pi fun _ ↦ hC.aemeasurable, matLaw_def]
    congr 1; funext i; exact pi_map_comp_injective _ hcol'_strict.injective
  have htop_le (u : (Fin (n + T) → ℝ) × (Fin (n + T) → ℝ)) :
      Ptop {top | (starMat s Afix top J K₀ u.1 u.2).permanent = 0} ≤
        Z_row.indicator (fun _ ↦ (1 : ENNReal)) u + ENNReal.ofReal (permMaxConc p (n - s)) := by
    by_cases hu : u ∈ Z_row
    · rw [Set.indicator_of_mem hu]; exact (prob_le_one : Ptop _ ≤ 1).trans le_self_add
    · rw [Set.indicator_of_notMem hu, zero_add]
      simp only [Z_row, mem_ofPred_eq, not_forall] at hu
      rcases hu with ⟨r₀, hr₀K, hr₀_ne⟩
      have hsr_ne : starRow J K₀ u.1 u.2 (col' ⟨r₀.1, by omega⟩) ≠ 0 := by
        have hc_eq : col' ⟨r₀.1, by omega⟩ = c_r r₀ := by
          simp only [col', show r₀.1 < n - s + 1 by omega, ↓reduceDIte, c_r]
        rw [hc_eq, starRow_castAdd_compl, ite_eq_left_iff.mpr (fun hn ↦ absurd hr₀K hn)]
        exact sub_ne_zero.mpr hr₀_ne
      let Afix' : Matrix (Fin (T + 1)) (Fin ((n - s) + (T + 1))) ℝ := Matrix.of fun i c ↦
        if hi : i.1 < T then Afix ⟨i.1, hi⟩ (col' c) else starRow J K₀ u.1 u.2 (col' c)
      let colsFun : Fin (T + 1) → Fin ((n - s) + (T + 1)) := fun j ↦
        if hj : j.1 < T then ⟨(n - s + 1) + j.1, by omega⟩ else ⟨r₀.1, by omega⟩
      have hcols_inj : Function.Injective colsFun := fun j₁ j₂ hj ↦ by
        dsimp only [colsFun] at hj; split_ifs at hj <;>
          have hv := congr_arg Fin.val hj <;> dsimp at hv <;> exact Fin.ext (by omega)
      let cols : Fin (T + 1) ↪ Fin ((n - s) + (T + 1)) := ⟨colsFun, hcols_inj⟩
      have hcol_cast (j : Fin T) : col' (cols j.castSucc) = Fin.natAdd n j := by
        have h1 : cols j.castSucc = ⟨(n - s + 1) + j.1, by omega⟩ := by
          change colsFun j.castSucc = _
          simp only [colsFun, Fin.val_castSucc, j.isLt, ↓reduceDIte]
        rw [h1]; simp only [col', show ¬ (n - s + 1) + j.1 < n - s + 1 by omega, ↓reduceDIte]
        exact Fin.ext (by simp)
      have hAfix' : hasNonzeroPermSubmatrix Afix' := by
        refine (hasNonzeroPermSubmatrix_iff Afix').mpr ⟨cols, ?_⟩
        let M := Afix'.submatrix id cols
        have hM_perm := permanent_fin_succ_last_row_eq_zero M fun j ↦ by
          simp only [M, Matrix.submatrix_apply, id_eq, Afix', Matrix.of_apply, Fin.val_last,
            lt_irrefl, ↓reduceDIte, hcol_cast j, starRow_natAdd]
        have hM_diag : M (Fin.last T) (Fin.last T) =
            starRow J K₀ u.1 u.2 (col' ⟨r₀.1, by omega⟩) := by
          have h1 : cols (Fin.last T) = ⟨r₀.1, by omega⟩ := by
            change colsFun (Fin.last T) = _; simp [colsFun]
          simp only [M, Matrix.submatrix_apply, id_eq, Afix', Matrix.of_apply, Fin.val_last,
            lt_irrefl, ↓reduceDIte, h1]
        have hM_sub : M.submatrix Fin.castSucc Fin.castSucc =
            Afix.submatrix id (Fin.natAdd n : Fin T → Fin (n + T)) := by
          ext i j; simp only [M, Matrix.submatrix_apply, id_eq, Afix', Matrix.of_apply,
            Fin.val_castSucc, i.isLt, ↓reduceDIte, hcol_cast j]
        rw [hM_perm, hM_diag, hM_sub]
        exact mul_ne_zero hsr_ne ((hasTrailingNonzeroPerm_iff Afix).mp hA)
      have hperm_eq (top : Fin (n - s) → Fin (n + T) → ℝ) :
          (starMat s Afix top J K₀ u.1 u.2).permanent =
            (concatMat Afix' (Matrix.of (projTop top))).permanent := by
        rw [← permanent_submatrix_equiv_left_right
          (starMat s Afix top J K₀ u.1 u.2) eRow eCol]
        refine congrArg Matrix.permanent ?_; ext r c
        rw [Matrix.submatrix_apply, starMat_def, minorMat_colSubset_def, minorMat_apply,
          show (Finset.univ \ SJ).orderEmbOfFin hScard (eCol c) = col' c from by
            simpa using (congr_fun hcol_eq (eCol c)).symm,
          concatMat_def, concatMat_def, Matrix.of_apply, Matrix.of_apply]
        by_cases h1 : r.1 < T
        · have hr_lt : (eRow r).1 < T := by change (rowPermFun r).1 < T; simp [rowPermFun, h1]
          simp only [show (Fin.castLE (Nat.sub_le (n + T) SJ.card) (eRow r)).1 < T from hr_lt,
            ↓reduceDIte, show r.1 < T + 1 by omega, Afix', Matrix.of_apply, h1]
          congr 1; exact Fin.ext (by change (rowPermFun r).1 = r.1; simp [rowPermFun, h1])
        · by_cases h2 : r.1 = T
          · have hr_eq : (eRow r).1 = T + (n - s) := by
              change (rowPermFun r).1 = T + (n - s); simp [rowPermFun, h2]
            have hidx : (⟨(Fin.castLE (Nat.sub_le (n + T) SJ.card) (eRow r)).1 - T,
                by omega⟩ : Fin n) = ⟨n - s, by omega⟩ := Fin.ext (by dsimp; omega)
            simp only [show ¬ (Fin.castLE (Nat.sub_le (n + T) SJ.card) (eRow r)).1 < T by
                dsimp; omega,
              ↓reduceDIte, show r.1 < T + 1 by omega, Afix', Matrix.of_apply, h1, hidx,
              joinRows_mid]
          · have hr_eq : (eRow r).1 = T + (r.1 - (T + 1)) := by
              change (rowPermFun r).1 = T + (r.1 - (T + 1)); simp [rowPermFun, h1, h2]
            have hlt : (⟨(Fin.castLE (Nat.sub_le (n + T) SJ.card) (eRow r)).1 - T,
                by omega⟩ : Fin n).1 < n - s := by dsimp; omega
            simp only [show ¬ (Fin.castLE (Nat.sub_le (n + T) SJ.card) (eRow r)).1 < T by
                dsimp; omega,
              show ¬ r.1 < T + 1 by omega, ↓reduceDIte, projTop, Matrix.of_apply]
            rw [joinRows_rows_lt top (starRow J K₀ u.1 u.2) 0 hlt]
            congr 1; exact Fin.ext (by dsimp; omega)
      have hev : {top | (starMat s Afix top J K₀ u.1 u.2).permanent = 0} =
          projTop ⁻¹' {top' | |(concatMat Afix' (Matrix.of top')).permanent - 0| ≤ 0} := by
        ext top; simp [hperm_eq top]
      have hB_meas : MeasurableSet
          {top' : Fin (n - s) → Fin ((n - s) + (T + 1)) → ℝ |
            |(concatMat Afix' (Matrix.of top')).permanent - 0| ≤ 0} :=
        measurableSet_le (continuous_abs.measurable.comp
          ((measurable_concatMat_permanent Afix').sub_const 0)) measurable_const
      rw [hev, ← Measure.map_apply hprojTop_meas hB_meas, hmapTop,
        ← ENNReal.ofReal_toReal (measure_ne_top (matLaw μ') _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal ((ProbabilityTheory.measureReal_abs_sub_le_levyConc
        (fun top' ↦ (concatMat Afix' (Matrix.of top')).permanent) (matLaw μ') 0 0).trans
        (le_permMaxConc hAfix' hμ'))
  let E_all : Set ((Fin (n - s) → Fin (n + T) → ℝ) ×
      ((Fin (n + T) → ℝ) × (Fin (n + T) → ℝ))) :=
    {x | (starMat s Afix x.1 J K₀ x.2.1 x.2.2).permanent = 0}
  have hEall_meas : MeasurableSet E_all :=
    (continuous_starMat_permanent Afix J K₀).measurable (measurableSet_singleton 0)
  rw [show {x | (starMat s Afix x.1 J K₀ x.2.1 x.2.2).permanent = 0} = E_all from rfl,
    measureReal_def, Measure.prod_apply_symm hEall_meas]
  have hlint : ∫⁻ u, Ptop ((fun top ↦ (top, u)) ⁻¹' E_all) ∂(Pmid.prod Pmid) ≤
      ENNReal.ofReal (p ^ K₀.card + permMaxConc p (n - s)) :=
    calc ∫⁻ u, Ptop ((fun top ↦ (top, u)) ⁻¹' E_all) ∂(Pmid.prod Pmid)
        ≤ ∫⁻ u, (Z_row.indicator (fun _ ↦ (1 : ENNReal)) u +
            ENNReal.ofReal (permMaxConc p (n - s))) ∂(Pmid.prod Pmid) := lintegral_mono htop_le
      _ = (Pmid.prod Pmid) Z_row + ENNReal.ofReal (permMaxConc p (n - s)) := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator hZrow_meas,
            setLIntegral_one, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (p ^ K₀.card) + ENNReal.ofReal (permMaxConc p (n - s)) :=
          add_le_add hZrow_le le_rfl
      _ = ENNReal.ofReal (p ^ K₀.card + permMaxConc p (n - s)) :=
          (ENNReal.ofReal_add (pow_nonneg hp₀ _) (permMaxConc_nonneg p (n - s))).symm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg (pow_nonneg hp₀ _) (permMaxConc_nonneg p (n - s))))

end StepThree

/-! ### 5. Main Lemma: `lem:hard-bound` (`hard_bound`) -/

section HardBound

private lemma pairSet_card_eq {n s : ℕ} (hs : 1 ≤ s) :
    ((((Finset.univ : Finset (Fin n)).powersetCard s) ×ˢ
      ((Finset.univ : Finset (Fin n)).powersetCard (s - 1))).filter
        fun q ↦ q.2 ⊆ q.1).card = s * n.choose s := by
  let U := (Finset.univ : Finset (Fin n)).powersetCard s
  rw [show (((Finset.univ : Finset (Fin n)).powersetCard s) ×ˢ
        ((Finset.univ : Finset (Fin n)).powersetCard (s - 1))).filter (fun q ↦ q.2 ⊆ q.1) =
      U.biUnion fun I ↦ (I.powersetCard (s - 1)).map
        ⟨fun J ↦ (I, J), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ from by
      ext ⟨I, J⟩; simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_biUnion, Finset.mem_map, Prod.ext_iff, Finset.subset_univ, true_and]
      exact ⟨fun ⟨⟨hIc, hJc⟩, hJI⟩ ↦ ⟨I, hIc, J, ⟨hJI, hJc⟩, rfl, rfl⟩,
        fun ⟨_, hIc, _, ⟨hJI, hJc⟩, rfl, rfl⟩ ↦ ⟨⟨hIc, hJc⟩, hJI⟩⟩,
    Finset.card_biUnion fun I₁ _ I₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_map, Prod.ext_iff] at h1 h2
      rcases h1 with ⟨_, _, h1, _⟩; rcases h2 with ⟨_, _, h2, _⟩; exact hne (h1.trans h2.symm),
    Finset.sum_eq_card_nsmul (b := s) fun I hI ↦ by
      rw [Finset.card_map, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hI).2]
      simpa [show (s - 1) + 1 = s by omega] using Nat.choose_succ_self_right (s - 1),
    smul_eq_mul, mul_comm, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma exp_bound_of_pow {p a r c : ℝ} {n k : ℕ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ha₀ : 0 < a) (ha_exp : a ≤ Real.exp ((r / 2) * (n : ℝ)))
    (hc_le : c ≤ r / 2) (hkn : (n : ℝ) * (r / (-Real.log p)) ≤ (k : ℝ)) :
    a * p ^ k ≤ Real.exp (-c * (n : ℝ)) := by
  have hlog_neg : Real.log p < 0 := Real.log_neg hp₀ hp₁
  have hkr : (k : ℝ) * Real.log p ≤ -r * (n : ℝ) :=
    (mul_le_mul_of_nonpos_right hkn hlog_neg.le).trans_eq (by field_simp [hlog_neg.ne])
  have hp_exp : p ^ k = Real.exp ((k : ℝ) * Real.log p) := by
    rw [← Real.exp_log hp₀, ← Real.exp_nat_mul]; simp [Real.exp_log hp₀]
  have hexp2 : Real.exp ((r / 2) * (n : ℝ)) * Real.exp (-r * (n : ℝ)) ≤
      Real.exp (-c * (n : ℝ)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc a * p ^ k = a * Real.exp ((k : ℝ) * Real.log p) := by rw [hp_exp]
    _ ≤ a * Real.exp (-r * (n : ℝ)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hkr) ha₀.le
    _ ≤ Real.exp ((r / 2) * (n : ℝ)) * Real.exp (-r * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right ha_exp (Real.exp_pos _).le
    _ ≤ Real.exp (-c * (n : ℝ)) := hexp2

/-- Joint minor anticoncentration bound (`lem:hard-bound`): for fixed `0 < p < 1` and `α > 0`,
there exist `c > 0` and `N ≥ 1` such that for all `n ≥ N`, `1 ≤ s ≤ n`, `Afix` with
`hasTrailingNonzeroPerm Afix`, `IsValidEntryLaws p μ`, and `z : ℝ`,
`Pr[E_z(s-1)^c ∩ E(s, α)] ≤ Pr[E_z(s-1, α/(4s))^c ∩ E(s, α)] ≤ α p^s f_p(n-s) + exp(-c n)`. -/
theorem hard_bound :
    ∀ {p : ℝ}, 0 < p → p < 1 → ∀ {α : ℝ}, 0 < α →
      ∃ c > (0 : ℝ), ∃ N : ℕ, 1 ≤ N ∧
        ∀ {n T s : ℕ}, N ≤ n → 1 ≤ s → s ≤ n →
          ∀ (Afix : Matrix (Fin T) (Fin (n + T)) ℝ), hasTrailingNonzeroPerm Afix →
          ∀ (μ : Fin n → Fin (n + T) → Measure ℝ), IsValidEntryLaws p μ → ∀ z : ℝ,
            (matLaw μ).real ((eventGoodZ Afix z (s - 1) 0)ᶜ ∩ eventGoodZ Afix 0 s α) ≤
              (matLaw μ).real ((eventGoodZ Afix z (s - 1) (α / (4 * s)))ᶜ ∩
                eventGoodZ Afix 0 s α) ∧
            (matLaw μ).real ((eventGoodZ Afix z (s - 1) (α / (4 * s)))ᶜ ∩
                eventGoodZ Afix 0 s α) ≤
              α * p ^ s * permMaxConc p (n - s) + Real.exp (-c * (n : ℝ)) := by
  intro p hp₀ hp₁ α hα
  let C : ℝ := 2 * relHalaszConst / (1 - p)
  have hC_pos : 0 < C := div_pos (mul_pos (by norm_num) relHalaszConst_pos) (sub_pos.mpr hp₁)
  let ν : ℝ := min ((1 - p) / 16) (((α ^ 2 * p) / (4 * C)) ^ 2)
  have hν_pos : 0 < ν := lt_min (div_pos (sub_pos.mpr hp₁) (by norm_num))
    (sq_pos_of_pos (div_pos (mul_pos (sq_pos_of_pos hα) hp₀) (mul_pos (by norm_num) hC_pos)))
  have hν_lt : ν < (1 - p) / 8 := (min_le_left _ _).trans_lt (by linarith [sub_pos.mpr hp₁])
  have hsqrt_ν : Real.sqrt ν ≤ (α ^ 2 * p) / (4 * C) :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have hlog_neg : Real.log p < 0 := Real.log_neg hp₀ hp₁
  have hneglog_pos : 0 < -Real.log p := neg_pos.mpr hlog_neg
  let r₁ : ℝ := (-Real.log p) / 4; let r₂ : ℝ := ν * (-Real.log p) / 4
  let c : ℝ := min (r₁ / 2) (r₂ / 2)
  have hc_pos : 0 < c := lt_min (div_pos (div_pos hneglog_pos (by norm_num)) (by norm_num))
    (div_pos (div_pos (mul_pos hν_pos hneglog_pos) (by norm_num)) (by norm_num))
  let M : ℝ := max 4 (max (2 * (4 / α + 1) / ν) (max (4 / ν) (Real.log (max 2 α) / c)))
  let N : ℕ := Nat.ceil M
  have h4_le_N : 4 ≤ N := by exact_mod_cast (le_max_left 4 _).trans (Nat.le_ceil M)
  refine ⟨c, hc_pos, N, by omega, fun {n T s} hn hs hsn Afix hA μ hμ z ↦ ?_⟩
  refine ⟨hard_bound_mono s hα z Afix hμ, ?_⟩
  classical
  have hvalid := (isValidEntryLaws_iff p μ).mp hμ
  have hM_le_n : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast hn)
  have hmax_exp : max 2 α ≤ Real.exp (c * (n : ℝ)) := by
    have h1 : Real.log (max 2 α) / c ≤ (n : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM_le_n)
    rw [← Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_left 2 α))]
    exact Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ hc_pos).mp h1])
  let E_all : Set (Fin n → Fin (n + T) → ℝ) :=
    (eventGoodZ Afix z (s - 1) (α / (4 * s)))ᶜ ∩ eventGoodZ Afix 0 s α
  let Ebad (top : Fin (n - s) → Fin (n + T) → ℝ) : Set (Fin (n + T) → ℝ) :=
    {ξ | joinRows s top ξ 0 ∉ eventGoodZ Afix z (s - 1) (α / (4 * s))}
  let goodTop : Set (Fin (n - s) → Fin (n + T) → ℝ) :=
    {top | joinRows s top 0 0 ∈ eventGoodZ Afix 0 s α}
  have hEall_meas : MeasurableSet E_all := (measurableSet_eventGoodZ Afix z (s - 1)
    (α / (4 * s))).compl.inter (measurableSet_eventGoodZ Afix 0 s α)
  let Ptop := topLaw s μ; let Pmid := midLaw s hs hsn μ; let Pbot := botLaw s hs hsn μ
  have : IsProbabilityMeasure (matLaw μ) := isProbabilityMeasure_matLaw hμ
  have : IsProbabilityMeasure Ptop := isProbabilityMeasure_topLaw s hμ
  have : IsProbabilityMeasure Pmid := isProbabilityMeasure_midLaw s hs hsn hμ
  have : IsProbabilityMeasure Pbot := isProbabilityMeasure_botLaw s hs hsn hμ
  have hmat_eq : (matLaw μ) E_all = ∫⁻ top,
      (Pmid.prod Pbot) (Prod.mk top ⁻¹' ((splitMatEquiv s hs hsn).symm ⁻¹' E_all)) ∂Ptop := by
    rw [show (matLaw μ) E_all = ((matLaw μ).map (splitMatEquiv s hs hsn))
          ((splitMatEquiv s hs hsn).symm ⁻¹' E_all) from by
        rw [MeasurableEquiv.map_apply]; congr 1; ext x
        simp only [mem_preimage, MeasurableEquiv.symm_apply_apply],
      map_splitMatEquiv_matLaw_eq s hs hsn μ hvalid.1,
      Measure.prod_apply (hEall_meas.preimage (splitMatEquiv s hs hsn).symm.measurable)]
  have hslice_mem (top : Fin (n - s) → Fin (n + T) → ℝ) (htop : top ∈ goodTop) :
      Prod.mk top ⁻¹' ((splitMatEquiv s hs hsn).symm ⁻¹' E_all) = Ebad top ×ˢ Set.univ := by
    ext ⟨ξ, bot⟩
    simp only [mem_preimage, splitMatEquiv_symm_apply, E_all, mem_inter_iff, mem_compl_iff,
      mem_prod, mem_univ, and_true, Ebad, mem_ofPred_eq]
    have h1 : joinRows s top ξ bot ∈ eventGoodZ Afix z (s - 1) (α / (4 * s)) ↔
        joinRows s top ξ 0 ∈ eventGoodZ Afix z (s - 1) (α / (4 * s)) :=
      eventGoodZ_indep_of_ge Afix z (s - 1) (α / (4 * s)) fun r hr ↦ by
        by_cases hlt : r.1 < n - s
        · rw [joinRows_rows_lt _ _ _ hlt, joinRows_rows_lt _ _ _ hlt]
        · have hreq : r = ⟨n - s, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hreq, joinRows_mid, joinRows_mid]
    have h2 : joinRows s top ξ bot ∈ eventGoodZ Afix 0 s α ↔ top ∈ goodTop :=
      eventGoodZ_indep_of_ge Afix 0 s α fun r hr ↦ by
        rw [joinRows_rows_lt _ _ _ hr, joinRows_rows_lt _ _ _ hr]
    exact ⟨fun ⟨hn1, _⟩ ↦ h1.not.mp hn1, fun hn1 ↦ ⟨h1.not.mpr hn1, h2.mpr htop⟩⟩
  have hslice_notMem (top : Fin (n - s) → Fin (n + T) → ℝ) (htop : top ∉ goodTop) :
      Prod.mk top ⁻¹' ((splitMatEquiv s hs hsn).symm ⁻¹' E_all) = ∅ := by
    ext ⟨ξ, bot⟩
    simp only [mem_preimage, splitMatEquiv_symm_apply, E_all, mem_inter_iff, mem_compl_iff,
      mem_empty_iff_false, iff_false, not_and]
    intro _ hG; exact False.elim (htop ((eventGoodZ_indep_of_ge Afix 0 s α fun r hr ↦ by
      rw [joinRows_rows_lt _ _ _ hr, joinRows_rows_lt _ _ _ hr]).mp hG))
  by_cases hcase : n ≤ 2 * s
  · have hsec_le (top : Fin (n - s) → Fin (n + T) → ℝ) : (Pmid.prod Pbot)
        (Prod.mk top ⁻¹' ((splitMatEquiv s hs hsn).symm ⁻¹' E_all)) ≤
          ENNReal.ofReal (2 * p ^ (s - 1)) := by
      by_cases htop : top ∈ goodTop
      · rw [hslice_mem top htop, Measure.prod_prod, measure_univ, mul_one,
          ← ENNReal.ofReal_toReal (measure_ne_top Pmid _), ← measureReal_def]
        have hF_card : α * (n.choose s : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard
            s).filter fun I ↦ (minorMat_colSubset (concatMat Afix (Matrix.of
              (joinRows s top 0 0))) I).permanent ≠ 0).card : ℝ) := by
          have hm : joinRows s top 0 0 ∈ eventGoodZ Afix 0 s α := htop
          rw [mem_eventGoodZ_iff] at hm; exact hm.le
        obtain ⟨H, hH_sub, hH_card, _⟩ :=
          dense_set_family_pairs hs hsn hα (Finset.filter_subset _ _) hF_card
        exact ENNReal.ofReal_le_ofReal
          (comb_of_first_two hs hsn hα Afix z hμ top hH_sub hH_card).2
      · rw [hslice_notMem top htop, measure_empty]; exact zero_le
    have hE_le_pow : (matLaw μ).real E_all ≤ 2 * p ^ (s - 1) := by
      rw [measureReal_def]; refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [hmat_eq]; exact (lintegral_mono hsec_le).trans_eq (by simp)
    have hpow_exp : 2 * p ^ (s - 1) ≤ Real.exp (-c * (n : ℝ)) := by
      refine exp_bound_of_pow hp₀ hp₁ (by norm_num) ((le_max_left 2 α).trans (hmax_exp.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (Nat.cast_nonneg n))))) (min_le_left _ _) ?_
      have hreal : (n : ℝ) ≤ 4 * ((s - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 4 * (s - 1))
      have : (n : ℝ) * (r₁ / (-Real.log p)) = (n : ℝ) / 4 := by
        dsimp only [r₁]; field_simp [hlog_neg.ne]
      linarith
    linarith [mul_nonneg (mul_nonneg hα.le (pow_nonneg hp₀.le s)) (permMaxConc_nonneg p (n - s))]
  · have hsn2 : 2 * s < n := Nat.lt_of_not_ge hcase
    let k : ℕ := Nat.floor (ν * ((n - s + 1 : ℕ) : ℝ))
    have hn_half : (n : ℝ) / 2 ≤ ((n - s + 1 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * ((n - s + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * (n - s + 1))
      linarith
    have hk_ge_4α : 4 / α ≤ (k : ℝ) := by
      have h0 : 2 * (4 / α + 1) / ν ≤ (n : ℝ) :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hM_le_n)
      have h1 : 2 * (4 / α + 1) ≤ ν * (n : ℝ) := by linarith [(div_le_iff₀ hν_pos).mp h0]
      have h3 : 4 / α + 1 ≤ ν * ((n - s + 1 : ℕ) : ℝ) :=
        (by linarith : 4 / α + 1 ≤ ν * ((n : ℝ) / 2)).trans
          (mul_le_mul_of_nonneg_left hn_half hν_pos.le)
      linarith [Nat.lt_floor_add_one (ν * ((n - s + 1 : ℕ) : ℝ))]
    have hk_ge_νn4 : ν * (n : ℝ) / 4 ≤ (k : ℝ) := by
      have h0 : 4 / ν ≤ (n : ℝ) :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM_le_n))
      have h1 : 4 ≤ ν * (n : ℝ) := by linarith [(div_le_iff₀ hν_pos).mp h0]
      have h3 : ν * (n : ℝ) / 2 ≤ ν * ((n - s + 1 : ℕ) : ℝ) :=
        (by ring : ν * (n : ℝ) / 2 = ν * ((n : ℝ) / 2)).symm ▸
          mul_le_mul_of_nonneg_left hn_half hν_pos.le
      linarith [Nat.lt_floor_add_one (ν * ((n - s + 1 : ℕ) : ℝ))]
    let PairSet : Finset (Finset (Fin n) × Finset (Fin n)) :=
      (((Finset.univ : Finset (Fin n)).powersetCard s) ×ˢ
        ((Finset.univ : Finset (Fin n)).powersetCard (s - 1))).filter fun q ↦ q.2 ⊆ q.1
    have hPair_card : PairSet.card = s * n.choose s := pairSet_card_eq hs
    have hchoose_pos : (0 : ℝ) < n.choose s := Nat.cast_pos.mpr (Nat.choose_pos hsn)
    have hPair_pos : (0 : ℝ) < PairSet.card := by
      rw [hPair_card, Nat.cast_mul]; exact mul_pos (Nat.cast_pos.mpr hs) hchoose_pos
    have hcoeff_prod : (4 * C * Real.sqrt ν / α) * p ^ (s - 1) ≤ α * p ^ s := by
      have h1 : 4 * C * Real.sqrt ν / α ≤ α * p :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ν (by positivity))
          hα.le).trans_eq (by field_simp [hC_pos.ne', hα.ne'])
      rw [show s = (s - 1) + 1 by omega, pow_succ', show (s - 1) + 1 - 1 = s - 1 by omega]
      calc (4 * C * Real.sqrt ν / α) * p ^ (s - 1) ≤ (α * p) * p ^ (s - 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hp₀.le (s - 1))
        _ = α * (p * p ^ (s - 1)) := by ring
    let starAll (q : Finset (Fin n) × Finset (Fin n)) (K₀ : Finset (Fin (n - q.2.card))) :
        Set ((Fin (n - s) → Fin (n + T) → ℝ) × ((Fin (n + T) → ℝ) × (Fin (n + T) → ℝ))) :=
      {x | (starMat s Afix x.1 q.2 K₀ x.2.1 x.2.2).permanent = 0}
    let starAvg (q : Finset (Fin n) × Finset (Fin n)) (top : Fin (n - s) → Fin (n + T) → ℝ) :
        ENNReal := ENNReal.ofReal ((1 : ℝ) / ((n - q.2.card).choose k : ℝ)) *
      ∑ K₀ ∈ (Finset.univ : Finset (Fin (n - q.2.card))).powersetCard k,
        (Pmid.prod Pmid) (Prod.mk top ⁻¹' starAll q K₀)
    have hsec_le (top : Fin (n - s) → Fin (n + T) → ℝ) : (Pmid.prod Pbot)
        (Prod.mk top ⁻¹' ((splitMatEquiv s hs hsn).symm ⁻¹' E_all)) ≤
          ENNReal.ofReal (α * p ^ s / (PairSet.card : ℝ)) * ∑ q ∈ PairSet, starAvg q top := by
      by_cases htop : top ∈ goodTop
      · rw [hslice_mem top htop, Measure.prod_prod, measure_univ, mul_one]
        have hF_card : α * (n.choose s : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard
            s).filter fun I ↦ (minorMat_colSubset (concatMat Afix (Matrix.of
              (joinRows s top 0 0))) I).permanent ≠ 0).card : ℝ) :=
          (mem_eventGoodZ_iff _ _ _ _ _).mp htop |>.le
        obtain ⟨H, hH_sub, hH_card, hH_deg⟩ :=
          dense_set_family_pairs hs hsn hα (Finset.filter_subset _ _) hF_card
        have hH_sub_Pair : H ⊆ PairSet := fun q hq ↦ by
          rcases hH_sub q hq with ⟨hqF, hq21, hq2c⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hqF).1,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hq2c⟩⟩, hq21⟩
        have hH_pos : (0 : ℝ) < H.card :=
          (mul_pos (mul_pos (half_pos hα) (Nat.cast_pos.mpr hs)) hchoose_pos).trans_le hH_card
        have hinv_H : 1 / (H.card : ℝ) ≤ (2 / α) / (PairSet.card : ℝ) := by
          rw [div_le_div_iff₀ hH_pos hPair_pos, one_mul, hPair_card, Nat.cast_mul,
            show (s : ℝ) * n.choose s = (2 / α) * ((α / 2) * s * n.choose s) by
              field_simp [hα.ne']]
          exact mul_le_mul_of_nonneg_left hH_card (by positivity)
        let avg (q : Finset (Fin n) × Finset (Fin n)) : ℝ :=
          (∑ K₀ ∈ (Finset.univ : Finset (Fin (n - q.2.card))).powersetCard k,
            (Pmid.prod Pmid).real (Prod.mk top ⁻¹' starAll q K₀)) /
              ((n - q.2.card).choose k : ℝ)
        have hsum_H : ∑ q ∈ H, Pmid.real {ξ | (minorMat_colSubset (concatMat Afix (Matrix.of
              (joinRows s top ξ 0))) q.2).permanent = z} ≤
            C * Real.sqrt ν * ∑ q ∈ PairSet, avg q :=
          calc _ ≤ ∑ q ∈ H, C * Real.sqrt ν * avg q := Finset.sum_le_sum fun q hq ↦
                claim_step_two hp₀ hp₁ hα hs hsn Afix top z hμ hH_sub hH_deg hq hν_pos hν_lt
                  hk_ge_4α
            _ = C * Real.sqrt ν * ∑ q ∈ H, avg q := by rw [Finset.mul_sum]
            _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                hH_sub_Pair fun _ _ _ ↦ by positivity) (by positivity)
        have hreal_bound : Pmid.real (Ebad top) ≤
            (α * p ^ s / (PairSet.card : ℝ)) * ∑ q ∈ PairSet, avg q :=
          calc Pmid.real (Ebad top) ≤ (2 * p ^ (s - 1) / (H.card : ℝ)) * ∑ q ∈ H, Pmid.real
                  {ξ | (minorMat_colSubset (concatMat Afix (Matrix.of
                    (joinRows s top ξ 0))) q.2).permanent = z} :=
                  (comb_of_first_two hs hsn hα Afix z hμ top hH_sub hH_card).1
            _ ≤ (2 * p ^ (s - 1) * ((2 / α) / (PairSet.card : ℝ))) * _ := by
                  refine mul_le_mul ?_ hsum_H (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
                    (by positivity)
                  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_H
                    (by positivity : 0 ≤ 2 * p ^ (s - 1))
            _ = (((4 * C * Real.sqrt ν / α) * p ^ (s - 1)) / (PairSet.card : ℝ)) * _ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hcoeff_prod hPair_pos.le)
                (Finset.sum_nonneg fun _ _ ↦ by positivity)
        have hofReal_rhs : ENNReal.ofReal ((α * p ^ s / (PairSet.card : ℝ)) *
              ∑ q ∈ PairSet, avg q) =
            ENNReal.ofReal (α * p ^ s / (PairSet.card : ℝ)) * ∑ q ∈ PairSet, starAvg q top := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
          congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_; dsimp only [avg, starAvg]
          rw [div_eq_mul_inv, mul_comm _ (((n - q.2.card).choose k : ℝ)⁻¹), ← one_div,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
              measureReal_nonneg]
          congr 1; refine Finset.sum_congr rfl fun K₀ _ ↦ ?_
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [← ENNReal.ofReal_toReal (measure_ne_top Pmid _), ← measureReal_def, ← hofReal_rhs]
        exact ENNReal.ofReal_le_ofReal hreal_bound
      · rw [hslice_notMem top htop, measure_empty]; exact zero_le
    have hstar_meas (q : Finset (Fin n) × Finset (Fin n)) (K₀ : Finset (Fin (n - q.2.card))) :
        MeasurableSet (starAll q K₀) :=
      (continuous_starMat_permanent Afix q.2 K₀).measurable (measurableSet_singleton 0)
    have hstarAvg_meas (q : Finset (Fin n) × Finset (Fin n)) : Measurable (starAvg q) :=
      (Finset.measurable_sum _ fun K₀ _ ↦
        measurable_measure_prodMk_left (hstar_meas q K₀)).const_mul _
    have hlint : (matLaw μ) E_all ≤
        ENNReal.ofReal (α * p ^ s / (PairSet.card : ℝ)) * ∑ q ∈ PairSet,
          (ENNReal.ofReal ((1 : ℝ) / ((n - q.2.card).choose k : ℝ)) *
            ∑ K₀ ∈ (Finset.univ : Finset (Fin (n - q.2.card))).powersetCard k,
              (Ptop.prod (Pmid.prod Pmid)) (starAll q K₀)) := by
      rw [hmat_eq]; refine (lintegral_mono hsec_le).trans_eq ?_
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun q _ ↦ hstarAvg_meas q),
        lintegral_finsetSum PairSet fun q _ ↦ hstarAvg_meas q]
      congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_; dsimp only [starAvg]
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun K₀ _ ↦
          measurable_measure_prodMk_left (hstar_meas q K₀)),
        lintegral_finsetSum _ fun K₀ _ ↦ measurable_measure_prodMk_left (hstar_meas q K₀)]
      congr 1; refine Finset.sum_congr rfl fun K₀ _ ↦ (Measure.prod_apply (hstar_meas q K₀)).symm
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _))) hlint
    rw [← measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _))] at hto
    have hsum_q_le :
        (∑ q ∈ PairSet, (ENNReal.ofReal ((1 : ℝ) / ((n - q.2.card).choose k : ℝ)) *
            ∑ K₀ ∈ (Finset.univ : Finset (Fin (n - q.2.card))).powersetCard k,
              (Ptop.prod (Pmid.prod Pmid)) (starAll q K₀)).toReal) ≤
          (PairSet.card : ℝ) * (p ^ k + permMaxConc p (n - s)) := by
      refine (Finset.sum_le_card_nsmul PairSet _ (p ^ k + permMaxConc p (n - s))
        fun q hq ↦ ?_).trans_eq (nsmul_eq_mul _ _)
      have hq2c : q.2.card = s - 1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2).2
      have hk_le_sub : k ≤ n - q.2.card := by
        have h1 : (k : ℝ) ≤ ((n - s + 1 : ℕ) : ℝ) := (Nat.floor_le (by positivity)).trans
          (mul_le_of_le_one_left (by positivity) (hν_lt.le.trans (by linarith)))
        have : k ≤ n - s + 1 := by exact_mod_cast h1
        omega
      have hchoose_q_pos : (0 : ℝ) < (n - q.2.card).choose k :=
        Nat.cast_pos.mpr (Nat.choose_pos hk_le_sub)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      have hinner : ∑ K₀ ∈ (Finset.univ : Finset (Fin (n - q.2.card))).powersetCard k,
          ((Ptop.prod (Pmid.prod Pmid)) (starAll q K₀)).toReal ≤
          ((n - q.2.card).choose k : ℝ) * (p ^ k + permMaxConc p (n - s)) :=
        (Finset.sum_le_card_nsmul _ _ (p ^ k + permMaxConc p (n - s)) fun K₀ hK₀ ↦ by
          rw [← measureReal_def, ← (Finset.mem_powersetCard.mp hK₀).2]
          exact starMat_prob_le hs hsn hA hμ hq2c K₀).trans_eq (by
            rw [nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
      exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq
        (by field_simp [hchoose_q_pos.ne'])
    have hE_le : (matLaw μ).real E_all ≤ α * p ^ s * (p ^ k + permMaxConc p (n - s)) :=
      hto.trans ((mul_le_mul_of_nonneg_left hsum_q_le (by positivity)).trans_eq
        (by field_simp [hPair_pos.ne']))
    have hpow_exp : α * p ^ s * p ^ k ≤ Real.exp (-c * (n : ℝ)) := by
      have hps : α * p ^ s * p ^ k ≤ α * p ^ k := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hα.le (pow_le_one₀ hp₀.le hp₁.le)) (pow_nonneg hp₀.le k)
      refine hps.trans (exp_bound_of_pow hp₀ hp₁ hα ((le_max_right 2 α).trans (hmax_exp.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Nat.cast_nonneg n))))) (min_le_right _ _) ?_)
      have : (n : ℝ) * (r₂ / (-Real.log p)) = ν * (n : ℝ) / 4 := by
        dsimp only [r₂]; field_simp [hlog_neg.ne]
      linarith
    linarith

end HardBound

end Papers.arxiv_2509_22577
