module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Alan Frieze, Wesley Pegden,
   "Loose paths in random ordered hypergraphs", arXiv:2504.12196,
   https://arxiv.org/abs/2504.12196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.TypicalBoundedDifferences
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_12196.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Section 2 Preliminaries (Part 1): Greedy Step Length on $\mathbb{Z}^+$

Formalization of Lemma 2.1 and Remark 1 of Section 2
of Dudek–Frieze–Pegden (*Loose paths in random ordered hypergraphs*, `arXiv:2504.12196`, rev.
2026-04-02). Claim 2.2 and Lemma 2.3 (Warnke's inequality) appear in `ConnectorsAndWarnke.lean`.

## Main declarations

- `Papers.arxiv_2504_12196.greedyStepTerm`, `greedyStepLength`, `expectedGreedyStep`:
  greedy step random variable $X = \sum_{i=0}^\infty X_i$ on $H^{(r)}(\mathbb{Z}^+, p)$ and its
  expectation $\mathbb{E}[X]$.
- `Papers.arxiv_2504_12196.integral_greedyStepTerm`, `expectedGreedyStep_eq_tsum`,
  `expectedGreedyStep_ge_and_le`, `tendsto_expectedGreedyStep_sub_atTop`,
  `exists_const_le_expectedGreedyStep_le`, `isTheta_expectedGreedyStep`,
  `expectedGreedyStep_two`: Lemma 2.1 (parts (i)–(iii)) and Remark 1.

## Source correspondence

- Section 2, Lemma 2.1 (`\label{lem:geometric}`, `L307–331`):
  - Part (i) (`\label{prop:geometric:i}`, `L311–314`): `integral_greedyStepTerm`,
    `summable_expectedGreedyStep_series`, `integrable_greedyStepLength`,
    `expectedGreedyStep_eq_tsum`.
  - Part (ii) (`\label{prop:geometric:ii}`, `L316–324`): `expectedGreedyStep_ge_and_le`,
    `tendsto_expectedGreedyStep_sub_atTop`, `tendsto_expectedGreedyStep_sub_const`.
  - Part (iii) (`\label{prop:geometric:iii}`, `L326–329`):
    `exists_const_le_expectedGreedyStep_le`, `isTheta_expectedGreedyStep`.
- Section 2, Remark 1 (`L491–493`): `integral_greedyStepTerm_two`, `expectedGreedyStep_two`.

## Formalization Notes

None for Lemma 2.1 or Remark 1 (see `ConnectorsAndWarnke.lean` and `README.md#formalization-notes`
for Lemma 2.3).
-/

public section

namespace Papers.arxiv_2504_12196

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped unitInterval

/-! ### Lemma 2.1: Greedy step length on `ℕ+` -/

section GreedyStep

private def pnatIcc (M : ℕ) : Finset ℕ+ :=
  (Finset.Icc 1 M).attach.map
    ⟨fun m : ↥(Finset.Icc 1 M) ↦ (⟨m.1, (Finset.mem_Icc.mp m.2).1⟩ : ℕ+),
      fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩

private lemma mem_pnatIcc_iff {M : ℕ} {v : ℕ+} : v ∈ pnatIcc M ↔ (v : ℕ) ≤ M := by
  rw [pnatIcc, Finset.mem_map]
  refine ⟨?_, fun hv ↦
    ⟨⟨v.1, Finset.mem_Icc.mpr ⟨v.2, hv⟩⟩, Finset.mem_attach _ _, PNat.coe_inj.mp rfl⟩⟩
  rintro ⟨m, _, rfl⟩
  exact (Finset.mem_Icc.mp m.2).2

private lemma card_pnatIcc (M : ℕ) : #(pnatIcc M) = M := by
  simp [pnatIcc]

private def edgesStartOneLe (r M : ℕ) : Finset (EdgeIndex r ℕ+) :=
  (((pnatIcc M).powersetCard r).filter ((1 : ℕ+) ∈ ·)).attach.map
    ⟨fun s : ↥(((pnatIcc M).powersetCard r).filter ((1 : ℕ+) ∈ ·)) ↦
        (⟨s.1, (mem_powersetCard.mp (mem_filter.mp s.2).1).2⟩ : EdgeIndex r ℕ+),
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : EdgeIndex r ℕ+ → Finset ℕ+) h)⟩

private lemma mem_edgesStartOneLe_iff {r M : ℕ} {e : EdgeIndex r ℕ+} :
    e ∈ edgesStartOneLe r M ↔ (1 : ℕ+) ∈ e.1 ∧ ∀ v ∈ e.1, (v : ℕ) ≤ M := by
  rw [edgesStartOneLe, Finset.mem_map]
  refine ⟨?_, fun ⟨h1, hs⟩ ↦
    ⟨⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨fun v hv ↦ mem_pnatIcc_iff.mpr (hs v hv), e.2⟩, h1⟩⟩,
     Finset.mem_attach _ _, Subtype.ext rfl⟩⟩
  rintro ⟨s, _, rfl⟩
  have hs := Finset.mem_filter.mp s.2
  exact ⟨hs.2, fun v hv ↦ mem_pnatIcc_iff.mp ((Finset.mem_powersetCard.mp hs.1).1 hv)⟩

private def edgesStartOneEq (r M : ℕ) : Finset (EdgeIndex r ℕ+) :=
  (edgesStartOneLe r M).filter (fun e ↦ ∃ v ∈ e.1, (v : ℕ) = M)

private lemma mem_edgesStartOneEq_iff {r M : ℕ} {e : EdgeIndex r ℕ+} :
    e ∈ edgesStartOneEq r M ↔
      (1 : ℕ+) ∈ e.1 ∧ (∀ v ∈ e.1, (v : ℕ) ≤ M) ∧ ∃ v ∈ e.1, (v : ℕ) = M := by
  simp only [edgesStartOneEq, mem_filter, mem_edgesStartOneLe_iff, and_assoc]

private lemma disjoint_edgesStartOne (r i : ℕ) :
    Disjoint (edgesStartOneLe r (r + i - 1)) (edgesStartOneEq r (r + i)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [mem_edgesStartOneLe_iff] at he1
  rw [mem_edgesStartOneEq_iff] at he2
  have hr_pos : 1 ≤ r := e.2 ▸ Finset.card_pos.mpr ⟨(1 : ℕ+), he1.1⟩
  rcases he2.2.2 with ⟨v, hv, hv_eq⟩
  have hle := he1.2 v hv
  omega

private lemma card_edgesStartOneLe {r M : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M) :
    #(edgesStartOneLe r M) = (M - 1).choose (r - 1) := by
  have h1 : (1 : ℕ+) ∈ pnatIcc M := mem_pnatIcc_iff.mpr hM
  have hcard : #((pnatIcc M).erase 1) = M - 1 := by
    rw [card_erase_of_mem h1, card_pnatIcc]
  rw [← hcard, ← card_powersetCard]
  refine card_bij (fun e _ ↦ e.1.erase 1) ?_ ?_ ?_
  · intro e he
    rw [mem_edgesStartOneLe_iff] at he
    refine mem_powersetCard.mpr ⟨erase_subset_erase 1 fun v hv ↦ mem_pnatIcc_iff.mpr (he.2 v hv),
      ?_⟩
    rw [card_erase_of_mem he.1, e.2]
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_edgesStartOneLe_iff] at he₁ he₂
    exact Subtype.ext (by rw [← insert_erase he₁.1, ← insert_erase he₂.1, heq])
  · intro s hs
    rcases mem_powersetCard.mp hs with ⟨hs_sub, hs_card⟩
    have h1s : (1 : ℕ+) ∉ s := fun h ↦ (mem_erase.mp (hs_sub h)).1 rfl
    have he_card : #(insert (1 : ℕ+) s) = r := by
      rw [card_insert_of_notMem h1s, hs_card]; omega
    refine ⟨⟨insert 1 s, he_card⟩, mem_edgesStartOneLe_iff.mpr ⟨mem_insert_self _ _, fun v hv ↦
      ?_⟩, erase_insert h1s⟩
    rcases Finset.mem_insert.mp hv with rfl | hvs
    · exact hM
    · exact mem_pnatIcc_iff.mp (erase_subset _ _ (hs_sub hvs))

private lemma card_edgesStartOneEq {r M : ℕ} (hr : 2 ≤ r) (hM : 2 ≤ M) :
    #(edgesStartOneEq r M) = (M - 2).choose (r - 2) := by
  let vM : ℕ+ := ⟨M, by omega⟩
  have hvM_ne : vM ≠ (1 : ℕ+) := fun h ↦ by
    have := congrArg PNat.val h
    change M = 1 at this
    omega
  have h1 : (1 : ℕ+) ∈ pnatIcc M := mem_pnatIcc_iff.mpr (by change 1 ≤ M; omega)
  have hvM : vM ∈ (pnatIcc M).erase 1 := mem_erase.mpr ⟨hvM_ne, mem_pnatIcc_iff.mpr le_rfl⟩
  have hcard : #(((pnatIcc M).erase 1).erase vM) = M - 2 := by
    rw [card_erase_of_mem hvM, card_erase_of_mem h1, card_pnatIcc, Nat.sub_sub]
  rw [← hcard, ← card_powersetCard]
  refine card_bij (fun e _ ↦ (e.1.erase 1).erase vM) ?_ ?_ ?_
  · intro e he
    rw [mem_edgesStartOneEq_iff] at he
    have hvMe : vM ∈ e.1 := by
      rcases he.2.2 with ⟨v, hv, hveq⟩
      exact (PNat.eq hveq : v = vM) ▸ hv
    have hvMe1 : vM ∈ e.1.erase 1 := mem_erase.mpr ⟨hvM_ne, hvMe⟩
    refine mem_powersetCard.mpr ⟨erase_subset_erase vM (erase_subset_erase 1 fun v hv ↦
      mem_pnatIcc_iff.mpr (he.2.1 v hv)), ?_⟩
    rw [card_erase_of_mem hvMe1, card_erase_of_mem he.1, e.2, Nat.sub_sub]
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_edgesStartOneEq_iff] at he₁ he₂
    have hvMe₁ : vM ∈ e₁.1.erase 1 := by
      rcases he₁.2.2 with ⟨v, hv, hveq⟩
      exact mem_erase.mpr ⟨hvM_ne, (PNat.eq hveq : v = vM) ▸ hv⟩
    have hvMe₂ : vM ∈ e₂.1.erase 1 := by
      rcases he₂.2.2 with ⟨v, hv, hveq⟩
      exact mem_erase.mpr ⟨hvM_ne, (PNat.eq hveq : v = vM) ▸ hv⟩
    have h_er : e₁.1.erase 1 = e₂.1.erase 1 := by
      rw [← insert_erase hvMe₁, ← insert_erase hvMe₂, heq]
    exact Subtype.ext (by rw [← insert_erase he₁.1, ← insert_erase he₂.1, h_er])
  · intro s hs
    rcases mem_powersetCard.mp hs with ⟨hs_sub, hs_card⟩
    have hvMs : vM ∉ s := fun h ↦ (mem_erase.mp (hs_sub h)).1 rfl
    have h1s : (1 : ℕ+) ∉ insert vM s := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hvM_ne.symm, fun h ↦ (mem_erase.mp (erase_subset _ _ (hs_sub h))).1 rfl⟩
    have he_card : #(insert (1 : ℕ+) (insert vM s)) = r := by
      rw [card_insert_of_notMem h1s, card_insert_of_notMem hvMs, hs_card]; omega
    refine ⟨⟨insert 1 (insert vM s), he_card⟩, mem_edgesStartOneEq_iff.mpr ⟨mem_insert_self _ _,
      fun v hv ↦ ?_, ⟨vM, mem_insert_of_mem (mem_insert_self _ _), rfl⟩⟩, ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hv1
      · change 1 ≤ M; omega
      · rcases Finset.mem_insert.mp hv1 with rfl | hvs
        · rfl
        · exact mem_pnatIcc_iff.mp (erase_subset _ _ (erase_subset _ _ (hs_sub hvs)))
    · rw [erase_insert h1s, erase_insert hvMs]

/-- The `i`-th greedy step term `X_i` on `EdgeConfig r ℕ+`: equals `r + i - 1` when an edge
starting at `1` and ending at `r + i` is present (Event (I)) and no edge starting at `1` ends
strictly before `r + i` (Event (II)), and `0` otherwise. -/
noncomputable def greedyStepTerm (r i : ℕ) (ω : EdgeConfig r ℕ+) : ℝ := by
  classical
  exact if (∃ e : EdgeIndex r ℕ+, (1 : ℕ+) ∈ e.1 ∧ (∀ v ∈ e.1, (v : ℕ) ≤ r + i) ∧
        (∃ v ∈ e.1, (v : ℕ) = r + i) ∧ ω e = true) ∧
      (∀ e : EdgeIndex r ℕ+, (1 : ℕ+) ∈ e.1 → (∀ v ∈ e.1, (v : ℕ) ≤ r + i - 1) →
        ω e = false) then
    ((r + i - 1 : ℕ) : ℝ)
  else 0

private lemma greedyStepTerm_eq_indicator (r i : ℕ) :
    greedyStepTerm r i =
      ({ω : EdgeConfig r ℕ+ |
        (∃ e ∈ edgesStartOneEq r (r + i), ω e = true) ∧
          (∀ e ∈ edgesStartOneLe r (r + i - 1), ω e = false)}).indicator
        (fun _ ↦ ((r + i - 1 : ℕ) : ℝ)) := by
  classical
  ext ω
  have hiff : ((∃ e : EdgeIndex r ℕ+, (1 : ℕ+) ∈ e.1 ∧ (∀ v ∈ e.1, (v : ℕ) ≤ r + i) ∧
        (∃ v ∈ e.1, (v : ℕ) = r + i) ∧ ω e = true) ∧
      (∀ e : EdgeIndex r ℕ+, (1 : ℕ+) ∈ e.1 → (∀ v ∈ e.1, (v : ℕ) ≤ r + i - 1) →
        ω e = false)) ↔
      ((∃ e ∈ edgesStartOneEq r (r + i), ω e = true) ∧
        (∀ e ∈ edgesStartOneLe r (r + i - 1), ω e = false)) := by
    simp only [mem_edgesStartOneEq_iff, mem_edgesStartOneLe_iff, and_imp, and_assoc]
  rw [greedyStepTerm, Set.indicator_apply]
  by_cases h2 : ω ∈ {ω : EdgeConfig r ℕ+ |
      (∃ e ∈ edgesStartOneEq r (r + i), ω e = true) ∧
        (∀ e ∈ edgesStartOneLe r (r + i - 1), ω e = false)}
  · have h1 := hiff.mpr (Set.mem_ofPred_eq.mp h2)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
  · have h1 : ¬ ((∃ e : EdgeIndex r ℕ+, (1 : ℕ+) ∈ e.1 ∧ (∀ v ∈ e.1, (v : ℕ) ≤ r + i) ∧
        (∃ v ∈ e.1, (v : ℕ) = r + i) ∧ ω e = true) ∧
      (∀ e : EdgeIndex r ℕ+, (1 : ℕ+) ∈ e.1 → (∀ v ∈ e.1, (v : ℕ) ≤ r + i - 1) →
        ω e = false)) := fun h ↦ h2 (Set.mem_ofPred_eq.mpr (hiff.mp h))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h1]

/-- `greedyStepTerm` is always nonnegative. -/
lemma greedyStepTerm_nonneg (r i : ℕ) (ω : EdgeConfig r ℕ+) :
    0 ≤ greedyStepTerm r i ω := by
  rw [greedyStepTerm_eq_indicator]
  exact Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _

private lemma measurableSet_greedyStepEvent (r i : ℕ) :
    MeasurableSet {ω : EdgeConfig r ℕ+ |
      (∃ e ∈ edgesStartOneEq r (r + i), ω e = true) ∧
        (∀ e ∈ edgesStartOneLe r (r + i - 1), ω e = false)} := by
  have heq : {ω : EdgeConfig r ℕ+ |
      (∃ e ∈ edgesStartOneEq r (r + i), ω e = true) ∧
        (∀ e ∈ edgesStartOneLe r (r + i - 1), ω e = false)} =
      (⋃ e ∈ edgesStartOneEq r (r + i), (fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {true}) ∩
        (⋂ e ∈ edgesStartOneLe r (r + i - 1),
          (fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {false}) := by
    ext ω; simp
  rw [heq]
  exact (MeasurableSet.iUnion fun e ↦ MeasurableSet.iUnion fun _ ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply e)).inter
    (MeasurableSet.iInter fun e ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_singleton false).preimage (measurable_pi_apply e))

/-- `greedyStepTerm r i` is measurable on `EdgeConfig r ℕ+`. -/
lemma measurable_greedyStepTerm (r i : ℕ) : Measurable (greedyStepTerm r i) := by
  rw [greedyStepTerm_eq_indicator]
  exact measurable_const.indicator (measurableSet_greedyStepEvent r i)

/-- `greedyStepTerm r i` is integrable under `hypergraphMeasure r ℕ+ p`. -/
lemma integrable_greedyStepTerm (r i : ℕ) (p : I) :
    Integrable (greedyStepTerm r i) (hypergraphMeasure r ℕ+ p) := by
  refine (integrable_const ((r + i - 1 : ℕ) : ℝ)).mono'
    (measurable_greedyStepTerm r i).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (greedyStepTerm_nonneg r i ω), greedyStepTerm_eq_indicator]
  exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ Nat.cast_nonneg _) ω

private lemma greedyStepTerm_unique_nonzero {r : ℕ} (hr : 1 ≤ r) (ω : EdgeConfig r ℕ+)
    {i j : ℕ} (hi : greedyStepTerm r i ω ≠ 0) (hj : greedyStepTerm r j ω ≠ 0) : i = j := by
  rw [greedyStepTerm_eq_indicator] at hi hj
  have hpi := Set.mem_ofPred_eq.mp (Set.mem_of_indicator_ne_zero hi)
  have hpj := Set.mem_ofPred_eq.mp (Set.mem_of_indicator_ne_zero hj)
  by_contra hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rcases hpi.1 with ⟨e, he, hω⟩
    rw [mem_edgesStartOneEq_iff] at he
    have he_lt : e ∈ edgesStartOneLe r (r + j - 1) :=
      mem_edgesStartOneLe_iff.mpr ⟨he.1, fun v hv ↦ (he.2.1 v hv).trans (by omega)⟩
    have hf := hpj.2 e he_lt
    rw [hω] at hf; cases hf
  · rcases hpj.1 with ⟨e, he, hω⟩
    rw [mem_edgesStartOneEq_iff] at he
    have he_lt : e ∈ edgesStartOneLe r (r + i - 1) :=
      mem_edgesStartOneLe_iff.mpr ⟨he.1, fun v hv ↦ (he.2.1 v hv).trans (by omega)⟩
    have hf := hpi.2 e he_lt
    rw [hω] at hf; cases hf

/-- For `1 ≤ r` and every `ω : EdgeConfig r ℕ+`, at most one term `greedyStepTerm r i ω` is
nonzero, so the series is everywhere summable. -/
lemma summable_greedyStepTerm {r : ℕ} (hr : 1 ≤ r) (ω : EdgeConfig r ℕ+) :
    Summable (fun i : ℕ ↦ greedyStepTerm r i ω) := by
  have hsub : Set.Subsingleton (Function.support (fun i : ℕ ↦ greedyStepTerm r i ω)) :=
    fun _ hi _ hj ↦ greedyStepTerm_unique_nonzero hr ω hi hj
  exact summable_of_ne_finset_zero (s := hsub.finite.toFinset) fun i hi ↦ by
    by_contra hne
    exact hi (hsub.finite.mem_toFinset.mpr hne)

/-- Total greedy step length `X = ∑_{i=0}^\infty X_i` on `EdgeConfig r ℕ+`. -/
noncomputable def greedyStepLength (r : ℕ) (ω : EdgeConfig r ℕ+) : ℝ :=
  ∑' i : ℕ, greedyStepTerm r i ω

/-- Definitional unfolding of `greedyStepLength`. -/
lemma greedyStepLength_def (r : ℕ) (ω : EdgeConfig r ℕ+) :
    greedyStepLength r ω = ∑' i : ℕ, greedyStepTerm r i ω := by rfl

/-- `greedyStepLength` is always nonnegative. -/
lemma greedyStepLength_nonneg (r : ℕ) (ω : EdgeConfig r ℕ+) : 0 ≤ greedyStepLength r ω :=
  tsum_nonneg fun i ↦ greedyStepTerm_nonneg r i ω

/-- `greedyStepLength r` is measurable on `EdgeConfig r ℕ+` for `1 ≤ r`. -/
lemma measurable_greedyStepLength {r : ℕ} (hr : 1 ≤ r) : Measurable (greedyStepLength r) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N (ω : EdgeConfig r ℕ+) ↦ ∑ i ∈ range N, greedyStepTerm r i ω)
    (fun N ↦ Finset.measurable_sum _ fun i _ ↦ measurable_greedyStepTerm r i)
    (tendsto_pi_nhds.mpr fun ω ↦ (summable_greedyStepTerm hr ω).hasSum.tendsto_sum_nat)

/-- Expected greedy step length `𝔼[X]` in `H^{(r)}(ℕ+, p)`. -/
noncomputable def expectedGreedyStep (r : ℕ) (p : I) : ℝ :=
  ∫ ω, greedyStepLength r ω ∂hypergraphMeasure r ℕ+ p

/-- Definitional unfolding of `expectedGreedyStep`. -/
lemma expectedGreedyStep_def (r : ℕ) (p : I) :
    expectedGreedyStep r p = ∫ ω, greedyStepLength r ω ∂hypergraphMeasure r ℕ+ p := by rfl

/-- `expectedGreedyStep` is always nonnegative. -/
lemma expectedGreedyStep_nonneg (r : ℕ) (p : I) : 0 ≤ expectedGreedyStep r p :=
  integral_nonneg fun ω ↦ greedyStepLength_nonneg r ω

private lemma hypergraphMeasure_real_forall_false {r : ℕ} (p : I) (S : Finset (EdgeIndex r ℕ+)) :
    (hypergraphMeasure r ℕ+ p).real (⋂ e ∈ S, (fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {false}) =
      (1 - (p : ℝ)) ^ #S := by
  have hind := (iIndepFun_eval_bernoulliProdMeasure (fun _ : EdgeIndex r ℕ+ ↦ p)).meas_biInter
    (S := S) (s := fun e ↦ (fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {false}) fun e _ ↦
      MeasurableSet.preimage (measurableSet_singleton false) (comap_measurable _)
  rw [hypergraphMeasure_def, measureReal_def, bernoulliHomMeasure_def, hind, ENNReal.toReal_prod]
  have hterm : ∀ e ∈ S, (bernoulliProdMeasure (fun _ : EdgeIndex r ℕ+ ↦ p)
      ((fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {false})).toReal = 1 - (p : ℝ) := fun e _ ↦ by
    rw [← measureReal_def]
    exact bernoulliProdMeasure_real_eval_false (fun _ : EdgeIndex r ℕ+ ↦ p) e
  rw [prod_congr rfl hterm, prod_const]

/-- **Lemma 2.1 (i), term expectation**:
for `2 ≤ r`, `i : ℕ`, and `p : unitInterval`,
`𝔼[X_i] = (r + i - 1) * (1 - p)^((r - 2 + i).choose (r - 1)) *`
`(1 - (1 - p)^((r - 2 + i).choose (r - 2)))`. -/
theorem integral_greedyStepTerm {r : ℕ} (hr : 2 ≤ r) (i : ℕ) (p : I) :
    ∫ ω, greedyStepTerm r i ω ∂hypergraphMeasure r ℕ+ p =
      ((r + i - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) *
        (1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2))) := by
  let S₁ := edgesStartOneLe r (r + i - 1)
  let S₂ := edgesStartOneEq r (r + i)
  let A : Set (EdgeConfig r ℕ+) := ⋂ e ∈ S₁, (fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {false}
  let B : Set (EdgeConfig r ℕ+) := ⋂ e ∈ S₁ ∪ S₂, (fun ω : EdgeConfig r ℕ+ ↦ ω e) ⁻¹' {false}
  have hA_meas : MeasurableSet A := MeasurableSet.iInter fun e ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_singleton false).preimage (measurable_pi_apply e)
  have hB_meas : MeasurableSet B := MeasurableSet.iInter fun e ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_singleton false).preimage (measurable_pi_apply e)
  have hBA : B ⊆ A := fun ω hω ↦ by
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, A, B] at hω ⊢
    exact fun e he ↦ hω e (Finset.mem_union_left S₂ he)
  have hAB_eq : A \ B = {ω : EdgeConfig r ℕ+ |
      (∃ e ∈ S₂, ω e = true) ∧ (∀ e ∈ S₁, ω e = false)} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Finset.mem_union, A, B]
    constructor
    · rintro ⟨h1, hnot⟩
      refine ⟨?_, h1⟩
      by_contra hfalse; push Not at hfalse
      refine hnot fun e he ↦ ?_
      rcases he with he₁ | he₂
      · exact h1 e he₁
      · exact Bool.eq_false_iff.mpr (hfalse e he₂)
    · rintro ⟨⟨e, he, hω⟩, h1⟩
      refine ⟨h1, fun h2 ↦ ?_⟩
      have := h2 e (Or.inr he)
      rw [hω] at this; cases this
  have hfun : greedyStepTerm r i =
      (A \ B).indicator (fun _ ↦ ((r + i - 1 : ℕ) : ℝ)) := by
    rw [greedyStepTerm_eq_indicator, hAB_eq]
  rw [hfun, integral_indicator_const _ (hA_meas.diff hB_meas), smul_eq_mul,
    MeasureTheory.measureReal_sdiff hBA hB_meas,
    hypergraphMeasure_real_forall_false p S₁, hypergraphMeasure_real_forall_false p (S₁ ∪ S₂),
    card_union_of_disjoint (disjoint_edgesStartOne r i)]
  have hc1 : #S₁ = (r - 2 + i).choose (r - 1) := by
    have hs1 : r + i - 1 - 1 = r - 2 + i := by omega
    rw [show #S₁ = (r + i - 1 - 1).choose (r - 1) from
      card_edgesStartOneLe (r := r) (M := r + i - 1) (by omega) (by omega), hs1]
  have hc2 : #S₂ = (r - 2 + i).choose (r - 2) := by
    have hs2 : r + i - 2 = r - 2 + i := by omega
    rw [show #S₂ = (r + i - 2).choose (r - 2) from
      card_edgesStartOneEq (r := r) (M := r + i) hr (by omega), hs2]
  rw [hc1, hc2, pow_add]
  ring

private lemma le_choose_of_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) : n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hk1'
    · simp
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkn) with rfl | hkn'
      · simp [Nat.choose_succ_self_right]
      · have h1 := ih (by omega : 1 ≤ k - 1) (by omega : k - 1 < n)
        have h2 := ih hk1 hkn'
        have hcs := Nat.choose_succ_succ n (k - 1)
        have hk_succ : (k - 1).succ = k := by omega
        rw [hk_succ, Nat.succ_eq_add_one] at hcs
        omega

private lemma one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    1 - (1 - p) ^ k ≤ (k : ℝ) * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hpow_le : (1 - p) ^ k ≤ 1 := pow_le_one₀ hq0 (sub_le_self 1 hp0)
    calc 1 - (1 - p) ^ (k + 1)
        = (1 - (1 - p) ^ k) + p * (1 - p) ^ k := by ring
      _ ≤ (k : ℝ) * p + p * 1 := add_le_add ih (mul_le_mul_of_nonneg_left hpow_le hp0)
      _ = ((k + 1 : ℕ) : ℝ) * p := by push_cast; ring

/-- Summability of the expectation series in Lemma 2.1(i) for `2 ≤ r` and `p : unitInterval`. -/
theorem summable_expectedGreedyStep_series {r : ℕ} (hr : 2 ≤ r) (p : I) :
    Summable (fun i : ℕ ↦
      ((r + i - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) *
        (1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2)))) := by
  by_cases hp0 : (p : ℝ) = 0
  · have hzero : (fun i : ℕ ↦ ((r + i - 1 : ℕ) : ℝ) *
        (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) *
          (1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2)))) = fun _ ↦ 0 := by
      ext i; simp [hp0]
    rw [hzero]; exact summable_zero
  · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp0)
    have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hq_lt : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp_pos
    have hq_norm : ‖1 - (p : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg hq_nn]
    have hsum1 : Summable (fun j : ℕ ↦ ((r + 1 : ℝ) + j) * (1 - (p : ℝ)) ^ (r + j)) := by
      have ha : Summable (fun j : ℕ ↦ (r + 1 : ℝ) * (1 - (p : ℝ)) ^ r * (1 - (p : ℝ)) ^ j) :=
        ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left _)
      have hb0 : Summable (fun j : ℕ ↦ (j : ℝ) * (1 - (p : ℝ)) ^ j) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
      have hb := hb0.mul_left ((1 - (p : ℝ)) ^ r)
      refine (ha.add hb).congr fun j ↦ ?_
      rw [pow_add]; ring
    rw [← summable_nat_add_iff 2]
    refine hsum1.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
    · have h0 : (0 : ℝ) ≤ ((r + (j + 2) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : 0 ≤ (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 1)) := pow_nonneg hq_nn _
      have h2 : 0 ≤ 1 - (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 2)) :=
        sub_nonneg.mpr (pow_le_one₀ hq_nn (sub_le_self 1 p.2.1))
      exact mul_nonneg (mul_nonneg h0 h1) h2
    · have hid : r - 2 + (j + 2) = r + j := by omega
      have hch : r + j ≤ (r - 2 + (j + 2)).choose (r - 1) := by
        rw [hid]; exact le_choose_of_lt (n := r + j) (k := r - 1) (by omega) (by omega)
      have hpow : (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 1)) ≤
          (1 - (p : ℝ)) ^ (r + j) :=
        pow_le_pow_of_le_one hq_nn (sub_le_self 1 p.2.1) hch
      have h1 : 1 - (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 2)) ≤ 1 :=
        sub_le_self 1 (pow_nonneg hq_nn _)
      have h2_nn : 0 ≤ 1 - (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 2)) :=
        sub_nonneg.mpr (pow_le_one₀ hq_nn (sub_le_self 1 p.2.1))
      have hcoe : ((r + (j + 2) - 1 : ℕ) : ℝ) = (r + 1 : ℝ) + (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcoe]
      calc ((r + 1 : ℝ) + j) * (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 1)) *
            (1 - (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 2)))
          ≤ ((r + 1 : ℝ) + j) * (1 - (p : ℝ)) ^ (r + j) *
              (1 - (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 2))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) h2_nn
        _ ≤ ((r + 1 : ℝ) + j) * (1 - (p : ℝ)) ^ (r + j) * 1 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) (pow_nonneg hq_nn _))
        _ = ((r + 1 : ℝ) + j) * (1 - (p : ℝ)) ^ (r + j) := mul_one _

private lemma summable_integral_norm_greedyStepTerm {r : ℕ} (hr : 2 ≤ r) (p : I) :
    Summable (fun i : ℕ ↦ ∫ ω, ‖greedyStepTerm r i ω‖ ∂hypergraphMeasure r ℕ+ p) := by
  have heq : (fun i : ℕ ↦ ∫ ω, ‖greedyStepTerm r i ω‖ ∂hypergraphMeasure r ℕ+ p) =
      fun i : ℕ ↦ ((r + i - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) *
        (1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2))) := by
    ext i
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (greedyStepTerm_nonneg r i _)]
    exact integral_greedyStepTerm hr i p
  rw [heq]; exact summable_expectedGreedyStep_series hr p

/-- `greedyStepLength r` is integrable under `hypergraphMeasure r ℕ+ p` for `2 ≤ r`. -/
theorem integrable_greedyStepLength {r : ℕ} (hr : 2 ≤ r) (p : I) :
    Integrable (greedyStepLength r) (hypergraphMeasure r ℕ+ p) := by
  let μ := hypergraphMeasure r ℕ+ p
  refine ⟨(measurable_greedyStepLength (by omega)).aestronglyMeasurable, ?_⟩
  have hnorm_le : ∀ ω, ‖greedyStepLength r ω‖ₑ ≤ ∑' i : ℕ, ‖greedyStepTerm r i ω‖ₑ := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (greedyStepLength_nonneg r ω), greedyStepLength_def]
    by_cases hex : ∃ i, greedyStepTerm r i ω ≠ 0
    · rcases hex with ⟨i₀, hi₀⟩
      have honly : (fun j ↦ greedyStepTerm r j ω) =
          fun j ↦ if j = i₀ then greedyStepTerm r i₀ ω else 0 := funext fun j ↦ by
        split_ifs with hji
        · subst hji; rfl
        · by_contra hj; exact hji (greedyStepTerm_unique_nonzero (by omega) ω hj hi₀)
      rw [honly, tsum_ite_eq, ← abs_of_nonneg (greedyStepTerm_nonneg r i₀ ω),
        ← Real.eNorm_eq_ofReal_abs]
      exact le_tsum (fun i ↦ ‖greedyStepTerm r i ω‖ₑ) i₀
    · push Not at hex
      simp [hex]
  have hlin : (∫⁻ ω, ∑' i : ℕ, ‖greedyStepTerm r i ω‖ₑ ∂μ) < ⊤ := by
    rw [lintegral_tsum (fun i ↦ (measurable_greedyStepTerm r i).eNorm.aemeasurable)]
    have hcoe : (fun i : ℕ ↦ ∫⁻ ω, ‖greedyStepTerm r i ω‖ₑ ∂μ) =
        fun i ↦ ‖∫ ω, ‖greedyStepTerm r i ω‖ ∂μ‖ₑ := funext fun i ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_greedyStepTerm r i p),
        Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg (greedyStepTerm r i ω))]
    rw [hcoe]
    exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2 <|
      NNReal.summable_coe.1 (summable_integral_norm_greedyStepTerm hr p).abs)
  exact lt_of_le_of_lt (lintegral_mono hnorm_le) hlin

/-- **Lemma 2.1 (i), total expectation**:
for `2 ≤ r` and `p : unitInterval`,
`𝔼[X] = ∑' i, (r + i - 1) * (1 - p)^((r - 2 + i).choose (r - 1)) *`
`(1 - (1 - p)^((r - 2 + i).choose (r - 2)))`. -/
theorem expectedGreedyStep_eq_tsum {r : ℕ} (hr : 2 ≤ r) (p : I) :
    expectedGreedyStep r p = ∑' i : ℕ,
      ((r + i - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) *
        (1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2))) := by
  rw [expectedGreedyStep_def]
  change ∫ ω, ∑' i : ℕ, greedyStepTerm r i ω ∂hypergraphMeasure r ℕ+ p = _
  rw [← integral_tsum_of_summable_integral_norm (fun i ↦ integrable_greedyStepTerm r i p)
    (summable_integral_norm_greedyStepTerm hr p)]
  exact tsum_congr fun i ↦ integral_greedyStepTerm hr i p

/-- **Remark 1** (`L491–493`): for `r = 2`, `𝔼[X_i] = (1 + i) * (1 - p)^i * p`. -/
theorem integral_greedyStepTerm_two (i : ℕ) (p : I) :
    ∫ ω, greedyStepTerm 2 i ω ∂hypergraphMeasure 2 ℕ+ p =
      (1 + (i : ℝ)) * (1 - (p : ℝ)) ^ i * (p : ℝ) := by
  rw [integral_greedyStepTerm (by omega)]
  have h1 : (2 - 2 + i).choose (2 - 1) = i := by simp
  have h2 : (2 - 2 + i).choose (2 - 2) = 1 := by simp
  have hcoe : ((2 + i - 1 : ℕ) : ℝ) = 1 + (i : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h1, h2, hcoe, pow_one]; ring

/-- **Remark 1** (`L491–493`): for `r = 2` and `0 < (p : ℝ)`, `𝔼[X] = 1 / p`. -/
theorem expectedGreedyStep_two {p : I} (hp : 0 < (p : ℝ)) :
    expectedGreedyStep 2 p = 1 / (p : ℝ) := by
  rw [expectedGreedyStep_eq_tsum (by omega)]
  have hterm : (fun i : ℕ ↦ ((2 + i - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ ((2 - 2 + i).choose (2 - 1)) *
      (1 - (1 - (p : ℝ)) ^ ((2 - 2 + i).choose (2 - 2)))) =
      fun i : ℕ ↦ (p : ℝ) * ((1 - (p : ℝ)) ^ i + (i : ℝ) * (1 - (p : ℝ)) ^ i) := by
    ext i
    have h1 : (2 - 2 + i).choose (2 - 1) = i := by simp
    have h2 : (2 - 2 + i).choose (2 - 2) = 1 := by simp
    have hcoe : ((2 + i - 1 : ℕ) : ℝ) = 1 + (i : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, h2, hcoe, pow_one]; ring
  rw [hterm, tsum_mul_left]
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hq1 : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp
  have hq_norm : ‖1 - (p : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hs1 := summable_geometric_of_lt_one hq0 hq1
  have hs2 : Summable (fun n : ℕ ↦ (n : ℝ) * (1 - (p : ℝ)) ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
  rw [hs1.tsum_add hs2, tsum_geometric_of_lt_one hq0 hq1,
    tsum_coe_mul_geometric_of_norm_lt_one hq_norm]
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  rw [show (1 - (1 - (p : ℝ))) = (p : ℝ) by ring]
  field_simp; ring

/-- **Lemma 2.1 (ii), two-sided inequality** (`\label{prop:geometric:ii}`, `L316–319`):
for `2 ≤ r` and `0 < (p : ℝ)`,
`r - p - r * (1 - p)^r ≤ 𝔼[X] ≤ r - p - r * (1 - p)^r + (p * r + 1) * (1 - p)^r / p^2`. -/
theorem expectedGreedyStep_ge_and_le {r : ℕ} (hr : 2 ≤ r) {p : I} (hp : 0 < (p : ℝ)) :
    (r : ℝ) - (p : ℝ) - (r : ℝ) * (1 - (p : ℝ)) ^ r ≤ expectedGreedyStep r p ∧
      expectedGreedyStep r p ≤
        (r : ℝ) - (p : ℝ) - (r : ℝ) * (1 - (p : ℝ)) ^ r +
          ((p : ℝ) * (r : ℝ) + 1) * (1 - (p : ℝ)) ^ r / (p : ℝ) ^ 2 := by
  let f : ℕ → ℝ := fun i ↦
    ((r + i - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) *
      (1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2)))
  have hsum : Summable f := summable_expectedGreedyStep_series hr p
  have hsplit : expectedGreedyStep r p = f 0 + f 1 + ∑' j : ℕ, f (j + 2) := by
    rw [expectedGreedyStep_eq_tsum hr p, ← hsum.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  have h01 : f 0 + f 1 = (r : ℝ) - (p : ℝ) - (r : ℝ) * (1 - (p : ℝ)) ^ r := by
    have h0 : f 0 = ((r : ℝ) - 1) * (p : ℝ) := by
      simp only [f, add_zero, Nat.choose_eq_zero_of_lt (by omega : r - 2 < r - 1), pow_zero,
        mul_one, Nat.choose_self, pow_one, sub_sub_cancel]
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h1 : f 1 = (r : ℝ) * (1 - (p : ℝ)) * (1 - (1 - (p : ℝ)) ^ (r - 1)) := by
      have hc1 : (r - 2 + 1).choose (r - 1) = 1 := by
        rw [show r - 2 + 1 = r - 1 by omega, Nat.choose_self]
      have hc2 : (r - 2 + 1).choose (r - 2) = r - 1 := by
        rw [show r - 2 + 1 = (r - 2) + 1 by omega, Nat.choose_succ_self_right]
        omega
      dsimp only [f]
      rw [hc1, hc2, pow_one, show r + 1 - 1 = r by omega]
    have hrpow : (1 - (p : ℝ)) * (1 - (p : ℝ)) ^ (r - 1) = (1 - (p : ℝ)) ^ r := by
      conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    rw [h0, h1]
    have h_alg : ((r : ℝ) - 1) * (p : ℝ) + (r : ℝ) * (1 - (p : ℝ)) *
        (1 - (1 - (p : ℝ)) ^ (r - 1)) =
        (r : ℝ) - (p : ℝ) - (r : ℝ) * ((1 - (p : ℝ)) * (1 - (p : ℝ)) ^ (r - 1)) := by ring
    rw [h_alg, hrpow]
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hq1 : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp
  have hq_norm : ‖1 - (p : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hf_nn : ∀ i, 0 ≤ f i := fun i ↦ by
    have h0' : (0 : ℝ) ≤ ((r + i - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1' : 0 ≤ (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) := pow_nonneg hq0 _
    have h2' : 0 ≤ 1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2)) :=
      sub_nonneg.mpr (pow_le_one₀ hq0 (sub_le_self 1 p.2.1))
    exact mul_nonneg (mul_nonneg h0' h1') h2'
  refine ⟨?_, ?_⟩
  · rw [hsplit, h01]
    exact le_add_of_nonneg_right (tsum_nonneg fun j ↦ hf_nn (j + 2))
  · rw [hsplit, h01]
    refine add_le_add le_rfl ?_
    let g : ℕ → ℝ := fun j ↦ ((r + 1 : ℝ) + j) * (1 - (p : ℝ)) ^ (r + j)
    have hsum_g : Summable g := by
      have ha : Summable (fun j : ℕ ↦ (r + 1 : ℝ) * (1 - (p : ℝ)) ^ r * (1 - (p : ℝ)) ^ j) :=
        (summable_geometric_of_lt_one hq0 hq1).mul_left _
      have hb0 : Summable (fun j : ℕ ↦ (j : ℝ) * (1 - (p : ℝ)) ^ j) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
      have hb := hb0.mul_left ((1 - (p : ℝ)) ^ r)
      exact (ha.add hb).congr fun j ↦ by simp only [g, pow_add]; ring
    have hle : ∀ j : ℕ, f (j + 2) ≤ g j := fun j ↦ by
      have hid : r - 2 + (j + 2) = r + j := by omega
      have hch : r + j ≤ (r - 2 + (j + 2)).choose (r - 1) := by
        rw [hid]; exact le_choose_of_lt (n := r + j) (k := r - 1) (by omega) (by omega)
      have hpow : (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 1)) ≤
          (1 - (p : ℝ)) ^ (r + j) :=
        pow_le_pow_of_le_one hq0 (sub_le_self 1 p.2.1) hch
      have h1 : 1 - (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 2)) ≤ 1 :=
        sub_le_self 1 (pow_nonneg hq0 _)
      have h2_nn : 0 ≤ 1 - (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 2)) :=
        sub_nonneg.mpr (pow_le_one₀ hq0 (sub_le_self 1 p.2.1))
      have hcoe : ((r + (j + 2) - 1 : ℕ) : ℝ) = (r + 1 : ℝ) + (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      dsimp only [f, g]
      rw [hcoe]
      calc ((r + 1 : ℝ) + j) * (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 1)) *
            (1 - (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 2)))
          ≤ ((r + 1 : ℝ) + j) * (1 - (p : ℝ)) ^ (r + j) *
              (1 - (1 - (p : ℝ)) ^ ((r - 2 + (j + 2)).choose (r - 2))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) h2_nn
        _ ≤ ((r + 1 : ℝ) + j) * (1 - (p : ℝ)) ^ (r + j) * 1 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) (pow_nonneg hq0 _))
        _ = ((r + 1 : ℝ) + j) * (1 - (p : ℝ)) ^ (r + j) := mul_one _
    have hts := ((hsum.comp_injective (add_left_injective 2)).tsum_le_tsum hle hsum_g)
    refine hts.trans_eq ?_
    have hsplit_g : g = fun j : ℕ ↦ (1 - (p : ℝ)) ^ r *
        ((r + 1 : ℝ) * (1 - (p : ℝ)) ^ j + (j : ℝ) * (1 - (p : ℝ)) ^ j) := by
      ext j; simp only [g, pow_add]; ring
    have hs1 := (summable_geometric_of_lt_one hq0 hq1).mul_left (r + 1 : ℝ)
    have hs2 : Summable (fun j : ℕ ↦ (j : ℝ) * (1 - (p : ℝ)) ^ j) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
    rw [hsplit_g, tsum_mul_left, hs1.tsum_add hs2, tsum_mul_left,
      tsum_geometric_of_lt_one hq0 hq1, tsum_coe_mul_geometric_of_norm_lt_one hq_norm,
      show (1 - (1 - (p : ℝ))) = (p : ℝ) by ring]
    have hp0 : (p : ℝ) ≠ 0 := hp.ne'
    field_simp; ring

/-- **Lemma 2.1 (ii), asymptotic `o_r(1)` for `p = Ω(1)`** (`\label{prop:geometric:ii}`,
`L320–324`): whenever `p r ≥ c > 0` eventually, `𝔼[X] - (r - p r) → 0` as `r → ∞`. -/
theorem tendsto_expectedGreedyStep_sub_atTop {p : ℕ → I}
    (hc : ∃ c > 0, ∀ᶠ r in Filter.atTop, c ≤ (p r : ℝ)) :
    Filter.Tendsto (fun r ↦ expectedGreedyStep r (p r) - ((r : ℝ) - (p r : ℝ)))
      Filter.atTop (nhds 0) := by
  rcases hc with ⟨c, hc_pos, hcp⟩
  let c₀ : ℝ := min c (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc_pos (by norm_num)
  have hc₀_le_c : c₀ ≤ c := min_le_left _ _
  have hc₀_lt_one : c₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let q : ℝ := 1 - c₀
  have hq0 : 0 ≤ q := sub_nonneg.mpr hc₀_lt_one.le
  have hq1 : q < 1 := sub_lt_self 1 hc₀_pos
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hlim_q : Filter.Tendsto (fun r : ℕ ↦ q ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hlim_rq : Filter.Tendsto (fun r : ℕ ↦ (r : ℝ) * q ^ r) Filter.atTop (nhds 0) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm).tendsto_atTop_zero
  let B : ℕ → ℝ := fun r ↦
    (r : ℝ) * q ^ r + ((r : ℝ) + 1) * q ^ r / c₀ ^ 2
  have hB : Filter.Tendsto B Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℕ ↦ ((r : ℝ) * q ^ r + q ^ r) / c₀ ^ 2)
        Filter.atTop (nhds ((0 + 0) / c₀ ^ 2)) :=
      ((hlim_rq.add hlim_q).div_const _)
    simpa [B, add_mul, one_mul] using hlim_rq.add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hB.neg) hB ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hcp] with r hr hpr
    have hcr : c₀ ≤ (p r : ℝ) := hc₀_le_c.trans hpr
    have hpr_pos : 0 < (p r : ℝ) := lt_of_lt_of_le hc₀_pos hcr
    have hge := (expectedGreedyStep_ge_and_le hr hpr_pos).1
    have hpow : (1 - (p r : ℝ)) ^ r ≤ q ^ r :=
      pow_le_pow_left₀ (sub_nonneg.mpr (p r).2.2) (by linarith) r
    have hB_ge : (r : ℝ) * (1 - (p r : ℝ)) ^ r ≤ B r := by
      have hterm2 : 0 ≤ ((r : ℝ) + 1) * q ^ r / c₀ ^ 2 :=
        div_nonneg (mul_nonneg (by positivity) (pow_nonneg hq0 r)) (sq_nonneg c₀)
      linarith [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    linarith
  · filter_upwards [eventually_ge_atTop 2, hcp] with r hr hpr
    have hcr : c₀ ≤ (p r : ℝ) := hc₀_le_c.trans hpr
    have hpr_pos : 0 < (p r : ℝ) := lt_of_lt_of_le hc₀_pos hcr
    have hle := (expectedGreedyStep_ge_and_le hr hpr_pos).2
    have hpow : (1 - (p r : ℝ)) ^ r ≤ q ^ r :=
      pow_le_pow_left₀ (sub_nonneg.mpr (p r).2.2) (by linarith) r
    have hpr_le1 : (p r : ℝ) * (r : ℝ) + 1 ≤ (r : ℝ) + 1 := by
      have := mul_le_mul_of_nonneg_right (p r).2.2 (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
      linarith
    have hdiv : ((p r : ℝ) * (r : ℝ) + 1) * (1 - (p r : ℝ)) ^ r / (p r : ℝ) ^ 2 ≤
        ((r : ℝ) + 1) * q ^ r / c₀ ^ 2 := by
      refine div_le_div₀ (mul_nonneg (by positivity) (pow_nonneg hq0 r))
        (mul_le_mul hpr_le1 hpow (pow_nonneg (sub_nonneg.mpr (p r).2.2) r) (by positivity))
        (sq_pos_of_pos hc₀_pos) (pow_le_pow_left₀ hc₀_pos.le hcr 2)
    have hsub_nonneg : 0 ≤ (r : ℝ) * (1 - (p r : ℝ)) ^ r :=
      mul_nonneg (Nat.cast_nonneg r) (pow_nonneg (sub_nonneg.mpr (p r).2.2) r)
    have hB_le : ((r : ℝ) + 1) * q ^ r / c₀ ^ 2 ≤ B r := by
      have h1 : (0 : ℝ) ≤ (r : ℝ) * q ^ r :=
        mul_nonneg (Nat.cast_nonneg r) (pow_nonneg hq0 r)
      linarith
    linarith

/-- **Lemma 2.1 (ii), constant-`p` specialization**: for fixed `0 < (p : ℝ)`,
`𝔼[X] - (r - p) → 0` as `r → ∞`. -/
theorem tendsto_expectedGreedyStep_sub_const {p : I} (hp : 0 < (p : ℝ)) :
    Filter.Tendsto (fun r ↦ expectedGreedyStep r p - ((r : ℝ) - (p : ℝ)))
      Filter.atTop (nhds 0) :=
  tendsto_expectedGreedyStep_sub_atTop ⟨(p : ℝ), hp, Eventually.of_forall fun _ ↦ le_rfl⟩

private lemma pow_le_choose_mul_pow {m k : ℕ} (hkm : k ≤ m) :
    m ^ k ≤ m.choose k * k ^ k := by
  have hprod : ∏ a ∈ range k, m * (k - a) ≤ ∏ a ∈ range k, (m - a) * k := by
    refine Finset.prod_le_prod fun a ha ↦ ?_
    have hak : a < k := mem_range.mp ha
    zify [hak.le, hak.le.trans hkm]
    nlinarith
  rw [prod_mul_distrib, prod_const, card_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_self, prod_mul_distrib, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, prod_const, card_range] at hprod
  have hfac_pos : 0 < Nat.factorial k := Nat.factorial_pos k
  nlinarith

private lemma div_pow_le_choose_real {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((m : ℝ) / (k : ℝ)) ^ k ≤ (m.choose k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [div_pow, div_le_iff₀ (pow_pos hkpos k)]
  exact_mod_cast pow_le_choose_mul_pow hkm

private lemma pow_le_factorial_mul_add_choose (k i : ℕ) :
    i ^ k ≤ Nat.factorial k * (k + i).choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc i ^ k = ∏ _a ∈ range k, i := by rw [prod_const, card_range]
    _ ≤ ∏ a ∈ range k, (k + i - a) :=
      Finset.prod_le_prod fun a ha ↦ by have := mem_range.mp ha; omega

private lemma mul_exp_neg_anti {c t₁ t₂ : ℝ} (hc : 0 < c) (ht₁ : 1 / c ≤ t₁) (hle : t₁ ≤ t₂) :
    t₂ * Real.exp (-c * t₂) ≤ t₁ * Real.exp (-c * t₁) := by
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (one_div_pos.mpr hc) ht₁
  have hlin : t₂ / t₁ - 1 ≤ c * (t₂ - t₁) := by
    rw [div_sub_one ht₁_pos.ne']
    have h1 : 1 ≤ c * t₁ := (div_le_iff₀ ht₁_pos).mp ((one_div_le hc ht₁_pos).mp ht₁)
    rw [div_le_iff₀ ht₁_pos]
    nlinarith [sub_nonneg.mpr hle]
  have hexp : t₂ / t₁ ≤ Real.exp (c * (t₂ - t₁)) :=
    (Real.add_one_le_exp (t₂ / t₁ - 1)).trans' (by linarith) |>.trans (Real.exp_le_exp.mpr hlin)
  rw [div_le_iff₀ ht₁_pos] at hexp
  calc t₂ * Real.exp (-c * t₂)
      = (t₂ * Real.exp (-(c * (t₂ - t₁)))) * Real.exp (-c * t₁) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ t₁ * Real.exp (-c * t₁) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        rw [Real.exp_neg]
        exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm t₁] using hexp)

private lemma expectedGreedyStep_le_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    ∃ c₂ > 0, ∀ p : I, 0 < (p : ℝ) →
      expectedGreedyStep r p ≤ c₂ / (p : ℝ) ^ (1 / ((r : ℝ) - 1)) := by
  let k : ℕ := r - 1
  have hkr : (k : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let c₂ : ℝ :=
    (2 * (k : ℝ)) ^ r + 2 * (k : ℝ) ^ (r - 1) * Real.Gamma ((r : ℝ) / (k : ℝ))
  have hc₂_pos : 0 < c₂ := by
    have hg := Real.Gamma_pos_of_pos (div_pos hrpos hkpos)
    exact add_pos (pow_pos (by positivity) r)
      (mul_pos (mul_pos zero_lt_two (pow_pos hkpos _)) hg)
  refine ⟨c₂, hc₂_pos, fun p hp ↦ ?_⟩
  let u : ℝ := (p : ℝ) ^ (1 / ((r : ℝ) - 1))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hp _
  have hu_le1 : u ≤ 1 := Real.rpow_le_one p.2.1 p.2.2 (by rw [← hkr]; positivity)
  have huk : u ^ k = (p : ℝ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul p.2.1, ← hkr, one_div_mul_cancel hkpos.ne',
      Real.rpow_one]
  let f : ℕ → ℝ := fun i ↦
    ((r + i - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) *
      (1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2)))
  have hsum : Summable f := summable_expectedGreedyStep_series (by omega) p
  let N : ℕ := ⌊(k : ℝ) / u⌋₊
  have hsplit : expectedGreedyStep r p =
      (∑ i ∈ range (N + 1), f i) + ∑' j : ℕ, f (N + 1 + j) := by
    rw [expectedGreedyStep_eq_tsum (by omega) p, ← hsum.sum_add_tsum_nat_add (N + 1)]
    congr 1; exact tsum_congr fun j ↦ by ring_nf
  have hN_le : (N : ℝ) ≤ (k : ℝ) / u := Nat.floor_le (by positivity)
  have hk_div_ge1 : 1 ≤ (k : ℝ) / u := by
    rw [le_div_iff₀ hu_pos, one_mul]; exact hu_le1.trans (by exact_mod_cast (by omega : 1 ≤ k))
  have hk_le : (k : ℝ) ≤ (k : ℝ) / u :=
    (le_div_iff₀ hu_pos).mpr (mul_le_of_le_one_right hkpos.le hu_le1)
  have hN1_le : (N : ℝ) + 1 ≤ 2 * (k : ℝ) / u := by
    have : 2 * (k : ℝ) / u = (k : ℝ) / u + (k : ℝ) / u := by ring
    linarith
  have hS1 : ∑ i ∈ range (N + 1), f i ≤ (2 * (k : ℝ)) ^ r / u := by
    have hterm : ∀ i ∈ range (N + 1), f i ≤ (p : ℝ) * (2 * (k : ℝ) / u) ^ (r - 1) := by
      intro i hi
      have hiN : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
      have hpow1 : (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) ≤ 1 :=
        pow_le_one₀ hq0 (sub_le_self 1 p.2.1)
      have hsub1 : 1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2)) ≤
          ((r - 2 + i).choose (r - 2) : ℝ) * (p : ℝ) :=
        one_sub_pow_le_mul p.2.1 p.2.2 _
      have hlin1 : ((r + i - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) / u := by
        have hcoe : ((r + i - 1 : ℕ) : ℝ) = (k : ℝ) + (i : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast [k]; rw [Nat.cast_sub (by omega)]; ring
        have hi_le : (i : ℝ) ≤ (k : ℝ) / u := (by exact_mod_cast hiN : (i : ℝ) ≤ N).trans hN_le
        have h2k : 2 * (k : ℝ) / u = (k : ℝ) / u + (k : ℝ) / u := by ring
        linarith
      have hlin2 : ((r - 2 + i : ℕ) : ℝ) ≤ 2 * (k : ℝ) / u :=
        (by exact_mod_cast (by omega : r - 2 + i ≤ r + i - 1) :
          ((r - 2 + i : ℕ) : ℝ) ≤ ((r + i - 1 : ℕ) : ℝ)).trans hlin1
      have hch_le : ((r - 2 + i).choose (r - 2) : ℝ) ≤ (2 * (k : ℝ) / u) ^ (r - 2) :=
        (by exact_mod_cast Nat.choose_le_pow (r - 2 + i) (r - 2) :
          ((r - 2 + i).choose (r - 2) : ℝ) ≤ ((r - 2 + i : ℕ) : ℝ) ^ (r - 2)).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hlin2 _)
      have h2_nn : 0 ≤ 1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2)) :=
        sub_nonneg.mpr (pow_le_one₀ hq0 (sub_le_self 1 p.2.1))
      calc f i ≤ ((r + i - 1 : ℕ) : ℝ) * 1 * (((r - 2 + i).choose (r - 2) : ℝ) * (p : ℝ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)) hsub1 h2_nn
              (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
        _ ≤ (2 * (k : ℝ) / u) * 1 * ((2 * (k : ℝ) / u) ^ (r - 2) * (p : ℝ)) := by gcongr
        _ = (p : ℝ) * (2 * (k : ℝ) / u) ^ (r - 1) := by
            rw [mul_one, ← mul_assoc, show r - 1 = (r - 2) + 1 by omega, pow_succ']; ring
    calc ∑ i ∈ range (N + 1), f i
        ≤ ∑ _i ∈ range (N + 1), (p : ℝ) * (2 * (k : ℝ) / u) ^ (r - 1) := sum_le_sum hterm
      _ = ((N : ℝ) + 1) * ((p : ℝ) * (2 * (k : ℝ) / u) ^ (r - 1)) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; rfl
      _ ≤ (2 * (k : ℝ) / u) * ((p : ℝ) * (2 * (k : ℝ) / u) ^ (r - 1)) := by gcongr
      _ = (p : ℝ) * ((2 * (k : ℝ)) ^ r / u ^ r) := by
          rw [mul_left_comm, ← pow_succ', show r - 1 + 1 = r by omega, div_pow]
      _ = (2 * (k : ℝ)) ^ r / u := by
          rw [show u ^ r = u ^ k * u from by rw [← pow_succ, show k + 1 = r by omega], huk]
          field_simp [hp.ne', hu_pos.ne']
  let c : ℝ := (p : ℝ) / (k : ℝ) ^ k
  have hc : 0 < c := div_pos hp (pow_pos hkpos k)
  let g : ℝ → ℝ := fun x ↦ x ^ (k : ℝ) * Real.exp (-c * x ^ (k : ℝ))
  have hg_int : IntegrableOn g (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < (k : ℝ)) hkpos hc
  have hS2 : ∑' j : ℕ, f (N + 1 + j) ≤
      2 * (k : ℝ) ^ (r - 1) * Real.Gamma ((r : ℝ) / (k : ℝ)) / u := by
    have hf_nn : ∀ j, 0 ≤ f (N + 1 + j) := fun j ↦ by
      have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
        (sub_nonneg.mpr (pow_le_one₀ hq0 (sub_le_self 1 p.2.1)))
    have hsum_range : ∀ K : ℕ, ∑ j ∈ range K, f (N + 1 + j) ≤
        2 * (k : ℝ) ^ (r - 1) * Real.Gamma ((r : ℝ) / (k : ℝ)) / u := fun K ↦ by
      let m : ℕ → ℕ := fun j ↦ r - 2 + (N + 1 + j)
      let s : ℕ → Set ℝ := fun j ↦ Set.Ioc ((m j : ℝ) - 1) (m j : ℝ)
      have hm1_gt : ∀ j : ℕ, (k : ℝ) / u < (m j : ℝ) - 1 := fun j ↦ by
        have hlt := Nat.lt_floor_add_one ((k : ℝ) / u)
        have : ((N + 2 : ℕ) : ℝ) ≤ (m j : ℝ) := by
          exact_mod_cast (by dsimp only [m]; omega : N + 2 ≤ m j)
        push_cast at this; linarith
      have hm1_pos : ∀ j : ℕ, 0 < (m j : ℝ) - 1 := fun j ↦ (div_pos hkpos hu_pos).trans (hm1_gt j)
      have hs_sub : ∀ j : ℕ, s j ⊆ Set.Ioi 0 := fun j _ hx ↦ (hm1_pos j).trans hx.1
      have hterm_le : ∀ j : ℕ, f (N + 1 + j) ≤ 2 * (p : ℝ) * ∫ x in s j, g x := fun j ↦ by
        have hm_ge : k ≤ m j := by dsimp only [m, k]; omega
        have hch1 : ((m j : ℝ) / (k : ℝ)) ^ k ≤ ((m j).choose (r - 1) : ℝ) := by
          simpa [k] using div_pow_le_choose_real (by omega : 1 ≤ k) hm_ge
        have hexp_le : (1 - (p : ℝ)) ^ ((m j).choose (r - 1)) ≤
            Real.exp (-c * (m j : ℝ) ^ k) := by
          calc (1 - (p : ℝ)) ^ ((m j).choose (r - 1))
              ≤ (Real.exp (-(p : ℝ))) ^ ((m j).choose (r - 1)) :=
                pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (Real.one_sub_le_exp_neg _) _
            _ = Real.exp (-((p : ℝ) * ((m j).choose (r - 1) : ℝ))) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-((p : ℝ) * ((m j : ℝ) / (k : ℝ)) ^ k)) := by gcongr
            _ = Real.exp (-c * (m j : ℝ) ^ k) := by congr 1; dsimp only [c]; rw [div_pow]; ring
        have hsub_le : 1 - (1 - (p : ℝ)) ^ ((m j).choose (r - 2)) ≤
            (p : ℝ) * ((m j : ℝ) ^ (r - 2)) := by
          calc 1 - (1 - (p : ℝ)) ^ ((m j).choose (r - 2))
              ≤ ((m j).choose (r - 2) : ℝ) * (p : ℝ) := one_sub_pow_le_mul p.2.1 p.2.2 _
            _ ≤ (m j : ℝ) ^ (r - 2) * (p : ℝ) := by
                gcongr; exact_mod_cast Nat.choose_le_pow (m j) (r - 2)
            _ = (p : ℝ) * (m j : ℝ) ^ (r - 2) := mul_comm _ _
        have hlin_le : ((r + (N + 1 + j) - 1 : ℕ) : ℝ) ≤ 2 * (m j : ℝ) := by
          exact_mod_cast (by dsimp only [m]; omega : r + (N + 1 + j) - 1 ≤ 2 * m j)
        have h2_nn : 0 ≤ 1 - (1 - (p : ℝ)) ^ ((m j).choose (r - 2)) :=
          sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1))
        have hg_pt : ∀ x ∈ s j, g (m j : ℝ) ≤ g x := fun x hx ↦ by
          have hx_pos : 0 < x := (hm1_pos j).trans hx.1
          have ht1 : 1 / c ≤ x ^ k := by
            have hc1 : 1 / c = ((k : ℝ) / u) ^ k := by
              dsimp only [c]; rw [div_pow, ← huk]; field_simp [hp.ne', hkpos.ne', hu_pos.ne']
            rw [hc1]
            exact pow_le_pow_left₀ (by positivity) ((hm1_gt j).le.trans hx.1.le) k
          have ht2 : x ^ k ≤ (m j : ℝ) ^ k := pow_le_pow_left₀ hx_pos.le hx.2 k
          simpa only [g, Real.rpow_natCast] using mul_exp_neg_anti hc ht1 ht2
        have hs_vol : volume.real (s j) = 1 := by simp [s, measureReal_def, Real.volume_Ioc]
        have hint_le : g (m j : ℝ) ≤ ∫ x in s j, g x := by
          have hconst_int : IntegrableOn (fun _ ↦ g (m j : ℝ)) (s j) volume :=
            integrableOn_const (by simp [s, Real.volume_Ioc])
          calc g (m j : ℝ) = ∫ _ in s j, g (m j : ℝ) := by
                rw [MeasureTheory.setIntegral_const, hs_vol, smul_eq_mul, one_mul]
            _ ≤ ∫ x in s j, g x := MeasureTheory.setIntegral_mono_on hconst_int
                (hg_int.mono_set (hs_sub j)) measurableSet_Ioc hg_pt
        calc f (N + 1 + j)
            ≤ (2 * (m j : ℝ)) * Real.exp (-c * (m j : ℝ) ^ k) *
                ((p : ℝ) * (m j : ℝ) ^ (r - 2)) := by
              refine mul_le_mul (mul_le_mul hlin_le hexp_le (pow_nonneg (sub_nonneg.mpr p.2.2) _)
                (by positivity)) hsub_le h2_nn (by positivity)
          _ = 2 * (p : ℝ) * ((m j : ℝ) ^ k * Real.exp (-c * (m j : ℝ) ^ k)) := by
              rw [show k = (r - 2) + 1 by dsimp only [k]; omega, pow_succ]; ring
          _ = 2 * (p : ℝ) * g (m j : ℝ) := by simp only [g, Real.rpow_natCast]
          _ ≤ 2 * (p : ℝ) * ∫ x in s j, g x := by gcongr
      have hpair : (↑(Finset.range K) : Set ℕ).Pairwise (Function.onFun Disjoint s) := by
        intro j₁ _ j₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro x hx₁ hx₂
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : ((m j₁ + 1 : ℕ) : ℝ) ≤ (m j₂ : ℝ) := by
            exact_mod_cast (by dsimp only [m]; omega : m j₁ + 1 ≤ m j₂)
          push_cast at this; linarith [hx₁.2, hx₂.1]
        · have : ((m j₂ + 1 : ℕ) : ℝ) ≤ (m j₁ : ℝ) := by
            exact_mod_cast (by dsimp only [m]; omega : m j₂ + 1 ≤ m j₁)
          push_cast at this; linarith [hx₂.2, hx₁.1]
      have hbi : ∑ j ∈ Finset.range K, ∫ x in s j, g x ≤ ∫ x in Set.Ioi 0, g x := by
        rw [← MeasureTheory.integral_biUnion_finset (Finset.range K) (fun _ _ ↦ measurableSet_Ioc)
          hpair (fun j _ ↦ hg_int.mono_set (hs_sub j))]
        refine MeasureTheory.setIntegral_mono_set hg_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
            mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_nonneg _))
          (Eventually.of_forall fun x hx ↦ ?_)
        rcases Set.mem_iUnion₂.mp hx with ⟨j, _, hxj⟩
        exact hs_sub j hxj
      have hgam : ∫ x in Set.Ioi (0 : ℝ), g x =
          c ^ (-((k : ℝ) + 1) / (k : ℝ)) * (1 / (k : ℝ)) * Real.Gamma ((r : ℝ) / (k : ℝ)) := by
        simpa only [g, show (k : ℝ) + 1 = (r : ℝ) by linarith] using
          integral_rpow_mul_exp_neg_mul_rpow hkpos (by linarith : -1 < (k : ℝ)) hc
      have hc_eq : (p : ℝ) * (c ^ (-((k : ℝ) + 1) / (k : ℝ)) * (1 / (k : ℝ))) =
          (k : ℝ) ^ (r - 1) / u := by
        have hrk : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by field_simp [hkpos.ne']
        have hkr_pow : ((k : ℝ) ^ k) ^ (1 + 1 / (k : ℝ)) = (k : ℝ) ^ r := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le,
            show (k : ℝ) * (1 + 1 / (k : ℝ)) = (r : ℝ) by field_simp [hkpos.ne']; linarith,
            Real.rpow_natCast]
        have hu_eq : u = (p : ℝ) ^ (1 / (k : ℝ)) := by dsimp only [u]; rw [hkr]
        rw [show -((k : ℝ) + 1) / (k : ℝ) = -(1 + 1 / (k : ℝ)) by rw [← hrk]; ring,
          Real.rpow_neg hc.le]
        dsimp only [c]
        rw [Real.div_rpow hp.le (by positivity), Real.rpow_add hp, Real.rpow_one, hkr_pow, ← hu_eq,
          inv_div, show (k : ℝ) ^ r = (k : ℝ) ^ (r - 1) * (k : ℝ) from by
            rw [← pow_succ, show r - 1 + 1 = r by omega]]
        field_simp [hp.ne', hkpos.ne', hu_pos.ne']
      calc ∑ j ∈ range K, f (N + 1 + j)
          ≤ ∑ j ∈ range K, 2 * (p : ℝ) * ∫ x in s j, g x := sum_le_sum fun j _ ↦ hterm_le j
        _ = 2 * (p : ℝ) * ∑ j ∈ range K, ∫ x in s j, g x := by rw [← mul_sum]
        _ ≤ 2 * (p : ℝ) * ∫ x in Set.Ioi (0 : ℝ), g x := by gcongr
        _ = 2 * (k : ℝ) ^ (r - 1) * Real.Gamma ((r : ℝ) / (k : ℝ)) / u := by
            rw [hgam]
            calc 2 * (p : ℝ) * (c ^ (-((k : ℝ) + 1) / (k : ℝ)) * (1 / (k : ℝ)) *
                  Real.Gamma ((r : ℝ) / (k : ℝ)))
                = 2 * ((p : ℝ) * (c ^ (-((k : ℝ) + 1) / (k : ℝ)) * (1 / (k : ℝ)))) *
                    Real.Gamma ((r : ℝ) / (k : ℝ)) := by ring
              _ = 2 * (k : ℝ) ^ (r - 1) * Real.Gamma ((r : ℝ) / (k : ℝ)) / u := by rw [hc_eq]; ring
    exact Real.tsum_le_of_sum_range_le hf_nn hsum_range
  rw [hsplit]
  calc (∑ i ∈ range (N + 1), f i) + ∑' j : ℕ, f (N + 1 + j)
      ≤ (2 * (k : ℝ)) ^ r / u + 2 * (k : ℝ) ^ (r - 1) * Real.Gamma ((r : ℝ) / (k : ℝ)) / u :=
        add_le_add hS1 hS2
    _ = c₂ / u := by dsimp only [c₂]; ring

private lemma le_expectedGreedyStep_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    ∃ c₁ > 0, ∀ p : I, 0 < (p : ℝ) →
      c₁ / (p : ℝ) ^ (1 / ((r : ℝ) - 1)) ≤ expectedGreedyStep r p := by
  let k : ℕ := r - 1
  have hkr : (k : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let p₀ : ℝ := min (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ k / 2)
  have hp₀_pos : 0 < p₀ := lt_min (by norm_num) (by positivity)
  let C_r : ℝ :=
    Real.exp (-2 * (r : ℝ) ^ k) / ((1 + (r : ℝ) ^ (r - 2)) * (Nat.factorial (r - 2) : ℝ))
  have hC_pos : 0 < C_r := div_pos (Real.exp_pos _)
    (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  let c₁ : ℝ := min (p₀ * p₀ ^ (1 / ((r : ℝ) - 1))) (C_r / 4 ^ r)
  have hc₁_pos : 0 < c₁ :=
    lt_min (mul_pos hp₀_pos (Real.rpow_pos_of_pos hp₀_pos _)) (div_pos hC_pos (by positivity))
  refine ⟨c₁, hc₁_pos, fun p hp ↦ ?_⟩
  let u : ℝ := (p : ℝ) ^ (1 / ((r : ℝ) - 1))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hp _
  have huk : u ^ k = (p : ℝ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul p.2.1, ← hkr, one_div_mul_cancel hkpos.ne',
      Real.rpow_one]
  let f : ℕ → ℝ := fun i ↦
    ((r + i - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) *
      (1 - (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 2)))
  have hsum : Summable f := summable_expectedGreedyStep_series (by omega) p
  have hf_nn : ∀ i, 0 ≤ f i := fun i ↦ by
    have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
      (sub_nonneg.mpr (pow_le_one₀ hq0 (sub_le_self 1 p.2.1)))
  by_cases hbig : p₀ < (p : ℝ)
  · have hf0 : f 0 = ((r : ℝ) - 1) * (p : ℝ) := by
      simp only [f, add_zero, Nat.choose_eq_zero_of_lt (by omega : r - 2 < r - 1), pow_zero,
        mul_one, Nat.choose_self, pow_one, sub_sub_cancel]
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hle_eg : f 0 ≤ expectedGreedyStep r p := by
      rw [expectedGreedyStep_eq_tsum (by omega) p]
      exact hsum.le_tsum 0 (fun i _ ↦ hf_nn i)
    have hpu : p₀ ^ (1 / ((r : ℝ) - 1)) ≤ u :=
      Real.rpow_le_rpow hp₀_pos.le hbig.le (by rw [← hkr]; positivity)
    have hr1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
      rw [← hkr]; exact_mod_cast (by omega : 1 ≤ k)
    calc c₁ / u ≤ (p₀ * p₀ ^ (1 / ((r : ℝ) - 1))) / u := by gcongr; exact min_le_left _ _
      _ ≤ (p₀ * u) / u := by gcongr
      _ = p₀ := mul_div_cancel_right₀ p₀ hu_pos.ne'
      _ ≤ (p : ℝ) := hbig.le
      _ ≤ ((r : ℝ) - 1) * (p : ℝ) := le_mul_of_one_le_left hp.le hr1
      _ ≤ expectedGreedyStep r p := hf0 ▸ hle_eg
  · have hp_le : (p : ℝ) ≤ p₀ := not_lt.mp hbig
    have hp_le_half : (p : ℝ) ≤ 1 / 2 := hp_le.trans (min_le_left _ _)
    have hp_lt_pow : (p : ℝ) < (1 / 2 : ℝ) ^ k :=
      hp_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self (by positivity)))
    have hu_lt_half : u < 1 / 2 := by
      have hpow_lt : u ^ k < (1 / 2 : ℝ) ^ k := huk.symm ▸ hp_lt_pow
      by_contra hge
      exact (not_le_of_gt hpow_lt) (pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) k)
    let M : ℕ := ⌊1 / u⌋₊
    have hM2 : 2 ≤ M := Nat.le_floor (by rw [le_div_iff₀ hu_pos]; norm_num; linarith)
    have hM_le : (M : ℝ) ≤ 1 / u := Nat.floor_le (by positivity)
    have hM_ge : 1 / (2 * u) ≤ (M : ℝ) := by
      have h1 : 1 / u < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / u)
      have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) = (1 / u) * u := (one_div_mul_cancel hu_pos.ne').symm
        _ ≤ (2 * (M : ℝ)) * u := by gcongr; linarith
        _ = (M : ℝ) * (2 * u) := by ring
    have hexp_1mp : Real.exp (-2 * (p : ℝ)) ≤ 1 - (p : ℝ) := by
      have h1p : 0 < 1 - (p : ℝ) := by linarith
      have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1p)
      rw [one_div, Real.log_inv] at hlog
      have hle_2p : (1 - (p : ℝ))⁻¹ - 1 ≤ 2 * (p : ℝ) := by
        have : (1 - (p : ℝ))⁻¹ - 1 = (p : ℝ) / (1 - (p : ℝ)) := by field_simp [h1p.ne']; ring
        rw [this, div_le_iff₀ h1p]; nlinarith [hp.le, hp_le_half]
      have hlog_ge : -2 * (p : ℝ) ≤ Real.log (1 - (p : ℝ)) := by linarith
      simpa [Real.exp_log h1p] using Real.exp_le_exp.mpr hlog_ge
    have hterm_ge : ∀ i ∈ Finset.Ioc (M / 2) M, C_r * (p : ℝ) * (i : ℝ) ^ k ≤ f i := fun i hi ↦ by
      have hi_lo : M / 2 < i := (Finset.mem_Ioc.mp hi).1
      have hi_hi : i ≤ M := (Finset.mem_Ioc.mp hi).2
      have hmi_le : ((r - 2 + i : ℕ) : ℝ) ≤ (r : ℝ) / u := by
        have h1 : (i : ℝ) ≤ 1 / u := (by exact_mod_cast hi_hi : (i : ℝ) ≤ M).trans hM_le
        have h2 : (1 : ℝ) ≤ 1 / u := (le_div_iff₀ hu_pos).mpr (by linarith)
        have h4 : ((r - 2 : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
        calc ((r - 2 + i : ℕ) : ℝ) = ((r - 2 : ℕ) : ℝ) + (i : ℝ) := by push_cast; rfl
          _ ≤ ((r - 2 : ℕ) : ℝ) * (1 / u) + (1 / u) := by
              gcongr; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h2
          _ = (((r - 2 : ℕ) : ℝ) + 1) * (1 / u) := by ring
          _ ≤ (r : ℝ) * (1 / u) := by gcongr
          _ = (r : ℝ) / u := by ring
      have hq_lb : Real.exp (-2 * (r : ℝ) ^ k) ≤ (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) := by
        have hch : ((r - 2 + i).choose (r - 1) : ℝ) ≤ (r : ℝ) ^ k / (p : ℝ) := by
          calc ((r - 2 + i).choose (r - 1) : ℝ)
              ≤ ((r - 2 + i : ℕ) : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow (r - 2 + i) k
            _ ≤ ((r : ℝ) / u) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hmi_le k
            _ = (r : ℝ) ^ k / (p : ℝ) := by rw [div_pow, huk]
        have hch' : (p : ℝ) * ((r - 2 + i).choose (r - 1) : ℝ) ≤ (r : ℝ) ^ k := by
          rw [mul_comm]; exact (le_div_iff₀ hp).mp hch
        calc Real.exp (-2 * (r : ℝ) ^ k)
            ≤ Real.exp (-2 * (p : ℝ) * ((r - 2 + i).choose (r - 1) : ℝ)) := by
              apply Real.exp_le_exp.mpr; linarith
          _ = (Real.exp (-2 * (p : ℝ))) ^ ((r - 2 + i).choose (r - 1)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 - (p : ℝ)) ^ ((r - 2 + i).choose (r - 1)) :=
              pow_le_pow_left₀ (Real.exp_nonneg _) hexp_1mp _
      let m : ℕ := (r - 2 + i).choose (r - 2)
      have hm_le : (m : ℝ) * (p : ℝ) ≤ (r : ℝ) ^ (r - 2) := by
        calc (m : ℝ) * (p : ℝ)
            ≤ ((r - 2 + i : ℕ) : ℝ) ^ (r - 2) * (p : ℝ) := by
              gcongr; exact_mod_cast Nat.choose_le_pow (r - 2 + i) (r - 2)
          _ ≤ ((r : ℝ) / u) ^ (r - 2) * (p : ℝ) := by gcongr
          _ = (r : ℝ) ^ (r - 2) * u := by
              rw [div_pow, ← huk, show k = (r - 2) + 1 by dsimp only [k]; omega, pow_succ]
              field_simp [hu_pos.ne']
          _ ≤ (r : ℝ) ^ (r - 2) * 1 := by gcongr; linarith
          _ = (r : ℝ) ^ (r - 2) := mul_one _
      have h1m_pow : (1 - (p : ℝ)) ^ m ≤ (1 + (m : ℝ) * (p : ℝ))⁻¹ := by
        have h1p_pos : 0 < 1 + (p : ℝ) := by linarith
        have hle1p : 1 - (p : ℝ) ≤ (1 + (p : ℝ))⁻¹ := by
          rw [← one_div, le_div_iff₀ h1p_pos]; nlinarith [sq_nonneg (p : ℝ)]
        have hbern : 1 + (m : ℝ) * (p : ℝ) ≤ (1 + (p : ℝ)) ^ m :=
          one_add_mul_le_pow (by linarith : -2 ≤ (p : ℝ)) m
        calc (1 - (p : ℝ)) ^ m ≤ ((1 + (p : ℝ))⁻¹) ^ m :=
              pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) hle1p m
          _ = ((1 + (p : ℝ)) ^ m)⁻¹ := inv_pow _ m
          _ ≤ (1 + (m : ℝ) * (p : ℝ))⁻¹ := inv_anti₀ (by positivity) hbern
      have hsub_lb : (m : ℝ) * (p : ℝ) / (1 + (r : ℝ) ^ (r - 2)) ≤ 1 - (1 - (p : ℝ)) ^ m := by
        have h1mp_pos : 0 < 1 + (m : ℝ) * (p : ℝ) := by positivity
        calc (m : ℝ) * (p : ℝ) / (1 + (r : ℝ) ^ (r - 2))
            ≤ (m : ℝ) * (p : ℝ) / (1 + (m : ℝ) * (p : ℝ)) := by gcongr
          _ = 1 - (1 + (m : ℝ) * (p : ℝ))⁻¹ := by field_simp [h1mp_pos.ne']; ring
          _ ≤ 1 - (1 - (p : ℝ)) ^ m := sub_le_sub_left h1m_pow 1
      have hch_lb : (i : ℝ) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ) ≤ (m : ℝ) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        have := pow_le_factorial_mul_add_choose (r - 2) i
        rw [mul_comm] at this; exact_mod_cast this
      have hlin_lb : (i : ℝ) ≤ ((r + i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ r + i - 1)
      have hsub_lb' :
          (p : ℝ) * ((i : ℝ) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ)) / (1 + (r : ℝ) ^ (r - 2)) ≤
            1 - (1 - (p : ℝ)) ^ m := by
        refine le_trans ?_ hsub_lb
        rw [mul_comm (p : ℝ)]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hch_lb hp.le) (by positivity)
      have hik : (i : ℝ) ^ k = (i : ℝ) * (i : ℝ) ^ (r - 2) := by
        rw [← pow_succ', show r - 2 + 1 = k by dsimp only [k]; omega]
      calc C_r * (p : ℝ) * (i : ℝ) ^ k
          = (i : ℝ) * Real.exp (-2 * (r : ℝ) ^ k) *
              ((p : ℝ) * ((i : ℝ) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ)) /
                (1 + (r : ℝ) ^ (r - 2))) := by
            dsimp only [C_r]; rw [hik, div_eq_mul_inv, mul_inv]; ring
        _ ≤ f i := by
            refine mul_le_mul (mul_le_mul hlin_lb hq_lb (Real.exp_nonneg _) (by positivity))
              hsub_lb' (by positivity)
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))
    have hsum_Ioc : (M : ℝ) ^ r / 2 ^ r ≤ ∑ i ∈ Finset.Ioc (M / 2) M, (i : ℝ) ^ k := by
      have hpt : ∀ i ∈ Finset.Ioc (M / 2) M, ((M : ℝ) / 2) ^ k ≤ (i : ℝ) ^ k := fun i hi ↦ by
        have : M < 2 * i := by have := (Finset.mem_Ioc.mp hi).1; omega
        have : (M : ℝ) / 2 ≤ (i : ℝ) := by
          have : (M : ℝ) < 2 * (i : ℝ) := by exact_mod_cast this
          linarith
        exact pow_le_pow_left₀ (by positivity) this k
      have hcard : (M : ℝ) / 2 ≤ (#(Finset.Ioc (M / 2) M) : ℝ) := by
        rw [Nat.card_Ioc]
        have : M ≤ 2 * (M - M / 2) := by omega
        have : (M : ℝ) ≤ 2 * ((M - M / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      calc (M : ℝ) ^ r / 2 ^ r = ((M : ℝ) / 2) * ((M : ℝ) / 2) ^ k := by
            rw [← div_pow, show r = k + 1 by dsimp only [k]; omega, pow_succ']
        _ ≤ (#(Finset.Ioc (M / 2) M) : ℝ) * ((M : ℝ) / 2) ^ k := by gcongr
        _ = ∑ _i ∈ Finset.Ioc (M / 2) M, ((M : ℝ) / 2) ^ k := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.Ioc (M / 2) M, (i : ℝ) ^ k := sum_le_sum hpt
    have hsub_fin : Finset.Ioc (M / 2) M ⊆ range (M + 1) := fun i hi ↦
      mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hi).2)
    have h4pow : ((2 : ℝ) * u) ^ r * 2 ^ r = 4 ^ r * u ^ r := by
      rw [mul_pow, mul_right_comm, ← mul_pow]; norm_num
    calc c₁ / u ≤ (C_r / 4 ^ r) / u := by gcongr; exact min_le_right _ _
      _ = C_r * (p : ℝ) * ((1 / (2 * u)) ^ r / 2 ^ r) := by
          have hur : u ^ r = (p : ℝ) * u := by
            rw [show r = k + 1 by dsimp only [k]; omega, pow_succ, huk]
          rw [div_pow, one_pow]
          field_simp [hp.ne', hu_pos.ne']
          rw [mul_comm u 2, h4pow, hur]
          ring
      _ ≤ C_r * (p : ℝ) * ((M : ℝ) ^ r / 2 ^ r) := by gcongr
      _ ≤ C_r * (p : ℝ) * ∑ i ∈ Finset.Ioc (M / 2) M, (i : ℝ) ^ k := by gcongr
      _ = ∑ i ∈ Finset.Ioc (M / 2) M, C_r * (p : ℝ) * (i : ℝ) ^ k := by rw [mul_sum]
      _ ≤ ∑ i ∈ Finset.Ioc (M / 2) M, f i := sum_le_sum hterm_ge
      _ ≤ ∑ i ∈ range (M + 1), f i := sum_le_sum_of_subset_of_nonneg hsub_fin fun i _ _ ↦ hf_nn i
      _ ≤ expectedGreedyStep r p := by
          rw [expectedGreedyStep_eq_tsum (by omega) p]
          exact hsum.sum_le_tsum (range (M + 1)) (fun i _ ↦ hf_nn i)

/-- **Lemma 2.1 (iii), explicit uniform bounds** (`\label{prop:geometric:iii}`, `L326–329`):
for `2 ≤ r`, there exist `0 < c₁, c₂` (depending only on `r`) such that for all `p : unitInterval`
with `0 < (p : ℝ)`, `c₁ / p^(1/(r-1)) ≤ 𝔼[X] ≤ c₂ / p^(1/(r-1))`. -/
theorem exists_const_le_expectedGreedyStep_le {r : ℕ} (hr : 2 ≤ r) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ p : I, 0 < (p : ℝ) →
      c₁ / (p : ℝ) ^ (1 / ((r : ℝ) - 1)) ≤ expectedGreedyStep r p ∧
        expectedGreedyStep r p ≤ c₂ / (p : ℝ) ^ (1 / ((r : ℝ) - 1)) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun p hp ↦ ?_⟩
    have hexp : (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
    rw [hexp, Real.rpow_one, expectedGreedyStep_two hp]
    exact ⟨le_rfl, le_rfl⟩
  · rcases le_expectedGreedyStep_of_three_le hr3 with ⟨c₁, hc₁, hlb⟩
    rcases expectedGreedyStep_le_of_three_le hr3 with ⟨c₂, hc₂, hub⟩
    exact ⟨c₁, c₂, hc₁, hc₂, fun p hp ↦ ⟨hlb p hp, hub p hp⟩⟩

/-- **Lemma 2.1 (iii), `Asymptotics.IsTheta` form** (`\label{prop:geometric:iii}`, `L326–329`):
along any filter `l` where `0 < (p n : ℝ)` eventually (in particular when `(p n : ℝ) → 0`),
`𝔼[X] =Θ[l] (1 / p^(1/(r-1)))`. -/
theorem isTheta_expectedGreedyStep {r : ℕ} (hr : 2 ≤ r) {ι : Type*} {l : Filter ι}
    {p : ι → I} (hp_pos : ∀ᶠ n in l, 0 < (p n : ℝ)) :
    (fun n ↦ expectedGreedyStep r (p n)) =Θ[l]
      (fun n ↦ 1 / (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) := by
  rcases exists_const_le_expectedGreedyStep_le hr with ⟨c₁, c₂, hc₁, hc₂, hbd⟩
  have h1 : (fun n ↦ expectedGreedyStep r (p n)) =O[l]
      (fun n ↦ 1 / (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨c₂, ?_⟩
    filter_upwards [hp_pos] with n hn
    have hnn_lhs : 0 ≤ expectedGreedyStep r (p n) := expectedGreedyStep_nonneg r (p n)
    have hnn_rhs : 0 ≤ 1 / (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) := by positivity
    rw [Real.norm_of_nonneg hnn_lhs, Real.norm_of_nonneg hnn_rhs]
    simpa [div_eq_mul_inv] using (hbd (p n) hn).2
  have h2 : (fun n ↦ 1 / (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) =O[l]
      (fun n ↦ expectedGreedyStep r (p n)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨c₁⁻¹, ?_⟩
    filter_upwards [hp_pos] with n hn
    have hnn_lhs : 0 ≤ 1 / (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) := by positivity
    have hnn_rhs : 0 ≤ expectedGreedyStep r (p n) := expectedGreedyStep_nonneg r (p n)
    rw [Real.norm_of_nonneg hnn_lhs, Real.norm_of_nonneg hnn_rhs]
    calc 1 / (p n : ℝ) ^ (1 / ((r : ℝ) - 1))
        = c₁⁻¹ * (c₁ / (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) := by field_simp [hc₁.ne']
      _ ≤ c₁⁻¹ * expectedGreedyStep r (p n) :=
          mul_le_mul_of_nonneg_left (hbd (p n) hn).1 (inv_nonneg.mpr hc₁.le)
  exact ⟨h1, h2⟩

end GreedyStep

end Papers.arxiv_2504_12196
