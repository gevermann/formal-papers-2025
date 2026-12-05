module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Fogel, Meir Feder, "Leave-One-Out
   Learning with Log-Loss", arXiv:2511.12718 (v1), https://arxiv.org/abs/2511.12718v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2511_12718.Defs
import PaperLib.Combinatorics.SetFamily.Trace
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Deterministic Lower Bounds and Multi-Class One-Inclusion Hypergraphs

Formalizes the `$d$-unique-values` hypothesis class, its exact VC-dimension, one-inclusion graph
structure, minimax leave-one-out regret lower bound, and the multi-class one-inclusion hypergraph
average-degree upper bound under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2511.12718v1`:
- `sections/realizable_hypothesis_classes.tex` (Figure 2, Theorem 7),
- `sections/multiclasss.tex` (Theorem 8 `\label{theorem_multiclass}`), and
- `appendix_sections/deterministic_hypothesis_class.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_12718

open Asymptotics Convexity Finset Filter ProbabilityTheory Real Set
open scoped BigOperators Hypergraph Topology

/-! ### 1. General Deterministic Hypothesis Class Regret Helpers -/

private lemma prod_eq_one_iff_forall_eq_one {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) : ∏ i : ι, f i = 1 ↔ ∀ i : ι, f i = 1 := by
  classical
  refine ⟨fun hprod i ↦ ?_, fun hall ↦ by simp [hall]⟩
  by_contra hne; have hlt : f i < 1 := lt_of_le_of_ne (h1 i) hne
  have hrest : ∏ j ∈ Finset.univ.erase i, f j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ h0 j) (fun j _ ↦ h1 j)
  have hmul : f i * ∏ j ∈ Finset.univ.erase i, f j < 1 := by
    by_cases hfi : f i = 0
    · simp [hfi]
    · have : 0 < f i := lt_of_le_of_ne (h0 i) (Ne.symm hfi); nlinarith
  rw [Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)] at hmul; linarith
private lemma det_isRealizable_iff_forall_weights_eq_one {N : ℕ} {X Y : Type*}
    {Θ : Set (CondHypothesis X Y)} {x : Fin N → X} {y : Fin N → Y} :
    IsRealizable Θ x y ↔ ∃ θ ∈ Θ, ∀ t : Fin N, (θ (x t)).weights (y t) = 1 := by
  rw [isRealizable_iff]; exact exists_congr fun θ ↦ and_congr_right fun _ ↦
    prod_eq_one_iff_forall_eq_one (fun t ↦ (θ (x t)).weights_nonneg (y t))
      (fun t ↦ stdSimplex_weights_le_one (θ (x t)) (y t))
private lemma stdSimplex_eq_of_weights_eq_one {Y : Type*} {p : StdSimplex ℝ Y} {y₁ y₂ : Y}
    (h1 : p.weights y₁ = 1) (h2 : p.weights y₂ = 1) : y₁ = y₂ := by
  classical
  by_contra hne
  have hpair : ({y₁, y₂} : Finset Y) ⊆ p.weights.support := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz' <;>
      [skip; rw [Finset.mem_singleton.mp hz']] <;> exact Finsupp.mem_support_iff.mpr (by linarith)
  have hle : ∑ z ∈ ({y₁, y₂} : Finset Y), p.weights z ≤ p.weights.sum (fun _ w ↦ w) := by
    rw [Finsupp.sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpair fun z _ _ ↦ p.weights_nonneg z
  rw [Finset.sum_pair hne, h1, h2, p.total] at hle; linarith
private lemma det_exists_unique_outcome {X Y : Type*} [Finite Y] {θ : CondHypothesis X Y}
    (hθ : IsDeterministicHyp θ) (x₀ : X) : ∃ y : Y, (θ x₀).weights y = 1 := by
  let _ := Fintype.ofFinite Y; by_contra hall; push Not at hall
  have hzero : ∀ y : Y, (θ x₀).weights y = 0 := fun y ↦
    (isDeterministicHyp_iff.mp hθ x₀ y).resolve_right (hall y)
  have htot := (θ x₀).total; rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot
  simp [hzero] at htot
private lemma det_realizable_nonempty {N : ℕ} {X Y : Type*} [Finite Y]
    {Θ : Set (CondHypothesis X Y)} (hdet : IsDeterministicClass Θ) (hΘ : Θ.Nonempty)
    (x : Fin N → X) : {y : Fin N → Y | IsRealizable Θ x y}.Nonempty := by
  obtain ⟨θ, hθ⟩ := hΘ; have hθd := isDeterministicClass_iff.mp hdet θ hθ
  exact ⟨fun t ↦ (det_exists_unique_outcome hθd (x t)).choose,
    det_isRealizable_iff_forall_weights_eq_one.mpr
      ⟨θ, hθ, fun t ↦ (det_exists_unique_outcome hθd (x t)).choose_spec⟩⟩
private lemma det_looRegret_eq_bot_of_not_realizable {N : ℕ} {X Y : Type*} (hN : 1 ≤ N)
    {Θ : Set (CondHypothesis X Y)} (hdet : IsDeterministicClass Θ) {x : Fin N → X} {y : Fin N → Y}
    (hy : ¬ IsRealizable Θ x y) (q : LooLearner N X Y) : looRegret x y Θ q = ⊥ := by
  rw [looRegret_def, sSup_eq_bot]; rintro _ ⟨θ, hθ, rfl⟩
  refine hypLooRegret_eq_bot_of_zero (by omega) x y θ q ?_; by_contra hno; push Not at hno
  exact hy (det_isRealizable_iff_forall_weights_eq_one.mpr ⟨θ, hθ, fun t ↦
    (isDeterministicHyp_iff.mp (isDeterministicClass_iff.mp hdet θ hθ) (x t) (y t)).resolve_left
      (hno t)⟩)
private lemma det_looRegret_eq_of_realizable {N : ℕ} {X Y : Type*} (hN : 1 ≤ N)
    {Θ : Set (CondHypothesis X Y)} (hdet : IsDeterministicClass Θ) {x : Fin N → X} {y : Fin N → Y}
    (hy : IsRealizable Θ x y) (q : LooLearner N X Y)
    (hq : ∀ t : Fin N, 0 < (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) :
    looRegret x y Θ q = ((((N : ℝ)⁻¹ * ∑ t : Fin N,
      -Real.log ((q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) : ℝ) : EReal)) := by
  have hN0 : N ≠ 0 := by omega
  obtain ⟨θ₀, hθ₀, h1⟩ := det_isRealizable_iff_forall_weights_eq_one.mp hy
  have hval : ∀ θ ∈ Θ, (∀ t : Fin N, (θ (x t)).weights (y t) = 1) → hypLooRegret x y θ q =
      ((((N : ℝ)⁻¹ * ∑ t : Fin N,
        -Real.log ((q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) : ℝ) : EReal)) := by
    intro θ _ hall
    rw [hypLooRegret_eq_coe_of_pos hN0 x y θ q (fun t ↦ by rw [hall t]; norm_num) hq,
      ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by rw [hall t, one_div, Real.log_inv])
  rw [looRegret_def]; refine le_antisymm (sSup_le_iff.mpr ?_) (le_sSup ⟨θ₀, hθ₀, hval θ₀ hθ₀ h1⟩)
  rintro _ ⟨θ, hθ, rfl⟩; dsimp only
  by_cases h0 : ∃ t : Fin N, (θ (x t)).weights (y t) = 0
  · rw [hypLooRegret_eq_bot_of_zero hN0 x y θ q h0]; exact bot_le
  · push Not at h0; exact (hval θ hθ fun t ↦ (isDeterministicHyp_iff.mp
      (isDeterministicClass_iff.mp hdet θ hθ) (x t) (y t)).resolve_left (h0 t)).le
private lemma det_looRegret_nonneg_of_realizable {N : ℕ} {X Y : Type*} (hN : 1 ≤ N)
    {Θ : Set (CondHypothesis X Y)} {x : Fin N → X} {y : Fin N → Y}
    (hy : IsRealizable Θ x y) (q : LooLearner N X Y) : (0 : EReal) ≤ looRegret x y Θ q := by
  have hN0 : N ≠ 0 := by omega
  obtain ⟨θ₀, hθ₀, h1⟩ := det_isRealizable_iff_forall_weights_eq_one.mp hy
  have hpos : ∀ t : Fin N, 0 < (θ₀ (x t)).weights (y t) := fun t ↦ by rw [h1 t]; norm_num
  rw [looRegret_def]; refine le_trans ?_ (le_sSup ⟨θ₀, hθ₀, rfl⟩); dsimp only
  by_cases hq0 : ∃ t : Fin N, (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) = 0
  · rw [hypLooRegret_eq_top_of_q_zero hN0 x y θ₀ q hpos hq0]; exact le_top
  · push Not at hq0
    have hqp : ∀ t : Fin N, 0 < (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) :=
      fun t ↦ lt_of_le_of_ne ((q _ _).weights_nonneg _) (hq0 t).symm
    rw [hypLooRegret_eq_coe_of_pos hN0 x y θ₀ q hpos hqp]; norm_cast
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ by
      rw [h1 t]; exact Real.log_nonneg ((one_le_div (hqp t)).mpr (stdSimplex_weights_le_one _ _)))
private lemma det_minimaxLooRegret_coe_toReal {N : ℕ} {X Y : Type*} [Finite Y] (hN : 1 ≤ N)
    {Θ : Set (CondHypothesis X Y)} (hdet : IsDeterministicClass Θ) (hΘ : Θ.Nonempty)
    (x : Fin N → X) : (minimaxLooRegretReal x Θ : EReal) = minimaxLooRegret x Θ ∧
      0 ≤ minimaxLooRegretReal x Θ := by
  let _ := Fintype.ofFinite Y; obtain ⟨y₀, hy₀⟩ := det_realizable_nonempty hdet hΘ x
  have _ : Nonempty Y := ⟨y₀ ⟨0, by omega⟩⟩
  have hle := minimaxLooRegret_le_log_card hN x Θ
  have hge : (0 : EReal) ≤ minimaxLooRegret x Θ := by
    rw [minimaxLooRegret_def, le_iInf_iff]; intro q; rw [worstCaseLooRegret_def]
    exact le_iSup_of_le y₀ (det_looRegret_nonneg_of_realizable hN hy₀ q)
  have hcoe : (minimaxLooRegretReal x Θ : EReal) = minimaxLooRegret x Θ :=
    minimaxLooRegretReal_def x Θ ▸ EReal.coe_toReal
      (lt_of_le_of_lt hle (EReal.coe_lt_top _)).ne (lt_of_lt_of_le EReal.bot_lt_zero hge).ne'
  exact ⟨hcoe, EReal.coe_nonneg.mp (hcoe.symm ▸ hge)⟩

/-! ### 2. The `$d$-Unique-Values` Class, VC-Dimension, and One-Inclusion Graph Structure -/

private def unitIntervalSeq (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 2), by positivity, by rw [div_le_one (by positivity)]; linarith⟩
private lemma unitIntervalSeq_injective : Function.Injective unitIntervalSeq := fun m n hmn ↦ by
  have hval : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := congrArg Subtype.val hmn
  field_simp [show ((m : ℝ) + 2) ≠ 0 by positivity, show ((n : ℝ) + 2) ≠ 0 by positivity] at hval
  exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
private def canonicalUnitFeatures (N : ℕ) : Fin N → Set.Icc (0 : ℝ) 1 :=
  fun t ↦ unitIntervalSeq t.1
private lemma canonicalUnitFeatures_injective (N : ℕ) :
    Function.Injective (canonicalUnitFeatures N) :=
  fun _ _ h ↦ Fin.ext (unitIntervalSeq_injective h)
private lemma exists_notMem_finset_unitInterval (A : Finset (Set.Icc (0 : ℝ) 1)) :
    ∃ z₀ : Set.Icc (0 : ℝ) 1, z₀ ∉ A := by
  let B := (Finset.range (#A + 1)).map ⟨unitIntervalSeq, unitIntervalSeq_injective⟩
  obtain ⟨z₀, _, hz₀⟩ := Finset.not_subset.mp fun hsub ↦ by
    have h : #B ≤ #A := Finset.card_le_card hsub; simp [B] at h
  exact ⟨z₀, hz₀⟩
private lemma dUniqueValuesClass_nonempty (d : ℕ) : (dUniqueValuesClass d).Nonempty := by
  classical
  exact ⟨deterministicHypOfFn (fun z ↦ decide (∃ i : Fin d, z = unitIntervalSeq 0)),
    mem_dUniqueValuesClass_iff.mpr ⟨fun _ ↦ unitIntervalSeq 0, rfl⟩⟩

/-- Every `$d$-unique-values` hypothesis class on $[0, 1]$ is deterministic. -/
theorem isDeterministicClass_dUniqueValuesClass (d : ℕ) :
    IsDeterministicClass (dUniqueValuesClass d) := by
  rw [isDeterministicClass_iff]; intro h hh
  obtain ⟨θ, rfl⟩ := mem_dUniqueValuesClass_iff.mp hh
  exact isDeterministicHyp_deterministicHypOfFn _

private lemma positiveRegion_dUniqueValues_eq_range {d : ℕ} (θ : Fin d → Set.Icc (0 : ℝ) 1) :
    positiveRegion (by classical exact deterministicHypOfFn (fun x ↦ decide (∃ i, x = θ i))) =
      Set.range θ := by
  classical
  ext x; rw [mem_positiveRegion_iff, deterministicHypOfFn_weights_apply]
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not, true_eq_decide_iff,
    Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- For $d = 0$, the positive-label family of `dUniqueValuesClass 0` consists solely of `{∅}`. -/
theorem positiveFamily_dUniqueValuesClass_zero : positiveFamily (dUniqueValuesClass 0) = {∅} := by
  ext S; rw [mem_positiveFamily_iff, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨h, hh, rfl⟩; obtain ⟨θ, rfl⟩ := mem_dUniqueValuesClass_iff.mp hh
    rw [positiveRegion_dUniqueValues_eq_range]; exact Set.range_eq_empty θ
  · rintro rfl; refine ⟨by classical exact deterministicHypOfFn (fun x ↦
        decide (∃ i : Fin 0, x = Fin.elim0 i)),
      mem_dUniqueValuesClass_iff.mpr ⟨Fin.elim0, rfl⟩,
      by rw [positiveRegion_dUniqueValues_eq_range]; exact Set.range_eq_empty _⟩

/-- For $d \ge 1$, the positive-label family of `dUniqueValuesClass d` consists of all nonempty
finite subsets of $[0, 1]$ of cardinality at most $d$. -/
theorem positiveFamily_dUniqueValuesClass_of_pos {d : ℕ} (hd : 1 ≤ d) :
    positiveFamily (dUniqueValuesClass d) =
      {S : Set (Set.Icc (0 : ℝ) 1) | S.Nonempty ∧ S.Finite ∧ S.ncard ≤ d} := by
  classical
  ext S; rw [mem_positiveFamily_iff]
  change (∃ θ ∈ dUniqueValuesClass d, positiveRegion θ = S) ↔ S.Nonempty ∧ S.Finite ∧ S.ncard ≤ d
  constructor
  · rintro ⟨h, hh, rfl⟩; obtain ⟨θ, rfl⟩ := mem_dUniqueValuesClass_iff.mp hh
    rw [positiveRegion_dUniqueValues_eq_range]
    refine ⟨⟨θ ⟨0, hd⟩, ⟨⟨0, hd⟩, rfl⟩⟩, Set.finite_range θ, ?_⟩
    rw [← show (Finset.univ.image θ : Set (Set.Icc (0 : ℝ) 1)) = Set.range θ by simp,
      Set.ncard_coe_finset]
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin d))) (f := θ)
  · rintro ⟨⟨z₀, hz₀⟩, hfin, hcard⟩; let F := hfin.toFinset
    have hFcard : #F ≤ d := by rw [← Set.ncard_eq_toFinset_card S hfin]; exact hcard
    let θ : Fin d → Set.Icc (0 : ℝ) 1 := fun i ↦
      if hi : i.1 < #F then (F.equivFin.symm ⟨i.1, hi⟩).1 else z₀
    refine ⟨deterministicHypOfFn (fun x ↦ decide (∃ i : Fin d, x = θ i)),
      mem_dUniqueValuesClass_iff.mpr ⟨θ, rfl⟩, ?_⟩
    rw [positiveRegion_dUniqueValues_eq_range]; ext x; simp only [Set.mem_range, θ]
    refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; split_ifs with hlt <;> [exact
        (Set.Finite.mem_toFinset hfin).mp (F.equivFin.symm ⟨i.1, hlt⟩).2; exact hz₀],
      fun hx ↦ let hxF := (Set.Finite.mem_toFinset hfin).mpr hx; let j := F.equivFin ⟨x, hxF⟩
        ⟨⟨j.1, lt_of_lt_of_le j.2 hFcard⟩, by
          split_ifs with hlt <;> [exact congrArg Subtype.val
            (F.equivFin.symm_apply_apply ⟨x, hxF⟩); exact (hlt j.2).elim]⟩⟩

/-- On any injective feature sequence $x : \mathrm{Fin}\,N \to [0, 1]$, a binary labeling $y$ is
realizable by `dUniqueValuesClass d` if and only if at most $d$ coordinates take value `true`. -/
theorem isRealizable_dUniqueValuesClass_iff {d N : ℕ} {x : Fin N → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective x) {y : Fin N → Bool} :
    IsRealizable (dUniqueValuesClass d) x y ↔ #{t : Fin N | y t = true} ≤ d := by
  classical
  rw [det_isRealizable_iff_forall_weights_eq_one]; constructor
  · rintro ⟨h, hh, hall⟩; obtain ⟨θ, rfl⟩ := mem_dUniqueValuesClass_iff.mp hh
    let T : Finset (Fin N) := {t : Fin N | y t = true}
    have hex : ∀ t : T, ∃ i : Fin d, x t.1 = θ i := fun ⟨t, ht⟩ ↦ by
      have hw := hall t
      rw [(Finset.mem_filter.mp ht).2, deterministicHypOfFn_weights_apply] at hw
      simpa [ite_eq_left_iff] using hw
    have hf : Function.Injective (fun t : T ↦ (hex t).choose) := fun t₁ t₂ hft ↦ Subtype.ext <|
      hx <| ((hex t₁).choose_spec.trans (congrArg θ hft)).trans (hex t₂).choose_spec.symm
    have hle := Fintype.card_le_of_injective _ hf; rwa [Fintype.card_fin, Fintype.card_coe] at hle
  · intro hT; let T : Finset (Fin N) := {t : Fin N | y t = true}
    obtain ⟨z₀, hz₀⟩ := exists_notMem_finset_unitInterval (Finset.univ.image x)
    have hxz₀ : ∀ t : Fin N, x t ≠ z₀ := fun t heq ↦
      hz₀ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, heq⟩)
    let θ : Fin d → Set.Icc (0 : ℝ) 1 := fun i ↦
      if hi : i.1 < #T then x (T.equivFin.symm ⟨i.1, hi⟩).1 else z₀
    refine ⟨deterministicHypOfFn (fun z ↦ decide (∃ i : Fin d, z = θ i)),
      mem_dUniqueValuesClass_iff.mpr ⟨θ, rfl⟩, fun t ↦ ?_⟩
    have hequiv : (∃ i : Fin d, x t = θ i) ↔ y t = true := by
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hyt ↦ ?_⟩
      · dsimp only [θ] at hi; split_ifs at hi with hlt
        · have hmem := (T.equivFin.symm ⟨i.1, hlt⟩).2
          rw [← hx hi] at hmem; exact (Finset.mem_filter.mp hmem).2
        · exact (hxz₀ t hi).elim
      · have htT : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hyt⟩
        let j := T.equivFin ⟨t, htT⟩; refine ⟨⟨j.1, lt_of_lt_of_le j.2 hT⟩, ?_⟩
        dsimp only [θ]; split_ifs with hlt
        · exact congrArg (fun u ↦ x u.1) (T.equivFin.symm_apply_apply ⟨t, htT⟩).symm
        · exact (hlt j.2).elim
    have hdec : decide (∃ i : Fin d, x t = θ i) = y t := by
      cases hyt : y t
      · exact decide_eq_false_iff_not.mpr fun hex ↦ Bool.false_ne_true (hyt ▸ hequiv.mp hex)
      · exact decide_eq_true_eq.mpr (hequiv.mpr hyt)
    rw [deterministicHypOfFn_weights_apply, hdec]; simp

/-- `dUniqueValuesClass d` has Vapnik–Chervonenkis dimension at most $d$. -/
theorem hasBinaryVCDimLe_dUniqueValuesClass (d : ℕ) :
    HasBinaryVCDimLe (dUniqueValuesClass d) d := by
  classical
  rw [hasBinaryVCDimLe_iff, ProbabilityTheory.hasVCDimLe_iff]; intro S hScard hshat
  obtain ⟨C, hC, hSC⟩ := ProbabilityTheory.shattersSet_iff.mp hshat
    (Set.Subset.rfl : (S : Set (Set.Icc (0 : ℝ) 1)) ⊆ S)
  obtain ⟨h, hh, rfl⟩ := mem_positiveFamily_iff.mp hC
  obtain ⟨θ, rfl⟩ := mem_dUniqueValuesClass_iff.mp hh
  rw [positiveRegion_dUniqueValues_eq_range] at hSC
  have hsub : S ⊆ Finset.univ.image θ := fun z hz ↦ by
    rcases (hSC.symm ▸ Finset.mem_coe.mpr hz).2 with ⟨i, rfl⟩
    exact Finset.mem_image_of_mem θ (Finset.mem_univ i)
  have h2 : #(Finset.univ.image θ) ≤ d := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin d))) (f := θ)
  have hS_le : #S ≤ d := (Finset.card_le_card hsub).trans h2; omega

/-- `dUniqueValuesClass d` has exact Vapnik–Chervonenkis dimension $d$. -/
theorem hasExactBinaryVCDim_dUniqueValuesClass (d : ℕ) :
    HasExactBinaryVCDim (dUniqueValuesClass d) d := by
  rw [hasExactBinaryVCDim_iff]; refine ⟨hasBinaryVCDimLe_dUniqueValuesClass d, ?_⟩
  let S : Finset (Set.Icc (0 : ℝ) 1) :=
    (Finset.range d).map ⟨unitIntervalSeq, unitIntervalSeq_injective⟩
  have hScard : #S = d := by simp [S]
  refine ⟨S, hScard, ProbabilityTheory.shattersSet_iff.mpr fun T hTS ↦ ?_⟩
  by_cases hd : d = 0
  · subst hd; have hS0 : (S : Set (Set.Icc (0 : ℝ) 1)) = ∅ := by ext z; simp [S]
    rw [positiveFamily_dUniqueValuesClass_zero]
    exact ⟨∅, Set.mem_singleton ∅, by simp [hS0, Set.eq_empty_of_subset hTS hS0]⟩
  · classical
    obtain ⟨z₀, hz₀⟩ := exists_notMem_finset_unitInterval S
    have hTle : T.ncard ≤ d :=
      (Set.ncard_le_ncard hTS S.finite_toSet).trans (by simp [Set.ncard_coe_finset, hScard])
    refine ⟨if T.Nonempty then T else {z₀}, ?_, ?_⟩
    · rw [positiveFamily_dUniqueValuesClass_of_pos (Nat.pos_of_ne_zero hd)]
      by_cases hTne : T.Nonempty <;> simp [hTne, S.finite_toSet.subset hTS, hTle,
        show 1 ≤ d by omega]
    · by_cases hTne : T.Nonempty
      · simp [hTne, Set.inter_eq_self_of_subset_right hTS]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hTne h).elim, Set.not_nonempty_iff_eq_empty.mp hTne]
        ext z; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]; rintro hzS rfl; exact hz₀ hzS

/-- On any injective feature tuple $x : \mathrm{Fin}\,N \to [0, 1]$, the number of realizable
sequences of `dUniqueValuesClass d` equals $\sum_{k=0}^d \binom{N}{k}$. -/
theorem card_realizableSeq_dUniqueValuesClass (d : ℕ) {N : ℕ} {x : Fin N → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective x) [Fintype (RealizableSeq (dUniqueValuesClass d) x)] :
    Fintype.card (RealizableSeq (dUniqueValuesClass d) x) =
      ∑ k ∈ Finset.range (d + 1), N.choose k := by
  classical
  let e : RealizableSeq (dUniqueValuesClass d) x ≃
      {S : Finset (Fin N) // S ∈ Finset.powersetCardLe d (Finset.univ : Finset (Fin N))} :=
    { toFun := fun u ↦ ⟨Finset.univ.filter (fun t : Fin N ↦ u.1 t = true),
        Finset.mem_powersetCardLe.mpr ⟨Finset.subset_univ _,
          (isRealizable_dUniqueValuesClass_iff hx).mp u.2⟩⟩
      invFun := fun S ↦ ⟨fun t ↦ decide (t ∈ S.1), (isRealizable_dUniqueValuesClass_iff hx).mpr
        (by rw [show (Finset.univ.filter fun t : Fin N ↦ decide (t ∈ S.1) = true) = S.1 by
              ext t; simp]; exact (Finset.mem_powersetCardLe.mp S.2).2)⟩
      left_inv := fun u ↦ Subtype.ext (funext fun t ↦ by dsimp only; cases h : u.1 t <;> simp [h])
      right_inv := fun S ↦ Subtype.ext (by ext t; simp) }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCardLe]; simp

/-- For $d = 2$ and $N = 5$ on any injective feature tuple $x : \mathrm{Fin}\,5 \to [0, 1]$, the
one-inclusion graph of `dUniqueValuesClass 2` has $16$ vertices. -/
theorem card_realizableSeq_dUniqueValuesClass_two_five {x : Fin 5 → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective x) [Fintype (RealizableSeq (dUniqueValuesClass 2) x)] :
     Fintype.card (RealizableSeq (dUniqueValuesClass 2) x) = 16 := by
  rw [card_realizableSeq_dUniqueValuesClass 2 hx]; decide

private lemma hammingDist_bool_eq_one_iff {N : ℕ} {u v : Fin N → Bool} :
    hammingDist u v = 1 ↔ ∃ t : Fin N, v = Function.update u t (!u t) := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (h : #{t : Fin N | u t ≠ v t} = 1)
    refine ⟨t, funext fun s ↦ ?_⟩; by_cases hst : s = t
    · subst hst; have hne : u s ≠ v s := (Finset.mem_filter.mp
        (by simp [ht] : s ∈ ({s : Fin N | u s ≠ v s} : Finset (Fin N)))).2
      rw [Function.update_self]; cases hu : u s <;> cases hv : v s <;> simp_all
    · rw [Function.update_of_ne hst]; by_contra hne
      have hmem : s ∈ ({r : Fin N | u r ≠ v r} : Finset (Fin N)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, Ne.symm hne⟩
      rw [ht, Finset.mem_singleton] at hmem; exact hst hmem
  · subst ht; have heq : ({s : Fin N | u s ≠ Function.update u t (!u t) s} : Finset (Fin N)) =
      {t} := by ext s; by_cases hst : s = t <;> simp [hst]
    simpa [hammingDist] using congrArg Finset.card heq

/-- For $d \ge 1$ on any injective feature tuple $x : \mathrm{Fin}\,N \to [0, 1]$, the all-`false`
realizable sequence has degree $N$ in the one-inclusion graph of `dUniqueValuesClass d`. -/
theorem degree_allFalse_dUniqueValuesClass {d N : ℕ} (hd : 1 ≤ d)
    {x : Fin N → Set.Icc (0 : ℝ) 1} (hx : Function.Injective x)
    [Fintype (RealizableSeq (dUniqueValuesClass d) x)]
    [DecidableRel (oneInclusionGraph (dUniqueValuesClass d) x).Adj] :
    (oneInclusionGraph (dUniqueValuesClass d) x).degree
      ⟨fun _ ↦ false, (isRealizable_dUniqueValuesClass_iff hx).mpr (by simp)⟩ = N := by
  classical
  let u₀ : RealizableSeq (dUniqueValuesClass d) x :=
    ⟨fun _ ↦ false, (isRealizable_dUniqueValuesClass_iff hx).mpr (by simp)⟩
  let f : Fin N ↪ RealizableSeq (dUniqueValuesClass d) x :=
    ⟨fun t ↦ ⟨Function.update (fun _ ↦ false) t true,
      (isRealizable_dUniqueValuesClass_iff hx).mpr (by
        rw [show ({s : Fin N | Function.update (fun _ : Fin N ↦ false) t true s = true} :
          Finset (Fin N)) = {t} by ext s; by_cases hst : s = t <;> simp [hst],
          Finset.card_singleton]; exact hd)⟩,
    fun t₁ t₂ h ↦ by
      have hval := congrArg (fun v ↦ v.1 t₁) h; dsimp only at hval
      rw [Function.update_self] at hval; by_contra hne
      rw [Function.update_of_ne hne] at hval; exact Bool.false_ne_true hval.symm⟩
  have hset :
      (oneInclusionGraph (dUniqueValuesClass d) x).neighborFinset u₀ = Finset.univ.map f := by
    ext v; rw [SimpleGraph.mem_neighborFinset, oneInclusionGraph_adj, hammingDist_bool_eq_one_iff,
      Finset.mem_map]
    exact ⟨fun ⟨t, hv⟩ ↦ ⟨t, Finset.mem_univ t, Subtype.ext (by
        change Function.update (fun _ ↦ false) t true = v.1; simpa [u₀] using hv.symm)⟩,
      fun ⟨t, _, hv⟩ ↦ ⟨t, by
        subst hv; change Function.update (fun _ ↦ false) t true = _; simp [u₀]⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_map, Finset.card_fin]

/-- For $d = 2$ and $N = 5$, the all-`false` node has degree $5$ in the one-inclusion graph of
`dUniqueValuesClass 2`. -/
theorem degree_allFalse_dUniqueValuesClass_two_five {x : Fin 5 → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective x) [Fintype (RealizableSeq (dUniqueValuesClass 2) x)]
    [DecidableRel (oneInclusionGraph (dUniqueValuesClass 2) x).Adj] :
    (oneInclusionGraph (dUniqueValuesClass 2) x).degree
      ⟨fun _ ↦ false, (isRealizable_dUniqueValuesClass_iff hx).mpr (by simp)⟩ = 5 :=
  degree_allFalse_dUniqueValuesClass (d := 2) (by decide) hx

/-- Every weight-$d$ realizable sequence has degree $d$ in the one-inclusion graph of
`dUniqueValuesClass d` on any injective feature tuple $x : \mathrm{Fin}\,N \to [0, 1]$. -/
theorem degree_weight_eq_dUniqueValuesClass {d N : ℕ} {x : Fin N → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective x) (u : RealizableSeq (dUniqueValuesClass d) x)
    (hw : #{t : Fin N | u.1 t = true} = d) [Fintype (RealizableSeq (dUniqueValuesClass d) x)]
    [DecidableRel (oneInclusionGraph (dUniqueValuesClass d) x).Adj] :
    (oneInclusionGraph (dUniqueValuesClass d) x).degree u = d := by
  classical
  let T : Finset (Fin N) := {t : Fin N | u.1 t = true}; have hTcard : #T = d := hw
  let f : {t : Fin N // t ∈ T} ↪ RealizableSeq (dUniqueValuesClass d) x :=
    ⟨fun t ↦ ⟨Function.update u.1 t.1 false,
      (isRealizable_dUniqueValuesClass_iff hx).mpr (by
        rw [show ({s : Fin N | Function.update u.1 t.1 false s = true} : Finset (Fin N)) =
          T.erase t.1 by ext s; by_cases hst : s = t.1 <;> simp [T, hst],
          Finset.card_erase_of_mem t.2, hTcard]; omega)⟩,
    fun t₁ t₂ h ↦ by
      have hval := congrArg (fun v ↦ v.1 t₁.1) h; dsimp only at hval
      rw [Function.update_self] at hval; by_contra hne
      rw [Function.update_of_ne (fun heq ↦ hne (Subtype.ext heq)),
        (Finset.mem_filter.mp t₁.2).2] at hval; exact Bool.false_ne_true hval⟩
  have hset :
      (oneInclusionGraph (dUniqueValuesClass d) x).neighborFinset u = Finset.univ.map f := by
    ext v; rw [SimpleGraph.mem_neighborFinset, oneInclusionGraph_adj, hammingDist_bool_eq_one_iff,
      Finset.mem_map]; refine ⟨?_, ?_⟩
    · rintro ⟨t, hv⟩; by_cases hut : u.1 t = true
      · exact ⟨⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hut⟩⟩, Finset.mem_univ _,
          Subtype.ext (by change Function.update u.1 t false = v.1; simpa [hut] using hv.symm)⟩
      · exfalso; have huf : u.1 t = false := Bool.eq_false_iff.mpr hut
        have hvcard := (isRealizable_dUniqueValuesClass_iff hx).mp v.2
        have heq : ({s : Fin N | v.1 s = true} : Finset (Fin N)) = insert t T := by
          ext s; rw [hv]; by_cases hst : s = t <;> simp [T, hst, huf]
        rw [heq, Finset.card_insert_of_notMem (by simp [T, huf]), hTcard] at hvcard; omega
    · rintro ⟨t, _, rfl⟩
      exact ⟨t.1, by
        change Function.update u.1 t.1 false = _; simp [(Finset.mem_filter.mp t.2).2]⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_map, Finset.card_univ,
    Fintype.card_coe, hTcard]

/-- For $d = 2$ and $N = 5$, every realizable sequence of weight $2$ has degree $2$ in the
one-inclusion graph of `dUniqueValuesClass 2`. -/
theorem degree_weightTwo_dUniqueValuesClass_two_five {x : Fin 5 → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective x) (u : RealizableSeq (dUniqueValuesClass 2) x)
    (hw : #{t : Fin 5 | u.1 t = true} = 2) [Fintype (RealizableSeq (dUniqueValuesClass 2) x)]
    [DecidableRel (oneInclusionGraph (dUniqueValuesClass 2) x).Adj] :
    (oneInclusionGraph (dUniqueValuesClass 2) x).degree u = 2 :=
  degree_weight_eq_dUniqueValuesClass hx u hw

/-- Every nonempty induced subgraph of the one-inclusion graph of `dUniqueValuesClass d` on an
injective feature tuple $x : \mathrm{Fin}\,N \to [0, 1]$ has minimal degree at most $d$. -/
theorem minDegree_induce_dUniqueValuesClass_le {d N : ℕ} {x : Fin N → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective x) {S : Set (RealizableSeq (dUniqueValuesClass d) x)}
    (hS : S.Nonempty) [Fintype S]
    [DecidableRel ((oneInclusionGraph (dUniqueValuesClass d) x).induce S).Adj] :
    ((oneInclusionGraph (dUniqueValuesClass d) x).induce S).minDegree ≤ d := by
  classical
  let G' := (oneInclusionGraph (dUniqueValuesClass d) x).induce S; obtain ⟨v₀, hv₀⟩ := hS
  obtain ⟨u, _, humax⟩ := Finset.exists_max_image (Finset.univ : Finset S)
    (fun v : S ↦ #{t : Fin N | v.1.1 t = true}) ⟨⟨v₀, hv₀⟩, Finset.mem_univ _⟩
  refine le_trans (SimpleGraph.minDegree_le_degree G' u) ?_
  let T : Finset (Fin N) := {t : Fin N | u.1.1 t = true}
  have hTle : #T ≤ d := (isRealizable_dUniqueValuesClass_iff hx).mp u.1.2
  have hadj : ∀ v : G'.neighborFinset u, hammingDist u.1.1 v.1.1.1 = 1 := fun v ↦
    oneInclusionGraph_adj.mp ((SimpleGraph.mem_neighborFinset G' u v.1).mp v.2)
  let g : G'.neighborFinset u → T := fun v ↦
    ⟨(hammingDist_bool_eq_one_iff.mp (hadj v)).choose, by
      let t := (hammingDist_bool_eq_one_iff.mp (hadj v)).choose
      have hvt := (hammingDist_bool_eq_one_iff.mp (hadj v)).choose_spec
      by_contra hnotT
      have huf : u.1.1 t = false := Bool.eq_false_iff.mpr fun hut ↦
        hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hut⟩)
      have heq : ({s : Fin N | v.1.1.1 s = true} : Finset (Fin N)) = insert t T := by
        ext s; rw [hvt, Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
        by_cases hst : s = t
        · subst hst
          rw [show (hammingDist_bool_eq_one_iff.mp (hadj v)).choose = t from rfl,
            Function.update_self]; simp [huf]
        · rw [Function.update_of_ne (show s ≠ t from hst)]; simp [hst]
      have hle : #{s : Fin N | v.1.1.1 s = true} ≤ #T := humax v.1 (Finset.mem_univ v.1)
      rw [heq, Finset.card_insert_of_notMem hnotT] at hle; omega⟩
  have hginj : Function.Injective g := fun v₁ v₂ hgv ↦ Subtype.ext <| Subtype.ext <|
    Subtype.ext <| (hammingDist_bool_eq_one_iff.mp (hadj v₁)).choose_spec.trans <| by
      rw [show (hammingDist_bool_eq_one_iff.mp (hadj v₁)).choose =
        (hammingDist_bool_eq_one_iff.mp (hadj v₂)).choose from congrArg Subtype.val hgv]
      exact (hammingDist_bool_eq_one_iff.mp (hadj v₂)).choose_spec.symm
  have hcard := Fintype.card_le_of_injective g hginj
  rw [Fintype.card_coe, Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  exact le_trans hcard hTle

/-- For $d = 2$ and $N = 5$, every nonempty induced subgraph of the one-inclusion graph of
`dUniqueValuesClass 2` has minimal degree at most $2$. -/
theorem minDegree_induce_dUniqueValuesClass_two_five_le {x : Fin 5 → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective x) {S : Set (RealizableSeq (dUniqueValuesClass 2) x)}
    (hS : S.Nonempty) [Fintype S]
    [DecidableRel ((oneInclusionGraph (dUniqueValuesClass 2) x).induce S).Adj] :
    ((oneInclusionGraph (dUniqueValuesClass 2) x).induce S).minDegree ≤ 2 :=
  minDegree_induce_dUniqueValuesClass_le hx hS

/-! ### 3. Symmetrized Layer-Average Jensen Inequalities and Minimax Lower Bound -/

private def indSeq {N : ℕ} (S : Finset (Fin N)) : Fin N → Bool := fun t ↦ decide (t ∈ S)
private def pairEmb {N : ℕ} (S : Finset (Fin N)) : Fin N ↪ Finset (Fin N) × Fin N :=
  ⟨fun t ↦ (S, t), fun _ _ h ↦ (Prod.mk.inj h).2⟩
@[simp] private lemma pairEmb_apply {N : ℕ} (S : Finset (Fin N)) (t : Fin N) :
    pairEmb S t = (S, t) := rfl
private lemma disjoint_pairEmb {N i : ℕ} (g : Finset (Fin N) → Finset (Fin N)) :
    Set.PairwiseDisjoint ↑((Finset.univ : Finset (Fin N)).powersetCard i)
      (fun S ↦ (g S).map (pairEmb S)) := by
  intro S₁ _ S₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
  obtain ⟨t₁, _, rfl⟩ := Finset.mem_map.mp hp₁; obtain ⟨t₂, _, heq⟩ := Finset.mem_map.mp hp₂
  exact hne (Prod.mk.inj heq).1.symm
private lemma leaveOneOut_pairedSeq_indSeq_insert {N : ℕ} {X : Type*} (x : Fin N → X)
    (S : Finset (Fin N)) (t : Fin N) :
    leaveOneOut (pairedSeq x (indSeq (insert t S))) t =
      leaveOneOut (pairedSeq x (indSeq S)) t := by
  funext i; rw [leaveOneOut_apply, leaveOneOut_apply, pairedSeq_apply, pairedSeq_apply]
  congr 1; simp only [indSeq, decide_eq_decide]
  refine ⟨fun h ↦ (Finset.mem_insert.mp h).resolve_left ?_, Finset.mem_insert_of_mem⟩
  split_ifs <;> intro heq <;> have hv := congrArg Fin.val heq <;> dsimp only at hv <;> omega
private def layerOutPairs (N i : ℕ) : Finset (Finset (Fin N) × Fin N) :=
  ((Finset.univ : Finset (Fin N)).powersetCard i).biUnion
    fun S ↦ (Finset.univ \ S).map (pairEmb S)
private def layerInPairs (N k : ℕ) : Finset (Finset (Fin N) × Fin N) :=
  ((Finset.univ : Finset (Fin N)).powersetCard k).biUnion fun S ↦ S.map (pairEmb S)
private lemma card_layerOutPairs (N i : ℕ) : #(layerOutPairs N i) = N.choose i * (N - i) := by
  rw [layerOutPairs, Finset.card_biUnion (disjoint_pairEmb _), Finset.sum_congr rfl fun S
      (hS : S ∈ (Finset.univ : Finset (Fin N)).powersetCard i) ↦ by rw [Finset.card_map,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, (Finset.mem_powersetCard.mp hS).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
private lemma sum_layerOutPairs {N i : ℕ} (f : Finset (Fin N) → Fin N → ℝ) :
    ∑ p ∈ layerOutPairs N i, f p.1 p.2 =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard i, ∑ t ∈ Finset.univ \ S, f S t := by
  rw [layerOutPairs, Finset.sum_biUnion (disjoint_pairEmb _)]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.sum_map]; rfl
private lemma card_layerInPairs (N k : ℕ) : #(layerInPairs N k) = N.choose k * k := by
  rw [layerInPairs, Finset.card_biUnion (disjoint_pairEmb _), Finset.sum_congr rfl fun S
      (hS : S ∈ (Finset.univ : Finset (Fin N)).powersetCard k) ↦ by
      rw [Finset.card_map, (Finset.mem_powersetCard.mp hS).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
private lemma sum_layerInPairs {N k : ℕ} (f : Finset (Fin N) → Fin N → ℝ) :
    ∑ p ∈ layerInPairs N k, f p.1 p.2 =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∑ t ∈ S, f S t := by
  rw [layerInPairs, Finset.sum_biUnion (disjoint_pairEmb _)]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.sum_map]; rfl

/-- Uniform average of the leave-one-out `true`-prediction probability of learner $q$ across all
pairs $(S, t)$ with $S \subseteq \mathrm{Fin}\,N$, $|S| = i$, and $t \notin S$. -/
def layerAvgTrueProb {N : ℕ} {X : Type*} (x : Fin N → X) (q : LooLearner N X Bool)
    (i : ℕ) : ℝ :=
  (∑ p ∈ layerOutPairs N i,
    (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true) /
    (#(layerOutPairs N i) : ℝ)

/-- Explicit formula for `layerAvgTrueProb` over size-$i$ subsets and exterior coordinates. -/
theorem layerAvgTrueProb_def {N : ℕ} {X : Type*} (x : Fin N → X) (q : LooLearner N X Bool)
    (i : ℕ) :
    layerAvgTrueProb x q i =
      (∑ p ∈ ((Finset.univ : Finset (Fin N)).powersetCard i).biUnion (fun S ↦
          (Finset.univ \ S).map ⟨fun t ↦ (S, t), fun _ _ h ↦ (Prod.mk.inj h).2⟩),
        (q (x p.2) (leaveOneOut (pairedSeq x (fun s ↦ decide (s ∈ p.1))) p.2)).weights true) /
        (#(((Finset.univ : Finset (Fin N)).powersetCard i).biUnion (fun S ↦
          (Finset.univ \ S).map ⟨fun t ↦ (S, t), fun _ _ h ↦ (Prod.mk.inj h).2⟩)) : ℝ) := by
  rw [layerAvgTrueProb, layerOutPairs]; rfl
private lemma layerInPairs_sum_eq_layerOutPairs {N i : ℕ} {X : Type*} (x : Fin N → X)
    (q : LooLearner N X Bool) :
    ∑ p ∈ layerInPairs N (i + 1),
        (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true =
      ∑ p ∈ layerOutPairs N i,
        (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true ∧
      #(layerInPairs N (i + 1)) = #(layerOutPairs N i) := by
  have hmo : ∀ p : Finset (Fin N) × Fin N, p ∈ layerOutPairs N i ↔ #p.1 = i ∧ p.2 ∉ p.1 := by
    rintro ⟨S, t⟩; simp [layerOutPairs, Finset.mem_powersetCard]
  have hmi : ∀ p : Finset (Fin N) × Fin N,
      p ∈ layerInPairs N (i + 1) ↔ #p.1 = i + 1 ∧ p.2 ∈ p.1 := by
    rintro ⟨S, t⟩; simp [layerInPairs, Finset.mem_powersetCard]
  have hbij : ∀ (f : Finset (Fin N) × Fin N → ℝ), (∀ S t, t ∉ S → f (insert t S, t) = f (S, t)) →
      ∑ p ∈ layerOutPairs N i, f p = ∑ p ∈ layerInPairs N (i + 1), f p := fun f hf ↦
    Finset.sum_nbij (fun p ↦ (insert p.2 p.1, p.2))
      (fun ⟨S, t⟩ hp ↦ let ⟨hc, hn⟩ := (hmo _).mp hp; (hmi _).mpr
        ⟨by rw [Finset.card_insert_of_notMem hn, hc], Finset.mem_insert_self t S⟩)
      (fun ⟨S₁, t₁⟩ hp₁ ⟨S₂, t₂⟩ hp₂ heq ↦ by
        obtain ⟨hins, rfl⟩ := Prod.mk.inj heq
        have her := congrArg (Finset.erase · t₁) hins
        rw [Finset.erase_insert ((hmo _).mp hp₁).2,
          Finset.erase_insert ((hmo _).mp hp₂).2] at her; exact Prod.ext her rfl)
      (fun ⟨S', t⟩ hp' ↦ let ⟨_, hin⟩ := (hmi _).mp hp'
        ⟨(S'.erase t, t), (hmo _).mpr ⟨by rw [Finset.card_erase_of_mem hin]; omega,
          Finset.notMem_erase t S'⟩, Prod.ext (Finset.insert_erase hin) rfl⟩)
      (fun ⟨S, t⟩ hp ↦ (hf S t ((hmo _).mp hp).2).symm)
  exact ⟨(hbij _ fun S t _ ↦ leaveOneOut_pairedSeq_indSeq_insert x S t ▸ rfl).symm, by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] using
      (hbij (fun _ ↦ (1 : ℝ)) fun _ _ _ ↦ rfl).symm⟩
private lemma neg_log_avg_le_avg_neg_log {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    {g : ι → ℝ} (hg : ∀ a ∈ A, 0 < g a) : 0 < (∑ a ∈ A, g a) / (#A : ℝ) ∧
      -Real.log ((∑ a ∈ A, g a) / (#A : ℝ)) ≤ (∑ a ∈ A, -Real.log (g a)) / (#A : ℝ) := by
  have hcard : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  refine ⟨div_pos (Finset.sum_pos hg hA) hcard, ?_⟩
  simpa [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using
    strictConcaveOn_log_Ioi.concaveOn.neg.map_sum_le (t := A) (w := fun _ ↦ (#A : ℝ)⁻¹) (p := g)
      (fun _ _ ↦ by positivity) (by simp [hcard.ne']) (fun a ha ↦ hg a ha)
private lemma bool_stdSimplex_false_eq_one_sub_true (p : StdSimplex ℝ Bool) :
    p.weights false = 1 - p.weights true := by
  have h := p.total; rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_bool] at h; linarith

private lemma dUniqueValues_seq_regret_le {d N : ℕ} (hN : 1 ≤ N)
    {x : Fin N → Set.Icc (0 : ℝ) 1} (hx : Function.Injective x)
    {q : LooLearner N (Set.Icc (0 : ℝ) 1) Bool} {R : ℝ}
    (hR : worstCaseLooRegret x (dUniqueValuesClass d) q ≤ (R : EReal))
    {S : Finset (Fin N)} (hS : #S ≤ d) :
    (∀ t ∈ S, 0 < (q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights true) ∧
      (∀ t ∈ Finset.univ \ S,
        0 < 1 - (q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights true) ∧
      (N : ℝ)⁻¹ * (∑ t ∈ S,
          -Real.log ((q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights true) +
        ∑ t ∈ Finset.univ \ S, -Real.log
          (1 - (q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights true)) ≤ R := by
  have hreal : IsRealizable (dUniqueValuesClass d) x (indSeq S) := by
    rw [isRealizable_dUniqueValuesClass_iff hx]
    rwa [show ({t : Fin N | indSeq S t = true} : Finset (Fin N)) = S by ext t; simp [indSeq]]
  have hleR : looRegret x (indSeq S) (dUniqueValuesClass d) q ≤ (R : EReal) :=
    (worstCaseLooRegret_def x (dUniqueValuesClass d) q ▸ le_iSup
      (fun y ↦ looRegret x y (dUniqueValuesClass d) q) (indSeq S)).trans hR
  have hqpos : ∀ t : Fin N,
      0 < (q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights (indSeq S t) := fun t ↦ by
    by_contra hnp; have hz := le_antisymm (not_lt.mp hnp) ((q _ _).weights_nonneg _)
    obtain ⟨θ₀, hθ₀, h1⟩ := det_isRealizable_iff_forall_weights_eq_one.mp hreal
    have htop := hypLooRegret_eq_top_of_q_zero (by omega) x (indSeq S) θ₀ q
      (fun s ↦ by rw [h1 s]; norm_num) ⟨t, hz⟩
    rw [looRegret_def] at hleR
    exact absurd ((htop.symm.trans_le (le_sSup
      (s := (fun θ ↦ hypLooRegret x (indSeq S) θ q) '' dUniqueValuesClass d)
      ⟨θ₀, hθ₀, rfl⟩)).trans hleR) (not_le.mpr (EReal.coe_lt_top R))
  refine ⟨fun t ht ↦ by simpa [indSeq, ht] using hqpos t, fun t ht ↦ by
      simpa [indSeq, (Finset.mem_sdiff.mp ht).2, bool_stdSimplex_false_eq_one_sub_true] using
        hqpos t, ?_⟩
  rw [det_looRegret_eq_of_realizable hN (isDeterministicClass_dUniqueValuesClass d) hreal q hqpos,
    EReal.coe_le_coe_iff] at hleR
  have hsplit : ∑ t : Fin N,
      -Real.log ((q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights (indSeq S t)) =
      ∑ t ∈ S, -Real.log ((q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights true) +
        ∑ t ∈ Finset.univ \ S,
          -Real.log (1 - (q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights true) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun t ht ↦ by simp [indSeq, ht])
      (Finset.sum_congr rfl fun t ht ↦ by
        simp [indSeq, (Finset.mem_sdiff.mp ht).2, bool_stdSimplex_false_eq_one_sub_true])
  rwa [← hsplit]

/-- Symmetrized layer-$0$ Jensen bound for `dUniqueValuesClass d`: if learner $q$ achieves
worst-case regret at most $R$, then $-\log(1 - \bar{q}_0) \le R$. -/
theorem dUniqueValues_layer_zero_bound {d N : ℕ} (hN : 1 ≤ N)
    {x : Fin N → Set.Icc (0 : ℝ) 1} (hx : Function.Injective x)
    {q : LooLearner N (Set.Icc (0 : ℝ) 1) Bool} {R : ℝ}
    (hR : worstCaseLooRegret x (dUniqueValuesClass d) q ≤ (R : EReal)) :
    layerAvgTrueProb x q 0 < 1 ∧ -Real.log (1 - layerAvgTrueProb x q 0) ≤ R := by
  have hcard : #(layerOutPairs N 0) = N := by simp [card_layerOutPairs]
  have hseq := dUniqueValues_seq_regret_le hN hx hR (S := ∅) (by simp)
  have hpos : ∀ p ∈ layerOutPairs N 0,
      0 < 1 - (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true := fun p hp ↦
    by simp only [layerOutPairs, Finset.powersetCard_zero, Finset.singleton_biUnion,
        Finset.mem_map, pairEmb_apply] at hp
       rcases hp with ⟨t, _, rfl⟩; exact hseq.2.1 t (by simp)
  obtain ⟨havg_pos, hj⟩ := neg_log_avg_le_avg_neg_log (Finset.card_pos.mp (by omega)) hpos
  have havg_eq : (∑ p ∈ layerOutPairs N 0,
      (1 - (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true)) /
      (#(layerOutPairs N 0) : ℝ) = 1 - layerAvgTrueProb x q 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div,
      div_self (by rw [hcard]; positivity), layerAvgTrueProb]
  rw [havg_eq] at havg_pos hj; refine ⟨by linarith, le_trans hj ?_⟩
  have hsum := sum_layerOutPairs (i := 0) fun S t ↦
    -Real.log (1 - (q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights true)
  rw [Finset.powersetCard_zero, Finset.sum_singleton] at hsum
  rw [hsum, hcard, div_eq_inv_mul]; simpa using hseq.2.2

/-- Symmetrized layer-$k$ Jensen bound ($1 \le k \le d$, $k < N$) for `dUniqueValuesClass d`:
$-(k/N)\log \bar{q}_{k-1} - ((N - k)/N)\log(1 - \bar{q}_k) \le R$. -/
theorem dUniqueValues_layer_pos_bound {d N k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (hkN : k < N)
    {x : Fin N → Set.Icc (0 : ℝ) 1} (hx : Function.Injective x)
    {q : LooLearner N (Set.Icc (0 : ℝ) 1) Bool} {R : ℝ}
    (hR : worstCaseLooRegret x (dUniqueValuesClass d) q ≤ (R : EReal)) :
    0 < layerAvgTrueProb x q (k - 1) ∧ layerAvgTrueProb x q k < 1 ∧
      -((k : ℝ) / (N : ℝ)) * Real.log (layerAvgTrueProb x q (k - 1)) -
        (((N - k : ℕ) : ℝ) / (N : ℝ)) * Real.log (1 - layerAvgTrueProb x q k) ≤ R := by
  have hN : 1 ≤ N := by omega
  have hch_pos : 0 < N.choose k := Nat.choose_pos (by omega)
  have hin_ne : (layerInPairs N k).Nonempty :=
    Finset.card_pos.mp (by rw [card_layerInPairs]; exact Nat.mul_pos hch_pos hk1)
  have hout_ne : (layerOutPairs N k).Nonempty :=
    Finset.card_pos.mp (by rw [card_layerOutPairs]; exact Nat.mul_pos hch_pos (by omega))
  have hin_pos : ∀ p ∈ layerInPairs N k,
      0 < (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true := fun p hp ↦ by
    simp only [layerInPairs, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_map,
      pairEmb_apply] at hp
    rcases hp with ⟨S, ⟨_, hSc⟩, t, htS, rfl⟩
    exact (dUniqueValues_seq_regret_le hN hx hR (S := S) (by omega)).1 t htS
  have hout_pos : ∀ p ∈ layerOutPairs N k,
      0 < 1 - (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true := fun p hp ↦
    by simp only [layerOutPairs, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_map,
        pairEmb_apply] at hp
       rcases hp with ⟨S, ⟨_, hSc⟩, t, htS, rfl⟩
       exact (dUniqueValues_seq_regret_le hN hx hR (S := S) (by omega)).2.1 t htS
  obtain ⟨havg_in_pos, hj_in⟩ := neg_log_avg_le_avg_neg_log hin_ne hin_pos
  obtain ⟨havg_out_pos, hj_out⟩ := neg_log_avg_le_avg_neg_log hout_ne hout_pos
  have hbij := layerInPairs_sum_eq_layerOutPairs (i := k - 1) x q
  rw [show k - 1 + 1 = k by omega] at hbij
  have havg_in_eq : (∑ p ∈ layerInPairs N k,
      (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true) /
      (#(layerInPairs N k) : ℝ) = layerAvgTrueProb x q (k - 1) := by
    rw [hbij.1, hbij.2, layerAvgTrueProb]
  have havg_out_eq : (∑ p ∈ layerOutPairs N k,
      (1 - (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true)) /
      (#(layerOutPairs N k) : ℝ) = 1 - layerAvgTrueProb x q k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div,
      div_self (Nat.cast_ne_zero.mpr hout_ne.card_pos.ne'), layerAvgTrueProb]
  rw [havg_in_eq] at havg_in_pos hj_in; rw [havg_out_eq] at havg_out_pos hj_out
  refine ⟨havg_in_pos, by linarith, ?_⟩
  have hsum_R : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      (N : ℝ)⁻¹ * (∑ t ∈ S,
          -Real.log ((q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights true) +
        ∑ t ∈ Finset.univ \ S,
          -Real.log (1 - (q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights true)) ≤
      (N.choose k : ℝ) * R := by
    simpa [Finset.card_powersetCard, nsmul_eq_mul] using Finset.sum_le_sum
      fun S (hS : S ∈ (Finset.univ : Finset (Fin N)).powersetCard k) ↦
        (dUniqueValues_seq_regret_le hN hx hR
          (by rw [(Finset.mem_powersetCard.mp hS).2]; exact hkd)).2.2
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    ← sum_layerInPairs fun S t ↦
      -Real.log ((q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights true),
    ← sum_layerOutPairs fun S t ↦
      -Real.log (1 - (q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights true)] at hsum_R
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hchpos : (0 : ℝ) < (N.choose k : ℝ) := Nat.cast_pos.mpr hch_pos
  have h1 : ((k : ℝ) / (N : ℝ)) * (-Real.log (layerAvgTrueProb x q (k - 1))) ≤
      (N : ℝ)⁻¹ * (∑ p ∈ layerInPairs N k,
        -Real.log ((q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true)) /
        (N.choose k : ℝ) :=
    (mul_le_mul_of_nonneg_left hj_in (by positivity)).trans (le_of_eq (by
      rw [card_layerInPairs, Nat.cast_mul]
      field_simp [hNpos.ne', hchpos.ne', (Nat.cast_pos.mpr hk1).ne']))
  have h2 : (((N - k : ℕ) : ℝ) / (N : ℝ)) * (-Real.log (1 - layerAvgTrueProb x q k)) ≤
      (N : ℝ)⁻¹ * (∑ p ∈ layerOutPairs N k,
        -Real.log (1 - (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true)) /
        (N.choose k : ℝ) :=
    (mul_le_mul_of_nonneg_left hj_out (by positivity)).trans (le_of_eq (by
      rw [card_layerOutPairs, Nat.cast_mul]
      field_simp [hNpos.ne', hchpos.ne', (Nat.cast_pos.mpr (by omega : 0 < N - k)).ne']))
  have htot := (div_le_iff₀ hchpos).mpr (by linarith :
    (N : ℝ)⁻¹ * (∑ p ∈ layerInPairs N k,
      -Real.log ((q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true) +
      ∑ p ∈ layerOutPairs N k,
      -Real.log (1 - (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true)) ≤
      R * (N.choose k : ℝ))
  rw [mul_add, add_div] at htot; linarith

/-- Symmetrized top-layer ($k = d$) Jensen bound for `dUniqueValuesClass d` ($1 \le d \le N$):
$-(d/N)\log \bar{q}_{d-1} \le R$. -/
theorem dUniqueValues_layer_top_bound {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {x : Fin N → Set.Icc (0 : ℝ) 1} (hx : Function.Injective x)
    {q : LooLearner N (Set.Icc (0 : ℝ) 1) Bool} {R : ℝ}
    (hR : worstCaseLooRegret x (dUniqueValuesClass d) q ≤ (R : EReal)) :
    0 < layerAvgTrueProb x q (d - 1) ∧
      -((d : ℝ) / (N : ℝ)) * Real.log (layerAvgTrueProb x q (d - 1)) ≤ R := by
  by_cases hdlt : d < N
  · obtain ⟨hp, _, hbd⟩ := dUniqueValues_layer_pos_bound hd le_rfl hdlt hx hR
    have : 0 ≤ layerAvgTrueProb x q d :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ (q _ _).weights_nonneg _) (by positivity)
    have : 0 ≤ (((N - d : ℕ) : ℝ) / (N : ℝ)) * (-Real.log (1 - layerAvgTrueProb x q d)) :=
      mul_nonneg (by positivity) (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith)))
    exact ⟨hp, by linarith⟩
  · obtain rfl : d = N := by omega
    have hin_ne : (layerInPairs d d).Nonempty :=
      Finset.card_pos.mp (by rw [card_layerInPairs, Nat.choose_self]; omega)
    have hin_pos : ∀ p ∈ layerInPairs d d,
        0 < (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true := fun p hp ↦ by
      simp only [layerInPairs, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_map,
        pairEmb_apply] at hp
      rcases hp with ⟨S, ⟨_, hSc⟩, t, htS, rfl⟩
      exact (dUniqueValues_seq_regret_le hd hx hR (S := S) hSc.le).1 t htS
    obtain ⟨havg_pos, hj_in⟩ := neg_log_avg_le_avg_neg_log hin_ne hin_pos
    have hbij := layerInPairs_sum_eq_layerOutPairs (i := d - 1) x q
    rw [show d - 1 + 1 = d by omega] at hbij
    have havg_eq : (∑ p ∈ layerInPairs d d,
        (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true) /
        (#(layerInPairs d d) : ℝ) = layerAvgTrueProb x q (d - 1) := by
      rw [hbij.1, hbij.2, layerAvgTrueProb]
    rw [havg_eq] at havg_pos hj_in
    have hseq2 := (dUniqueValues_seq_regret_le hd hx hR (S := Finset.univ) (by simp)).2.2
    simp only [Finset.sdiff_self, Finset.sum_empty, add_zero] at hseq2
    have hsum := sum_layerInPairs (N := d) (k := d) fun S t ↦
      -Real.log ((q (x t) (leaveOneOut (pairedSeq x (indSeq S)) t)).weights true)
    have hpcard : ((Finset.univ : Finset (Fin d)).powersetCard d) = {Finset.univ} :=
      Finset.ext fun S ↦ by rw [Finset.mem_powersetCard, Finset.mem_singleton]
                            exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h.2),
                              fun h ↦ by subst h; simp⟩
    rw [hpcard, Finset.sum_singleton] at hsum
    rw [card_layerInPairs, Nat.choose_self, one_mul, hsum, div_eq_inv_mul] at hj_in
    exact ⟨havg_pos, by rw [div_self (Nat.cast_pos.mpr hd).ne', neg_one_mul]; linarith⟩
private lemma layerAvgTrueProb_le_one {N i : ℕ} {X : Type*} (x : Fin N → X)
    (q : LooLearner N X Bool) : layerAvgTrueProb x q i ≤ 1 := by
  rw [layerAvgTrueProb]; by_cases h0 : #(layerOutPairs N i) = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (layerOutPairs N i)
      (fun p ↦ (q (x p.2) (leaveOneOut (pairedSeq x (indSeq p.1)) p.2)).weights true) 1
      (fun p _ ↦ stdSimplex_weights_le_one _ _)
private lemma two_mul_log_ge_one_of_ge_three {N : ℕ} (hN : 3 ≤ N) : 1 ≤ 2 * Real.log (N : ℝ) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (1 / 2))
    rw [← Real.exp_add] at hm; norm_num at hm; linarith
  have h3 : Real.exp 1 ≤ 4 := by
    have hm := mul_le_mul h2 h2 (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.exp_add] at hm; norm_num at hm; exact hm
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog := Real.log_le_log (Real.exp_pos 1) (by nlinarith : Real.exp 1 ≤ (N : ℝ) ^ 2)
  rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog; exact hlog

/-- Non-asymptotic minimax leave-one-out regret lower bound for `dUniqueValuesClass d`: for
$d \ge 1$, $N \ge \max(2d, 3)$, and any injective $x : \mathrm{Fin}\,N \to [0, 1]$,
$R^*_{\mathrm{loo}}(x^N, \Theta_d) \ge \frac{d \log N}{N} - \frac{d \log(2 d \log N)}{N}$. -/
theorem minimaxLooRegretReal_dUniqueValuesClass_ge {d N : ℕ} (hd : 1 ≤ d)
    (hN : max (2 * d) 3 ≤ N) {x : Fin N → Set.Icc (0 : ℝ) 1} (hx : Function.Injective x) :
    (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) -
        (d : ℝ) * Real.log (2 * (d : ℝ) * Real.log (N : ℝ)) / (N : ℝ) ≤
      minimaxLooRegretReal x (dUniqueValuesClass d) := by
  have hN2d := le_of_max_le_left hN; have hN3 := le_of_max_le_right hN
  have hN1 : 1 ≤ N := by omega
  let B : ℝ := (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) -
    (d : ℝ) * Real.log (2 * (d : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
  suffices hE : (B : EReal) ≤ minimaxLooRegret x (dUniqueValuesClass d) by
    rw [← (det_minimaxLooRegret_coe_toReal hN1 (isDeterministicClass_dUniqueValuesClass d)
      (dUniqueValuesClass_nonempty d) x).1, EReal.coe_le_coe_iff] at hE; exact hE
  rw [minimaxLooRegret_def]; refine le_iInf fun q ↦ ?_
  by_cases htop : worstCaseLooRegret x (dUniqueValuesClass d) q = ⊤
  · rw [htop]; exact le_top
  · have hreal0 : IsRealizable (dUniqueValuesClass d) x (indSeq ∅) := by
      rw [isRealizable_dUniqueValuesClass_iff hx]; simp [indSeq]
    have hge0 : (0 : EReal) ≤ worstCaseLooRegret x (dUniqueValuesClass d) q :=
      (worstCaseLooRegret_def x (dUniqueValuesClass d) q).symm ▸
        le_iSup_of_le (indSeq ∅) (det_looRegret_nonneg_of_realizable hN1 hreal0 q)
    let R : ℝ := (worstCaseLooRegret x (dUniqueValuesClass d) q).toReal
    have hReq : worstCaseLooRegret x (dUniqueValuesClass d) q = (R : EReal) :=
      (EReal.coe_toReal htop (lt_of_lt_of_le EReal.bot_lt_zero hge0).ne').symm
    rw [hReq, EReal.coe_le_coe_iff]
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h2log := two_mul_log_ge_one_of_ge_three hN3
    have h1le_arg : 1 ≤ 2 * (d : ℝ) * Real.log (N : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    by_cases hRbig : (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) ≤ R
    · have : 0 ≤ (d : ℝ) * Real.log (2 * (d : ℝ) * Real.log (N : ℝ)) / (N : ℝ) :=
        div_nonneg (mul_nonneg hdpos.le (Real.log_nonneg h1le_arg)) hNpos.le
      dsimp only [B]; linarith
    · push Not at hRbig
      obtain ⟨hqd_pos, htop_bd⟩ := dUniqueValues_layer_top_bound hd (by omega) hx hReq.le
      have hsub_bound : layerAvgTrueProb x q (d - 1) < 1 ∧
          -Real.log (1 - layerAvgTrueProb x q (d - 1)) ≤ 2 * R := by
        by_cases hd1 : d = 1
        · subst hd1; rw [Nat.sub_self]
          obtain ⟨hq0_lt, h0_bd⟩ := dUniqueValues_layer_zero_bound hN1 hx hReq.le
          have hq0_nn : 0 ≤ layerAvgTrueProb x q 0 := div_nonneg
            (Finset.sum_nonneg fun _ _ ↦ (q _ _).weights_nonneg _) (Nat.cast_nonneg _)
          have h0_nn : 0 ≤ -Real.log (1 - layerAvgTrueProb x q 0) :=
            neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
          exact ⟨hq0_lt, by linarith⟩
        · obtain ⟨hqk_pos, hqk_lt, hk_bd⟩ :=
            dUniqueValues_layer_pos_bound (by omega : 1 ≤ d - 1) (by omega) (by omega) hx hReq.le
          have hprev_nn : 0 ≤ -((↑(d - 1) : ℝ) / (N : ℝ)) *
              Real.log (layerAvgTrueProb x q (d - 1 - 1)) := by
            rw [neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
              (Real.log_nonpos hqk_pos.le (layerAvgTrueProb_le_one x q)))
          have hhalf : (1 / 2 : ℝ) ≤ ((N - (d - 1) : ℕ) : ℝ) / (N : ℝ) :=
            (le_div_iff₀ hNpos).mpr (by
              have : (N : ℝ) ≤ 2 * ((N - (d - 1) : ℕ) : ℝ) :=
                by exact_mod_cast (by omega : N ≤ 2 * (N - (d - 1)))
              linarith)
          have hneglog_nn : 0 ≤ -Real.log (1 - layerAvgTrueProb x q (d - 1)) :=
            neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith [hqd_pos.le]))
          have := mul_le_mul_of_nonneg_right hhalf hneglog_nn; exact ⟨hqk_lt, by linarith⟩
      have h2R_le : -Real.log (1 - layerAvgTrueProb x q (d - 1)) ≤
          2 * (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) := by
        have hle := hsub_bound.2.trans (by linarith : 2 * R ≤ 2 * ((d : ℝ) * Real.log N / N))
        ring_nf at hle ⊢; exact hle
      have hexp_le : Real.exp (-(2 * (d : ℝ) * Real.log (N : ℝ) / (N : ℝ))) ≤
          1 - layerAvgTrueProb x q (d - 1) := by
        rw [← Real.exp_log (by linarith [hsub_bound.1] : 0 < 1 - layerAvgTrueProb x q (d - 1))]
        exact Real.exp_le_exp.mpr (by linarith)
      have hqd_le : layerAvgTrueProb x q (d - 1) ≤ 2 * (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) := by
        linarith [Real.add_one_le_exp (-(2 * (d : ℝ) * Real.log (N : ℝ) / (N : ℝ)))]
      have hlog_qd : Real.log (layerAvgTrueProb x q (d - 1)) ≤
          Real.log (2 * (d : ℝ) * Real.log (N : ℝ)) - Real.log (N : ℝ) := by
        rw [← Real.log_div (by linarith : 0 < 2 * (d : ℝ) * Real.log (N : ℝ)).ne' hNpos.ne']
        exact Real.log_le_log hqd_pos hqd_le
      have hmul_bd : -((d : ℝ) / (N : ℝ)) *
          (Real.log (2 * (d : ℝ) * Real.log (N : ℝ)) - Real.log (N : ℝ)) ≤ R := by
        have hcoef : (0 : ℝ) ≤ (d : ℝ) / (N : ℝ) := by positivity
        nlinarith [htop_bd]
      dsimp only [B]; linarith [show -((d : ℝ) / (N : ℝ)) *
        (Real.log (2 * (d : ℝ) * Real.log (N : ℝ)) - Real.log (N : ℝ)) = B by ring]

/-- For every finite Vapnik–Chervonenkis dimension $d \in \mathbb{N}$, there exist a feature space
$X$, a deterministic binary hypothesis class $\Theta$ on $X$ of exact VC-dimension $d$, a sequence
of feature tuples $x_N : \mathrm{Fin}\,N \to X$, and a remainder $r(N) = o(\log N / N)$ such that
$R^*_{\mathrm{loo}}(x_N, \Theta) \ge \frac{d \log N}{N} + r(N)$ for all $N \ge 1$. -/
theorem exists_detClass_exact_vcDim_minimax_lower_bound (d : ℕ) :
    ∃ (X : Type) (Θ : Set (CondHypothesis X Bool)) (x : ∀ N : ℕ, Fin N → X) (r : ℕ → ℝ),
      IsDeterministicClass Θ ∧ HasExactBinaryVCDim Θ d ∧
      r =o[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) ∧
      ∀ N : ℕ, 1 ≤ N →
        (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) + r N ≤ minimaxLooRegretReal (x N) Θ := by
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨Set.Icc (0 : ℝ) 1, dUniqueValuesClass 0, canonicalUnitFeatures, fun _ ↦ 0,
      isDeterministicClass_dUniqueValuesClass 0, hasExactBinaryVCDim_dUniqueValuesClass 0,
      Asymptotics.isLittleO_zero _ _, fun N hN ↦ by
        simpa using (det_minimaxLooRegret_coe_toReal hN
          (isDeterministicClass_dUniqueValuesClass 0)
          (dUniqueValuesClass_nonempty 0) (canonicalUnitFeatures N)).2⟩
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let r : ℕ → ℝ := fun N ↦
      if max (2 * d) 3 ≤ N then -((d : ℝ) * Real.log (2 * (d : ℝ) * Real.log (N : ℝ)) / (N : ℝ))
      else -((d : ℝ) * Real.log (N : ℝ) / (N : ℝ))
    refine ⟨Set.Icc (0 : ℝ) 1, dUniqueValuesClass d, canonicalUnitFeatures, r,
      isDeterministicClass_dUniqueValuesClass d, hasExactBinaryVCDim_dUniqueValuesClass d,
      ?_, fun N hN ↦ ?_⟩
    · rw [Asymptotics.isLittleO_iff_tendsto']
      · have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        have hcomb : Tendsto (fun N : ℕ ↦ -(d : ℝ) * (Real.log (2 * (d : ℝ)) / Real.log (N : ℝ) +
            Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))) Filter.atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds.div_atTop hlog_top).add
            ((by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
              Tendsto (fun u : ℝ ↦ Real.log u / u) Filter.atTop (𝓝 0)).comp
                hlog_top)).const_mul (-(d : ℝ))
        refine hcomb.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (max (2 * d) 3)] with N hNge
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_pos : 0 < Real.log (N : ℝ) := by
          linarith [two_mul_log_ge_one_of_ge_three (le_of_max_le_right hNge)]
        dsimp only [r]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hNge).elim,
          Real.log_mul (by positivity : (0 : ℝ) < 2 * (d : ℝ)).ne' hlog_pos.ne']
        field_simp [hNpos.ne', hlog_pos.ne']
      · filter_upwards [Filter.eventually_ge_atTop 3] with N hN3 hzero
        exact absurd hzero (div_pos (by linarith [two_mul_log_ge_one_of_ge_three hN3])
          (Nat.cast_pos.mpr (by omega))).ne'
    · dsimp only [r]; by_cases hNge : max (2 * d) 3 ≤ N
      · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hNge).elim]
        linarith [minimaxLooRegretReal_dUniqueValuesClass_ge hd hNge
          (canonicalUnitFeatures_injective N)]
      · rw [ite_eq_right_iff.mpr fun hge ↦ (hNge hge).elim, add_neg_cancel]
        exact (det_minimaxLooRegret_coe_toReal hN (isDeterministicClass_dUniqueValuesClass d)
          (dUniqueValuesClass_nonempty d) (canonicalUnitFeatures N)).2

/-! ### 4. Multi-Class One-Inclusion Hypergraphs and Peeling Regret Bound -/

private def fillLoo {α : Type*} {N : ℕ} (u : Fin (N - 1) → α) (t : Fin N) (val : α) :
    Fin N → α := fun s ↦
  if _ : s.1 < t.1 then u ⟨s.1, by have := t.2; omega⟩
  else if _ : s.1 = t.1 then val else u ⟨s.1 - 1, by have := s.2; omega⟩
private lemma leaveOneOut_fillLoo {α : Type*} {N : ℕ} (u : Fin (N - 1) → α) (t : Fin N)
    (val : α) : leaveOneOut (fillLoo u t val) t = u := by
  funext i; rw [leaveOneOut_apply]; dsimp only [fillLoo]
  by_cases hlt : i.1 < t.1
  · simp [hlt]
  · simp [hlt, show ¬ (i.1 + 1 < t.1) by omega, show i.1 + 1 ≠ t.1 by omega]
private lemma fillLoo_leaveOneOut {α : Type*} {N : ℕ} (y : Fin N → α) (t : Fin N) :
    fillLoo (leaveOneOut y t) t (y t) = y := by
  funext s; dsimp only [fillLoo]; split_ifs with hlt heq
  · rw [leaveOneOut_apply]; simp [hlt]
  · exact congrArg y (Fin.ext heq.symm)
  · rw [leaveOneOut_apply]; refine congrArg y (Fin.ext ?_)
    simp only [show ¬ (s.1 - 1 < t.1) by omega, ↓reduceIte]; omega
private lemma leaveOneOut_eq_iff_eq_outside {α : Type*} {N : ℕ} {y₁ y₂ : Fin N → α} {t : Fin N} :
    leaveOneOut y₁ t = leaveOneOut y₂ t ↔ ∀ s : Fin N, s ≠ t → y₁ s = y₂ s := by
  refine ⟨fun heq s hst ↦ ?_, fun hall ↦ funext fun i ↦ ?_⟩
  · have hs₁ := congrFun (fillLoo_leaveOneOut y₁ t) s
    have hs₂ := congrFun (fillLoo_leaveOneOut y₂ t) s
    have hne : s.1 ≠ t.1 := fun hv ↦ hst (Fin.ext hv)
    dsimp only [fillLoo] at hs₁ hs₂; rw [heq] at hs₁
    split_ifs at hs₁ hs₂ <;> exact hs₁.symm.trans hs₂
  · rw [leaveOneOut_apply, leaveOneOut_apply]; exact hall _ (by
      split_ifs <;> intro heq <;> have hv := congrArg Fin.val heq <;> dsimp only at hv <;> omega)

/-- Every hyperedge $e$ of `oneInclusionHypergraphOfSet W` has cardinality at most $m$ and
uniquely determines its coordinate $t : \mathrm{Fin}\,N$ and leave-one-out context
$u : \mathrm{Fin}\,(N - 1) \to \mathrm{Fin}\,m$. -/
theorem oneInclusionHypergraphOfSet_edge_unique_coord_context {N m : ℕ}
    {W : Set (Fin N → Fin m)} {e : Set (Fin N → Fin m)}
    (he : e ∈ E(oneInclusionHypergraphOfSet W)) :
    e.ncard ≤ m ∧
      ∃! p : Fin N × (Fin (N - 1) → Fin m), e = {y ∈ W | leaveOneOut y p.1 = p.2} := by
  obtain ⟨_, h2, t, u, rfl⟩ := mem_oneInclusionHypergraphOfSet_edgeSet.mp he
  let E := {y ∈ W | leaveOneOut y t = u}; change 2 ≤ E.ncard at h2
  have hfin : E.Finite := Set.toFinite E
  have hrank : E.ncard ≤ m := by
    let _ := hfin.fintype
    have hcard := Fintype.card_le_of_injective (fun y : E ↦ y.1 t) fun y₁ y₂ hfy ↦ Subtype.ext <|
      by rw [← fillLoo_leaveOneOut y₁.1 t, ← fillLoo_leaveOneOut y₂.1 t, y₁.2.2, y₂.2.2]
         exact congrArg (fillLoo u t) hfy
    rwa [Fintype.card_fin, ← Set.Finite.card_toFinset hfin, ← Set.ncard_eq_toFinset_card E hfin]
      at hcard
  refine ⟨hrank, ⟨(t, u), rfl, ?_⟩⟩; rintro ⟨t', u'⟩ heq
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := (Set.one_lt_ncard hfin).mp (by omega : 1 < E.ncard)
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hne
  have hy₁' : y₁ ∈ {y ∈ W | leaveOneOut y t' = u'} := heq ▸ hy₁
  have hy₂' : y₂ ∈ {y ∈ W | leaveOneOut y t' = u'} := heq ▸ hy₂
  have hs_t : s₀ = t :=
    by_contra fun h ↦ hs₀ (leaveOneOut_eq_iff_eq_outside.mp (hy₁.2.trans hy₂.2.symm) s₀ h)
  have hs_t' : s₀ = t' :=
    by_contra fun h ↦ hs₀ (leaveOneOut_eq_iff_eq_outside.mp (hy₁'.2.trans hy₂'.2.symm) s₀ h)
  have htt' : t' = t := hs_t'.symm.trans hs_t; subst htt'
  exact Prod.ext rfl (hy₁'.2.symm.trans hy₁.2)

private lemma det_realizable_eq_of_feature_eq {N : ℕ} {X Y : Type*}
    {Θ : Set (CondHypothesis X Y)} {x : Fin N → X} {y : Fin N → Y} (hy : IsRealizable Θ x y)
    {s t : Fin N} (hxt : x s = x t) : y s = y t := by
  obtain ⟨θ, _, hall⟩ := det_isRealizable_iff_forall_weights_eq_one.mp hy
  exact stdSimplex_eq_of_weights_eq_one (hxt ▸ hall s) (hall t)

/-- At any coordinate $t$ witnessing a hyperedge of `oneInclusionHypergraph Θ x`, the feature
$x_t$ is distinct from $x_s$ for all $s \ne t$. -/
theorem oneInclusionHypergraph_feature_ne_of_mem_edgeSet {N m : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X (Fin m))} {x : Fin N → X}
    {e : Set (Fin N → Fin m)} (he : e ∈ E(oneInclusionHypergraph Θ x))
    {t : Fin N} {u : Fin (N - 1) → Fin m}
    (het : e = {y | IsRealizable Θ x y ∧ leaveOneOut y t = u})
    {s : Fin N} (hst : s ≠ t) : x s ≠ x t := by
  rw [oneInclusionHypergraph_def] at he
  obtain ⟨_, h2, _⟩ := mem_oneInclusionHypergraphOfSet_edgeSet.mp he
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ :=
    (Set.one_lt_ncard (Set.toFinite e)).mp (by omega : 1 < e.ncard)
  rw [het] at hy₁ hy₂; have hout := leaveOneOut_eq_iff_eq_outside.mp (hy₁.2.trans hy₂.2.symm)
  have hyt_ne : y₁ t ≠ y₂ t := fun heq ↦ hne <| funext fun r ↦
    if hrt : r = t then hrt ▸ heq else hout r hrt
  exact fun hxeq ↦ hyt_ne ((det_realizable_eq_of_feature_eq hy₁.1 hxeq).symm.trans
    ((hout s hst).trans (det_realizable_eq_of_feature_eq hy₂.1 hxeq)))

/-- Sub-hypergraph maximal average degree bound on `oneInclusionHypergraph Θ x`: every nonempty
subset $W$ of realizable outcome sequences induces a one-inclusion hypergraph of average degree at
most $\mu$. -/
def HasSubhypergraphAvgDegreeLe {N m : ℕ} {X : Type*}
    (Θ : Set (CondHypothesis X (Fin m))) (x : Fin N → X) (μ : ℝ) : Prop :=
  ∀ W : Set (Fin N → Fin m), W.Nonempty → W ⊆ {y | IsRealizable Θ x y} →
    hypergraphAvgDegree (oneInclusionHypergraphOfSet W) ≤ μ

/-- Unapplied definitional equality for `HasSubhypergraphAvgDegreeLe`. -/
theorem hasSubhypergraphAvgDegreeLe_def {N m : ℕ} {X : Type*}
    (Θ : Set (CondHypothesis X (Fin m))) (x : Fin N → X) (μ : ℝ) :
    HasSubhypergraphAvgDegreeLe Θ x μ =
      (∀ W : Set (Fin N → Fin m), W.Nonempty → W ⊆ {y | IsRealizable Θ x y} →
        hypergraphAvgDegree (oneInclusionHypergraphOfSet W) ≤ μ) := by ext; exact Iff.rfl

/-- Characterization of `HasSubhypergraphAvgDegreeLe`. -/
@[simp]
theorem hasSubhypergraphAvgDegreeLe_iff {N m : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X (Fin m))} {x : Fin N → X} {μ : ℝ} :
    HasSubhypergraphAvgDegreeLe Θ x μ ↔
      ∀ W : Set (Fin N → Fin m), W.Nonempty → W ⊆ {y | IsRealizable Θ x y} →
        hypergraphAvgDegree (oneInclusionHypergraphOfSet W) ≤ μ := Iff.rfl

private def peelOuter {N m : ℕ} (W : Set (Fin N → Fin m)) (μ : ℝ) : Set (Fin N → Fin m) :=
  {v ∈ W | ((oneInclusionHypergraphOfSet W).degree v : ℝ) ≤ μ}
private def peelRem {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (μ : ℝ) : ℕ → Set (Fin N → Fin m)
  | 0 => W₀
  | r + 1 => peelRem W₀ μ r \ peelOuter (peelRem W₀ μ r) μ
private def peelLayer {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (μ : ℝ) (r : ℕ) :
    Set (Fin N → Fin m) := peelOuter (peelRem W₀ μ r) μ
private lemma peelRem_antitone {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (μ : ℝ) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : peelRem W₀ μ r₂ ⊆ peelRem W₀ μ r₁ := by
  induction hr with | refl => exact Set.Subset.rfl | step _ ih => exact Set.sdiff_subset.trans ih
private lemma peelLayer_eq_of_mem {N m : ℕ} {W₀ : Set (Fin N → Fin m)} {μ : ℝ}
    {v : Fin N → Fin m} {r₁ r₂ : ℕ} (h₁ : v ∈ peelLayer W₀ μ r₁)
    (h₂ : v ∈ peelLayer W₀ μ r₂) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact ((peelRem_antitone W₀ μ hlt h₂.1).2 h₁).elim
  · rfl
  · exact ((peelRem_antitone W₀ μ hgt h₁.1).2 h₂).elim
private lemma peelOuter_nonempty {N m : ℕ} {W : Set (Fin N → Fin m)} (hW : W.Nonempty) {μ : ℝ}
    (havg : hypergraphAvgDegree (oneInclusionHypergraphOfSet W) ≤ μ) :
    (peelOuter W μ).Nonempty := by
  have hfin : (V(oneInclusionHypergraphOfSet W)).Finite :=
    by rw [oneInclusionHypergraphOfSet_vertexSet]; exact Set.toFinite W
  let F := hfin.toFinset
  have hFne : F.Nonempty :=
    (Set.Finite.toFinset_nonempty hfin).mpr (by rwa [oneInclusionHypergraphOfSet_vertexSet])
  rw [hypergraphAvgDegree_of_finite _ hfin,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hFne.card_pos.ne'] at havg
  by_contra hemp
  have hgt : ∀ v ∈ F, μ < ((oneInclusionHypergraphOfSet W).degree v : ℝ) := fun v hv ↦ by
    by_contra hle; refine hemp ⟨v, ?_, not_lt.mp hle⟩
    simpa [oneInclusionHypergraphOfSet_vertexSet] using (Set.Finite.mem_toFinset hfin).mp hv
  have hsum := Finset.sum_lt_sum_of_nonempty hFne hgt
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith [(div_le_iff₀ (Nat.cast_pos.mpr hFne.card_pos)).mp havg]
private lemma exists_peelLayer_of_avgDegreeLe {N m : ℕ} {X : Type*}
    {Θ : Set (CondHypothesis X (Fin m))} {x : Fin N → X} {μ : ℝ}
    (hμ : HasSubhypergraphAvgDegreeLe Θ x μ) {v : Fin N → Fin m}
    (hv : v ∈ {y | IsRealizable Θ x y}) :
    ∃ r : ℕ, v ∈ peelLayer {y | IsRealizable Θ x y} μ r := by
  let W₀ : Set (Fin N → Fin m) := {y | IsRealizable Θ x y}
  have hcard_dec : ∀ r : ℕ, peelRem W₀ μ r = ∅ ∨ (peelRem W₀ μ r).ncard + r ≤ W₀.ncard := by
    intro r; induction r with
    | zero => right; simp [peelRem]
    | succ r ih =>
      rcases ih with hemp | hle
      · left; simp [peelRem, hemp]
      · by_cases hne : (peelRem W₀ μ r).Nonempty
        · obtain ⟨w, hw⟩ := peelOuter_nonempty hne
            (hasSubhypergraphAvgDegreeLe_iff.mp hμ _ hne (peelRem_antitone W₀ μ (Nat.zero_le r)))
          have hlt := Set.ncard_lt_ncard
            ⟨Set.sdiff_subset, fun hsub ↦ (hsub hw.1).2 hw⟩ (Set.toFinite _)
          change (peelRem W₀ μ r \ peelOuter (peelRem W₀ μ r) μ).ncard < _ at hlt
          right; change (peelRem W₀ μ r \ peelOuter (peelRem W₀ μ r) μ).ncard + (r + 1) ≤ _; omega
        · left; simp [peelRem, Set.not_nonempty_iff_eq_empty.mp hne]
  have haux : ∀ k : ℕ, v ∉ peelRem W₀ μ k → ∃ r < k, v ∈ peelLayer W₀ μ r := by
    intro k; induction k with
    | zero => exact fun hnot ↦ (hnot hv).elim
    | succ k ih =>
      intro hnot; by_cases hvk : v ∈ peelRem W₀ μ k
      · exact ⟨k, Nat.lt_succ_self k, by by_contra hnl; exact hnot ⟨hvk, hnl⟩⟩
      · obtain ⟨r, hrk, hvr⟩ := ih hvk; exact ⟨r, Nat.lt_succ_of_lt hrk, hvr⟩
  obtain ⟨r, _, hvr⟩ := haux (W₀.ncard + 1)
    (by simp [(hcard_dec (W₀.ncard + 1)).resolve_right (by omega)])
  exact ⟨r, hvr⟩
private def vertexLayer {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (μ : ℝ) (y : Fin N → Fin m) : ℕ :=
  sInf {r : ℕ | y ∈ peelLayer W₀ μ r}
private def fiberActive {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (t : Fin N)
    (u : Fin (N - 1) → Fin m) : Finset (Fin m) :=
  by classical exact Finset.univ.filter fun k ↦ fillLoo u t k ∈ W₀
private def fiberMaxLvl {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (μ : ℝ) (t : Fin N)
    (u : Fin (N - 1) → Fin m) : ℕ :=
  (fiberActive W₀ t u).sup fun k ↦ vertexLayer W₀ μ (fillLoo u t k)
private def fiberTop {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (μ : ℝ) (t : Fin N)
    (u : Fin (N - 1) → Fin m) : Finset (Fin m) :=
  (fiberActive W₀ t u).filter fun k ↦ vertexLayer W₀ μ (fillLoo u t k) = fiberMaxLvl W₀ μ t u
private def fiberLow {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (μ : ℝ) (t : Fin N)
    (u : Fin (N - 1) → Fin m) : Finset (Fin m) :=
  (fiberActive W₀ t u).filter fun k ↦ ¬ vertexLayer W₀ μ (fillLoo u t k) = fiberMaxLvl W₀ μ t u
private lemma fiberTop_nonempty {N m : ℕ} {W₀ : Set (Fin N → Fin m)} {μ : ℝ} {t : Fin N}
    {u : Fin (N - 1) → Fin m} (hA : (fiberActive W₀ t u).Nonempty) :
    (fiberTop W₀ μ t u).Nonempty :=
  let ⟨k, hkA, hkm⟩ :=
    Finset.exists_mem_eq_sup (fiberActive W₀ t u) hA fun k ↦ vertexLayer W₀ μ (fillLoo u t k)
  ⟨k, Finset.mem_filter.mpr ⟨hkA, hkm.symm⟩⟩
private lemma card_fiberTop_add_fiberLow_le {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (μ : ℝ)
    (t : Fin N) (u : Fin (N - 1) → Fin m) : #(fiberTop W₀ μ t u) + #(fiberLow W₀ μ t u) ≤ m := by
  rw [fiberTop, fiberLow, Finset.card_filter_add_card_filter_not]
  exact (Finset.card_le_univ _).trans (by simp)
private def fiberWeight {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (μ : ℝ)
    (t : Fin N) (u : Fin (N - 1) → Fin m) (j : Fin m) : ℝ :=
  let C := fiberTop W₀ μ t u; let B := fiberLow W₀ μ t u
  let den : ℝ := ((m - 1 : ℕ) : ℝ) * (N : ℝ)
  if (fiberActive W₀ t u).Nonempty then
    (if j ∈ C then (1 - (#B : ℝ) / den) / (#C : ℝ) else 0) + (if j ∈ B then 1 / den else 0)
  else (m : ℝ)⁻¹
private lemma fiberWeight_nonneg {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (μ : ℝ) (hm : 2 ≤ m)
    (hN : 2 ≤ N) (t : Fin N) (u : Fin (N - 1) → Fin m) (j : Fin m) :
    0 ≤ fiberWeight W₀ μ t u j := by
  dsimp only [fiberWeight]; by_cases hAne : (fiberActive W₀ t u).Nonempty
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hAne).elim]
    refine add_nonneg ?_ (by split_ifs <;> positivity)
    split_ifs with hjC
    · have hCB := card_fiberTop_add_fiberLow_le W₀ μ t u
      have hBle : (#(fiberLow W₀ μ t u) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        have := (fiberTop_nonempty (μ := μ) hAne).card_pos
        exact_mod_cast (by omega : #(fiberLow W₀ μ t u) ≤ m - 1)
      have hden : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) * (N : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact div_nonneg (sub_nonneg.mpr ((div_le_one hden).mpr (by nlinarith))) (Nat.cast_nonneg _)
    · norm_num
  · rw [ite_eq_right_iff.mpr fun heq ↦ (hAne heq).elim]; positivity
private lemma fiberWeight_sum {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (μ : ℝ) (hm : 2 ≤ m)
    (t : Fin N) (u : Fin (N - 1) → Fin m) : ∑ j : Fin m, fiberWeight W₀ μ t u j = 1 := by
  dsimp only [fiberWeight]; by_cases hAne : (fiberActive W₀ t u).Nonempty
  · have hCpos : (0 : ℝ) < (#(fiberTop W₀ μ t u) : ℝ) :=
      Nat.cast_pos.mpr (fiberTop_nonempty (μ := μ) hAne).card_pos
    simp only [hAne, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hCpos.ne', mul_one_div]; ring
  · simp [hAne, (Nat.cast_pos.mpr (by omega : 0 < m)).ne']
private def fiberPeelingSimplex {N m : ℕ} (W₀ : Set (Fin N → Fin m)) (μ : ℝ) (hm : 2 ≤ m)
    (hN : 2 ≤ N) (t : Fin N) (u : Fin (N - 1) → Fin m) : StdSimplex ℝ (Fin m) :=
  mkStdSimplex (fiberWeight W₀ μ t u) (fiberWeight_nonneg W₀ μ hm hN t u)
    (fiberWeight_sum W₀ μ hm t u)

/-- Recursive outer-layer hypergraph peeling learner for a deterministic multi-class hypothesis
class $\Theta$ on $x : \mathrm{Fin}\,N \to X$ ($m \ge 2$, $N \ge 2$). -/
def hypergraphPeelingLearner {N m : ℕ} {X : Type*}
    (Θ : Set (CondHypothesis X (Fin m))) (x : Fin N → X) (μ : ℝ) (hm : 2 ≤ m) (hN : 2 ≤ N) :
    LooLearner N X (Fin m) := fun x₀ z ↦ by
  classical
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact if hrep : ∃ i : Fin (N - 1), (z i).1 = x₀ then diracSimplex (z hrep.choose).2
    else if ht : ∃ t : Fin N, x t = x₀ ∧ leaveOneOut x t = Prod.fst ∘ z then
      fiberPeelingSimplex {y | IsRealizable Θ x y} μ hm hN ht.choose (Prod.snd ∘ z)
    else uniformSimplex (Fin m)

private lemma fiberPeelingSimplex_weight_ge {N m : ℕ} {W₀ : Set (Fin N → Fin m)} {μ : ℝ}
    (hm : 2 ≤ m) (hN : 2 ≤ N) (hallW : ∀ v ∈ W₀, ∃ r : ℕ, v ∈ peelLayer W₀ μ r)
    {v : Fin N → Fin m} (hv : v ∈ W₀) {r : ℕ} (hvr : v ∈ peelLayer W₀ μ r) (t : Fin N) :
    (2 ≤ ({y ∈ peelRem W₀ μ r | leaveOneOut y t = leaveOneOut v t}).ncard ∧
        1 / (((m - 1 : ℕ) : ℝ) * (N : ℝ)) ≤
          (fiberPeelingSimplex W₀ μ hm hN t (leaveOneOut v t)).weights (v t)) ∨
      1 - 1 / (N : ℝ) ≤ (fiberPeelingSimplex W₀ μ hm hN t (leaveOneOut v t)).weights (v t) := by
  let u := leaveOneOut v t; let A := fiberActive W₀ t u
  let C := fiberTop W₀ μ t u; let B := fiberLow W₀ μ t u
  let lvl : Fin m → ℕ := fun j ↦ vertexLayer W₀ μ (fillLoo u t j)
  have hmemA : ∀ j : Fin m, j ∈ A ↔ fillLoo u t j ∈ W₀ := fun j ↦ by
    classical simp [A, fiberActive]
  have hvt_mem : v t ∈ A := (hmemA (v t)).mpr (by rw [fillLoo_leaveOneOut v t]; exact hv)
  have hAne : A.Nonempty := ⟨v t, hvt_mem⟩
  have hlvl_mem : ∀ j ∈ A, fillLoo u t j ∈ peelLayer W₀ μ (lvl j) := fun j hj ↦
    Nat.sInf_mem (s := {r' : ℕ | fillLoo u t j ∈ peelLayer W₀ μ r'}) (hallW _ ((hmemA j).mp hj))
  have hlvl_vt : lvl (v t) = r := by
    have hm1 := hlvl_mem (v t) hvt_mem
    rw [fillLoo_leaveOneOut v t] at hm1; exact peelLayer_eq_of_mem hm1 hvr
  have htwo_of_ne : ∀ j₁ ∈ A, r ≤ lvl j₁ → j₁ ≠ v t →
      2 ≤ ({y ∈ peelRem W₀ μ r | leaveOneOut y t = u}).ncard := fun j₁ hj₁ hrj₁ hne ↦ by
    let S := {y ∈ peelRem W₀ μ r | leaveOneOut y t = u}
    have hneq : fillLoo u t j₁ ≠ v := fun heq ↦ by
      have ht := congrFun heq t; dsimp only [fillLoo] at ht
      split_ifs at ht <;> first | exact hne ht | omega
    have hsub : ({fillLoo u t j₁, v} : Set (Fin N → Fin m)) ⊆ S := by
      rintro y (rfl | rfl)
      · exact ⟨peelRem_antitone W₀ μ hrj₁ (hlvl_mem j₁ hj₁).1, leaveOneOut_fillLoo u t j₁⟩
      · exact ⟨hvr.1, rfl⟩
    linarith [Set.ncard_pair hneq, Set.ncard_le_ncard hsub (Set.toFinite S)]
  have hCne : C.Nonempty := fiberTop_nonempty hAne
  have hCB := card_fiberTop_add_fiberLow_le W₀ μ t u
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) * (N : ℝ) := mul_pos hm1_pos hN_pos
  rw [fiberPeelingSimplex, mkStdSimplex_weights_apply]; dsimp only [fiberWeight]
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hAne).elim]
  by_cases hvtC : v t ∈ C
  · have hvtB : v t ∉ B := fun hB ↦ (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hvtC).2
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hvtC).elim,
      ite_eq_right_iff.mpr fun hmem ↦ (hvtB hmem).elim, add_zero]
    by_cases hC1 : #C = 1
    · right; have hC1' : #(fiberTop W₀ μ t u) = 1 := hC1
      have hBleR : (#(fiberLow W₀ μ t u) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : #(fiberLow W₀ μ t u) ≤ m - 1)
      rw [hC1', Nat.cast_one, div_one]
      have hdiv : (#(fiberLow W₀ μ t u) : ℝ) / (((m - 1 : ℕ) : ℝ) * (N : ℝ)) ≤ 1 / (N : ℝ) :=
        (div_le_div_iff₀ hden_pos hN_pos).mpr (by nlinarith)
      linarith
    · left; have hCpos_nat : 0 < #C := hCne.card_pos
      obtain ⟨j₁, hj₁C, hj₁ne⟩ := Finset.exists_mem_ne (by omega : 1 < #C) (v t)
      have hvt_lvl : lvl (v t) = A.sup lvl := (Finset.mem_filter.mp hvtC).2
      have hj₁_lvl : lvl j₁ = A.sup lvl := (Finset.mem_filter.mp hj₁C).2
      refine ⟨htwo_of_ne j₁ (Finset.mem_filter.mp hj₁C).1 (by omega) hj₁ne, ?_⟩
      have hCB_le : (#C : ℝ) + (#B : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (N : ℝ) := by
        have h2 : 2 * (m - 1) ≤ N * (m - 1) := Nat.mul_le_mul_right (m - 1) hN
        have h3 : m ≤ 2 * (m - 1) := by omega
        exact_mod_cast hCB.trans (by nlinarith : m ≤ (m - 1) * N)
      have hdiv := (div_le_one hden_pos).mpr hCB_le
      rw [add_div] at hdiv; rw [le_div_iff₀ (Nat.cast_pos.mpr hCpos_nat), one_div_mul_eq_div]
      linarith
  · have hvtB : v t ∈ B :=
      Finset.mem_filter.mpr ⟨hvt_mem, fun hmem ↦ hvtC (Finset.mem_filter.mpr ⟨hvt_mem, hmem⟩)⟩
    rw [ite_eq_right_iff.mpr fun hmem ↦ (hvtC hmem).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot hvtB).elim, zero_add]
    left; refine ⟨?_, le_rfl⟩; obtain ⟨j₁, hj₁C⟩ := hCne
    have hle_sup : lvl (v t) ≤ A.sup lvl := Finset.le_sup (f := lvl) hvt_mem
    have hj₁_lvl : lvl j₁ = A.sup lvl := (Finset.mem_filter.mp hj₁C).2
    exact htwo_of_ne j₁ (Finset.mem_filter.mp hj₁C).1 (by omega) (fun heq ↦ hvtC (heq ▸ hj₁C))

/-- Non-asymptotic minimax leave-one-out regret bound for multi-class deterministic hypothesis
classes under sub-hypergraph average degree at most $\mu$:
$R^*_{\mathrm{loo}}(x^N, \Theta) \le \frac{\mu \log((m - 1) N)}{N} - \log(1 - 1 / N)$. -/
theorem multiclass_hypergraph_avg_degree_nonasymptotic {N m : ℕ} {X : Type*} (hm : 2 ≤ m)
    (hN : 2 ≤ N) {μ : ℝ} {Θ : Set (CondHypothesis X (Fin m))}
    (hdet : IsDeterministicClass Θ) (hΘ : Θ.Nonempty) {x : Fin N → X}
    (hdeg : HasSubhypergraphAvgDegreeLe Θ x μ) :
    minimaxLooRegretReal x Θ ≤
      μ * Real.log (((m - 1 : ℕ) : ℝ) * (N : ℝ)) / (N : ℝ) - Real.log (1 - 1 / (N : ℝ)) := by
  classical
  have hN1 : 1 ≤ N := by omega
  let Bound : ℝ :=
    μ * Real.log (((m - 1 : ℕ) : ℝ) * (N : ℝ)) / (N : ℝ) - Real.log (1 - 1 / (N : ℝ))
  suffices hE : minimaxLooRegret x Θ ≤ (Bound : EReal) by
    rwa [← (det_minimaxLooRegret_coe_toReal hN1 hdet hΘ x).1, EReal.coe_le_coe_iff] at hE
  let q := hypergraphPeelingLearner Θ x μ hm hN
  let W₀ : Set (Fin N → Fin m) := {y | IsRealizable Θ x y}
  have hallW : ∀ w ∈ W₀, ∃ r : ℕ, w ∈ peelLayer W₀ μ r :=
    fun _ hw ↦ exists_peelLayer_of_avgDegreeLe hdeg hw
  rw [minimaxLooRegret_def]; refine iInf_le_of_le q ?_
  rw [worstCaseLooRegret_def, iSup_le_iff]; intro v
  by_cases hv : IsRealizable Θ x v
  · obtain ⟨r, hvr⟩ := hallW v hv
    let wt : Fin N → ℝ := fun t ↦ (q (x t) (leaveOneOut (pairedSeq x v) t)).weights (v t)
    have hwt_cases : ∀ t : Fin N,
        (2 ≤ ({y ∈ peelRem W₀ μ r | leaveOneOut y t = leaveOneOut v t}).ncard ∧
          1 / (((m - 1 : ℕ) : ℝ) * (N : ℝ)) ≤ wt t) ∨ 1 - 1 / (N : ℝ) ≤ wt t := fun t ↦ by
      let z := leaveOneOut (pairedSeq x v) t
      have hz_fst : Prod.fst ∘ z = leaveOneOut x t := funext fun i ↦ by simp [z]
      have hz_snd : Prod.snd ∘ z = leaveOneOut v t := funext fun i ↦ by simp [z]
      by_cases hrep : ∃ i : Fin (N - 1), (z i).1 = x t
      · right; have hq_eq : q (x t) z = diracSimplex (v t) := by
          dsimp only [q, hypergraphPeelingLearner]; rw [dite_eq_left hrep]
          let i₁ := hrep.choose
          let s₁ : Fin N := ⟨if i₁.1 < t.1 then i₁.1 else i₁.1 + 1, by split_ifs <;> omega⟩
          have hzs₁ : z i₁ = (x s₁, v s₁) := by simp [z, s₁, leaveOneOut_apply, pairedSeq_apply]
          exact congrArg diracSimplex ((congrArg Prod.snd hzs₁).trans
            (det_realizable_eq_of_feature_eq hv ((congrArg Prod.fst hzs₁).symm.trans
              hrep.choose_spec)))
        change 1 - 1 / (N : ℝ) ≤ (q (x t) z).weights (v t)
        rw [hq_eq, diracSimplex_weights_self]; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      · have ht_ex : ∃ t' : Fin N, x t' = x t ∧ leaveOneOut x t' = Prod.fst ∘ z :=
          ⟨t, rfl, hz_fst.symm⟩
        have hq_eq : q (x t) z = fiberPeelingSimplex W₀ μ hm hN t (leaveOneOut v t) := by
          dsimp only [q, hypergraphPeelingLearner]; rw [dite_eq_right hrep, dite_eq_left ht_ex]
          have ht_eq : ht_ex.choose = t := by
            by_contra hne
            have hval_ne : ht_ex.choose.1 ≠ t.1 := fun hv' ↦ hne (Fin.ext hv')
            let idx : Fin (N - 1) :=
              ⟨if ht_ex.choose.1 < t.1 then ht_ex.choose.1 else ht_ex.choose.1 - 1,
                by have := ht_ex.choose.2; split_ifs <;> omega⟩
            exact hrep ⟨idx, ((congrFun hz_fst idx).trans (by
              rw [leaveOneOut_apply]; exact congrArg x (Fin.ext (by
                dsimp only [idx]; split_ifs <;> omega)))).trans ht_ex.choose_spec.1⟩
          rw [ht_eq, hz_snd]
        change _ ∧ _ ≤ (q (x t) z).weights (v t) ∨ _ ≤ (q (x t) z).weights (v t)
        rw [hq_eq]; exact fiberPeelingSimplex_weight_ge hm hN hallW hv hvr t
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) * (N : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) hN_pos
    have h1N_pos : 0 < 1 - 1 / (N : ℝ) := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hN2]
    have hwt_pos : ∀ t : Fin N, 0 < wt t := fun t ↦ (hwt_cases t).elim
      (fun h ↦ lt_of_lt_of_le (div_pos zero_lt_one hden_pos) h.2) (lt_of_lt_of_le h1N_pos)
    rw [det_looRegret_eq_of_realizable hN1 hdet hv q hwt_pos, EReal.coe_le_coe_iff]
    let D : Finset (Fin N) := Finset.univ.filter fun t ↦ wt t < 1 - 1 / (N : ℝ)
    have hD_prop : ∀ t ∈ D,
        2 ≤ ({y ∈ peelRem W₀ μ r | leaveOneOut y t = leaveOneOut v t}).ncard ∧
        1 / (((m - 1 : ℕ) : ℝ) * (N : ℝ)) ≤ wt t := fun t ht ↦
      (hwt_cases t).resolve_right (not_le.mpr (Finset.mem_filter.mp ht).2)
    have hD_card_le : (#D : ℝ) ≤ μ := by
      let H_r := oneInclusionHypergraphOfSet (peelRem W₀ μ r)
      have hinc_fin : (H_r.incEdges v).Finite := Set.toFinite _
      let g : D → H_r.incEdges v := fun t ↦
        ⟨{y ∈ peelRem W₀ μ r | leaveOneOut y t.1 = leaveOneOut v t.1},
          Hypergraph.mem_incEdges_iff.mpr ⟨mem_oneInclusionHypergraphOfSet_edgeSet.mpr
            ⟨fun _ h ↦ h.1, (hD_prop t.1 t.2).1, t.1, leaveOneOut v t.1, rfl⟩, ⟨hvr.1, rfl⟩⟩⟩
      have hginj : Function.Injective g := fun t₁ t₂ hgt ↦ Subtype.ext <| by
        obtain ⟨_, p, _, hp_uniq⟩ := oneInclusionHypergraphOfSet_edge_unique_coord_context
          ((Hypergraph.mem_incEdges_iff.mp (g t₁).2).1)
        exact (Prod.mk.inj <| (hp_uniq (t₁.1, leaveOneOut v t₁.1) rfl).trans
          (hp_uniq (t₂.1, leaveOneOut v t₂.1) (congrArg Subtype.val hgt)).symm).1
      let _ := hinc_fin.fintype
      have hcard := Fintype.card_le_of_injective g hginj
      rw [Fintype.card_coe, ← Set.Finite.card_toFinset hinc_fin,
        ← Set.ncard_eq_toFinset_card _ hinc_fin, ← Hypergraph.degree_def] at hcard
      exact (Nat.cast_le.mpr hcard).trans hvr.2
    have hlog_den_nn : 0 ≤ Real.log (((m - 1 : ℕ) : ℝ) * (N : ℝ)) := Real.log_nonneg (by
      have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith)
    have hsumD : ∑ t ∈ D, -Real.log (wt t) ≤ μ * Real.log (((m - 1 : ℕ) : ℝ) * (N : ℝ)) := by
      refine le_trans (Finset.sum_le_card_nsmul D (fun t ↦ -Real.log (wt t)) _ fun t ht ↦ ?_)
        (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hD_card_le hlog_den_nn)
      have hle := Real.log_le_log (div_pos zero_lt_one hden_pos) (hD_prop t ht).2
      rw [one_div, Real.log_inv] at hle; linarith
    have hsumDc : ∑ t ∈ Finset.univ \ D, -Real.log (wt t) ≤
        (N : ℝ) * (-Real.log (1 - 1 / (N : ℝ))) := by
      refine le_trans (Finset.sum_le_card_nsmul (Finset.univ \ D) (fun t ↦ -Real.log (wt t)) _
        fun t ht ↦ neg_le_neg <| Real.log_le_log h1N_pos <| not_lt.mp fun hlt ↦
          (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩)) ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ (Finset.univ \ D)).trans (by simp))
        (neg_nonneg.mpr (Real.log_nonpos h1N_pos.le
          (by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity])))
    rw [← Finset.sum_sdiff (Finset.subset_univ D), add_comm]
    exact (mul_le_mul_of_nonneg_left (add_le_add hsumD hsumDc) (by positivity)).trans
      (le_of_eq (by dsimp only [Bound]; field_simp [hN_pos.ne']; ring))
  · rw [det_looRegret_eq_bot_of_not_realizable hN1 hdet hv q]; exact bot_le

/-- For $m = 1$, every nonempty deterministic hypothesis class has zero minimax leave-one-out
regret. -/
theorem multiclass_minimaxLooRegretReal_one {N : ℕ} {X : Type*} (hN : 1 ≤ N)
    {Θ : Set (CondHypothesis X (Fin 1))} (hdet : IsDeterministicClass Θ) (hΘ : Θ.Nonempty)
    (x : Fin N → X) : minimaxLooRegretReal x Θ = 0 := by
  obtain ⟨hcoe, _⟩ := det_minimaxLooRegret_coe_toReal hN hdet hΘ x
  have hle := minimaxLooRegret_le_log_card hN x Θ
  rw [Fintype.card_fin, Nat.cast_one, Real.log_one, ← hcoe] at hle
  linarith [EReal.coe_nonpos.mp hle]

/-- Asymptotic multi-class one-inclusion hypergraph regret bound: for every $m \ge 1$ and
$\mu \ge 0$, there exists $r(N) = o(\log N / N)$ depending only on $(m, \mu)$ such that for all
deterministic nonempty $\Theta$, $N \ge 2$, and $x : \mathrm{Fin}\,N \to X$ satisfying
`HasSubhypergraphAvgDegreeLe Θ x μ`,
$R^*_{\mathrm{loo}}(x^N, \Theta) \le \frac{\mu \log N}{N} + r(N)$. -/
theorem multiclass_hypergraph_avg_degree_regret_bound {m : ℕ} {X : Type*} (hm : 1 ≤ m)
    {μ : ℝ} (hμ0 : 0 ≤ μ) {Θ : Set (CondHypothesis X (Fin m))}
    (hdet : IsDeterministicClass Θ) (hΘ : Θ.Nonempty) :
    ∃ r : ℕ → ℝ,
      r =o[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → X), HasSubhypergraphAvgDegreeLe Θ x μ →
        minimaxLooRegretReal x Θ ≤ μ * Real.log (N : ℝ) / (N : ℝ) + r N := by
  by_cases hm1 : m = 1
  · subst hm1; refine ⟨fun _ ↦ 0, Asymptotics.isLittleO_zero _ _, fun N hN x _ ↦ ?_⟩
    rw [multiclass_minimaxLooRegretReal_one (by omega) hdet hΘ x, add_zero]
    exact div_nonneg (mul_nonneg hμ0 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))))
      (by positivity)
  · have hm2 : 2 ≤ m := by omega
    let r : ℕ → ℝ := fun N ↦
      if 2 ≤ N then μ * Real.log ((m - 1 : ℕ) : ℝ) / (N : ℝ) - Real.log (1 - 1 / (N : ℝ)) else 0
    refine ⟨r, ?_, fun N hN x hdeg ↦ ?_⟩
    · rw [Asymptotics.isLittleO_iff_tendsto']
      · have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        have ht1 : Tendsto (fun N : ℕ ↦ μ * Real.log ((m - 1 : ℕ) : ℝ) / Real.log (N : ℝ))
            Filter.atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog_top
        have ht2 : Tendsto
            (fun N : ℕ ↦ (-Real.log (1 - 1 / (N : ℝ)) * (N : ℝ)) / Real.log (N : ℝ))
            Filter.atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (tendsto_const_nhds (x := (2 : ℝ)).div_atTop hlog_top) ?_ ?_ <;>
            filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
          · have h1N : 0 < 1 - 1 / (N : ℝ) := by
              have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
              linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) this]
            exact div_nonneg (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos h1N.le
              (by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]))) (by positivity))
              (by linarith [two_mul_log_ge_one_of_ge_three hN3])
          · have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
            have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
            have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
            have hub : -Real.log (1 - 1 / (N : ℝ)) ≤ 1 / ((N : ℝ) - 1) := by
              rw [show 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) by field_simp,
                ← Real.log_inv, inv_div]
              exact (Real.log_le_sub_one_of_pos (div_pos hNpos hNm1)).trans
                (le_of_eq (by field_simp; ring))
            exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hub hNpos.le).trans
              (by rw [one_div_mul_eq_div, div_le_iff₀ hNm1]; linarith))
              (by linarith [two_mul_log_ge_one_of_ge_three hN3])
        have ht12 := ht1.add ht2; rw [add_zero] at ht12; refine ht12.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_pos : 0 < Real.log (N : ℝ) := by linarith [two_mul_log_ge_one_of_ge_three hN3]
        dsimp only [r]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (by omega)).elim]
        field_simp [hNpos.ne', hlog_pos.ne']; ring
      · filter_upwards [Filter.eventually_ge_atTop 3] with N hN3 hzero
        exact absurd hzero (div_pos (by linarith [two_mul_log_ge_one_of_ge_three hN3])
          (Nat.cast_pos.mpr (by omega))).ne'
    · have hbd := multiclass_hypergraph_avg_degree_nonasymptotic hm2 hN hdet hΘ hdeg
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [r]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hN).elim]
      rw [Real.log_mul hm1_pos.ne' hNpos.ne'] at hbd; linarith [show
        μ * (Real.log ((m - 1 : ℕ) : ℝ) + Real.log (N : ℝ)) / (N : ℝ) =
        μ * Real.log (N : ℝ) / (N : ℝ) + μ * Real.log ((m - 1 : ℕ) : ℝ) / (N : ℝ) by ring]

end Papers.arxiv_2511_12718
