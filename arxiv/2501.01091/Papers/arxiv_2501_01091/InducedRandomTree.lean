module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai,
   Yu-Liang Wu, "Projected Spread Models", arXiv:2501.01091, https://arxiv.org/abs/2501.01091.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2501_01091.Examples
public import Papers.arxiv_2501_01091.RandomTree

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Induced Random `1`-Spread Processes over Potential `k`-Patterns

This module formalizes the induced random `1`-spread model `\{\mathbf{Z}^{[k]}_n\}_{n \ge 0}` over
`\mathbf{B}^{[k]}` (`PotentialPattern p k`) for `1 \le k`, the associated `0`-block projected
process `\{\mathbf{Z}^{[k],\Phi}_n\}_{n \ge 0}`, the bounded-degree `j \log j` integrability bound,
almost-sure population conservation and initial-state decomposition, and the concrete two-type `1`-
and `2`-pattern tree realizations from *Projected Spread Models* (`arXiv:2501.01091v1`).

## Main declarations

* `Papers.arxiv_2501_01091.inducedTreeFiltration`, `inducedTreePop`, `InducedChoice`,
  `inducedChoicePMF`, `inducedChoicePMF_toMeasure`, `inducedChildPattern`, `inducedSpreadOffspring`,
  `isStochasticSubstitutionProcess_inducedTreePop`, `offspringMeanMatrix_inducedOne_apply`.
* `Papers.arxiv_2501_01091.inducedProjectedTreePop`, `ae_inducedProjectedTreePop_eq_card`.
* `Papers.arxiv_2501_01091.sum_inducedSpreadOffspring_le`, `inducedSpreadOffspring_le`,
  `summable_and_tsum_inducedSpread_mul_log_le`, `condIntegral_inducedTreePop_one_mul_log_eq`,
  `condIntegral_inducedTreePop_one_mul_log_le`.
* `Papers.arxiv_2501_01091.ae_sum_inducedTreePop_eq_sum_treePop`,
  `sum_inducedProjectedTreePop_eq_sum_inducedTreePop`,
  `ae_inducedProjectedTreePop_sum_eq_sum_treePop`, `pairwiseDisjoint_inducedTreePop_zero_single`,
  `ae_treePop_zero_iff_existsUnique_potentialPatternAt`.
* `Papers.arxiv_2501_01091.exR1TreeProbs`, `exR1Pot1Equiv`, `card_potentialPattern_exR1_one`,
  `exR1Good2`, `patternOccurProb_exR1Good2`, `exR1Bad2`, `patternOccurProb_exR1Bad2`,
  `offspringMeanMatrix_exR1_induced_eq`, `exR2_initial_probs`.

## Source correspondence

* `arXiv:2501.01091v1`, Sections 3.2 (Examples 3.3–3.4, Lemma 3.5, Theorem 3.6) and 4.2.2.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2501_01091/Errata.lean`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2501_01091

/-! ### 1. Induced random `1`-spread model `\{\mathbf{Z}^{[k]}_n\}_{n \ge 0}` -/

section InducedSpreadProcess

/-- Shifted depth filtration `(randomTreeFiltration d B (n + k))_{n \ge 0}` for `inducedTreePop`. -/
def inducedTreeFiltration (d : ℕ) (B : Type*) (k : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (RandomTreeSample d B)) where
  seq n := randomTreeFiltration d B (n + k)
  mono' _ _ hmn := (randomTreeFiltration d B).mono (Nat.add_le_add_right hmn k)
  le' n := (randomTreeFiltration d B).le (n + k)

/-- Definitional unfolding of `inducedTreeFiltration` at generation `n`. -/
theorem inducedTreeFiltration_def (d : ℕ) (B : Type*) (k n : ℕ) :
    inducedTreeFiltration d B k n = randomTreeFiltration d B (n + k) := by rfl

/-- Evaluation of `inducedTreeFiltration` at generation `n`. -/
@[simp] theorem inducedTreeFiltration_apply (d : ℕ) (B : Type*) (k n : ℕ) :
    inducedTreeFiltration d B k n = randomTreeFiltration d B (n + k) := by rfl

/-- Generation-`n` population count vector `\mathbf{Z}^{[k]}_n(\omega)` of potential `k`-patterns
`η : PotentialPattern p k` realized along `sigmaShell d n`. -/
def inducedTreePop {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k n : ℕ) (ω : RandomTreeSample d B)
    (η : PotentialPattern p k) : ℕ :=
  ((sigmaShell d n).filter fun u ↦ realizedSubpatternOpt k ω u = some η.1).card

/-- Definitional unfolding of `inducedTreePop`. -/
theorem inducedTreePop_def {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k n : ℕ) (ω : RandomTreeSample d B) :
    inducedTreePop p k n ω = fun η ↦
      ((sigmaShell d n).filter fun u ↦ realizedSubpatternOpt k ω u = some η.1).card := by rfl

/-- Coordinatewise evaluation of `inducedTreePop`. -/
@[simp, grind =] theorem inducedTreePop_apply {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k n : ℕ) (ω : RandomTreeSample d B)
    (η : PotentialPattern p k) :
    inducedTreePop p k n ω η =
      ((sigmaShell d n).filter fun u ↦ realizedSubpatternOpt k ω u = some η.1).card := by rfl

/-- `inducedTreePop p k 0 ω = Pi.single η 1` iff `realizedSubpatternOpt k ω 1 = some η.1`. -/
theorem inducedTreePop_zero_eq_single_iff {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (ω : RandomTreeSample d B)
    (η : PotentialPattern p k) :
    inducedTreePop p k 0 ω = Pi.single η 1 ↔ realizedSubpatternOpt k ω 1 = some η.1 := by
  have hcard (η' : PotentialPattern p k) :
      inducedTreePop p k 0 ω η' = if realizedSubpatternOpt k ω 1 = some η'.1 then 1 else 0 := by
    rw [inducedTreePop_apply, sigmaShell_zero]
    by_cases h : realizedSubpatternOpt k ω 1 = some η'.1 <;> simp [Finset.filter_singleton, h]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval := congrFun h η; rw [hcard η, Pi.single_eq_same] at hval
    split_ifs at hval with h1; exact h1
  · ext η'; rw [hcard η', h]; by_cases hη : η' = η
    · subst hη; simp
    · simp [Pi.single_eq_of_ne hη, show η.1 ≠ η'.1 from fun heq ↦ hη (Subtype.ext heq.symm)]

/-- Under `randomTreeMeasure (PMF.pure b₀) p`, the initial probability that `inducedTreePop p k 0`
equals `Pi.single η 1` is `patternOccurProb p η.1` when `η.1.root = b₀` and `0` otherwise. -/
theorem randomTreeMeasure_pure_inducedTreePop_zero_eq_single {d : ℕ} {B : Type*} [Fintype B]
    [DecidableEq B] (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (b₀ : B)
    (η : PotentialPattern p k) :
    randomTreeMeasure (PMF.pure b₀) p {ω | inducedTreePop p k 0 ω = Pi.single η 1} =
      if η.1.root = b₀ then patternOccurProb p η.1 else 0 := by
  rw [show {ω : RandomTreeSample d B | inducedTreePop p k 0 ω = Pi.single η 1} =
      {ω | realizedSubpatternOpt k ω 1 = some η.1} by
    ext ω; exact inducedTreePop_zero_eq_single_iff p k ω η]
  split_ifs with hroot
  · subst hroot; rw [patternOccurProb_def]
  · refine measure_mono_null (fun ω hω ↦ ?_) ?_ (t := (fun ω ↦ ω none) ⁻¹' ({⟨b₀⟩}ᶜ : Set _))
    · rw [mem_ofPred_eq, realizedSubpatternOpt_eq_some_iff] at hω
      have h1 := hω 1 (one_mem_deltaLe d k)
      rw [mul_one, realizedLabel_one, rootLabel_def, TreePattern.label_one, Option.some.injEq] at h1
      exact fun hnone ↦ hroot (h1.symm.trans (congrArg RootSymbol.val hnone))
    · rw [← Measure.map_apply (measurable_pi_apply none) (measurableSet_singleton _).compl,
        randomTreeMeasure_def, Measure.infinitePi_map_eval, treeCoordMeasure_none, PMF.pure_map,
        PMF.toMeasure_pure, Measure.dirac_apply' _ (measurableSet_singleton _).compl,
        Set.indicator_of_notMem (by simp)]

/-- Independent `1`-pattern choice table over boundary shell nodes `w ∈ sigmaShell d k` and `b : B`
driving one transition step of `inducedTreePop p k`. -/
@[expose] def InducedChoice (d : ℕ) (B : Type*) (k : ℕ) : Type _ :=
  ↥(sigmaShell d k) → ∀ b : B, RootedOnePattern d B b

instance instFiniteInducedChoice {d : ℕ} {B : Type*} [Finite B] {k : ℕ} :
    Finite (InducedChoice d B k) :=
  inferInstanceAs (Finite (↥(sigmaShell d k) → ∀ b : B, RootedOnePattern d B b))
instance instFintypeInducedChoice {d : ℕ} {B : Type*} [Fintype B] {k : ℕ} :
    Fintype (InducedChoice d B k) := Fintype.ofFinite _
instance instDecidableEqInducedChoice {d : ℕ} {B : Type*} {k : ℕ} :
    DecidableEq (InducedChoice d B k) := Classical.decEq _
instance instMeasurableSpaceInducedChoice {d : ℕ} {B : Type*} {k : ℕ} :
    MeasurableSpace (InducedChoice d B k) :=
  inferInstanceAs (MeasurableSpace (↥(sigmaShell d k) → ∀ b : B, RootedOnePattern d B b))

private lemma singleton_inducedChoice_eq {d k : ℕ} {B : Type*} (ch : InducedChoice d B k) :
    ({ch} : Set (InducedChoice d B k)) = Set.univ.pi fun w ↦ Set.univ.pi fun b ↦ {ch w b} := by
  ext f; exact ⟨fun h w _ b _ ↦ by rw [Set.mem_singleton_iff.mp h]; rfl, fun h ↦
    Set.mem_singleton_iff.mpr (funext fun w ↦ funext fun b ↦
      Set.mem_singleton_iff.mp (h w trivial b trivial))⟩

instance instMeasurableSingletonClassInducedChoice {d : ℕ} {B : Type*} [Countable B] {k : ℕ} :
    MeasurableSingletonClass (InducedChoice d B k) :=
  ⟨fun ch ↦ singleton_inducedChoice_eq ch ▸
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _⟩
instance instDiscreteMeasurableSpaceInducedChoice {d : ℕ} {B : Type*} [Finite B] {k : ℕ} :
    DiscreteMeasurableSpace (InducedChoice d B k) :=
  ⟨fun s ↦ by
    rw [show s = ⋃ ch ∈ s, ({ch} : Set (InducedChoice d B k)) by ext f; simp]
    exact MeasurableSet.biUnion (Set.to_countable s) fun ch _ ↦ measurableSet_singleton ch⟩

private lemma sum_prod_inducedChoice {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) :
    ∑ ch : InducedChoice d B k, ∏ w : ↥(sigmaShell d k), ∏ b : B, p b (ch w b) = 1 := by
  classical
  let F₁ : Fintype (↥(sigmaShell d k) → ∀ b : B, RootedOnePattern d B b) := instFintypeInducedChoice
  change @Finset.sum (↥(sigmaShell d k) → ∀ b : B, RootedOnePattern d B b) _ _
    (@Finset.univ _ F₁) (fun ch ↦ ∏ w : ↥(sigmaShell d k), ∏ b : B, p b (ch w b)) = 1
  rw [Subsingleton.elim F₁ Pi.instFintype]
  exact (Fintype.prod_sum (fun (_ : ↥(sigmaShell d k)) (g : ∀ b : B, RootedOnePattern d B b) ↦
    ∏ b : B, p b (g b))).symm.trans <| Finset.prod_eq_one fun _ _ ↦
    (Fintype.prod_sum (fun b q ↦ p b q)).symm.trans <|
      Finset.prod_eq_one fun b _ ↦ (tsum_fintype _).symm.trans (p b).tsum_coe

/-- Product `PMF` on `InducedChoice d B k` assigning independent law `p b` to each `(w, b)`. -/
def inducedChoicePMF {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) : PMF (InducedChoice d B k) :=
  PMF.ofFintype (fun ch ↦ ∏ w : ↥(sigmaShell d k), ∏ b : B, p b (ch w b))
    (sum_prod_inducedChoice p k)

/-- Pointwise evaluation of `inducedChoicePMF` as the product over `sigmaShell d k × B`. -/
@[simp] theorem inducedChoicePMF_apply {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (ch : InducedChoice d B k) :
    inducedChoicePMF p k ch = ∏ w : ↥(sigmaShell d k), ∏ b : B, p b (ch w b) :=
  PMF.ofFintype_apply (sum_prod_inducedChoice p k) ch

private lemma measure_inducedChoice_ext {d : ℕ} {B : Type*} [Finite B] {k : ℕ}
    {ν₁ ν₂ : Measure (InducedChoice d B k)}
    (h : ∀ ch : InducedChoice d B k, ν₁ {ch} = ν₂ {ch}) : ν₁ = ν₂ := by
  refine Measure.ext fun s _ ↦ ?_
  have hs : s = ⋃ ch ∈ s, ({ch} : Set (InducedChoice d B k)) := by ext f; simp
  have hdisj : s.PairwiseDisjoint (fun ch : InducedChoice d B k ↦ ({ch} : Set _)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hs, measure_biUnion (Set.to_countable s) hdisj (fun ch _ ↦ measurableSet_singleton ch),
    measure_biUnion (Set.to_countable s) hdisj (fun ch _ ↦ measurableSet_singleton ch)]
  exact tsum_congr fun ch ↦ h ch.1

/-- `(inducedChoicePMF p k).toMeasure` coincides with iterated `Measure.pi` of `(p b).toMeasure`. -/
theorem inducedChoicePMF_toMeasure {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) :
    (inducedChoicePMF p k).toMeasure =
      Measure.pi fun _ : ↥(sigmaShell d k) ↦ Measure.pi fun b : B ↦ (p b).toMeasure := by
  refine measure_inducedChoice_ext fun ch ↦ ?_
  rw [(inducedChoicePMF p k).toMeasure_apply_singleton ch (measurableSet_singleton ch),
    inducedChoicePMF_apply, singleton_inducedChoice_eq ch]
  let ch' : ↥(sigmaShell d k) → ∀ b : B, RootedOnePattern d B b := ch
  change _ = (Measure.pi fun _ : ↥(sigmaShell d k) ↦ Measure.pi fun b : B ↦ (p b).toMeasure)
    (Set.univ.pi fun w ↦ Set.univ.pi fun b ↦ {ch' w b})
  rw [Measure.pi_pi]; refine Finset.prod_congr rfl fun w _ ↦ ?_; rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun b _ ↦
    ((p b).toMeasure_apply_singleton (ch w b) (measurableSet_singleton _)).symm

private lemma dropLast_mul_of_eq {d : ℕ} (v : FreeMonoid (Fin d)) (j : Fin d) :
    FreeMonoid.ofList (v * FreeMonoid.of j).toList.dropLast = v :=
  FreeMonoid.ext_iff.mpr (by simp [FreeMonoid.toList_mul, FreeMonoid.toList_of])
private lemma getLast_mul_of_eq {d : ℕ} (v : FreeMonoid (Fin d)) (j : Fin d)
    (hne : (v * FreeMonoid.of j).toList ≠ []) : (v * FreeMonoid.of j).toList.getLast hne = j := by
  simp [show (v * FreeMonoid.of j).toList = v.toList ++ [j] by
    simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]]

/-- Child `k`-pattern in direction `i : Fin d` determined by parent `k`-pattern `η` (`1 ≤ k`),
proof `hi : (η.label (FreeMonoid.of i)).isSome`, and boundary choice table `ch`. -/
def inducedChildPattern {d k : ℕ} {B : Type*} (hk : 1 ≤ k) (η : TreePattern d k B)
    (ch : InducedChoice d B k) (i : Fin d) (hi : (η.label (FreeMonoid.of i)).isSome) :
    TreePattern d k B where
  label g :=
    if wordLen g < k then η.label (FreeMonoid.of i * g)
    else if hgk : wordLen g = k then
      have hne : g.toList ≠ [] := by
        intro hnil; rw [wordLen_def, hnil, List.length_nil] at hgk; omega
      have hw : FreeMonoid.of i * FreeMonoid.ofList g.toList.dropLast ∈ sigmaShell d k := by
        rw [mem_sigmaShell, wordLen_mul, wordLen_of, wordLen_ofList, List.length_dropLast,
          ← wordLen_def, hgk]; omega
      match η.label (FreeMonoid.of i * FreeMonoid.ofList g.toList.dropLast) with
      | none => none
      | some b => (ch ⟨FreeMonoid.of i * FreeMonoid.ofList g.toList.dropLast, hw⟩ b).1.label
          (FreeMonoid.of (g.toList.getLast hne))
    else none
  root_isSome := by have h0 : 0 < k := hk; simpa [wordLen_one, h0] using hi
  depth_le g _ hg := by
    by_cases hlt : wordLen g < k
    · exact hlt.le
    · simp only [hlt, ↓reduceIte] at hg; split_ifs at hg with heq; exact heq.le
  prefix_closed v j hv := by
    have hlen : wordLen (v * FreeMonoid.of j) = wordLen v + 1 := by simp
    by_cases hlt : wordLen (v * FreeMonoid.of j) < k
    · have hv_lt : wordLen v < k := by omega
      simp only [hlt, hv_lt, ↓reduceIte, ← mul_assoc] at hv ⊢
      exact η.prefix_closed (FreeMonoid.of i * v) j hv
    · simp only [hlt, ↓reduceIte] at hv; by_cases heq : wordLen (v * FreeMonoid.of j) = k
      · simp only [heq, ↓reduceDIte] at hv; have hv_lt : wordLen v < k := by omega
        simp only [hv_lt, ↓reduceIte]
        cases hlab :
            η.label (FreeMonoid.of i * FreeMonoid.ofList (v * FreeMonoid.of j).toList.dropLast) with
        | none => rw [hlab] at hv; simp at hv
        | some b => rw [dropLast_mul_of_eq v j] at hlab; simp [hlab]
      · simp only [heq, ↓reduceDIte] at hv; simp at hv

/-- On nodes strictly shallower than `k`, `inducedChildPattern` shifts `η.label` by `i`. -/
@[simp] theorem inducedChildPattern_label_of_lt {d k : ℕ} {B : Type*} (hk : 1 ≤ k)
    (η : TreePattern d k B) (ch : InducedChoice d B k) (i : Fin d)
    (hi : (η.label (FreeMonoid.of i)).isSome) {g : FreeMonoid (Fin d)} (hg : wordLen g < k) :
    (inducedChildPattern hk η ch i hi).label g = η.label (FreeMonoid.of i * g) := by
  simp [inducedChildPattern, hg]

/-- On boundary nodes `v * FreeMonoid.of j` of depth `k`, `inducedChildPattern` reads `ch`. -/
theorem inducedChildPattern_label_mul_of_of_eq {d k : ℕ} {B : Type*} (hk : 1 ≤ k)
    (η : TreePattern d k B) (ch : InducedChoice d B k) (i : Fin d)
    (hi : (η.label (FreeMonoid.of i)).isSome) (v : FreeMonoid (Fin d)) (j : Fin d)
    (hv : wordLen v + 1 = k) :
    (inducedChildPattern hk η ch i hi).label (v * FreeMonoid.of j) =
      match η.label (FreeMonoid.of i * v) with
      | none => none
      | some b => (ch ⟨FreeMonoid.of i * v, mem_sigmaShell.mpr
          (by rw [wordLen_mul, wordLen_of]; omega)⟩ b).1.label (FreeMonoid.of j) := by
  have hgk : wordLen (v * FreeMonoid.of j) = k := by simp [hv]
  dsimp only [inducedChildPattern]; simp only [hgk, lt_irrefl, ↓reduceIte, ↓reduceDIte]
  have hne : (v * FreeMonoid.of j).toList ≠ [] := by
    intro hnil; rw [wordLen_def, hnil, List.length_nil] at hgk; omega
  simp only [dropLast_mul_of_eq v j, getLast_mul_of_eq v j hne]; cases η.label _ <;> rfl

/-- Offspring multiplicity vector `inducedSpreadOffspring p k hk η ch η₂` counting directions
`i : Fin d` where `η.1` has an alive child whose induced `k`-pattern under `ch` equals `η₂.1`. -/
def inducedSpreadOffspring {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (hk : 1 ≤ k)
    (η : PotentialPattern p k) (ch : InducedChoice d B k) (η₂ : PotentialPattern p k) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦
    if hi : (η.1.label (FreeMonoid.of i)).isSome then inducedChildPattern hk η.1 ch i hi = η₂.1
    else False).card

/-- Definitional unfolding of `inducedSpreadOffspring`. -/
theorem inducedSpreadOffspring_def {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (hk : 1 ≤ k)
    (η : PotentialPattern p k) (ch : InducedChoice d B k) :
    inducedSpreadOffspring p k hk η ch = fun η₂ ↦
      (Finset.univ.filter fun i : Fin d ↦
        if hi : (η.1.label (FreeMonoid.of i)).isSome then inducedChildPattern hk η.1 ch i hi = η₂.1
        else False).card := by rfl

/-- Componentwise evaluation of `inducedSpreadOffspring`. -/
@[simp, grind =]
theorem inducedSpreadOffspring_apply {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (hk : 1 ≤ k)
    (η : PotentialPattern p k) (ch : InducedChoice d B k) (η₂ : PotentialPattern p k) :
    inducedSpreadOffspring p k hk η ch η₂ =
      (Finset.univ.filter fun i : Fin d ↦
        if hi : (η.1.label (FreeMonoid.of i)).isSome then inducedChildPattern hk η.1 ch i hi = η₂.1
        else False).card := by rfl

private lemma exists_mul_of_of_wordLen_pos {d : ℕ} {g : FreeMonoid (Fin d)} (hg : 0 < wordLen g) :
    ∃ (v : FreeMonoid (Fin d)) (j : Fin d),
      g = v * FreeMonoid.of j ∧ wordLen v + 1 = wordLen g := by
  have hne : g.toList ≠ [] := by intro h; rw [wordLen_def, h] at hg; exact Nat.lt_irrefl 0 hg
  refine ⟨FreeMonoid.ofList g.toList.dropLast, g.toList.getLast hne,
    FreeMonoid.ext_iff.mpr (by simp [List.dropLast_append_getLast hne]), ?_⟩
  have hpos : 0 < g.toList.length := by rwa [wordLen_def] at hg
  rw [wordLen_ofList, wordLen_def, List.length_dropLast]; omega

private def sampleChoice {d k : ℕ} {B : Type*} (u : FreeMonoid (Fin d))
    (ω : RandomTreeSample d B) : InducedChoice d B k := fun w ↦ ω (some (u * w.1))

private lemma realizedSubpatternOpt_mul_of_eq_inducedChildPattern {d k : ℕ} {B : Type*}
    (hk : 1 ≤ k) (ω : RandomTreeSample d B) (u : FreeMonoid (Fin d)) {q : TreePattern d k B}
    (hu : realizedSubpatternOpt k ω u = some q) (i : Fin d)
    (hi : (q.label (FreeMonoid.of i)).isSome) :
    realizedSubpatternOpt k ω (u * FreeMonoid.of i) =
      some (inducedChildPattern hk q (sampleChoice u ω) i hi) := by
  rw [realizedSubpatternOpt_eq_some_iff] at hu ⊢; intro g hg
  rcases (mem_deltaLe.mp hg).lt_or_eq with hlt | heq
  · rw [inducedChildPattern_label_of_lt hk q (sampleChoice u ω) i hi hlt, mul_assoc]
    exact hu (FreeMonoid.of i * g) (mem_deltaLe.mpr (by simp; omega))
  · obtain ⟨v, j, rfl, hlen⟩ := exists_mul_of_of_wordLen_pos (by omega : 0 < wordLen g)
    rw [inducedChildPattern_label_mul_of_of_eq hk q (sampleChoice u ω) i hi v j (hlen.trans heq)]
    have huw := hu (FreeMonoid.of i * v) (mem_deltaLe.mpr (by simp; omega))
    rw [show u * FreeMonoid.of i * (v * FreeMonoid.of j) =
        u * (FreeMonoid.of i * v) * FreeMonoid.of j by simp [mul_assoc],
      realizedLabel_mul_of, huw]; cases q.label (FreeMonoid.of i * v) <;> rfl

private def inducedNodeType {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (u : FreeMonoid (Fin d))
    (ω : RandomTreeSample d B) : Option (PotentialPattern p k) :=
  match realizedSubpatternOpt k ω u with
  | none => none
  | some q =>
    let _ := Classical.propDecidable; if hq : IsPotentialPattern p q then some ⟨q, hq⟩ else none
private lemma inducedNodeType_eq_none_of_none {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (u : FreeMonoid (Fin d))
    (ω : RandomTreeSample d B) (h : realizedSubpatternOpt k ω u = none) :
    inducedNodeType p k u ω = none := by simp [inducedNodeType, h]
private lemma inducedNodeType_eq_some_iff {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (u : FreeMonoid (Fin d))
    (ω : RandomTreeSample d B) (η : PotentialPattern p k) :
    inducedNodeType p k u ω = some η ↔ realizedSubpatternOpt k ω u = some η.1 := by
  dsimp only [inducedNodeType]; cases hsub : realizedSubpatternOpt k ω u with
  | none => simp
  | some q =>
    dsimp only; split_ifs with hq
    · exact ⟨fun h ↦ congrArg (some ∘ Subtype.val) (Option.some.inj h),
        fun h ↦ congrArg some (Subtype.ext (Option.some.inj h))⟩
    · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd η.2 (Option.some.inj h ▸ hq)⟩

private lemma mul_left_inj_freeMonoid {d : ℕ} (u : FreeMonoid (Fin d)) :
    Function.Injective (fun w : FreeMonoid (Fin d) ↦ u * w) := fun _ _ h ↦
  FreeMonoid.ext_iff.mpr (List.append_cancel_left
    (by simpa only [FreeMonoid.toList_mul] using FreeMonoid.ext_iff.mp h))

private lemma map_choice_eq_inducedChoicePMF {d : ℕ} {B : Type*} [Fintype B] (p₀ : PMF B)
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (u : FreeMonoid (Fin d)) :
    (randomTreeMeasure p₀ p).map (sampleChoice (k := k) u) =
      (inducedChoicePMF p k).toMeasure := by
  classical
  have hm_ch : Measurable (sampleChoice (d := d) (k := k) (B := B) u) :=
    measurable_pi_iff.mpr fun w ↦ measurable_pi_apply (some (u * w.1))
  refine measure_inducedChoice_ext fun ch ↦ ?_
  rw [Measure.map_apply hm_ch (measurableSet_singleton ch),
    (inducedChoicePMF p k).toMeasure_apply_singleton ch (measurableSet_singleton ch),
    inducedChoicePMF_apply]
  let emb : ↥(sigmaShell d k) ↪ Option (FreeMonoid (Fin d)) :=
    ⟨fun w ↦ some (u * w.1),
      fun _ _ h ↦ Subtype.ext (mul_left_inj_freeMonoid u (Option.some.inj h))⟩
  let s : Finset (Option (FreeMonoid (Fin d))) := Finset.univ.map emb
  let t : ∀ idx : Option (FreeMonoid (Fin d)), Set (TreeCoord d B idx) := fun idx ↦
    match idx with
    | none => Set.univ
    | some x => if hx : ∃ w : ↥(sigmaShell d k), x = u * w.1 then
        Set.univ.pi fun b ↦ {ch (Classical.choose hx) b} else Set.univ
  have ht_eq (w : ↥(sigmaShell d k)) : t (some (u * w.1)) = Set.univ.pi fun b ↦ {ch w b} := by
    have hex : ∃ w' : ↥(sigmaShell d k), u * w.1 = u * w'.1 := ⟨w, rfl⟩
    simp only [t, hex, ↓reduceDIte]; rw [show Classical.choose hex = w from
      Subtype.ext (mul_left_inj_freeMonoid u (Classical.choose_spec hex)).symm]
  have hpre : sampleChoice u ⁻¹' ({ch} : Set (InducedChoice d B k)) = (s : Set _).pi t := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe]
    refine ⟨fun hω idx hidx ↦ ?_, fun hω ↦ funext fun w ↦ funext fun b ↦ ?_⟩
    · rcases Finset.mem_map.mp hidx with ⟨w, _, rfl⟩
      change ω (some (u * w.1)) ∈ t (some (u * w.1)); rw [ht_eq w]
      exact fun b _ ↦ Set.mem_singleton_iff.mpr (congrFun (congrFun hω w) b)
    · have hval : ω (some (u * w.1)) ∈ t (some (u * w.1)) :=
        hω (emb w) (Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩)
      rw [ht_eq w, Set.mem_univ_pi] at hval; exact Set.mem_singleton_iff.mp (hval b)
  have hmt : ∀ idx ∈ s, MeasurableSet (t idx) := fun idx hidx ↦ by
    rcases Finset.mem_map.mp hidx with ⟨w, _, rfl⟩
    change MeasurableSet (t (some (u * w.1))); rw [ht_eq w]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  rw [hpre, randomTreeMeasure_def, Measure.infinitePi_pi _ hmt, Finset.prod_map]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  change treeCoordMeasure p₀ p (some (u * w.1)) (t (some (u * w.1))) = _
  rw [treeCoordMeasure_some, ht_eq w, Measure.pi_pi]
  exact Finset.prod_congr rfl fun b _ ↦
    (p b).toMeasure_apply_singleton (ch w b) (measurableSet_singleton _)

/-- For `1 ≤ k`, `inducedTreePop p k` forms a multitype stochastic substitution process adapted to
`inducedTreeFiltration d B k` under `randomTreeMeasure p₀ p` with laws `inducedChoicePMF p k` and
`inducedSpreadOffspring p k hk`. -/
theorem isStochasticSubstitutionProcess_inducedTreePop {d : ℕ} {B : Type*} [Fintype B]
    [DecidableEq B] (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) {k : ℕ} (hk : 1 ≤ k) :
    IsStochasticSubstitutionProcess (inducedTreeFiltration d B k) (randomTreeMeasure p₀ p)
      (fun _ ↦ inducedChoicePMF p k) (inducedSpreadOffspring p k hk) (inducedTreePop p k) := by
  let coordSet (u : FreeMonoid (Fin d)) : Set (Option (FreeMonoid (Fin d))) :=
    (fun w : FreeMonoid (Fin d) ↦ some (u * w)) '' (sigmaShell d k : Set (FreeMonoid (Fin d)))
  refine isStochasticSubstitutionProcess_of_treeShell p₀ p (inducedTreeFiltration d B k)
    (fun _ ↦ inducedChoicePMF p k) (inducedSpreadOffspring p k hk)
    (fun _ u ω ↦ inducedNodeType p k u ω) (fun _ u _ ↦ sampleChoice u) (fun _ u ↦ coordSet u)
    (inducedTreePop p k)
    (fun t ω η ↦ by rw [inducedTreePop_apply]; congr 1; ext u; simp [inducedNodeType_eq_some_iff])
    (fun t u hu opt ↦ by
      have hlen : wordLen u + k ≤ t + k := by rw [mem_sigmaShell.mp hu]
      rw [inducedTreeFiltration_apply]; cases opt with
      | some η =>
        rw [show {ω : RandomTreeSample d B | inducedNodeType p k u ω = some η} =
            {ω | realizedSubpatternOpt k ω u = some η.1} by
          ext ω; exact inducedNodeType_eq_some_iff p k u ω η]
        exact measurableSet_realizedSubpatternOpt_eq hlen (some η.1)
      | none =>
        rw [show {ω : RandomTreeSample d B | inducedNodeType p k u ω = none} =
            (⋃ η : PotentialPattern p k, {ω | realizedSubpatternOpt k ω u = some η.1})ᶜ by
          ext ω; simp only [mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion,
            ← inducedNodeType_eq_some_iff]; cases inducedNodeType p k u ω <;> simp]
        exact (MeasurableSet.iUnion fun (η : PotentialPattern p k) ↦
          measurableSet_realizedSubpatternOpt_eq hlen (some η.1)).compl)
    (fun t ↦ by
      rw [inducedTreeFiltration_apply, randomTreeFiltration_def]
      refine biSup_mono fun idx hidx ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_iUnion, coordSet, Set.mem_image, Finset.mem_coe,
        mem_sigmaShell]
      rintro ⟨u, hu, w, hw, h_eq⟩; cases idx with
      | none => cases h_eq
      | some x =>
        injection h_eq with hx; subst hx; rw [mem_ofPred_eq] at hidx; dsimp only at hidx
        rw [wordLen_mul, hu, hw] at hidx; exact Nat.lt_irrefl (t + k) hidx)
    (fun t u₁ hu₁ u₂ hu₂ hne ↦ Set.disjoint_left.mpr fun idx h₁ h₂ ↦ by
      rcases h₁ with ⟨w₁, _, rfl⟩; rcases h₂ with ⟨w₂, _, h_eq⟩; injection h_eq with hmul
      have hlist : u₂.toList ++ w₂.toList = u₁.toList ++ w₁.toList := by
        simpa only [FreeMonoid.toList_mul] using FreeMonoid.ext_iff.mp hmul
      have hlen : u₂.toList.length = u₁.toList.length := by
        simp only [← wordLen_def, mem_sigmaShell.mp hu₁, mem_sigmaShell.mp hu₂]
      exact hne (FreeMonoid.ext_iff.mpr (List.append_inj hlist hlen).1.symm))
    (fun t u _ _ ↦ by
      let m_u := ⨆ idx ∈ coordSet u, MeasurableSpace.comap
        (fun ω : RandomTreeSample d B ↦ ω idx) (instMeasurableSpaceTreeCoord idx)
      exact (@measurable_pi_iff (RandomTreeSample d B) _ _ m_u _).mpr fun w ↦
        measurable_iff_comap_le.mpr (le_biSup (fun idx ↦ MeasurableSpace.comap
          (fun ω : RandomTreeSample d B ↦ ω idx) (instMeasurableSpaceTreeCoord idx))
            ⟨w.1, w.2, rfl⟩))
    (fun _ u _ _ ↦ map_choice_eq_inducedChoicePMF p₀ p k u) (fun t ↦ ?_)
  filter_upwards [ae_isPotentialPattern_of_realizedSubpatternOpt p₀ p k] with ω hpot
  ext η₂; rw [inducedTreePop_apply, card_filter_sigmaShell_succ, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; cases hsub : realizedSubpatternOpt k ω u with
  | none =>
    rw [inducedNodeType_eq_none_of_none p k u ω hsub]; dsimp only
    rw [Pi.zero_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _
    have hulab : realizedLabel ω u = none := (realizedSubpatternOpt_eq_none_iff k ω u).mp hsub
    have hchild : realizedSubpatternOpt k ω (u * FreeMonoid.of i) = none :=
      (realizedSubpatternOpt_eq_none_iff k ω (u * FreeMonoid.of i)).mpr
        (by rw [realizedLabel_mul_of, hulab])
    simp [hchild]
  | some q =>
    rw [(inducedNodeType_eq_some_iff p k u ω ⟨q, hpot u q hsub⟩).mpr hsub]
    trans (Finset.univ.filter fun i : Fin d ↦
      if hi : (q.label (FreeMonoid.of i)).isSome then
        inducedChildPattern hk q (sampleChoice u ω) i hi = η₂.1 else False).card
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : (q.label (FreeMonoid.of i)).isSome
      · simp only [hi, ↓reduceDIte,
          realizedSubpatternOpt_mul_of_eq_inducedChildPattern hk ω u hsub i hi, Option.some.injEq]
      · have hnone_u : realizedLabel ω (u * FreeMonoid.of i) = none :=
          ((realizedSubpatternOpt_eq_some_iff k ω u q).mp hsub (FreeMonoid.of i)
            (mem_deltaLe.mpr (by simp [hk]))).trans (Option.not_isSome_iff_eq_none.mp hi)
        rw [(realizedSubpatternOpt_eq_none_iff k ω _).mpr hnone_u]; simp [hi]
    · rfl

private lemma inducedChildPattern_one_eq {d : ℕ} {B : Type*} (η : TreePattern d 1 B)
    (ch : InducedChoice d B 1) (i : Fin d) (hi : (η.label (FreeMonoid.of i)).isSome) {b : B}
    (hb : η.label (FreeMonoid.of i) = some b) :
    inducedChildPattern le_rfl η ch i hi =
      (ch ⟨FreeMonoid.of i, mem_sigmaShell.mpr (wordLen_of i)⟩ b).1 := by
  refine TreePattern.ext_deltaLe fun g hg ↦ ?_
  rcases (mem_deltaLe.mp hg).lt_or_eq with hlt | heq
  · have hg1 : g = 1 := wordLen_eq_zero_iff.mp (by omega); subst hg1
    rw [inducedChildPattern_label_of_lt le_rfl η ch i hi (by simp), mul_one, hb,
      TreePattern.label_one, (ch _ b).2]
  · obtain ⟨v, j, rfl, hlen⟩ := exists_mul_of_of_wordLen_pos (by omega : 0 < wordLen g)
    have hv1 : v = 1 := wordLen_eq_zero_iff.mp (by omega); subst hv1
    simpa [hb] using inducedChildPattern_label_mul_of_of_eq le_rfl η ch i hi 1 j (by simp)

private lemma sum_inducedChoicePMF_filter_eval_eq {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ)
    (w₀ : ↥(sigmaShell d k)) (b₀ : B) (q₀ : RootedOnePattern d B b₀) :
    ∑ ch : InducedChoice d B k,
        (if (ch w₀ b₀).1 = q₀.1 then (inducedChoicePMF p k ch).toReal else 0) =
      (p b₀ q₀).toReal := by
  let evalCoord : InducedChoice d B k → RootedOnePattern d B b₀ := fun ch ↦ ch w₀ b₀
  have hm_ev : Measurable evalCoord := (measurable_pi_apply b₀).comp (measurable_pi_apply w₀)
  have hmap : (inducedChoicePMF p k).toMeasure.map evalCoord = (p b₀).toMeasure := by
    let π := Measure.pi fun _ : ↥(sigmaShell d k) ↦ Measure.pi fun b : B ↦ (p b).toMeasure
    have hπ : π.map (Function.eval b₀ ∘ Function.eval w₀) = (p b₀).toMeasure := by
      rw [← Measure.map_map (measurable_pi_apply b₀) (measurable_pi_apply w₀),
        (measurePreserving_eval
          (fun _ : ↥(sigmaShell d k) ↦ Measure.pi fun b : B ↦ (p b).toMeasure) w₀).map_eq,
        (measurePreserving_eval (fun b : B ↦ (p b).toMeasure) b₀).map_eq]
    exact (congrArg (Measure.map evalCoord) (inducedChoicePMF_toMeasure p k)).trans hπ
  have hsing := congrArg (fun ν : Measure (RootedOnePattern d B b₀) ↦ ν {q₀}) hmap
  rw [Measure.map_apply hm_ev (measurableSet_singleton q₀),
    (p b₀).toMeasure_apply_singleton q₀ (measurableSet_singleton q₀)] at hsing
  let S := Finset.univ.filter (fun ch : InducedChoice d B k ↦ (ch w₀ b₀).1 = q₀.1)
  have hpre : evalCoord ⁻¹' {q₀} = ⋃ ch ∈ S, ({ch} : Set (InducedChoice d B k)) := by
    ext ch; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, S, evalCoord]
    exact ⟨fun h ↦ ⟨ch, congrArg Subtype.val h, rfl⟩, fun ⟨_, hc, hce⟩ ↦ hce ▸ Subtype.ext hc⟩
  have hdisj : (S : Set _).PairwiseDisjoint (fun ch : InducedChoice d B k ↦ ({ch} : Set _)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hpre, measure_biUnion_finset hdisj (fun ch _ ↦ measurableSet_singleton ch)] at hsing
  simp_rw [(inducedChoicePMF p k).toMeasure_apply_singleton _ (measurableSet_singleton _)] at hsing
  have htr := congrArg ENNReal.toReal hsing
  rwa [ENNReal.toReal_sum (fun ch _ ↦ (inducedChoicePMF p k).apply_ne_top ch),
    Finset.sum_filter] at htr

/-- For `k = 1`, entry `(η₁, η₂)` of the induced offspring mean matrix equals the multiplicity of
`η₂.1.root` among the children of `η₁.1` times `(patternOccurProb p η₂.1).toReal`. -/
theorem offspringMeanMatrix_inducedOne_apply {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (η₁ η₂ : PotentialPattern p 1) :
    offspringMeanMatrix (fun _ ↦ inducedChoicePMF p 1)
      (inducedSpreadOffspring p 1 le_rfl) η₁ η₂ =
      (onePatternOffspring η₁.1 η₂.1.root : ℝ) * (patternOccurProb p η₂.1).toReal := by
  rw [offspringMeanMatrix_apply]
  have hcast (ch : InducedChoice d B 1) :
      (inducedSpreadOffspring p 1 le_rfl η₁ ch η₂ : ℝ) =
        ∑ i : Fin d, if hi : (η₁.1.label (FreeMonoid.of i)).isSome then
          if inducedChildPattern le_rfl η₁.1 ch i hi = η₂.1 then (1 : ℝ) else 0 else 0 := by
    rw [inducedSpreadOffspring_apply, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp_all
  simp_rw [hcast, Finset.mul_sum]; rw [Finset.sum_comm]
  have hdir (i : Fin d) :
      (∑ ch : InducedChoice d B 1, (inducedChoicePMF p 1 ch).toReal *
        (if hi : (η₁.1.label (FreeMonoid.of i)).isSome then
          if inducedChildPattern le_rfl η₁.1 ch i hi = η₂.1 then (1 : ℝ) else 0 else 0)) =
        if η₁.1.label (FreeMonoid.of i) = some η₂.1.root then (patternOccurProb p η₂.1).toReal
        else 0 := by
    by_cases hi : (η₁.1.label (FreeMonoid.of i)).isSome
    · simp only [hi, ↓reduceDIte]; obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hi
      simp_rw [inducedChildPattern_one_eq η₁.1 _ i hi hb]; rw [hb]; simp only [Option.some.injEq]
      by_cases hbr : b = η₂.1.root
      · subst hbr; simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
        have hsum := sum_inducedChoicePMF_filter_eval_eq p 1
          ⟨FreeMonoid.of i, mem_sigmaShell.mpr (wordLen_of i)⟩ η₂.1.root ⟨η₂.1, rfl⟩
        simpa only [patternOccurProb_one] using hsum
      · simp only [hbr, ↓reduceIte]; refine Finset.sum_eq_zero fun ch _ ↦ ?_
        refine mul_eq_zero_of_right _ ?_; split_ifs with h
        · exact absurd h (fun heq ↦ hbr ((ch _ b).2.symm.trans (congrArg TreePattern.root heq)))
        · rfl
    · simp [Option.not_isSome_iff_eq_none.mp hi]
  simp_rw [hdir, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, onePatternOffspring_apply]

end InducedSpreadProcess

/-! ### 2. Associated `0`-block projected process `\{\mathbf{Z}^{[k],\Phi}_n\}_{n \ge 0}` -/

section InducedProjectedProcess

/-- Generation-`n` population count vector `\mathbf{Z}^{[k],\Phi}_n(\omega)` obtained by applying a
`k`-block code `Φk : TreePattern d k B → A` on `PotentialPattern p k`. -/
def inducedProjectedTreePop {d : ℕ} {B A : Type*} [Fintype B] [DecidableEq B] [DecidableEq A]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (Φk : TreePattern d k B → A)
    (n : ℕ) (ω : RandomTreeSample d B) (a : A) : ℕ :=
  ∑ η ∈ Finset.univ.filter (fun η : PotentialPattern p k ↦ Φk η.1 = a), inducedTreePop p k n ω η

/-- Definitional unfolding of `inducedProjectedTreePop`. -/
theorem inducedProjectedTreePop_def {d : ℕ} {B A : Type*} [Fintype B] [DecidableEq B]
    [DecidableEq A] (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ)
    (Φk : TreePattern d k B → A) (n : ℕ) (ω : RandomTreeSample d B) :
    inducedProjectedTreePop p k Φk n ω = fun a ↦
      ∑ η ∈ Finset.univ.filter (fun η : PotentialPattern p k ↦ Φk η.1 = a),
        inducedTreePop p k n ω η := by rfl

/-- Coordinatewise evaluation of `inducedProjectedTreePop`. -/
@[simp, grind =] theorem inducedProjectedTreePop_apply {d : ℕ} {B A : Type*} [Fintype B]
    [DecidableEq B] [DecidableEq A] (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ)
    (Φk : TreePattern d k B → A) (n : ℕ) (ω : RandomTreeSample d B) (a : A) :
    inducedProjectedTreePop p k Φk n ω a =
      ∑ η ∈ Finset.univ.filter (fun η : PotentialPattern p k ↦ Φk η.1 = a),
        inducedTreePop p k n ω η := by rfl

/-- Almost surely under `randomTreeMeasure p₀ p`, `inducedProjectedTreePop p k Φk n ω a` equals the
number of generation-`n` nodes whose realized `k`-subpattern maps to `a` under `Φk`. -/
theorem ae_inducedProjectedTreePop_eq_card {d : ℕ} {B A : Type*} [Fintype B] [DecidableEq B]
    [DecidableEq A] (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ)
    (Φk : TreePattern d k B → A) :
    ∀ᵐ ω ∂(randomTreeMeasure p₀ p), ∀ (n : ℕ) (a : A),
      inducedProjectedTreePop p k Φk n ω a =
        ((sigmaShell d n).filter fun u ↦ (realizedSubpatternOpt k ω u).map Φk = some a).card := by
  classical
  filter_upwards [ae_isPotentialPattern_of_realizedSubpatternOpt p₀ p k] with ω hpot n a
  simp only [inducedProjectedTreePop_apply, inducedTreePop_apply]; rw [← Finset.card_biUnion]
  · congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨η, hΦ, hu, hsub⟩ ↦ ⟨hu, by simp [hsub, hΦ]⟩, fun ⟨hu, hmap⟩ ↦ ?_⟩
    cases hsub : realizedSubpatternOpt k ω u with
    | none => simp [hsub] at hmap
    | some q =>
      rw [hsub, Option.map_some, Option.some.injEq] at hmap
      exact ⟨⟨q, hpot u q hsub⟩, hmap, hu, rfl⟩
  · intro η₁ _ η₂ _ hne; exact Finset.disjoint_left.mpr fun u h₁ h₂ ↦ by
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (Subtype.ext (Option.some.inj (h₁.2.symm.trans h₂.2)))

end InducedProjectedProcess

/-! ### 3. Bounded-degree `j \log j` integrability bound -/

section BoundedDegreeJLogJ

/-- Across all target patterns `η₂ : PotentialPattern p k`, the total induced offspring count of
`η₁` under any choice table `ch` is at most the tree degree `d`. -/
theorem sum_inducedSpreadOffspring_le {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (hk : 1 ≤ k)
    (η₁ : PotentialPattern p k) (ch : InducedChoice d B k) :
    ∑ η₂ : PotentialPattern p k, inducedSpreadOffspring p k hk η₁ ch η₂ ≤ d := by
  simp only [inducedSpreadOffspring_apply]; rw [← Finset.card_biUnion]
  · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  · intro η₂ _ η₃ _ hne; exact Finset.disjoint_left.mpr fun i h₂ h₃ ↦ by
      simp only [Finset.mem_filter] at h₂ h₃; rcases h₂ with ⟨_, h₂⟩; rcases h₃ with ⟨_, h₃⟩
      split_ifs at h₂ h₃ with hi; exact hne (Subtype.ext (h₂.symm.trans h₃))

/-- Each component of `inducedSpreadOffspring p k hk η₁ ch` is bounded above by `d`. -/
theorem inducedSpreadOffspring_le {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (hk : 1 ≤ k)
    (η₁ : PotentialPattern p k) (ch : InducedChoice d B k) (η₂ : PotentialPattern p k) :
    inducedSpreadOffspring p k hk η₁ ch η₂ ≤ d :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ η₂)).trans
    (sum_inducedSpreadOffspring_le p k hk η₁ ch)

private lemma nat_mul_log_le_of_le {m d : ℕ} (hmd : m ≤ d) :
    (m : ℝ) * Real.log (m : ℝ) ≤ (d : ℝ) * Real.log (d : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, zero_mul]; rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · exact mul_nonneg (Nat.cast_nonneg d)
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0))
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
    have hmd_r : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
    exact mul_le_mul hmd_r (Real.log_le_log (by linarith) hmd_r)
      (Real.log_nonneg hm1) (Nat.cast_nonneg d)
private lemma sum_pmf_toReal_univ {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have h1 := congrArg ENNReal.toReal μ.tsum_coe
  rwa [tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ μ.apply_ne_top a), ENNReal.toReal_one] at h1

/-- Summability and `d \log d` upper bound for the `j \log j` expectation of
`inducedSpreadOffspring p k hk η₁ · η₂` under `inducedChoicePMF p k`. -/
theorem summable_and_tsum_inducedSpread_mul_log_le {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) {k : ℕ} (hk : 1 ≤ k)
    (η₁ η₂ : PotentialPattern p k) :
    Summable (fun ch : InducedChoice d B k ↦ (inducedChoicePMF p k ch).toReal *
        ((inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ) *
          Real.log (inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ))) ∧
      (∑' ch : InducedChoice d B k, (inducedChoicePMF p k ch).toReal *
        ((inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ) *
          Real.log (inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ))) ≤ (d : ℝ) * Real.log (d : ℝ) ∧
      (∑ ch : InducedChoice d B k, (inducedChoicePMF p k ch).toReal *
        ((inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ) *
          Real.log (inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ))) ≤ (d : ℝ) * Real.log (d : ℝ) := by
  have hsum_le :
      (∑ ch : InducedChoice d B k, (inducedChoicePMF p k ch).toReal *
        ((inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ) *
          Real.log (inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ))) ≤ (d : ℝ) * Real.log (d : ℝ) :=
    (Finset.sum_le_sum fun ch _ ↦ mul_le_mul_of_nonneg_left
      (nat_mul_log_le_of_le (inducedSpreadOffspring_le p k hk η₁ ch η₂))
        ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, sum_pmf_toReal_univ, one_mul])
  exact ⟨(hasSum_fintype _).summable, by rwa [tsum_fintype], hsum_le⟩

private lemma tsum_pmf_map_fintype_mul {α β : Type*} [Fintype α]
    (μ : PMF α) (g : α → β) (f : β → ℝ) :
    ∑' b : β, ((μ.map g) b).toReal * f b = ∑ a : α, (μ a).toReal * f (g a) := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.image g) fun b hb ↦ by
    have h0 : (μ.map g) b = 0 := by
      rw [PMF.map_apply, tsum_fintype]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [show b ≠ g a from fun h ↦ hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h.symm⟩)]
    simp [h0]]
  have hterm (b : β) : ((μ.map g) b).toReal = ∑ a : α, if b = g a then (μ a).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [μ.apply_ne_top])]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hterm, Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (g a) (fun b _ hba ↦ by simp [hba])
    (fun hga ↦ (hga (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)).elim)]; simp

/-- Conditional expectation identity for `Z^{[k]}_{1, η₂} \log Z^{[k]}_{1, η₂}` given the initial
event `{ω | inducedTreePop p k 0 ω = Pi.single η₁ 1}` of nonzero probability. -/
theorem condIntegral_inducedTreePop_one_mul_log_eq {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) {k : ℕ} (hk : 1 ≤ k)
    (η₁ η₂ : PotentialPattern p k)
    (h0 : randomTreeMeasure p₀ p {ω | inducedTreePop p k 0 ω = Pi.single η₁ 1} ≠ 0) :
    ∫ ω, (inducedTreePop p k 1 ω η₂ : ℝ) * Real.log (inducedTreePop p k 1 ω η₂ : ℝ)
        ∂((randomTreeMeasure p₀ p)[|{ω | inducedTreePop p k 0 ω = Pi.single η₁ 1}]) =
      ∑ ch : InducedChoice d B k, (inducedChoicePMF p k ch).toReal *
        ((inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ) *
          Real.log (inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ)) := by
  let A : Set (RandomTreeSample d B) := {ω | inducedTreePop p k 0 ω = Pi.single η₁ 1}
  let ν : Measure (RandomTreeSample d B) := (randomTreeMeasure p₀ p)[|A]
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure h0
  have hproc_μ := isStochasticSubstitutionProcess_inducedTreePop p₀ p hk
  have hm_single : MeasurableSet ({Pi.single η₁ 1} : Set (PotentialPattern p k → ℕ)) := by
    rw [show ({Pi.single η₁ (1 : ℕ)} : Set (PotentialPattern p k → ℕ)) =
        Set.univ.pi fun η ↦ {Pi.single η₁ 1 η} by ext x; simp [funext_iff]]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  have hA0 : MeasurableSet[inducedTreeFiltration d B k 0] A := (hproc_μ.adapted 0) hm_single
  have hproc_ν : IsStochasticSubstitutionProcess (inducedTreeFiltration d B k) ν
      (fun _ ↦ inducedChoicePMF p k) (inducedSpreadOffspring p k hk) (inducedTreePop p k) :=
    isStochasticSubstitutionProcess_cond hproc_μ hA0
  let f : (PotentialPattern p k → ℕ) → ℝ := fun y ↦ (y η₂ : ℝ) * Real.log (y η₂ : ℝ)
  have hf_meas : Measurable (fun ω ↦ f (inducedTreePop p k 1 ω)) := (measurable_of_countable f).comp
    ((hproc_μ.adapted 1).mono ((inducedTreeFiltration d B k).le 1) le_rfl)
  have hf_int : Integrable (fun ω ↦ f (inducedTreePop p k 1 ω)) ν := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable ((d : ℝ) * Real.log (d : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ f (inducedTreePop p k 1 ω) := by
      dsimp only [f]; rcases eq_or_ne (inducedTreePop p k 1 ω η₂) 0 with hz | hnz
      · rw [hz]; simp
      · exact mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnz))
    rw [Real.norm_of_nonneg hnn]; exact nat_mul_log_le_of_le
      (by rw [inducedTreePop_apply]; exact (Finset.card_filter_le _ _).trans_eq (by simp))
  let gStep : (PotentialPattern p k → ℕ) → ℝ := fun n ↦ ∑' y,
    (branchStepPMF (fun _ ↦ inducedChoicePMF p k) (inducedSpreadOffspring p k hk) n y).toReal * f y
  have hg_ae : (fun ω ↦ gStep (inducedTreePop p k 0 ω)) =ᵐ[ν] fun _ ↦ gStep (Pi.single η₁ 1) := by
    filter_upwards [ae_cond_mem ((inducedTreeFiltration d B k).le 0 A hA0)] with ω hω
    exact congrArg gStep hω
  have htower := setIntegral_comp_succ_eq hproc_ν
    (@MeasurableSet.univ _ (inducedTreeFiltration d B k 0)) f hf_int
    ((integrable_const (gStep (Pi.single η₁ 1))).congr hg_ae.symm)
  simp only [Measure.restrict_univ] at htower; change ∫ ω, f (inducedTreePop p k 1 ω) ∂ν = _
  rw [htower, integral_congr_ae hg_ae, integral_const, probReal_univ, one_smul]
  dsimp only [gStep, f]; rw [branchStepPMF_single_one, tsum_pmf_map_fintype_mul]

/-- Conditional `j \log j` expectation bound `≤ d \log d` for `inducedTreePop p k` (`1 ≤ k`) given
`inducedTreePop p k 0 = Pi.single η₁ 1` of nonzero probability. -/
theorem condIntegral_inducedTreePop_one_mul_log_le {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) {k : ℕ} (hk : 1 ≤ k)
    (η₁ η₂ : PotentialPattern p k)
    (h0 : randomTreeMeasure p₀ p {ω | inducedTreePop p k 0 ω = Pi.single η₁ 1} ≠ 0) :
    ∫ ω, (inducedTreePop p k 1 ω η₂ : ℝ) * Real.log (inducedTreePop p k 1 ω η₂ : ℝ)
        ∂((randomTreeMeasure p₀ p)[|{ω | inducedTreePop p k 0 ω = Pi.single η₁ 1}]) ≤
      (d : ℝ) * Real.log (d : ℝ) :=
  (condIntegral_inducedTreePop_one_mul_log_eq p₀ p hk η₁ η₂ h0).trans_le
    (summable_and_tsum_inducedSpread_mul_log_le p hk η₁ η₂).2.2

end BoundedDegreeJLogJ

/-! ### 4. Population conservation and initial-event partition -/

section PopulationConservation

/-- Almost surely under `randomTreeMeasure p₀ p`, the total generation-`n` population of
`inducedTreePop p k` coincides with the total generation-`n` population of `treePop d`. -/
theorem ae_sum_inducedTreePop_eq_sum_treePop {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) :
    ∀ᵐ ω ∂(randomTreeMeasure p₀ p), ∀ n : ℕ,
      ∑ η : PotentialPattern p k, inducedTreePop p k n ω η = ∑ b : B, treePop d n ω b := by
  classical
  filter_upwards [ae_isPotentialPattern_of_realizedSubpatternOpt p₀ p k] with ω hpot n
  simp only [inducedTreePop_apply, treePop_apply]; rw [← Finset.card_biUnion, ← Finset.card_biUnion]
  · congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    refine ⟨fun ⟨η, hu, hsub⟩ ↦ ?_, fun ⟨b, hu, hb⟩ ↦ ?_⟩
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
        (by rw [← realizedSubpatternOpt_isSome k ω u, hsub]; rfl); exact ⟨b, hu, hb⟩
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
        (by rw [realizedSubpatternOpt_isSome, hb]; rfl : (realizedSubpatternOpt k ω u).isSome)
      exact ⟨⟨q, hpot u q hq⟩, hu, hq⟩
  · intro b₁ _ b₂ _ hne; exact Finset.disjoint_left.mpr fun u h₁ h₂ ↦ by
      simp only [Finset.mem_filter] at h₁ h₂; exact hne (Option.some.inj (h₁.2.symm.trans h₂.2))
  · intro η₁ _ η₂ _ hne; exact Finset.disjoint_left.mpr fun u h₁ h₂ ↦ by
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (Subtype.ext (Option.some.inj (h₁.2.symm.trans h₂.2)))

/-- Summing `inducedProjectedTreePop p k Φk n ω` over `a : A` recovers `∑ η, inducedTreePop`. -/
theorem sum_inducedProjectedTreePop_eq_sum_inducedTreePop {d : ℕ} {B A : Type*} [Fintype B]
    [DecidableEq B] [Fintype A] [DecidableEq A] (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ)
    (Φk : TreePattern d k B → A) (n : ℕ) (ω : RandomTreeSample d B) :
    ∑ a : A, inducedProjectedTreePop p k Φk n ω a =
      ∑ η : PotentialPattern p k, inducedTreePop p k n ω η := by
  simp only [inducedProjectedTreePop_apply]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Almost surely under `randomTreeMeasure p₀ p`, `∑ a, inducedProjectedTreePop` equals
`∑ b, treePop d n ω b` for all `n : ℕ`. -/
theorem ae_inducedProjectedTreePop_sum_eq_sum_treePop {d : ℕ} {B A : Type*} [Fintype B]
    [DecidableEq B] [Fintype A] [DecidableEq A] (p₀ : PMF B)
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (Φk : TreePattern d k B → A) :
    ∀ᵐ ω ∂(randomTreeMeasure p₀ p), ∀ n : ℕ,
      ∑ a : A, inducedProjectedTreePop p k Φk n ω a = ∑ b : B, treePop d n ω b := by
  filter_upwards [ae_sum_inducedTreePop_eq_sum_treePop p₀ p k] with ω hω n
  rw [sum_inducedProjectedTreePop_eq_sum_inducedTreePop, hω n]

/-- For every `b₀ : B`, the initial events `{ω | inducedTreePop p k 0 ω = Pi.single η.1 1}` are
pairwise disjoint across `η : PotentialPatternAt p k b₀`. -/
theorem pairwiseDisjoint_inducedTreePop_zero_single {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (b₀ : B) :
    (Set.univ : Set (PotentialPatternAt p k b₀)).PairwiseDisjoint
      (fun η ↦ {ω : RandomTreeSample d B | inducedTreePop p k 0 ω = Pi.single η.1 1}) := by
  intro η₁ _ η₂ _ hne; refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
  have hval := congrFun ((h₁ : inducedTreePop p k 0 ω = _).symm.trans h₂) η₁.1
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (fun h ↦ hne (Subtype.ext h))] at hval
  exact one_ne_zero hval

/-- Almost surely under `randomTreeMeasure p₀ p`, for every `b₀ : B`, `treePop d 0 ω = Pi.single
b₀ 1` iff there exists a (unique) `η : PotentialPatternAt p k b₀` with
`inducedTreePop p k 0 ω = Pi.single η.1 1`. -/
theorem ae_treePop_zero_iff_existsUnique_potentialPatternAt {d : ℕ} {B : Type*} [Fintype B]
    [DecidableEq B] (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) :
    ∀ᵐ ω ∂(randomTreeMeasure p₀ p), ∀ b₀ : B,
      (treePop d 0 ω = Pi.single b₀ 1 ↔
        ∃! η : PotentialPatternAt p k b₀, inducedTreePop p k 0 ω = Pi.single η.1 1) ∧
      (treePop d 0 ω = Pi.single b₀ 1 ↔
        ∃ η : PotentialPatternAt p k b₀, inducedTreePop p k 0 ω = Pi.single η.1 1) := by
  filter_upwards [ae_isPotentialPattern_of_realizedSubpatternOpt p₀ p k] with ω hpot b₀
  have hex : treePop d 0 ω = Pi.single b₀ 1 ↔
      ∃ η : PotentialPatternAt p k b₀, inducedTreePop p k 0 ω = Pi.single η.1 1 := by
    rw [treePop_zero_eq_single_iff]; refine ⟨fun hroot ↦ ?_, fun ⟨η, hη⟩ ↦ ?_⟩
    · obtain ⟨q, hq_eq⟩ := Option.isSome_iff_exists.mp
        ((realizedSubpatternOpt_isSome k ω 1).trans (by simp))
      have hq_pot : IsPotentialPattern p q := hpot 1 q hq_eq
      have hl := (realizedSubpatternOpt_eq_some_iff k ω 1 q).mp hq_eq 1 (one_mem_deltaLe d k)
      rw [mul_one, realizedLabel_one, hroot, TreePattern.label_one, Option.some.injEq] at hl
      exact ⟨⟨⟨q, hq_pot⟩, hl.symm⟩,
        (inducedTreePop_zero_eq_single_iff p k ω ⟨q, hq_pot⟩).mpr hq_eq⟩
    · have hl := (realizedSubpatternOpt_eq_some_iff k ω 1 η.1.1).mp
        ((inducedTreePop_zero_eq_single_iff p k ω η.1).mp hη) 1 (one_mem_deltaLe d k)
      rwa [mul_one, realizedLabel_one, TreePattern.label_one, η.2, Option.some.injEq] at hl
  refine ⟨⟨fun h ↦ ?_, fun ⟨η, hη, _⟩ ↦ hex.mpr ⟨η, hη⟩⟩, hex⟩
  obtain ⟨η, hη⟩ := hex.mp h; exact ⟨η, hη, fun η' hη' ↦ by_contra fun hne ↦ Set.disjoint_left.mp
    (pairwiseDisjoint_inducedTreePop_zero_single p k b₀ trivial trivial (Ne.symm hne)) hη hη'⟩

end PopulationConservation
/-! ### 5. Worked two-type `1`- and `2`-pattern tree realizations -/
section WorkedExamplesR1R2

private def exR1AtomChildren : Fin 2 → Fin 2 → Fin 3 → Option (Fin 2)
  | 0, 0 => ![some 0, some 1, none] | 0, 1 => ![some 0, some 0, some 1]
  | 1, 0 => ![some 0, none, none] | 1, 1 => ![some 0, some 1, none]
private def exR1Atom (b m : Fin 2) : RootedOnePattern 3 (Fin 2) b :=
  ⟨TreePattern.ofChildren b (exR1AtomChildren b m), TreePattern.ofChildren_root _ _⟩
private lemma exR1Atom_injective (b : Fin 2) : Function.Injective (exR1Atom b) := fun m₁ m₂ h ↦ by
  fin_cases b <;> fin_cases m₁ <;> fin_cases m₂ <;> first | rfl |
    (have h1 := congrArg (fun q : RootedOnePattern 3 (Fin 2) _ ↦ q.1.label (FreeMonoid.of 1)) h
     have h2 := congrArg (fun q : RootedOnePattern 3 (Fin 2) _ ↦ q.1.label (FreeMonoid.of 2)) h
     simp [exR1Atom, exR1AtomChildren] at h1 h2)
private lemma exR1Probs_toReal_values :
    (exR1Probs 0 0).toReal = 1 / 3 ∧ (exR1Probs 0 1).toReal = 2 / 3 ∧
      (exR1Probs 1 0).toReal = 1 / 2 ∧ (exR1Probs 1 1).toReal = 1 / 2 := by
  have hs0 := sum_pmf_toReal_univ (exR1Probs 0); have hs1 := sum_pmf_toReal_univ (exR1Probs 1)
  rw [Fin.sum_univ_two] at hs0 hs1
  have hm00 := congrFun (congrFun exR1Mean_eq_offspringMeanMatrix 0) 0
  have hm11 := congrFun (congrFun exR1Mean_eq_offspringMeanMatrix 1) 1
  simp only [offspringMeanMatrix_apply, Fin.sum_univ_two] at hm00 hm11
  change (exR1Probs 0 0).toReal * (1 : ℕ) + (exR1Probs 0 1).toReal * (2 : ℕ) = 5 / 3 at hm00
  change (exR1Probs 1 0).toReal * (0 : ℕ) + (exR1Probs 1 1).toReal * (1 : ℕ) = 1 / 2 at hm11
  norm_num at hm00 hm11; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
private lemma exR1Probs_values :
    exR1Probs 0 0 = 1 / 3 ∧ exR1Probs 0 1 = 2 / 3 ∧
      exR1Probs 1 0 = 1 / 2 ∧ exR1Probs 1 1 = 1 / 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := exR1Probs_toReal_values
  have hc {x : ℝ≥0∞} {a b : ℝ} (hne : x ≠ ⊤) (hb : 0 < b) (htr : x.toReal = a / b) :
      x = ENNReal.ofReal a / ENNReal.ofReal b := by rw [← ENNReal.ofReal_toReal hne, htr,
    ENNReal.ofReal_div_of_pos hb]
  exact ⟨by simpa using hc ((exR1Probs 0).apply_ne_top 0) (by norm_num) h00,
    by simpa using hc ((exR1Probs 0).apply_ne_top 1) (by norm_num) h01,
    by simpa using hc ((exR1Probs 1).apply_ne_top 0) (by norm_num) h10,
    by simpa using hc ((exR1Probs 1).apply_ne_top 1) (by norm_num) h11⟩

/-- Canonical ordered-children `3`-tree realization of the two-type random `1`-spread law
`exR1Probs`, placing masses `1/3, 2/3` on `(b₁; b₁, b₂, none), (b₁; b₁, b₁, b₂)` and `1/2, 1/2`
on `(b₂; b₁, none, none), (b₂; b₁, b₂, none)`. -/
def exR1TreeProbs (b : Fin 2) : PMF (RootedOnePattern 3 (Fin 2) b) := (exR1Probs b).map (exR1Atom b)

private lemma exR1TreeProbs_atom (b m : Fin 2) :
    exR1TreeProbs b (exR1Atom b m) = exR1Probs b m := by
  rw [exR1TreeProbs, PMF.map_apply, tsum_fintype, Finset.sum_eq_single m (fun m' _ hm' ↦ by
    simp [show exR1Atom b m ≠ exR1Atom b m' from fun h ↦ hm' (exR1Atom_injective b h).symm])
    (fun hm ↦ (hm (Finset.mem_univ m)).elim)]; simp
private lemma exR1TreeProbs_ne_zero_iff (b : Fin 2) (q : RootedOnePattern 3 (Fin 2) b) :
    exR1TreeProbs b q ≠ 0 ↔ ∃ m : Fin 2, exR1Atom b m = q := by
  rw [← (exR1TreeProbs b).mem_support_iff, exR1TreeProbs, PMF.mem_support_map_iff]
  refine ⟨fun ⟨m, _, hmq⟩ ↦ ⟨m, hmq⟩, ?_⟩
  rintro ⟨m, rfl⟩; refine ⟨m, ?_, rfl⟩; rw [(exR1Probs b).mem_support_iff]
  obtain ⟨h00, h01, h10, h11⟩ := exR1Probs_values
  fin_cases b <;> fin_cases m <;> norm_num [h00, h01, h10, h11]
private def fin4ToPair : Fin 4 → Fin 2 × Fin 2
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
private def fin4EquivPair : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun := fin4ToPair; invFun | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | (1, 1) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨b, m⟩; fin_cases b <;> fin_cases m <;> rfl
private lemma isPotentialPattern_exR1Atom (b m : Fin 2) :
    IsPotentialPattern exR1TreeProbs (exR1Atom b m).1 := by
  rw [isPotentialPattern_iff, patternOccurProb_one]
  have hroot : (exR1Atom b m).1.root = b := (exR1Atom b m).2
  cases hroot; exact (exR1TreeProbs_ne_zero_iff _ _).mpr ⟨m, rfl⟩

/-- Canonical enumeration `Fin 4 ≃ PotentialPattern exR1TreeProbs 1` ordering the four potential
`1`-patterns as `\mathbf{b}_1, \mathbf{b}_2, \mathbf{b}_3, \mathbf{b}_4`. -/
def exR1Pot1Equiv : Fin 4 ≃ PotentialPattern exR1TreeProbs 1 :=
  fin4EquivPair.trans
    { toFun := fun bm ↦ ⟨(exR1Atom bm.1 bm.2).1, isPotentialPattern_exR1Atom bm.1 bm.2⟩
      invFun := fun η ↦
        have hex : ∃ m : Fin 2, exR1Atom η.1.root m = ⟨η.1, rfl⟩ :=
          (exR1TreeProbs_ne_zero_iff η.1.root ⟨η.1, rfl⟩).mp
            (by simpa [isPotentialPattern_iff, patternOccurProb_one] using η.2)
        (η.1.root, Classical.choose hex)
      left_inv := fun ⟨b, m⟩ ↦ by
        dsimp only; have hroot : (exR1Atom b m).1.root = b := (exR1Atom b m).2
        refine Prod.ext hroot ?_; cases hroot
        exact exR1Atom_injective _ (Classical.choose_spec
          (⟨m, rfl⟩ : ∃ m' : Fin 2, exR1Atom (exR1Atom b m).1.root m' = ⟨(exR1Atom b m).1, rfl⟩))
      right_inv := fun ⟨q, hq⟩ ↦ by
        dsimp only; have hex : ∃ m : Fin 2, exR1Atom q.root m = ⟨q, rfl⟩ :=
          (exR1TreeProbs_ne_zero_iff q.root ⟨q, rfl⟩).mp
            (by simpa [isPotentialPattern_iff, patternOccurProb_one] using hq)
        exact Subtype.ext (congrArg (fun r : RootedOnePattern 3 (Fin 2) q.root ↦ r.1)
          (Classical.choose_spec hex)) }

/-- The two-type random `1`-spread model `exR1TreeProbs` has exactly `4` potential `1`-patterns. -/
theorem card_potentialPattern_exR1_one : Fintype.card (PotentialPattern exR1TreeProbs 1) = 4 :=
  (Fintype.card_congr exR1Pot1Equiv.symm).trans (Fintype.card_fin 4)

private def twoLevelPattern {d : ℕ} {B : Type*} (b₀ : B) (c₁ : Fin d → Option B)
    (c₂ : Fin d → Fin d → Option B) (hcl : ∀ i j, (c₂ i j).isSome → (c₁ i).isSome) :
    TreePattern d 2 B where
  label g := match g.toList with | [] => some b₀ | [i] => c₁ i | [i, j] => c₂ i j | _ => none
  root_isSome := by simp
  depth_le g _ hg := by
    cases h : g.toList with
    | nil => simp [wordLen_def, h]
    | cons i l =>
      cases l with | nil => simp [wordLen_def, h] | cons _ l' =>
        cases l' <;> simp [wordLen_def, h] at hg ⊢
  prefix_closed u j hu := by
    cases h : u.toList with
    | nil => simp
    | cons i l =>
      have hmul : (u * FreeMonoid.of j).toList = i :: (l ++ [j]) := by simp [h]
      cases l with
      | nil => simp only [hmul, List.nil_append] at hu; exact hcl i j hu
      | cons _ l' => cases l' <;> simp [hmul] at hu

/-- Explicit potential `2`-pattern for `exR1TreeProbs` with root `0`, depth-`1` `(0; 0, 1, none)`,
left child `(0; 0, 0, 1)`, and middle child `(1; 0, none, none)`. -/
def exR1Good2 : TreePattern 3 2 (Fin 2) :=
  twoLevelPattern 0 ![some 0, some 1, none]
    (fun | 0 => ![some 0, some 0, some 1] | 1 => ![some 0, none, none] | 2 => ![none, none, none])
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢)

/-- Explicit non-potential `2`-pattern for `exR1TreeProbs` matching `Figure4_2.png`
(`\label{Fig: non-potential 2-patterns}`), with impossible left child `(0; 0, 1, 1)`. -/
def exR1Bad2 : TreePattern 3 2 (Fin 2) :=
  twoLevelPattern 0 ![some 0, some 1, none]
    (fun | 0 => ![some 0, some 1, some 1] | 1 => ![some 0, none, none] | 2 => ![none, none, none])
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢)

private lemma prod_deltaLt_two {d : ℕ} {M : Type*} [CommMonoid M] (f : FreeMonoid (Fin d) → M) :
    ∏ g ∈ deltaLt d 2, f g = f 1 * ∏ i : Fin d, f (FreeMonoid.of i) := by
  classical
  have hd : deltaLt d 2 = insert (1 : FreeMonoid (Fin d))
      (Finset.univ.map ⟨FreeMonoid.of, FreeMonoid.of_injective⟩) := by
    ext g; simp only [mem_deltaLt, Finset.mem_insert, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    refine ⟨fun hg ↦ ?_, fun h ↦ by rcases h with rfl | ⟨i, rfl⟩ <;> simp⟩
    rcases Nat.eq_zero_or_pos (wordLen g) with h0 | hpos
    · exact Or.inl (wordLen_eq_zero_iff.mp h0)
    · obtain ⟨v, i, rfl, hlen⟩ := exists_mul_of_of_wordLen_pos hpos
      have hv1 : v = 1 := wordLen_eq_zero_iff.mp (by omega); subst hv1
      exact Or.inr ⟨i, (one_mul _).symm⟩
  rw [hd, Finset.prod_insert, Finset.prod_map]; · rfl
  · simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, not_exists]
    intro i h; have hl := congrArg wordLen h; simp at hl

/-- `exR1Good2` has occurrence probability `1 / 9` and is a potential `2`-pattern under
`exR1TreeProbs`. -/
theorem patternOccurProb_exR1Good2 :
    (patternOccurProb exR1TreeProbs exR1Good2).toReal = 1 / 9 ∧
      IsPotentialPattern exR1TreeProbs exR1Good2 := by
  obtain ⟨h00, h01, h10, _⟩ := exR1Probs_values
  have hprob : patternOccurProb exR1TreeProbs exR1Good2 = (1 / 3 : ℝ≥0∞) * (2 / 3) * (1 / 2) := by
    rw [patternOccurProb_eq_prod, prod_deltaLt_two, Fin.prod_univ_three,
      show exR1Good2.label 1 = some 0 from rfl,
      show exR1Good2.label (FreeMonoid.of 0) = some 0 from rfl,
      show exR1Good2.label (FreeMonoid.of 1) = some 1 from rfl,
      show exR1Good2.label (FreeMonoid.of 2) = none from rfl]; dsimp only
    rw [show (fun i : Fin 3 ↦ exR1Good2.label (1 * FreeMonoid.of i)) = exR1AtomChildren 0 0 by
        ext i; fin_cases i <;> rfl,
      show (fun i : Fin 3 ↦ exR1Good2.label (FreeMonoid.of 0 * FreeMonoid.of i)) =
        exR1AtomChildren 0 1 by ext i; fin_cases i <;> rfl,
      show (fun i : Fin 3 ↦ exR1Good2.label (FreeMonoid.of 1 * FreeMonoid.of i)) =
        exR1AtomChildren 1 0 by ext i; fin_cases i <;> rfl, mul_one]
    change exR1TreeProbs 0 (exR1Atom 0 0) *
      (exR1TreeProbs 0 (exR1Atom 0 1) * exR1TreeProbs 1 (exR1Atom 1 0)) = _
    rw [exR1TreeProbs_atom, exR1TreeProbs_atom, exR1TreeProbs_atom, h00, h01, h10, mul_assoc]
  exact ⟨by rw [hprob]; norm_num [ENNReal.toReal_mul],
    (isPotentialPattern_iff _ _).mpr (by rw [hprob]; norm_num)⟩

/-- `exR1Bad2` has occurrence probability `0` and is not a potential `2`-pattern under
`exR1TreeProbs`. -/
theorem patternOccurProb_exR1Bad2 :
    patternOccurProb exR1TreeProbs exR1Bad2 = 0 ∧ ¬ IsPotentialPattern exR1TreeProbs exR1Bad2 := by
  have hprob : patternOccurProb exR1TreeProbs exR1Bad2 = 0 := by
    rw [patternOccurProb_eq_prod, prod_deltaLt_two, Fin.prod_univ_three,
      show exR1Bad2.label (FreeMonoid.of 0) = some 0 from rfl]; dsimp only
    have hbad : exR1TreeProbs 0
        ⟨TreePattern.ofChildren 0 (fun i ↦ exR1Bad2.label (FreeMonoid.of 0 * FreeMonoid.of i)),
          TreePattern.ofChildren_root _ _⟩ = 0 := by
      by_contra hne; obtain ⟨m, hm⟩ := (exR1TreeProbs_ne_zero_iff 0 _).mp hne
      have hl1 := congrArg (fun q : RootedOnePattern 3 (Fin 2) 0 ↦ q.1.label (FreeMonoid.of 1)) hm
      have hl2 := congrArg (fun q : RootedOnePattern 3 (Fin 2) 0 ↦ q.1.label (FreeMonoid.of 2)) hm
      fin_cases m <;> simp [exR1Atom, exR1AtomChildren, exR1Bad2, twoLevelPattern] at hl1 hl2
    rw [hbad]; simp
  exact ⟨hprob, by simp [isPotentialPattern_iff, hprob]⟩

private lemma exR1Pot1_prob_and_root (k : Fin 4) :
    (patternOccurProb exR1TreeProbs (exR1Pot1Equiv k).1).toReal =
      (exR1Probs (fin4ToPair k).1 (fin4ToPair k).2).toReal ∧
    (exR1Pot1Equiv k).1.root = (fin4ToPair k).1 :=
  ⟨by
    rw [patternOccurProb_one]
    fin_cases k <;> exact congrArg ENNReal.toReal (exR1TreeProbs_atom _ _),
    by fin_cases k <;> rfl⟩

/-- Reindexing the offspring mean matrix of the induced `1`-spread model over
`PotentialPattern exR1TreeProbs 1` along `exR1Pot1Equiv` yields `ex422MeanTrue`. -/
theorem offspringMeanMatrix_exR1_induced_eq :
    Matrix.reindex exR1Pot1Equiv.symm exR1Pot1Equiv.symm
      (offspringMeanMatrix (fun _ ↦ inducedChoicePMF exR1TreeProbs 1)
        (inducedSpreadOffspring exR1TreeProbs 1 le_rfl)) = ex422MeanTrue := by
  obtain ⟨h00, h01, h10, h11⟩ := exR1Probs_toReal_values
  have hO (b m c : Fin 2) : onePatternOffspring (exR1Atom b m).1 c =
      (![![![1, 1], ![2, 1]], ![![1, 0], ![1, 1]]] : Fin 2 → Fin 2 → Fin 2 → ℕ) b m c := by
    rw [onePatternOffspring_apply]; fin_cases b <;> fin_cases m <;> fin_cases c <;> decide
  have hM (a b : Fin 4) : ex422MeanTrue a b = ![![1 / 3, 2 / 3, 1 / 2, 1 / 2],
      ![2 / 3, 4 / 3, 1 / 2, 1 / 2], ![1 / 3, 2 / 3, 0, 0], ![1 / 3, 2 / 3, 1 / 2, 1 / 2]] a b :=
    rfl
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  have hq (k : Fin 4) : (exR1Pot1Equiv k).1 = (exR1Atom (fin4ToPair k).1 (fin4ToPair k).2).1 := rfl
  rw [offspringMeanMatrix_inducedOne_apply, (exR1Pot1_prob_and_root j).1,
    (exR1Pot1_prob_and_root j).2, hq i, hO, hM]
  fin_cases i <;> fin_cases j <;> simp [fin4ToPair, h00, h01, h10, h11] <;> norm_num

/-- Initial-state probabilities of `inducedTreePop exR1TreeProbs 1 0` under `PMF.pure 0`
(`(1/3, 2/3, 0, 0)`) and `PMF.pure 1` (`(0, 0, 1/2, 1/2)`). -/
theorem exR2_initial_probs :
    (∀ k : Fin 4,
      (randomTreeMeasure (PMF.pure (0 : Fin 2)) exR1TreeProbs
        {ω | inducedTreePop exR1TreeProbs 1 0 ω = Pi.single (exR1Pot1Equiv k) 1}).toReal =
        (![1 / 3, 2 / 3, 0, 0] : Fin 4 → ℝ) k) ∧
    (∀ k : Fin 4,
      (randomTreeMeasure (PMF.pure (1 : Fin 2)) exR1TreeProbs
        {ω | inducedTreePop exR1TreeProbs 1 0 ω = Pi.single (exR1Pot1Equiv k) 1}).toReal =
        (![0, 0, 1 / 2, 1 / 2] : Fin 4 → ℝ) k) := by
  obtain ⟨h00, h01, h10, h11⟩ := exR1Probs_toReal_values
  have hsingle (b₀ : Fin 2) (k : Fin 4) :
      (randomTreeMeasure (PMF.pure b₀) exR1TreeProbs
        {ω | inducedTreePop exR1TreeProbs 1 0 ω = Pi.single (exR1Pot1Equiv k) 1}).toReal =
      if (fin4ToPair k).1 = b₀ then
        (exR1Probs (fin4ToPair k).1 (fin4ToPair k).2).toReal else 0 := by
    rw [randomTreeMeasure_pure_inducedTreePop_zero_eq_single, (exR1Pot1_prob_and_root k).2]
    split_ifs
    · exact (exR1Pot1_prob_and_root k).1
    · simp
  constructor <;> intro k <;> fin_cases k <;> simp [hsingle, fin4ToPair, h00, h01, h10, h11]

end WorkedExamplesR1R2
end Papers.arxiv_2501_01091
