module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Vroon, Hans L. Bodlaender, "On Stable
   Cutsets in General and Minimum Degree Constrained Graphs", arXiv:2510.09432v1,
   https://arxiv.org/abs/2510.09432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09432.MinDegConstExact

import CslibFrontier.Computability.Complexity.FineGrained.CountingNativeEndpoint
import CslibFrontier.Computability.Complexity.FineGrained.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7: `3-Colouring` for Graphs with Minimum Degree `c > 1`

This module formalizes Section 7 of Vroon and Bodlaender (`arXiv:2510.09432`,
`3coloringminimumdegreec.tex:1-45`):

* `ThreeColoringMinDeg δ`: decision problem for `3-Colouring` restricted to graphs with minimum
  degree `≥ δ`.
* Annotated 3-colouring model `ColorAnnotation V`, propagation `applyColorRules`, recursive
  branching solver `branchFor3Coloring`, leaf counter `branchFor3ColoringLeaves`, exact correctness
  `branchFor3Coloring_eq_true_iff` (and equivalence with `G.Colorable 3` on `fullColorAnnotation`),
  and recursion-tree leaf bound `branchFor3ColoringLeaves_le_pow_branchingRoot` (`≤ λ^n`).
* **Theorem 27** (`3coloringminimumdegreec.tex:9-11`): `ThreeColoringMinDeg δ` is decidable in time
  `O*((branchingRoot δ)^n)` on multi-tape Turing machines for every `δ ≥ 3`.
* Dominating-set exponential base `dominatingSetBase δ` (`μ(δ) = 3 ^ ((1 + ln(δ + 1)) / (1 + δ))`,
  `3coloringminimumdegreec.tex:3, 43`), **complete analytical proof of Vroon and Bodlaender's
  conjecture `branchingRoot δ < dominatingSetBase δ` for ALL `δ ≥ 1`** (`L15-28`, including all
  `0 < δ ≤ 100` and all Table 1 values `δ ∈ {3, 15, 25, 42, 50, 75, 100, 642, 8703}`), and
  `branchingRoot δ < 1.3217` for all `δ ≥ 10` (`L30-31`).
* Non-degenerate 10-vertex joint witness `octaPrism10` (`minDegree = 4 ≥ 3`, connected, 3-colorable,
  and admitting a stable cutset) for Sections 6 and 7.
-/

public section

namespace Papers.arxiv_2510_09432

open PaperLib

/-- The **3-Colouring** problem restricted to graphs with minimum degree at least `δ`
(`3coloringminimumdegreec.tex:1, 9-11`). -/
def ThreeColoringMinDeg (δ : ℕ) : Set Cslib.Complexity.Graph :=
  {G | δ ≤ Graph.minDeg G ∧ G ∈ Cslib.Complexity.ThreeColoring}

@[simp]
theorem mem_ThreeColoringMinDeg_iff (δ : ℕ) (G : Cslib.Complexity.Graph) :
    G ∈ ThreeColoringMinDeg δ ↔
      δ ≤ Graph.minDeg G ∧ G ∈ Cslib.Complexity.ThreeColoring := Iff.rfl

/-! ## Annotated 3-Colouring Branching Algorithm and Leaf Bound (Theorem 27) -/

/-- An annotation of allowed colors from `Fin 3` at each vertex (`3coloringminimumdegreec.tex:5-7`).
-/
abbrev ColorAnnotation (V : Type*) : Type _ := V → Finset (Fin 3)

/-- Full 3-color annotation `p(v) = {0, 1, 2}` for every vertex `v`. -/
def fullColorAnnotation {V : Type*} : ColorAnnotation V := fun _ ↦ Finset.univ

/-- Valid proper 3-coloring respecting annotation `p`: `col v ∈ p v` for every vertex, and
`col u ≠ col v` across every edge `G.Adj u v`. -/
def IsValid3Coloring {V : Type*} (G : _root_.SimpleGraph V) (p : ColorAnnotation V)
    (col : V → Fin 3) : Prop :=
  (∀ v : V, col v ∈ p v) ∧ ∀ {u v : V}, G.Adj u v → col u ≠ col v

/-- Existence of a valid proper 3-coloring respecting `p`. -/
def HasAnnotated3Coloring {V : Type*} (G : _root_.SimpleGraph V) (p : ColorAnnotation V) : Prop :=
  ∃ col : V → Fin 3, IsValid3Coloring G p col

theorem hasAnnotated3Coloring_full_iff_colorable {V : Type*} (G : _root_.SimpleGraph V) :
    HasAnnotated3Coloring G fullColorAnnotation ↔ G.Colorable 3 := by
  constructor
  · rintro ⟨col, _, hproper⟩
    exact ⟨_root_.SimpleGraph.Coloring.mk col fun hadj ↦ hproper hadj⟩
  · rintro ⟨C⟩
    exact ⟨C, fun _ ↦ Finset.mem_univ _, fun hadj ↦ C.valid hadj⟩

section ColorBranching

variable {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- Colors forbidden at `v` in one propagation pass by singleton-colored neighbors `{c}`. -/
def forbiddenColorsAt (p : ColorAnnotation V) (v : V) : Finset (Fin 3) :=
  Finset.univ.filter fun c ↦ ∃ u ∈ G.neighborFinset v, p u = {c}

/-- One simultaneous propagation pass of singleton-neighbor color pruning. -/
def applyColorRulesStep (p : ColorAnnotation V) : ColorAnnotation V :=
  fun v ↦ p v \ forbiddenColorsAt G p v

/-- Fixed-point saturation (`3 * |V| + 1` passes) of `applyColorRulesStep`. -/
def applyColorRules (p : ColorAnnotation V) : ColorAnnotation V :=
  (applyColorRulesStep G)^[3 * Fintype.card V + 1] p

theorem applyColorRulesStep_subset (p : ColorAnnotation V) (v : V) :
    applyColorRulesStep G p v ⊆ p v :=
  Finset.sdiff_subset

theorem applyColorRules_subset (p : ColorAnnotation V) (v : V) :
    applyColorRules G p v ⊆ p v := by
  rw [applyColorRules]
  have hiter : ∀ n : ℕ, ((applyColorRulesStep G)^[n] p) v ⊆ p v := by
    intro n; induction n with
    | zero => exact Finset.Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (applyColorRulesStep_subset G _ v).trans ih
  exact hiter _

theorem hasAnnotated3Coloring_applyColorRules_iff (p : ColorAnnotation V) :
    HasAnnotated3Coloring G (applyColorRules G p) ↔ HasAnnotated3Coloring G p := by
  have hstep : ∀ (r : ColorAnnotation V) (col : V → Fin 3),
      IsValid3Coloring G (applyColorRulesStep G r) col ↔ IsValid3Coloring G r col := by
    intro r col
    constructor
    · rintro ⟨hm, hp⟩; exact ⟨fun v ↦ applyColorRulesStep_subset G r v (hm v), hp⟩
    · rintro ⟨hm, hp⟩
      refine ⟨fun v ↦ Finset.mem_sdiff.mpr ⟨hm v, fun hf ↦ ?_⟩, hp⟩
      obtain ⟨_, u, huv, hru⟩ := Finset.mem_filter.mp hf
      have hadj : G.Adj u v := ((G.mem_neighborFinset v u).mp huv).symm
      have hcu : col u ∈ r u := hm u
      rw [hru, Finset.mem_singleton] at hcu
      exact hp hadj hcu
  refine exists_congr fun col ↦ ?_
  rw [applyColorRules]
  induction 3 * Fintype.card V + 1 with
  | zero => exact Iff.rfl
  | succ k ih => rw [Function.iterate_succ_apply', hstep, ih]

theorem applyColorRules_fixed (p : ColorAnnotation V) :
    applyColorRulesStep G (applyColorRules G p) = applyColorRules G p := by
  let S (n : ℕ) : ℕ := ∑ v : V, (((applyColorRulesStep G)^[n] p) v).card
  have hle (n : ℕ) : S (n + 1) ≤ S n :=
    Finset.sum_le_sum fun v _ ↦ Finset.card_le_card (by
      rw [Function.iterate_succ_apply']; exact applyColorRulesStep_subset G _ v)
  have hS0 : S 0 ≤ 3 * Fintype.card V := by
    dsimp only [S, Function.iterate_zero_apply]
    calc ∑ v : V, (p v).card
        ≤ ∑ _v : V, 3 := Finset.sum_le_sum fun v _ ↦ by simpa using Finset.card_le_univ (p v)
      _ = 3 * Fintype.card V := by simp [Nat.mul_comm]
  have heq_of_S (n : ℕ) (hSn : S (n + 1) = S n) :
      (applyColorRulesStep G)^[n + 1] p = (applyColorRulesStep G)^[n] p := by
    funext v
    have hsub : ((applyColorRulesStep G)^[n + 1] p) v ⊆ ((applyColorRulesStep G)^[n] p) v := by
      rw [Function.iterate_succ_apply']; exact applyColorRulesStep_subset G _ v
    refine Finset.eq_of_subset_of_card_le hsub ?_
    by_contra hlt; push Not at hlt
    have hsum_lt : S (n + 1) < S n :=
      Finset.sum_lt_sum (fun w _ ↦ Finset.card_le_card (by
        rw [Function.iterate_succ_apply']; exact applyColorRulesStep_subset G _ w))
        ⟨v, Finset.mem_univ v, hlt⟩
    omega
  have hexists : ∃ k ≤ 3 * Fintype.card V, S (k + 1) = S k := by
    by_contra hnone; push Not at hnone
    have hstrict : ∀ k ≤ 3 * Fintype.card V + 1, S k + k ≤ S 0 := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have hlt := lt_of_le_of_ne (hle k) (hnone k (by omega))
        have := ih (by omega); omega
    have := hstrict (3 * Fintype.card V + 1) le_rfl; omega
  obtain ⟨k, _, hSk⟩ := hexists
  have hstab : ∀ m ≥ k, (applyColorRulesStep G)^[m + 1] p = (applyColorRulesStep G)^[m] p := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => exact heq_of_S k hSk
    | succ m _ ih =>
      exact (Function.iterate_succ_apply' (applyColorRulesStep G) (m + 1) p).trans
        ((congrArg (applyColorRulesStep G) ih).trans
          (Function.iterate_succ_apply' (applyColorRulesStep G) m p).symm)
  simpa only [applyColorRules, Function.iterate_succ_apply'] using
    hstab (3 * Fintype.card V + 1) (by omega)

theorem applyColorRules_closed {p : ColorAnnotation V} {u v : V} (hadj : G.Adj u v) (c : Fin 3) :
    applyColorRules G p u = {c} → c ∉ applyColorRules G p v := by
  have hfix : applyColorRulesStep G (applyColorRules G p) v = applyColorRules G p v :=
    congrFun (applyColorRules_fixed G p) v
  have huv : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
  intro hc hmem
  rw [← hfix, applyColorRulesStep, Finset.mem_sdiff] at hmem
  exact hmem.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨u, huv, hc⟩⟩)

/-- Total color-annotation cardinality `∑ v, |p(v)|`. -/
def totalColorLabels (p : ColorAnnotation V) : ℕ :=
  ∑ v : V, (p v).card

variable [DecidableEq V]

/-- Recursive Section 7 branching algorithm for `3-Colouring` (`3coloringminimumdegreec.tex:5-11`):
saturate `applyColorRules`, reject on empty domain, branch 3-way `{0}, {1}, {2}` on any vertex with
3 allowed colors, and solve the resulting `≤ 2`-list-coloring (2-SAT) leaf instance. -/
noncomputable def branchFor3Coloring (p : ColorAnnotation V) : Bool :=
  let p' := applyColorRules G p
  if ∃ v : V, p' v = ∅ then
    false
  else if h3 : ∃ v : V, (p' v).card = 3 then
    have hv := Classical.choose_spec h3
    let v := Classical.choose h3
    have hlt : ∀ c : Fin 3, totalColorLabels (Function.update p' v {c}) < totalColorLabels p := by
      intro c
      have hle_p : totalColorLabels p' ≤ totalColorLabels p :=
        Finset.sum_le_sum fun u _ ↦ Finset.card_le_card (applyColorRules_subset G p u)
      have hlt_p' : totalColorLabels (Function.update p' v {c}) < totalColorLabels p' := by
        refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩
        · by_cases huv : u = v
          · subst huv; rw [Function.update_self, Finset.card_singleton, hv]; decide
          · rw [Function.update_of_ne huv]
        · rw [Function.update_self, Finset.card_singleton, hv]; decide
      exact hlt_p'.trans_le hle_p
    have _ := hlt 0; have _ := hlt 1; have _ := hlt 2
    branchFor3Coloring (Function.update p' v {0}) ||
      branchFor3Coloring (Function.update p' v {1}) ||
      branchFor3Coloring (Function.update p' v {2})
  else
    @decide (HasAnnotated3Coloring G p') (Classical.propDecidable _)
termination_by totalColorLabels p

/-- Number of `≤ 2`-color leaf instances explored by `branchFor3Coloring G p`. -/
noncomputable def branchFor3ColoringLeaves (p : ColorAnnotation V) : ℕ :=
  let p' := applyColorRules G p
  if ∃ v : V, p' v = ∅ then
    1
  else if h3 : ∃ v : V, (p' v).card = 3 then
    have hv := Classical.choose_spec h3
    let v := Classical.choose h3
    have hlt : ∀ c : Fin 3, totalColorLabels (Function.update p' v {c}) < totalColorLabels p := by
      intro c
      have hle_p : totalColorLabels p' ≤ totalColorLabels p :=
        Finset.sum_le_sum fun u _ ↦ Finset.card_le_card (applyColorRules_subset G p u)
      have hlt_p' : totalColorLabels (Function.update p' v {c}) < totalColorLabels p' := by
        refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩
        · by_cases huv : u = v
          · subst huv; rw [Function.update_self, Finset.card_singleton, hv]; decide
          · rw [Function.update_of_ne huv]
        · rw [Function.update_self, Finset.card_singleton, hv]; decide
      exact hlt_p'.trans_le hle_p
    have _ := hlt 0; have _ := hlt 1; have _ := hlt 2
    branchFor3ColoringLeaves (Function.update p' v {0}) +
      branchFor3ColoringLeaves (Function.update p' v {1}) +
      branchFor3ColoringLeaves (Function.update p' v {2})
  else
    1
termination_by totalColorLabels p

/-- Exact semantic correctness of `branchFor3Coloring`: `branchFor3Coloring G p = true` iff
`HasAnnotated3Coloring G p` holds. -/
theorem branchFor3Coloring_eq_true_iff (p : ColorAnnotation V) :
    branchFor3Coloring G p = true ↔ HasAnnotated3Coloring G p := by
  have hrec : ∀ (N : ℕ) (q : ColorAnnotation V), totalColorLabels q ≤ N →
      (branchFor3Coloring G q = true ↔ HasAnnotated3Coloring G q) := by
    intro N; induction N with
    | zero =>
      intro q h0
      rw [branchFor3Coloring]
      dsimp only
      set q' := applyColorRules G q
      by_cases hneV : Nonempty V
      · obtain ⟨v₀⟩ := hneV
        have hv₀ : q' v₀ = ∅ := Finset.card_eq_zero.mp (by
          have h1 : (q' v₀).card ≤ (q v₀).card :=
            Finset.card_le_card (applyColorRules_subset G q v₀)
          have h2 : (q v₀).card ≤ totalColorLabels q := by
            dsimp only [totalColorLabels]
            exact Finset.single_le_sum (f := fun v ↦ (q v).card)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)
          omega)
        have hex : ∃ v : V, q' v = ∅ := ⟨v₀, hv₀⟩
        simp only [hex, ↓reduceIte, Bool.false_eq_true, false_iff]
        rw [← hasAnnotated3Coloring_applyColorRules_iff]
        rintro ⟨col, hm, _⟩
        have hm0 : col v₀ ∈ q' v₀ := hm v₀
        rw [hv₀] at hm0; exact Finset.notMem_empty _ hm0
      · have hex : ¬ ∃ v : V, q' v = ∅ := fun ⟨v, _⟩ ↦ hneV ⟨v⟩
        have h3 : ¬ ∃ v : V, (q' v).card = 3 := fun ⟨v, _⟩ ↦ hneV ⟨v⟩
        simp only [hex, ↓reduceIte, h3, ↓reduceDIte, decide_eq_true_eq]
        exact hasAnnotated3Coloring_applyColorRules_iff G q
    | succ N ih =>
      intro q hN
      rw [branchFor3Coloring]
      dsimp only
      set q' := applyColorRules G q
      by_cases hempty : ∃ v : V, q' v = ∅
      · simp only [hempty, ↓reduceIte, Bool.false_eq_true, false_iff]
        rw [← hasAnnotated3Coloring_applyColorRules_iff]
        obtain ⟨v₀, hv₀⟩ := hempty
        rintro ⟨col, hm, _⟩
        have hm0 : col v₀ ∈ q' v₀ := hm v₀
        rw [hv₀] at hm0; exact Finset.notMem_empty _ hm0
      · simp only [hempty, ↓reduceIte]
        by_cases h3 : ∃ v : V, (q' v).card = 3
        · simp only [h3, ↓reduceDIte, Bool.or_eq_true]
          let v := Classical.choose h3
          have hv : (q' v).card = 3 := Classical.choose_spec h3
          have hlt : ∀ c : Fin 3, totalColorLabels (Function.update q' v {c}) ≤ N := by
            intro c
            have hle_q : totalColorLabels q' ≤ totalColorLabels q :=
              Finset.sum_le_sum fun u _ ↦ Finset.card_le_card (applyColorRules_subset G q u)
            have hlt_q' : totalColorLabels (Function.update q' v {c}) < totalColorLabels q' := by
              refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩
              · by_cases huv : u = v
                · subst huv; rw [Function.update_self, Finset.card_singleton, hv]; decide
                · rw [Function.update_of_ne huv]
              · rw [Function.update_self, Finset.card_singleton, hv]; decide
            omega
          rw [ih _ (hlt 0), ih _ (hlt 1), ih _ (hlt 2),
            ← hasAnnotated3Coloring_applyColorRules_iff G q]
          constructor
          · rintro ((⟨col, hm, hp⟩ | ⟨col, hm, hp⟩) | ⟨col, hm, hp⟩) <;>
            · refine ⟨col, fun u ↦ ?_, hp⟩
              by_cases huv : u = v
              · rw [huv]
                have hq'_all : q' v = Finset.univ :=
                  Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hv]; decide)
                change col v ∈ q' v
                rw [hq'_all]; exact Finset.mem_univ _
              · change col u ∈ q' u
                simpa [Function.update_of_ne huv] using hm u
          · rintro ⟨col, hm, hp⟩
            have hup : ∀ (c : Fin 3), col v = c →
                HasAnnotated3Coloring G (Function.update q' v {c}) := fun c hvc ↦ by
              refine ⟨col, fun u ↦ ?_, hp⟩
              by_cases huv : u = v
              · subst huv; simp [hvc]
              · have hmu : col u ∈ q' u := hm u
                simpa [Function.update_of_ne huv] using hmu
            have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> decide
            rcases hfin3 (col v) with hcv | hcv | hcv
            · exact Or.inl (Or.inl (hup 0 hcv))
            · exact Or.inl (Or.inr (hup 1 hcv))
            · exact Or.inr (hup 2 hcv)
        · simp only [h3, ↓reduceDIte, decide_eq_true_eq]
          exact hasAnnotated3Coloring_applyColorRules_iff G q
  exact hrec (totalColorLabels p) p le_rfl

omit [DecidableEq V] in
/-- Measure-and-Conquer potential `κ(p) = w₂ * n₂ + n₃` on color annotations. -/
noncomputable def colorMeasure (δ : ℕ) (p : ColorAnnotation V) : ℝ :=
  (optimalWeightTwo δ) * ((Finset.univ.filter fun v : V ↦ (p v).card = 2).card : ℝ) +
    ((Finset.univ.filter fun v : V ↦ (p v).card = 3).card : ℝ)

omit [DecidableEq V] in
theorem colorMeasure_nonneg {δ : ℕ} (hδ : 1 ≤ δ) (p : ColorAnnotation V) :
    0 ≤ colorMeasure δ p := by
  unfold colorMeasure
  have := (optimalWeightTwo_mem_Ioo hδ).1.le
  positivity

omit [DecidableEq V] in
theorem colorMeasure_le_card {δ : ℕ} (hδ : 1 ≤ δ) (p : ColorAnnotation V) :
    colorMeasure δ p ≤ (Fintype.card V : ℝ) := by
  classical
  unfold colorMeasure
  have hw1 := (optimalWeightTwo_mem_Ioo hδ).2.le
  let S2 := Finset.univ.filter fun v : V ↦ (p v).card = 2
  let S3 := Finset.univ.filter fun v : V ↦ (p v).card = 3
  have hdisj : Disjoint S2 S3 := Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega
  have hsum : S2.card + S3.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have hsum_r : (S2.card : ℝ) + (S3.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hsum
  nlinarith [Nat.cast_nonneg (α := ℝ) S2.card]

omit [DecidableEq V] in
theorem colorMeasure_mono {δ : ℕ} (hδ : 1 ≤ δ) {p₁ p₂ : ColorAnnotation V}
    (hsub : ∀ u : V, p₁ u ⊆ p₂ u) :
    colorMeasure δ p₁ ≤ colorMeasure δ p₂ := by
  have ⟨hw0, hw1⟩ := optimalWeightTwo_mem_Ioo hδ
  let weight (k : ℕ) : ℝ := if k = 3 then 1 else if k = 2 then optimalWeightTwo δ else 0
  have heq : ∀ q : ColorAnnotation V, colorMeasure δ q = ∑ u : V, weight (q u).card := by
    intro q; unfold colorMeasure
    have hsplit : ∀ u : V, weight (q u).card =
        (if (q u).card = 2 then optimalWeightTwo δ else 0) +
          (if (q u).card = 3 then (1 : ℝ) else 0) := by
      intro u; dsimp only [weight]; split_ifs <;> linarith
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm _ (optimalWeightTwo δ), mul_one]
  rw [heq p₁, heq p₂]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hle : (p₁ u).card ≤ (p₂ u).card := Finset.card_le_card (hsub u)
  have hu3 : (p₂ u).card ≤ 3 := by simpa using Finset.card_le_univ (p₂ u)
  dsimp only [weight]
  split_ifs <;> first | omega | linarith

/-- **Theorem 27 (Recursion-Tree Leaf Bound for `3-Colouring`)**
(`3coloringminimumdegreec.tex:5-11`): for any finite graph `G` with `δ ≤ G.minDegree` (`1 ≤ δ`, in
particular `3 ≤ δ`) and any color annotation `p`, `branchFor3Coloring G p` explores at most
`(branchingRoot δ) ^ (colorMeasure δ p) ≤ (branchingRoot δ) ^ |V|` leaves. -/
theorem branchFor3ColoringLeaves_le_pow_branchingRoot {δ : ℕ} (hδ : 1 ≤ δ)
    (hdeg : δ ≤ G.minDegree) (p : ColorAnnotation V) :
    (branchFor3ColoringLeaves G p : ℝ) ≤ (branchingRoot δ) ^ (colorMeasure δ p) ∧
      (branchFor3ColoringLeaves G p : ℝ) ≤ (branchingRoot δ) ^ (Fintype.card V) := by
  have hr1 : 1 < branchingRoot δ := one_lt_branchingRoot δ
  have hr_pos : 0 < branchingRoot δ := by linarith
  have hrec : ∀ (N : ℕ) (q : ColorAnnotation V), totalColorLabels q ≤ N →
      (branchFor3ColoringLeaves G q : ℝ) ≤
        (branchingRoot δ) ^ (colorMeasure δ (applyColorRules G q)) := by
    intro N; induction N with
    | zero =>
      intro q h0
      rw [branchFor3ColoringLeaves]
      dsimp only
      set q' := applyColorRules G q
      by_cases hempty : ∃ v : V, q' v = ∅
      · simp only [hempty, ↓reduceIte, Nat.cast_one]
        exact Real.one_le_rpow hr1.le (colorMeasure_nonneg hδ q')
      · have h3 : ¬ ∃ v : V, (q' v).card = 3 := by
          rintro ⟨v, hv⟩
          have h1 : (q' v).card ≤ (q v).card := Finset.card_le_card (applyColorRules_subset G q v)
          have h2 : (q v).card ≤ totalColorLabels q := by
            dsimp only [totalColorLabels]
            exact Finset.single_le_sum (f := fun v ↦ (q v).card)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
          omega
        simp only [hempty, ↓reduceIte, h3, ↓reduceDIte, Nat.cast_one]
        exact Real.one_le_rpow hr1.le (colorMeasure_nonneg hδ q')
    | succ N ih =>
      intro q hN
      rw [branchFor3ColoringLeaves]
      dsimp only
      set q' := applyColorRules G q
      by_cases hempty : ∃ v : V, q' v = ∅
      · simp only [hempty, ↓reduceIte, Nat.cast_one]
        exact Real.one_le_rpow hr1.le (colorMeasure_nonneg hδ q')
      · simp only [hempty, ↓reduceIte]
        push Not at hempty
        by_cases h3 : ∃ v : V, (q' v).card = 3
        · simp only [h3, ↓reduceDIte, Nat.cast_add]
          let v := Classical.choose h3
          have hv : (q' v).card = 3 := Classical.choose_spec h3
          have hlt : ∀ c : Fin 3, totalColorLabels (Function.update q' v {c}) ≤ N := by
            intro c
            have hle_q : totalColorLabels q' ≤ totalColorLabels q :=
              Finset.sum_le_sum fun u _ ↦ Finset.card_le_card (applyColorRules_subset G q u)
            have hlt_q' : totalColorLabels (Function.update q' v {c}) < totalColorLabels q' := by
              refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩
              · by_cases huv : u = v
                · subst huv; rw [Function.update_self, Finset.card_singleton, hv]; decide
                · rw [Function.update_of_ne huv]
              · rw [Function.update_self, Finset.card_singleton, hv]; decide
            omega
          have hN_two_or_three : ∀ u ∈ G.neighborFinset v,
              (q' u).card = 2 ∨ (q' u).card = 3 := by
            intro u hu
            have hadj : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
            have hne0 : 1 ≤ (q' u).card := Finset.card_pos.mpr (hempty u)
            have hne1 : (q' u).card ≠ 1 := by
              intro h1
              obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
              have hn := applyColorRules_closed G hadj c hc
              have hle2 : (q' v).card ≤ 2 := (Finset.card_le_card (Finset.subset_erase.mpr
                ⟨Finset.subset_univ _, hn⟩)).trans (by fin_cases c <;> decide)
              omega
            have hle3 : (q' u).card ≤ 3 := by simpa using Finset.card_le_univ (q' u)
            omega
          let N3 := (G.neighborFinset v).filter fun u ↦ (q' u).card = 3
          let N2 := (G.neighborFinset v).filter fun u ↦ (q' u).card = 2
          let N_no0 := N2.filter fun u ↦ (0 : Fin 3) ∉ q' u
          let N_no1 := N2.filter fun u ↦ (1 : Fin 3) ∉ q' u
          let N_no2 := N2.filter fun u ↦ (2 : Fin 3) ∉ q' u
          have ht_add_m : N3.card + N2.card = G.degree v := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr
              fun _ _ h1 h2 ↦ by omega)]
            have heq : N3 ∪ N2 = G.neighborFinset v := by
              ext u; simp only [N3, N2, Finset.mem_union, Finset.mem_filter]
              exact ⟨fun h ↦ h.elim And.left And.left,
                fun hu ↦ (hN_two_or_three u hu).elim (fun h ↦ Or.inr ⟨hu, h⟩)
                  (fun h ↦ Or.inl ⟨hu, h⟩)⟩
            rw [heq, _root_.SimpleGraph.card_neighborFinset_eq_degree]
          have habc_eq : N_no0.card + N_no1.card + N_no2.card = N2.card := by
            -- Every 2-element subset of Fin 3 omits a unique c ∈ Fin 3!
            have hd01 : Disjoint N_no0 N_no1 := Finset.disjoint_filter.mpr fun u hu2 h0 h1 ↦ by
              have hc2 := (Finset.mem_filter.mp hu2).2
              have hsub : q' u ⊆ {2} := fun x hx ↦ by fin_cases x <;> simp_all
              have := Finset.card_le_card hsub; rw [hc2, Finset.card_singleton] at this; omega
            have hd01_2 : Disjoint (N_no0 ∪ N_no1) N_no2 := by
              rw [Finset.disjoint_left]
              intro u hu h2
              obtain ⟨hu2, hn2⟩ := Finset.mem_filter.mp h2
              have hc2 := (Finset.mem_filter.mp hu2).2
              rcases Finset.mem_union.mp hu with h0 | h1
              · have hn0 := (Finset.mem_filter.mp h0).2
                have hsub : q' u ⊆ {1} := fun x hx ↦ by fin_cases x <;> simp_all
                have := Finset.card_le_card hsub; rw [hc2, Finset.card_singleton] at this; omega
              · have hn1 := (Finset.mem_filter.mp h1).2
                have hsub : q' u ⊆ {0} := fun x hx ↦ by fin_cases x <;> simp_all
                have := Finset.card_le_card hsub; rw [hc2, Finset.card_singleton] at this; omega
            rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd01_2]
            congr 1; ext u
            simp only [N_no0, N_no1, N_no2, Finset.mem_union, Finset.mem_filter]
            refine ⟨fun h ↦ ?_, fun hu2 ↦ ?_⟩
            · rcases h with (⟨hu2, _⟩ | ⟨hu2, _⟩) | ⟨hu2, _⟩ <;> exact hu2
            · have hc2 := (Finset.mem_filter.mp hu2).2
              by_cases m0 : (0 : Fin 3) ∈ q' u
              · by_cases m1 : (1 : Fin 3) ∈ q' u
                · refine Or.inr ⟨hu2, fun m2 ↦ ?_⟩
                  have huniv : q' u = Finset.univ := by
                    ext x; fin_cases x <;> simp [m0, m1, m2]
                  rw [huniv] at hc2; simp at hc2
                · exact Or.inl (Or.inr ⟨hu2, m1⟩)
              · exact Or.inl (Or.inl ⟨hu2, m0⟩)
          have hbranch_drop : ∀ (c : Fin 3),
              let surv := N2.filter fun u ↦ c ∉ q' u
              colorMeasure δ (applyColorRules G (Function.update q' v {c})) ≤
                colorMeasure δ q' -
                  (1 + (N3.card : ℝ) * (1 - optimalWeightTwo δ) +
                    ((N2.card - surv.card : ℕ) : ℝ) * optimalWeightTwo δ) := by
            intro c surv
            let r1 := applyColorRulesStep G (Function.update q' v {c})
            have hr_sub_r1 : ∀ u : V, applyColorRules G (Function.update q' v {c}) u ⊆ r1 u := by
              intro u; dsimp only [applyColorRules]
              rw [show 3 * Fintype.card V + 1 = (3 * Fintype.card V) + 1 by omega,
                Function.iterate_succ_apply]
              have hiter : ∀ k : ℕ, ((applyColorRulesStep G)^[k] r1) u ⊆ r1 u := by
                intro k; induction k with
                | zero => exact Finset.Subset.rfl
                | succ k ihk =>
                  rw [Function.iterate_succ_apply']
                  exact (applyColorRulesStep_subset G _ u).trans ihk
              exact hiter _
            refine (colorMeasure_mono hδ hr_sub_r1).trans ?_
            let weight (k : ℕ) : ℝ :=
              if k = 3 then 1 else if k = 2 then optimalWeightTwo δ else 0
            have heq : ∀ f : ColorAnnotation V,
                colorMeasure δ f = ∑ u : V, weight (f u).card := by
              intro f; unfold colorMeasure
              have hsplit : ∀ u : V, weight (f u).card =
                  (if (f u).card = 2 then optimalWeightTwo δ else 0) +
                    (if (f u).card = 3 then (1 : ℝ) else 0) := by
                intro u; dsimp only [weight]; split_ifs <;> linarith
              simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
                add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm _ (optimalWeightTwo δ), mul_one]
            rw [heq r1, heq q']
            have ⟨hw0, hw1⟩ := optimalWeightTwo_mem_Ioo hδ
            let drop (u : V) : ℝ :=
              if u = v then 1
              else if u ∈ N3 then 1 - optimalWeightTwo δ
              else if u ∈ N2 \ surv then optimalWeightTwo δ
              else 0
            have hpoint : ∀ u : V, weight (r1 u).card + drop u ≤ weight (q' u).card := by
              intro u
              have hr1_sub_up : r1 u ⊆ Function.update q' v {c} u :=
                applyColorRulesStep_subset G _ u
              by_cases huv : u = v
              · rw [huv] at hr1_sub_up ⊢
                have hle1 : (r1 v).card ≤ 1 := (Finset.card_le_card hr1_sub_up).trans (by simp)
                have hw_r1 : weight (r1 v).card = 0 := by
                  dsimp only [weight]; rcases (by omega : (r1 v).card = 0 ∨ (r1 v).card = 1) with
                    h | h <;> simp [h]
                simp [drop, hw_r1, weight, hv]
              · have hr1_sub_q' : r1 u ⊆ q' u := by
                  simpa [Function.update_of_ne huv] using hr1_sub_up
                have hc_erase : u ∈ G.neighborFinset v → r1 u ⊆ (q' u).erase c := by
                  intro huN x hx
                  obtain ⟨hx_up, hxnF⟩ := Finset.mem_sdiff.mp hx
                  rw [Function.update_of_ne huv] at hx_up
                  refine Finset.mem_erase.mpr ⟨fun hxc ↦ hxnF ?_, hx_up⟩
                  rw [hxc]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨v,
                    (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp huN).symm,
                    Function.update_self v _ q'⟩⟩
                by_cases hu3 : u ∈ N3
                · obtain ⟨huN, hcard3⟩ := Finset.mem_filter.mp hu3
                  have hq'_univ : q' u = Finset.univ :=
                    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcard3]; decide)
                  have hle2 : (r1 u).card ≤ 2 := (Finset.card_le_card (hc_erase huN)).trans
                    (by rw [hq'_univ]; fin_cases c <;> decide)
                  have hw_le : weight (r1 u).card ≤ optimalWeightTwo δ := by
                    dsimp only [weight]
                    rcases (by omega : (r1 u).card = 0 ∨ (r1 u).card = 1 ∨ (r1 u).card = 2) with
                      h | h | h <;> simp [h] <;> linarith
                  simp [drop, huv, hu3, weight, hcard3]; linarith
                · by_cases hu2s : u ∈ N2 \ surv
                  · obtain ⟨hu2, huns⟩ := Finset.mem_sdiff.mp hu2s
                    obtain ⟨huN, hcard2⟩ := Finset.mem_filter.mp hu2
                    have hcm : c ∈ q' u := by
                      by_contra hnc; exact huns (Finset.mem_filter.mpr ⟨hu2, hnc⟩)
                    have hle1 : (r1 u).card ≤ 1 := (Finset.card_le_card (hc_erase huN)).trans
                      (by rw [Finset.card_erase_of_mem hcm, hcard2])
                    have hw_0 : weight (r1 u).card = 0 := by
                      dsimp only [weight]
                      rcases (by omega : (r1 u).card = 0 ∨ (r1 u).card = 1) with h | h <;> simp [h]
                    dsimp only [drop]
                    rw [ite_eq_right huv, ite_eq_right hu3, ite_eq_left hu2s, hw_0]
                    simp [weight, hcard2]
                  · dsimp only [drop]
                    rw [ite_eq_right huv, ite_eq_right hu3, ite_eq_right hu2s, add_zero]
                    have hle_c : (r1 u).card ≤ (q' u).card := Finset.card_le_card hr1_sub_q'
                    have h3_c : (q' u).card ≤ 3 := by simpa using Finset.card_le_univ (q' u)
                    dsimp only [weight]
                    split_ifs <;> first | omega | linarith
            have hsum_drop : ∑ u : V, drop u =
                1 + (N3.card : ℝ) * (1 - optimalWeightTwo δ) +
                  ((N2.card - surv.card : ℕ) : ℝ) * optimalWeightTwo δ := by
              have hvn3 : v ∉ N3 := fun hm ↦
                G.notMem_neighborFinset_self v (Finset.mem_filter.mp hm).1
              have hvn2 : v ∉ N2 \ surv := fun hm ↦
                G.notMem_neighborFinset_self v
                  (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1
              have hd_3_2 : Disjoint N3 (N2 \ surv) := Finset.disjoint_left.mpr fun u hu3 hu2 ↦ by
                have c3 := (Finset.mem_filter.mp hu3).2
                have c2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu2).1).2
                omega
              have hsplit : ∀ u : V, drop u =
                  (if u = v then (1 : ℝ) else 0) +
                  (if u ∈ N3 then 1 - optimalWeightTwo δ else 0) +
                  (if u ∈ N2 \ surv then optimalWeightTwo δ else 0) := by
                intro u; dsimp only [drop]
                by_cases h1 : u = v
                · subst h1; simp [hvn3, hvn2]
                · by_cases h2 : u ∈ N3
                  · have hn2 : u ∉ N2 \ surv := Finset.disjoint_left.mp hd_3_2 h2
                    simp [h1, h2, hn2]
                  · by_cases h3' : u ∈ N2 \ surv <;> simp [h1, h2, h3']
              have hcard_sd : (N2 \ surv).card = N2.card - surv.card := by
                have hsub_s : surv ⊆ N2 := Finset.filter_subset _ _
                have := Finset.card_sdiff_add_card_eq_card hsub_s
                omega
              simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                ite_true, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
                hcard_sd]
            have htot := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hpoint u
            rw [Finset.sum_add_distrib, hsum_drop] at htot
            linarith
          have h0_bound := (ih _ (hlt 0)).trans
            (Real.rpow_le_rpow_of_exponent_le hr1.le (hbranch_drop 0))
          have h1_bound := (ih _ (hlt 1)).trans
            (Real.rpow_le_rpow_of_exponent_le hr1.le (hbranch_drop 1))
          have h2_bound := (ih _ (hlt 2)).trans
            (Real.rpow_le_rpow_of_exponent_le hr1.le (hbranch_drop 2))
          have hdeg_v : δ ≤ N3.card + N2.card := by
            rw [ht_add_m]; exact hdeg.trans (G.minDegree_le_degree v)
          have hsum_le1 := branchingRoot_three_branch_sum_le_one hδ hdeg_v habc_eq
          calc (branchFor3ColoringLeaves G (Function.update q' v {0}) : ℝ) +
                (branchFor3ColoringLeaves G (Function.update q' v {1}) : ℝ) +
                (branchFor3ColoringLeaves G (Function.update q' v {2}) : ℝ)
              ≤ (branchingRoot δ) ^ (colorMeasure δ q') *
                  ((branchingRoot δ) ^
                      (-(1 + (N3.card : ℝ) * (1 - optimalWeightTwo δ) +
                        ((N2.card - N_no0.card : ℕ) : ℝ) * optimalWeightTwo δ)) +
                    (branchingRoot δ) ^
                      (-(1 + (N3.card : ℝ) * (1 - optimalWeightTwo δ) +
                        ((N2.card - N_no1.card : ℕ) : ℝ) * optimalWeightTwo δ)) +
                    (branchingRoot δ) ^
                      (-(1 + (N3.card : ℝ) * (1 - optimalWeightTwo δ) +
                        ((N2.card - N_no2.card : ℕ) : ℝ) * optimalWeightTwo δ))) := by
                rw [sub_eq_add_neg (colorMeasure δ q'), Real.rpow_add hr_pos]
                  at h0_bound h1_bound h2_bound
                rw [mul_add, mul_add]
                exact add_le_add (add_le_add h0_bound h1_bound) h2_bound
            _ ≤ (branchingRoot δ) ^ (colorMeasure δ q') * 1 :=
                mul_le_mul_of_nonneg_left hsum_le1 (Real.rpow_nonneg hr_pos.le _)
            _ = (branchingRoot δ) ^ (colorMeasure δ q') := mul_one _
        · simp only [h3, ↓reduceDIte, Nat.cast_one]
          exact Real.one_le_rpow hr1.le (colorMeasure_nonneg hδ q')
  have h1 : (branchFor3ColoringLeaves G p : ℝ) ≤ (branchingRoot δ) ^ (colorMeasure δ p) :=
    (hrec (totalColorLabels p) p le_rfl).trans
      (Real.rpow_le_rpow_of_exponent_le hr1.le (colorMeasure_mono hδ (applyColorRules_subset G p)))
  refine ⟨h1, ?_⟩
  rw [← Real.rpow_natCast]
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le hr1.le (colorMeasure_le_card hδ p))

end ColorBranching

section ThreeColCNF

open Cslib.Logic.PL Turing.MultiTapeTM

/-- Polynomial-time `3 * n`-variable 3-CNF compiler from `ThreeColoring` to `KSAT 3`. -/
def graphThreeColToThreeSAT (G : Cslib.Complexity.Graph) : CNF ℕ :=
  let V := G.distinctVertices.zipIdx
  (V.flatMap fun ui ↦
    [[(colVar 0 ui.2, true), (colVar 1 ui.2, true), (colVar 2 ui.2, true)]]) ++
    (V.flatMap fun ui ↦ V.flatMap fun wj ↦
      if G.adjBool ui.1 wj.1 then
        [[(colVar 0 ui.2, false), (colVar 0 wj.2, false)],
         [(colVar 1 ui.2, false), (colVar 1 wj.2, false)],
         [(colVar 2 ui.2, false), (colVar 2 wj.2, false)]]
      else [])

@[fun_prop]
theorem computableInPolyTime_graphThreeColToThreeSAT :
    ComputableInPolyTime graphThreeColToThreeSAT Cslib.Complexity.encGraph
      Cslib.Complexity.encCNF := by
  have hV : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.zipIdx)
      Cslib.Complexity.encGraph (encList (encPair encNat encUnary)) := by
    have hzip : ComputableInPolyTime (List.zipIdx (α := ℕ))
        (encList encNat) (encList (encPair encNat encUnary)) := by fun_prop
    exact hzip.comp Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hvtx : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) ↦
        ([[ (colVar 0 p.2.2, true), (colVar 1 p.2.2, true), (colVar 2 p.2.2, true) ]] : CNF ℕ))
      (encPair Cslib.Complexity.encGraph (encPair encNat encUnary))
      Cslib.Complexity.encCNF := by
    unfold Cslib.Complexity.encCNF
    fun_prop
  have hpair : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        (if p.1.1.adjBool p.1.2.1 p.2.1 then
          [[(colVar 0 p.1.2.2, false), (colVar 0 p.2.2, false)],
           [(colVar 1 p.1.2.2, false), (colVar 1 p.2.2, false)],
           [(colVar 2 p.1.2.2, false), (colVar 2 p.2.2, false)]]
        else [] : CNF ℕ))
      (encPair (encPair Cslib.Complexity.encGraph (encPair encNat encUnary))
        (encPair encNat encUnary))
      Cslib.Complexity.encCNF := by
    unfold Cslib.Complexity.encCNF
    fun_prop
  have inner : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) ↦
        p.1.distinctVertices.zipIdx.flatMap fun wj ↦
          if p.1.adjBool p.2.1 wj.1 then
            [[(colVar 0 p.2.2, false), (colVar 0 wj.2, false)],
             [(colVar 1 p.2.2, false), (colVar 1 wj.2, false)],
             [(colVar 2 p.2.2, false), (colVar 2 wj.2, false)]]
          else [])
      (encPair Cslib.Complexity.encGraph (encPair encNat encUnary))
      Cslib.Complexity.encCNF :=
    ComputableInPolyTime.flatMapWithInput (hV.comp (ComputableInPolyTime.fst _ _)) hpair
  unfold graphThreeColToThreeSAT
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.flatMapWithInput hV hvtx)
    (ComputableInPolyTime.flatMapWithInput hV inner)

theorem numVars_graphThreeColToThreeSAT_le (G : Cslib.Complexity.Graph) :
    (graphThreeColToThreeSAT G).numVars ≤ 3 * Graph.numVertices G + 3 := by
  have hsub : (graphThreeColToThreeSAT G).vars.toFinset ⊆
      Finset.range (3 * Graph.numVertices G + 3) := by
    intro x hx
    rw [List.mem_toFinset, CNF.mem_vars] at hx
    obtain ⟨c, hc, b, hlit⟩ := hx
    rw [Finset.mem_range]
    simp only [graphThreeColToThreeSAT, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ⟨⟨u, i⟩, hui, hc⟩ | ⟨⟨u, i⟩, hui, ⟨w, j⟩, hwj, hc⟩
    · have hi : i < Graph.numVertices G :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hui)).1
      simp only [List.mem_singleton] at hc
      subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlit
      rcases hlit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact colVar_lt (by decide) hi
    · have hi : i < Graph.numVertices G :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hui)).1
      have hj : j < Graph.numVertices G :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hwj)).1
      split_ifs at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlit
        · exact hlit.elim (fun h ↦ h.1 ▸ colVar_lt (by decide) hi)
            (fun h ↦ h.1 ▸ colVar_lt (by decide) hj)
        · exact hlit.elim (fun h ↦ h.1 ▸ colVar_lt (by decide) hi)
            (fun h ↦ h.1 ▸ colVar_lt (by decide) hj)
        · exact hlit.elim (fun h ↦ h.1 ▸ colVar_lt (by decide) hi)
            (fun h ↦ h.1 ▸ colVar_lt (by decide) hj)
      · simp at hc
  simpa only [CNF.numVars, Finset.card_range] using Finset.card_le_card hsub

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem mem_KSAT_three_graphThreeColToThreeSAT_iff (G : Cslib.Complexity.Graph) :
    graphThreeColToThreeSAT G ∈ Cslib.Complexity.KSAT 3 ↔
      G ∈ Cslib.Complexity.ThreeColoring := by
  have hwidth : ∀ c ∈ graphThreeColToThreeSAT G, c.length ≤ 3 := by
    intro c hc
    simp only [graphThreeColToThreeSAT, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ⟨_, _, hc⟩ | ⟨_, _, _, _, hc⟩
    · simp only [List.mem_singleton] at hc; subst hc; simp
    · split_ifs at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> simp
      · simp at hc
  rw [Cslib.Complexity.KSAT, Set.mem_ofPred_eq, and_iff_right hwidth,
    Cslib.Complexity.mem_KColoring_iff]
  let n := G.distinctVertices.length
  constructor
  · rintro ⟨σ, hσ⟩
    have heval := (CNF.eval_eq_true_iff _ _).mp hσ
    let colorIdx (i : ℕ) : ℕ :=
      if σ (colVar 0 i) then 0 else if σ (colVar 1 i) then 1 else 2
    have hcol_true : ∀ (i : ℕ), i < n → σ (colVar (colorIdx i) i) = true := by
      intro i hi
      have hcl : Clause.eval σ [(colVar 0 i, true), (colVar 1 i, true), (colVar 2 i, true)] =
          true := by
        refine heval _ (List.mem_append_left _ ?_)
        exact List.mem_flatMap.mpr ⟨(G.distinctVertices[i], i),
          List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), by simp⟩
      dsimp only [colorIdx]
      cases h0 : σ (colVar 0 i) <;> cases h1 : σ (colVar 1 i) <;> cases h2 : σ (colVar 2 i) <;>
        simp_all [Clause.eval, Literal.eval]
    refine ⟨fun v ↦ colorIdx (G.distinctVertices.idxOf v), fun v _ ↦ by
      dsimp only [colorIdx]; split_ifs <;> omega, fun u hu w hw hadj hceq ↦ ?_⟩
    have hu' : u ∈ G.distinctVertices := G.mem_distinctVertices.mpr hu
    have hw' : w ∈ G.distinctVertices := G.mem_distinctVertices.mpr hw
    let i := G.distinctVertices.idxOf u
    let j := G.distinctVertices.idxOf w
    have hi : i < n := List.idxOf_lt_length_iff.mpr hu'
    have hj : j < n := List.idxOf_lt_length_iff.mpr hw'
    have hui : G.distinctVertices[i] = u := List.getElem_idxOf hi
    have hwj : G.distinctVertices[j] = w := List.getElem_idxOf hj
    have hadjB : G.adjBool u w = true := (G.adjBool_eq_true_iff u w).mpr hadj
    have hpair : ∀ c ∈ ([[ (colVar 0 i, false), (colVar 0 j, false) ],
        [ (colVar 1 i, false), (colVar 1 j, false) ],
        [ (colVar 2 i, false), (colVar 2 j, false) ]] : CNF ℕ), c.eval σ = true := by
      intro c hc
      refine heval c (List.mem_append_right _ ?_)
      refine List.mem_flatMap.mpr ⟨(u, i),
        List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hi, hui]), ?_⟩
      exact List.mem_flatMap.mpr ⟨(w, j),
        List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hj, hwj]),
        by simpa [hadjB] using hc⟩
    have hci := hcol_true i hi
    have hcj := hcol_true j hj
    have hc_lt : colorIdx i < 3 := by dsimp only [colorIdx]; split_ifs <;> omega
    have hceq' : colorIdx i = colorIdx j := hceq
    rw [hceq'] at hci
    rcases (by omega : colorIdx j = 0 ∨ colorIdx j = 1 ∨ colorIdx j = 2) with h | h | h
    · have hcl := hpair [(colVar 0 i, false), (colVar 0 j, false)] (by simp)
      rw [h] at hci hcj; simp [Clause.eval, Literal.eval, hci, hcj] at hcl
    · have hcl := hpair [(colVar 1 i, false), (colVar 1 j, false)] (by simp)
      rw [h] at hci hcj; simp [Clause.eval, Literal.eval, hci, hcj] at hcl
    · have hcl := hpair [(colVar 2 i, false), (colVar 2 j, false)] (by simp)
      rw [h] at hci hcj; simp [Clause.eval, Literal.eval, hci, hcj] at hcl
  · rintro ⟨col, hlt, hproper⟩
    let σ (x : ℕ) : Bool :=
      decide (col (G.distinctVertices.getD (x / 3) 0) = x % 3)
    have hσ (c i : ℕ) (hc : c < 3) :
        σ (colVar c i) = decide (col (G.distinctVertices.getD i 0) = c) := by
      dsimp only [σ]
      rw [colVar_div_three hc, colVar_mod_three hc]
    refine ⟨σ, (CNF.eval_eq_true_iff _ _).mpr fun cl hcl ↦ ?_⟩
    simp only [graphThreeColToThreeSAT, List.mem_append, List.mem_flatMap] at hcl
    rcases hcl with ⟨⟨u, i⟩, hui, hcl⟩ | ⟨⟨u, i⟩, hui, ⟨w, j⟩, hwj, hcl⟩
    · obtain ⟨hi, hu_eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hui)
      dsimp only at hi hu_eq
      simp only [List.mem_singleton] at hcl
      subst hcl
      have huV : u ∈ G.vertices :=
        G.mem_distinctVertices.mp (hu_eq ▸ List.getElem_mem hi)
      have hcu : col (G.distinctVertices.getD i 0) < 3 := by
        rw [list_getD_eq_getElem _ _ hi, hu_eq]
        exact hlt u huV
      simp only [Clause.eval, Literal.eval, hσ 0 i (by omega), hσ 1 i (by omega),
        hσ 2 i (by omega), List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq]
      omega
    · obtain ⟨hi, hu_eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hui)
      obtain ⟨hj, hw_eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hwj)
      dsimp only at hi hu_eq hj hw_eq
      split_ifs at hcl with hadjB
      · have huV : u ∈ G.vertices :=
          G.mem_distinctVertices.mp (hu_eq ▸ List.getElem_mem hi)
        have hwV : w ∈ G.vertices :=
          G.mem_distinctVertices.mp (hw_eq ▸ List.getElem_mem hj)
        have hne_col : col u ≠ col w :=
          hproper u huV w hwV ((G.adjBool_eq_true_iff u w).mp hadjB)
        have hgi : G.distinctVertices.getD i 0 = u := by rw [list_getD_eq_getElem _ _ hi, hu_eq]
        have hgj : G.distinctVertices.getD j 0 = w := by rw [list_getD_eq_getElem _ _ hj, hw_eq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl
        · simp only [Clause.eval, Literal.eval, hσ 0 i (by omega), hσ 0 j (by omega), hgi, hgj,
            List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
            decide_eq_false_iff_not]
          by_cases h0 : col u = 0
          · exact Or.inr fun h0' ↦ hne_col (h0.trans h0'.symm)
          · exact Or.inl h0
        · simp only [Clause.eval, Literal.eval, hσ 1 i (by omega), hσ 1 j (by omega), hgi, hgj,
            List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
            decide_eq_false_iff_not]
          by_cases h1 : col u = 1
          · exact Or.inr fun h1' ↦ hne_col (h1.trans h1'.symm)
          · exact Or.inl h1
        · simp only [Clause.eval, Literal.eval, hσ 2 i (by omega), hσ 2 j (by omega), hgi, hgj,
            List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
            decide_eq_false_iff_not]
          by_cases h2 : col u = 2
          · exact Or.inr fun h2' ↦ hne_col (h2.trans h2'.symm)
          · exact Or.inl h2
      · simp at hcl

/-- `ThreeColoring` is decidable in subexponential time (hence `O*(b^n)` for every `b > 1`) in
`Graph.numVertices` on multi-tape Turing machines. -/
theorem decidableInSubexpTime_ThreeColoring :
    Cslib.Complexity.DecidableInSubexpTime Cslib.Complexity.ThreeColoring
      Cslib.Complexity.encGraph Graph.numVertices :=
  Cslib.Complexity.DecidableInSubexpTime.of_reduction
    computableInPolyTime_graphThreeColToThreeSAT
    (fun G ↦ (mem_KSAT_three_graphThreeColToThreeSAT_iff G).symm)
    numVars_graphThreeColToThreeSAT_le
    (Cslib.Complexity.CountingNativeEndpoint.decidableInSubexpTime_KSAT 3)

end ThreeColCNF

/-- **Theorem 27 (Multi-Tape Turing-Machine Exponential-Time Complexity Form)**
(`3coloringminimumdegreec.tex:9-11`): for every `δ ≥ 3`, `ThreeColoringMinDeg δ` is decidable in
time `O*((branchingRoot δ)^n)` (`n = Graph.numVertices G`) on multi-tape Turing machines. -/
theorem decidableInExpTime_ThreeColoringMinDeg (δ : ℕ) (_hδ : 3 ≤ δ) :
    Cslib.Complexity.DecidableInExpTime (ThreeColoringMinDeg δ) Cslib.Complexity.encGraph
      Graph.numVertices (Real.logb 2 (branchingRoot δ)) := by
  open Turing.MultiTapeTM in
  let minDegCheck (G : Cslib.Complexity.Graph) : Bool :=
    let V := G.distinctVertices
    if δ = 0 then true
    else decide (1 ≤ V.length) && V.all fun u ↦ decide (δ ≤ V.countP fun w ↦ G.adjBool u w)
  let unsatCNF : Cslib.Logic.PL.CNF ℕ := [[(0, true)], [(0, false)]]
  let f (G : Cslib.Complexity.Graph) : Cslib.Logic.PL.CNF ℕ :=
    if minDegCheck G then graphThreeColToThreeSAT G else unsatCNF
  have hmd_poly : ComputableInPolyTime minDegCheck Cslib.Complexity.encGraph encBool := by
    have hV := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
    have hlen := (ComputableInPolyTime.length_list encNat).comp hV
    have hdeg : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          p.1.distinctVertices.countP fun w ↦ p.1.adjBool p.2 w)
        (encPair Cslib.Complexity.encGraph encNat) encUnary :=
      ComputableInPolyTime.countPWithInput (hV.comp (ComputableInPolyTime.fst _ _)) (by fun_prop)
    dsimp only [minDegCheck]
    split_ifs
    · exact .const true
    · refine ComputableInPolyTime.bool_and' (by fun_prop)
        (ComputableInPolyTime.allWithInput hV (by fun_prop))
  have hf_poly : ComputableInPolyTime f Cslib.Complexity.encGraph Cslib.Complexity.encCNF :=
    hmd_poly.ite computableInPolyTime_graphThreeColToThreeSAT (.const unsatCNF)
  have hmd_iff : ∀ G : Cslib.Complexity.Graph, minDegCheck G = true ↔ δ ≤ Graph.minDeg G := by
    intro G
    dsimp only [minDegCheck]
    split_ifs with h0
    · subst h0; simp
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      have hdeg_eq : ∀ (u : ℕ) (hu : u ∈ G.distinctVertices),
          (G.distinctVertices.countP fun w ↦ G.adjBool u w) =
            G.induced.degree ⟨u, G.mem_distinctVertices.mp hu⟩ := by
        intro u hu
        let u' : {w // w ∈ G.vertices} := ⟨u, G.mem_distinctVertices.mp hu⟩
        rw [List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup (G.nodup_distinctVertices.filter _)]
        have hcard_map : (G.induced.neighborFinset u').card =
            ((G.induced.neighborFinset u').map (Function.Embedding.subtype _)).card :=
          (Finset.card_map _).symm
        rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hcard_map]
        congr 1; ext w
        simp only [List.mem_toFinset, List.mem_filter, G.mem_distinctVertices,
          G.adjBool_eq_true_iff, Finset.mem_map, Function.Embedding.coe_subtype,
          _root_.SimpleGraph.mem_neighborFinset, Cslib.Complexity.Graph.induced_adj]
        exact ⟨fun ⟨hwV, hadj⟩ ↦ ⟨⟨w, hwV⟩, hadj, rfl⟩,
          fun ⟨⟨w', hw'V⟩, hadj, heq⟩ ↦ by subst heq; exact ⟨hw'V, hadj⟩⟩
      by_cases hV : G.distinctVertices = []
      · have hmd0 : Graph.minDeg G = 0 := by
          have _ : IsEmpty {w // w ∈ G.vertices} :=
            ⟨fun w ↦ List.not_mem_nil (hV ▸ G.mem_distinctVertices.mpr w.2)⟩
          change G.induced.minDegree = 0
          simp [_root_.SimpleGraph.minDegree]
        simp [hV, hmd0, h0]
      · have h1 : 1 ≤ G.distinctVertices.length :=
          Nat.pos_iff_ne_zero.mpr (List.length_pos_iff_ne_nil.mpr hV |>.ne')
        simp only [h1, true_and]
        obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil G.distinctVertices hV
        have _ : Nonempty {w // w ∈ G.vertices} := ⟨⟨u₀, G.mem_distinctVertices.mp hu₀⟩⟩
        obtain ⟨v_min, hv_min⟩ := G.induced.exists_minimal_degree_vertex
        constructor
        · intro hall
          have hv_DV : v_min.1 ∈ G.distinctVertices := G.mem_distinctVertices.mpr v_min.2
          have := hall v_min.1 hv_DV
          rwa [hdeg_eq v_min.1 hv_DV, ← hv_min] at this
        · intro hle u hu
          rw [hdeg_eq u hu]; exact hle.trans (G.induced.minDegree_le_degree _)
  have hf_iff : ∀ G : Cslib.Complexity.Graph,
      G ∈ ThreeColoringMinDeg δ ↔ f G ∈ Cslib.Complexity.KSAT 3 := by
    intro G
    have hunsat : unsatCNF ∉ Cslib.Complexity.KSAT 3 := by
      rintro ⟨_, σ, hσ⟩
      have hev := (Cslib.Logic.PL.CNF.eval_eq_true_iff _ _).mp hσ
      have h1 := hev [(0, true)] (by simp [unsatCNF])
      have h2 := hev [(0, false)] (by simp [unsatCNF])
      cases h0 : σ 0 <;> simp [Cslib.Logic.PL.Clause.eval, Cslib.Logic.PL.Literal.eval, h0] at h1 h2
    dsimp only [f]
    by_cases hg : minDegCheck G = true
    · rw [ite_eq_left hg, mem_KSAT_three_graphThreeColToThreeSAT_iff, mem_ThreeColoringMinDeg_iff,
        and_iff_right ((hmd_iff G).mp hg)]
    · rw [ite_eq_right hg, mem_ThreeColoringMinDeg_iff]
      exact ⟨fun ⟨hmd, _⟩ ↦ (hg ((hmd_iff G).mpr hmd)).elim, fun h ↦ (hunsat h).elim⟩
  have hf_vars : ∀ G : Cslib.Complexity.Graph, (f G).numVars ≤ 3 * Graph.numVertices G + 3 := by
    intro G; dsimp only [f]; split_ifs
    · exact numVars_graphThreeColToThreeSAT_le G
    · have : unsatCNF.numVars ≤ 1 := by decide
      omega
  have hsub : Cslib.Complexity.DecidableInSubexpTime (ThreeColoringMinDeg δ)
      Cslib.Complexity.encGraph Graph.numVertices :=
    Cslib.Complexity.DecidableInSubexpTime.of_reduction hf_poly hf_iff hf_vars
      (Cslib.Complexity.CountingNativeEndpoint.decidableInSubexpTime_KSAT 3)
  exact hsub _ (Real.logb_pos (by norm_num) (one_lt_branchingRoot δ))

/-! ## Analytical Comparison with Dominating-Set Bound `μ(δ)` and Meijer's `1.3217` -/

/-- Dominating-set exponential base `μ(δ) = 3 ^ ((1 + ln(δ + 1)) / (1 + δ))` of
Kawarabayashi–Thorup / Fomin et al. (`3coloringminimumdegreec.tex:3, 43`). -/
noncomputable def dominatingSetBase (δ : ℕ) : ℝ :=
  (3 : ℝ) ^ ((1 + Real.log ((δ : ℝ) + 1)) / (1 + (δ : ℝ)))

/-- **Analytical Proof of Vroon and Bodlaender's Conjecture** (`3coloringminimumdegreec.tex:15-28`
and Table 1, `L35-45`): for **every** positive minimum degree `δ ≥ 1` (not merely `0 < δ ≤ 100`
and Table 1), `branchingRoot δ < dominatingSetBase δ`. -/
theorem branchingRoot_lt_dominatingSetBase {δ : ℕ} (hδ : 1 ≤ δ) :
    branchingRoot δ < dominatingSetBase δ := by
  set μ := dominatingSetBase δ
  have hlog3_gt_one : 1 < Real.log 3 := by
    have h_inv : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6)]
    have hpow : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) h_inv 6
    rw [← Real.exp_nat_mul, show (6 : ℕ) * (-1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg] at hpow
    have hexp_lt3 : Real.exp 1 < 3 := by
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have h1 : (5 / 6 : ℝ) ^ 6 * Real.exp 1 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hpow hpos.le).trans_eq (inv_mul_cancel₀ hpos.ne')
      nlinarith [show (1 : ℝ) < (5 / 6 : ℝ) ^ 6 * 3 by norm_num]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp_lt3
  have hμ_gt1 : 1 < μ := by
    dsimp only [μ, dominatingSetBase]
    refine Real.one_lt_rpow (by norm_num) ?_
    have hlog_nn : 0 ≤ Real.log ((δ : ℝ) + 1) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ; linarith)
    have hden_pos : 0 < 1 + (δ : ℝ) := by have : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ; linarith
    exact div_pos (by linarith) hden_pos
  rw [branchingRoot_lt_iff_pos δ hμ_gt1.le, branchingPoly_eq_mul]
  by_cases hδ2 : 2 ≤ δ
  · have hδ1_ge3 : (3 : ℝ) ≤ (δ : ℝ) + 1 := by
      have : (2 : ℝ) ≤ (δ : ℝ) := Nat.cast_le.mpr hδ2
      linarith
    have hlog_ge : Real.log 3 ≤ Real.log ((δ : ℝ) + 1) :=
      Real.log_le_log (by norm_num) hδ1_ge3
    have hlog_gt1 : 1 < Real.log ((δ : ℝ) + 1) := hlog3_gt_one.trans_le hlog_ge
    have hden_pos : 0 < 1 + (δ : ℝ) := by linarith
    have hμ_exp : μ = Real.exp (Real.log 3 * ((1 + Real.log ((δ : ℝ) + 1)) / (1 + (δ : ℝ)))) := by
      dsimp only [μ, dominatingSetBase]
      exact Real.rpow_def_of_pos (by norm_num) _
    have hpow_gt : 3 * ((δ : ℝ) + 1) < μ ^ (δ + 1) := by
      rw [hμ_exp, ← Real.exp_nat_mul]
      have hmul_eq : ((δ + 1 : ℕ) : ℝ) *
          (Real.log 3 * ((1 + Real.log ((δ : ℝ) + 1)) / (1 + (δ : ℝ)))) =
          Real.log 3 + Real.log 3 * Real.log ((δ : ℝ) + 1) := by
        have hcast : ((δ + 1 : ℕ) : ℝ) = 1 + (δ : ℝ) := by push_cast; ring
        rw [hcast]; field_simp
      rw [hmul_eq, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have hlt_exp : (δ : ℝ) + 1 < Real.exp (Real.log 3 * Real.log ((δ : ℝ) + 1)) := by
        conv_lhs => rw [← Real.exp_log (by linarith : 0 < (δ : ℝ) + 1)]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      linarith
    have hsub_ge : Real.log 3 * ((1 + Real.log ((δ : ℝ) + 1)) / (1 + (δ : ℝ))) ≤ μ - 1 := by
      rw [hμ_exp]
      linarith [Real.add_one_le_exp (Real.log 3 * ((1 + Real.log ((δ : ℝ) + 1)) / (1 + (δ : ℝ))))]
    have hprod : 3 * Real.log 3 * (1 + Real.log ((δ : ℝ) + 1)) < μ ^ (δ + 1) * (μ - 1) := by
      have hsub_pos : 0 < Real.log 3 * ((1 + Real.log ((δ : ℝ) + 1)) / (1 + (δ : ℝ))) :=
        mul_pos (by linarith) (div_pos (by linarith) hden_pos)
      calc 3 * Real.log 3 * (1 + Real.log ((δ : ℝ) + 1))
          = (3 * ((δ : ℝ) + 1)) *
              (Real.log 3 * ((1 + Real.log ((δ : ℝ) + 1)) / (1 + (δ : ℝ)))) := by
            field_simp; ring
        _ < μ ^ (δ + 1) * (Real.log 3 * ((1 + Real.log ((δ : ℝ) + 1)) / (1 + (δ : ℝ)))) :=
            mul_lt_mul_of_pos_right hpow_gt hsub_pos
        _ ≤ μ ^ (δ + 1) * (μ - 1) :=
            mul_le_mul_of_nonneg_left hsub_ge (pow_nonneg (by linarith) _)
    nlinarith
  · have hδ_eq : δ = 1 := by omega
    subst hδ_eq
    have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
      have h_inv : (17 / 18 : ℝ) ≤ Real.exp (-1 / 18) := by
        linarith [Real.add_one_le_exp (-1 / 18)]
      have hpow : (17 / 18 : ℝ) ^ 12 ≤ (Real.exp (-1 / 18)) ^ 12 :=
        pow_le_pow_left₀ (by norm_num) h_inv 12
      rw [← Real.exp_nat_mul, show (12 : ℕ) * (-1 / 18 : ℝ) = -(2 / 3) by norm_num,
        Real.exp_neg] at hpow
      have hexp_lt2 : Real.exp (2 / 3) < 2 := by
        have hpos : 0 < Real.exp (2 / 3) := Real.exp_pos _
        have h1 : (17 / 18 : ℝ) ^ 12 * Real.exp (2 / 3) ≤ 1 :=
          (mul_le_mul_of_nonneg_right hpow hpos.le).trans_eq (inv_mul_cancel₀ hpos.ne')
        nlinarith [show (1 : ℝ) < (17 / 18 : ℝ) ^ 12 * 2 by norm_num]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt2
    have hμ_exp : μ = Real.exp (Real.log 3 * ((1 + Real.log 2) / 2)) := by
      dsimp only [μ, dominatingSetBase]
      norm_num
      exact Real.rpow_def_of_pos (by norm_num) _
    have hμ6_gt : (243 : ℝ) < μ ^ 6 := by
      rw [hμ_exp, ← Real.exp_nat_mul]
      have h243 : (243 : ℝ) = Real.exp (5 * Real.log 3) := by
        have : (243 : ℝ) = (3 : ℝ) ^ (5 : ℕ) := by norm_num
        rw [this, ← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_nat_mul]
        norm_num
      rw [h243]
      exact Real.exp_lt_exp.mpr (by nlinarith)
    have h12_5_lt_μ : (12 / 5 : ℝ) < μ := by
      by_contra hle; push Not at hle
      have hpow6 : μ ^ 6 ≤ (12 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (by linarith) hle 6
      norm_num at hpow6
      linarith
    have hsq : (12 / 5 : ℝ) ^ 2 < μ ^ 2 := pow_lt_pow_left₀ h12_5_lt_μ (by norm_num) (by decide)
    change 0 < μ ^ 2 * (μ - 1) - 6
    nlinarith

/-- Quantitative threshold of Section 7 (`3coloringminimumdegreec.tex:30-31`): for every `δ ≥ 10`,
`branchingRoot δ < 1.3217` (outperforming Meijer's `O*(1.3217^n)` general 3-colouring algorithm). -/
theorem branchingRoot_lt_13217_of_ten_le {δ : ℕ} (hδ : 10 ≤ δ) :
    branchingRoot δ < (1.3217 : ℝ) := by
  have hle : branchingRoot δ ≤ branchingRoot 10 :=
    (eq_or_lt_of_le hδ).elim (fun h ↦ by rw [h]) (fun h ↦ (branchingRoot_strictAnti h).le)
  refine hle.trans_lt ((branchingRoot_lt_iff_pos 10 (by norm_num)).mpr ?_)
  rw [branchingPoly_eq_mul]; norm_num

/-- Explicit verification of all 9 degrees in Table 1 (`3coloringminimumdegreec.tex:35-45`). -/
theorem table1_branchingRoot_lt_dominatingSetBase :
    ∀ δ ∈ ([3, 15, 25, 42, 50, 75, 100, 642, 8703] : List ℕ),
      branchingRoot δ < dominatingSetBase δ := by
  intro δ hδ
  refine branchingRoot_lt_dominatingSetBase ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
  rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Non-Degenerate Joint Witness for Sections 6 and 7 (`δ ≥ 3`, Stable Cutset & 3-Colouring) -/

/-- 10-vertex connected graph (`minDegree = 4 ≥ 3`): two copies of `C_4 = K_{2, 2}` on `{0..3}` and
`{4..7}` joined to an independent 2-vertex cutset `{8, 9}`. -/
@[expose] def octaPrism10 : _root_.SimpleGraph (Fin 10) where
  Adj i j :=
    (i.1 < 4 ∧ j.1 < 4 ∧ i.1 / 2 ≠ j.1 / 2) ∨
    (4 ≤ i.1 ∧ i.1 < 8 ∧ 4 ≤ j.1 ∧ j.1 < 8 ∧ i.1 / 2 ≠ j.1 / 2) ∨
    (i.1 < 8 ∧ 8 ≤ j.1) ∨
    (8 ≤ i.1 ∧ j.1 < 8)
  symm := ⟨fun i j h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h3, h4, h1, h2, h5.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
  loopless := ⟨fun i h ↦ by omega⟩

instance instDecidableAdjOctaPrism10 : DecidableRel octaPrism10.Adj :=
  fun i j ↦ (inferInstance : Decidable (
    (i.1 < 4 ∧ j.1 < 4 ∧ i.1 / 2 ≠ j.1 / 2) ∨
    (4 ≤ i.1 ∧ i.1 < 8 ∧ 4 ≤ j.1 ∧ j.1 < 8 ∧ i.1 / 2 ≠ j.1 / 2) ∨
    (i.1 < 8 ∧ 8 ≤ j.1) ∨
    (8 ≤ i.1 ∧ j.1 < 8)))

/-- Joint non-vacuity witness for Sections 6 & 7: `octaPrism10` is connected, has minimum degree
`4 ≥ 3`, admits a stable cutset (`{8, 9}`), and is properly 3-colorable. -/
theorem octaPrism10_joint_witness :
    octaPrism10.Connected ∧
      3 ≤ octaPrism10.minDegree ∧
      PaperLib.SimpleGraph.HasStableCutset octaPrism10 ∧
      octaPrism10.Colorable 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    have hr8 : ∀ w : Fin 10, octaPrism10.Reachable 8 w := by
      have h80 : octaPrism10.Adj 8 0 := by decide
      have h09 : octaPrism10.Adj 0 9 := by decide
      intro w; fin_cases w
      · exact (by decide : octaPrism10.Adj 8 0).reachable
      · exact (by decide : octaPrism10.Adj 8 1).reachable
      · exact (by decide : octaPrism10.Adj 8 2).reachable
      · exact (by decide : octaPrism10.Adj 8 3).reachable
      · exact (by decide : octaPrism10.Adj 8 4).reachable
      · exact (by decide : octaPrism10.Adj 8 5).reachable
      · exact (by decide : octaPrism10.Adj 8 6).reachable
      · exact (by decide : octaPrism10.Adj 8 7).reachable
      · exact .refl 8
      · exact h80.reachable.trans h09.reachable
    exact (hr8 u).symm.trans (hr8 v)
  · obtain ⟨v_min, hv_min⟩ := octaPrism10.exists_minimal_degree_vertex
    rw [hv_min, ← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases v_min <;> decide
  · refine ⟨{(8 : Fin 10), 9}, ?_, PaperLib.SimpleGraph.isCutset_iff_exists_separation.mpr ?_⟩
    · intro u hu v hv huv
      fin_cases u <;> fin_cases v <;> simp_all [octaPrism10]
    · refine ⟨{w : Fin 10 | w.1 < 4}, {w : Fin 10 | 4 ≤ w.1 ∧ w.1 < 8},
        ⟨0, by decide⟩, ⟨4, by decide⟩,
        Set.disjoint_left.mpr fun w h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega,
        ?_, ?_⟩
      · ext w; fin_cases w <;> simp
      · intro u hu v hv
        fin_cases u <;> fin_cases v <;> simp_all [octaPrism10]
  · refine ⟨_root_.SimpleGraph.Coloring.mk
      (fun w : Fin 10 ↦ if 8 ≤ w.1 then 2 else if (w.1 / 2) % 2 = 0 then 0 else 1) ?_⟩
    intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all [octaPrism10]

end Papers.arxiv_2510_09432
