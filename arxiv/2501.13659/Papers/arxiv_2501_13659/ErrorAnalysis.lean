module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnupriya Anupindi, Peter Kritzer,
   "Reduced digital nets", arXiv:2501.13659, https://arxiv.org/abs/2501.13659. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.NetDiscrepancy
public import Papers.arxiv_2501_13659.RowReduced

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Star Discrepancy Error Analysis for Row-Reduced Digital Nets

This module formalizes Section 2.3 of Anupindi and Kritzer, *Reduced digital nets*
(`arXiv:2501.13659v1`):
- Equation `\eqref{AKeq:disc_bound_global}` (`weightedStarDiscrepancy_rowReduced_le_split`):
  decomposition of the weighted star discrepancy bound for row-reduced digital nets into inactive
  subsets `u ⊈ [s*]`, active singletons `u ⊆ [s*]` with `|u| = 1`, and active multi-index subsets
  `u ⊆ [s*]` with `|u| ≥ 2`;
- Equation `\eqref{AKeq:disc_term_1}` (`productWeight_le_of_not_subset_active`,
  `weightedStarDiscrepancy_inactive_le`): product-weight bound for subsets containing an inactive
  coordinate `j ∉ [s*]`;
- Equations `\eqref{AKeq:disc_term_2}` and `\eqref{AKeq:disc_term_3}`
  (`weightedStarDiscrepancy_singleton_active_le`, `weightedStarDiscrepancy_multi_active_le`):
  substitution of the Corollary 1 projection quality bounds into the active singleton and
  multi-index maxima;
- Equation `\eqref{AKeq:disc_bound_global_2}` (`weightedStarDiscrepancy_rowReduced_le`):
  the combined explicit weighted star discrepancy bound in terms of the original projected quality
  parameters `(t_u)` and reduction indices `(w_j)`.

## Main declarations

- `Papers.arxiv_2501_13659.supOrZero`, `Papers.arxiv_2501_13659.nonemptySubsets`:
  finite maximum over possibly empty subfamilies in `ℝ` and the collection of nonempty subsets of
  `Fin s`.
- `Papers.arxiv_2501_13659.weightedStarDiscrepancy_rowReduced_le_split`:
  equation `\eqref{AKeq:disc_bound_global}`.
- `Papers.arxiv_2501_13659.productWeight_le_of_not_subset_active`,
  `Papers.arxiv_2501_13659.weightedStarDiscrepancy_inactive_le`:
  equation `\eqref{AKeq:disc_term_1}`.
- `Papers.arxiv_2501_13659.weightedStarDiscrepancy_singleton_active_le`,
  `Papers.arxiv_2501_13659.weightedStarDiscrepancy_multi_active_le`:
  equations `\eqref{AKeq:disc_term_2}` and `\eqref{AKeq:disc_term_3}`.
- `Papers.arxiv_2501_13659.weightedStarDiscrepancy_rowReduced_le`:
  equation `\eqref{AKeq:disc_bound_global_2}`.

## Source correspondence

- `Row_red_250123_arXiv.tex`:
  Section 2.3, equations `\eqref{AKeq:disc_bound_global}`, `\eqref{AKeq:disc_term_1}`,
  `\eqref{AKeq:disc_term_2}`, `\eqref{AKeq:disc_term_3}`, and `\eqref{AKeq:disc_bound_global_2}`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2501_13659

/-! ### 1. Finite maxima over subfamilies and nonempty subsets -/

/-- Maximum of `f : α → ℝ` over a finite set `S`, defaulting to `0` when `S` is empty. -/
noncomputable def supOrZero {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h f else 0

/-- Definitional unfolding of `supOrZero`. -/
lemma supOrZero_def {α : Type*} (S : Finset α) (f : α → ℝ) :
    supOrZero S f = if h : S.Nonempty then S.sup' h f else 0 := by
  unfold supOrZero; rfl

/-- If `f` is non-negative on `S`, then `0 ≤ supOrZero S f`. -/
lemma supOrZero_nonneg {α : Type*} {S : Finset α} {f : α → ℝ} (hf : ∀ a ∈ S, 0 ≤ f a) :
    0 ≤ supOrZero S f := by
  rw [supOrZero_def]
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact (hf a ha).trans (Finset.le_sup' f ha)
  · exact le_rfl

/-- Every element `a ∈ S` satisfies `f a ≤ supOrZero S f`. -/
lemma le_supOrZero {α : Type*} {S : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ S) :
    f a ≤ supOrZero S f := by
  have hne : S.Nonempty := ⟨a, ha⟩
  rw [supOrZero_def, dite_eq_left hne]
  exact Finset.le_sup' f ha

/-- If `0 ≤ c` and `f a ≤ c` for all `a ∈ S`, then `supOrZero S f ≤ c`. -/
lemma supOrZero_le {α : Type*} {S : Finset α} {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ a ∈ S, f a ≤ c) :
    supOrZero S f ≤ c := by
  rw [supOrZero_def]
  split_ifs with h
  · exact Finset.sup'_le h f hf
  · exact hc

/-- Monotonicity of `supOrZero` in the objective function when `f` is non-negative. -/
lemma supOrZero_mono {α : Type*} {S : Finset α} {f g : α → ℝ}
    (hf : ∀ a ∈ S, 0 ≤ f a) (hfg : ∀ a ∈ S, f a ≤ g a) :
    supOrZero S f ≤ supOrZero S g := by
  refine supOrZero_le (supOrZero_nonneg fun a ha ↦ (hf a ha).trans (hfg a ha)) fun a ha ↦ ?_
  exact (hfg a ha).trans (le_supOrZero ha)

/-- Finset of all nonempty subsets `∅ ≠ u ⊆ Fin s`. -/
def nonemptySubsets (s : ℕ) : Finset (Finset (Fin s)) :=
  (Finset.univ : Finset (Fin s)).powerset.filter Finset.Nonempty

/-- Definitional unfolding of `nonemptySubsets`. -/
lemma nonemptySubsets_def (s : ℕ) :
    nonemptySubsets s = (Finset.univ : Finset (Fin s)).powerset.filter Finset.Nonempty := by
  unfold nonemptySubsets; rfl

/-- Membership in `nonemptySubsets s`. -/
@[simp, grind =]
lemma mem_nonemptySubsets {s : ℕ} {u : Finset (Fin s)} :
    u ∈ nonemptySubsets s ↔ u.Nonempty := by
  simp [nonemptySubsets]

/-! ### 2. Three-way discrepancy split `\eqref{AKeq:disc_bound_global}` -/

private lemma linfStarDiscrepancy_le_card {d N : ℕ} (Q : Fin N → Fin d → ℝ) :
    NumberTheory.Discrepancy.linfStarDiscrepancy Q ≤ (N : ℝ) := by
  rw [NumberTheory.Discrepancy.linfStarDiscrepancy_def]
  have hne : (Set.Icc (0 : Fin d → ℝ) 1).Nonempty := ⟨1, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hvol : MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 y) ≤ 1 := by
    rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ hy.1 i)]
    exact Finset.prod_le_one₀ (fun i _ ↦ hy.1 i) (fun i _ ↦ hy.2 i)
  exact NumberTheory.Discrepancy.abs_localDiscrepancy_le Q hvol

/-- Equation `\eqref{AKeq:disc_bound_global}`: for any `b^m`-point set `P` in `[0, 1)^s` (`b ≥ 2`,
`s ≥ 1`) and non-negative weights `γ`, the weighted star discrepancy is bounded by the maximum of
three terms over nonempty `u ⊆ Fin s`:
1. `γ u` for `u ⊈ activeCoordSet m w`;
2. `γ u * (b^{t̃_u} / b^m)` for `u ⊆ activeCoordSet m w` with `|u| = 1`;
3. `γ u * (b^{t̃_u} / b^m) * fkBound b |u| m` for `u ⊆ activeCoordSet m w` with `|u| ≥ 2`. -/
theorem weightedStarDiscrepancy_rowReduced_le_split {b m s : ℕ} (hb : 2 ≤ b) (hs : 1 ≤ s)
    {P : Fin (b ^ m) → Fin s → ℝ} (hP : ∀ k, P k ∈ QMC.halfOpenUnitCube s)
    (w : Fin s → ℕ) {γ : Finset (Fin s) → ℝ} (hγ : ∀ u, u.Nonempty → 0 ≤ γ u) :
    QMC.weightedStarDiscrepancy γ P ≤
      max (supOrZero ((nonemptySubsets s).filter fun u ↦ ¬ u ⊆ activeCoordSet m w) γ)
        (max
          (supOrZero ((nonemptySubsets s).filter fun u ↦ u ⊆ activeCoordSet m w ∧ u.card = 1)
            (fun u ↦ γ u * ((b : ℝ) ^ projMinQualityParam b m s P u / (b : ℝ) ^ m)))
          (supOrZero ((nonemptySubsets s).filter fun u ↦ u ⊆ activeCoordSet m w ∧ 2 ≤ u.card)
            (fun u ↦ γ u * ((b : ℝ) ^ projMinQualityParam b m s P u / (b : ℝ) ^ m *
              QMC.fkBound b u.card m)))) := by
  classical
  have hbm_pos_nat : 0 < b ^ m := pow_pos (by omega) m
  have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  rw [QMC.weightedStarDiscrepancy_eq_max_linfStarDiscrepancy hs hbm_pos_nat hγ hP]
  refine Finset.sup'_le _ _ fun u hu ↦ ?_
  have hu_ne : u.Nonempty := (Finset.mem_filter.1 hu).2
  have hγu : 0 ≤ γ u := hγ u hu_ne
  by_cases hsub : u ⊆ activeCoordSet m w
  · let γu : Finset (Fin s) → ℝ := fun v ↦ if v = u then γ u else 0
    have hγu_nn : ∀ v, v.Nonempty → 0 ≤ γu v := fun v _ ↦ by
      dsimp only [γu]; split_ifs <;> [exact hγu; exact le_rfl]
    have hfk := QMC.weightedStarDiscrepancy_le_fk13_proj hb hs hP hγu_nn
      (tProj := projMinQualityParam b m s P) (fun v hv ↦ by
        rw [projMinQualityParam_def]
        exact QMC.isTMSNet_minQualityParam (Finset.Nonempty.card_pos hv)
          (QMC.projPoints_mem_halfOpenUnitCube hP v))
    rw [QMC.weightedStarDiscrepancy_eq_max_linfStarDiscrepancy hs hbm_pos_nat hγu_nn hP] at hfk
    have hterm : γ u * NumberTheory.Discrepancy.linfStarDiscrepancy (QMC.projPoints P u) /
        ((b ^ m : ℕ) : ℝ) ≤
        γ u * ((b : ℝ) ^ projMinQualityParam b m s P u / (b : ℝ) ^ m *
          (if u.card = 1 then 1 else QMC.fkBound b u.card m)) := by
      have hlhs : γ u * NumberTheory.Discrepancy.linfStarDiscrepancy (QMC.projPoints P u) /
          ((b ^ m : ℕ) : ℝ) =
          γu u * NumberTheory.Discrepancy.linfStarDiscrepancy (QMC.projPoints P u) /
            ((b ^ m : ℕ) : ℝ) := by simp [γu]
      rw [hlhs]
      refine ((Finset.le_sup' (fun v ↦ γu v * NumberTheory.Discrepancy.linfStarDiscrepancy
        (QMC.projPoints P v) / ((b ^ m : ℕ) : ℝ)) hu).trans hfk).trans ?_
      refine Finset.sup'_le _ _ fun v _ ↦ ?_
      by_cases hvu : v = u
      · subst hvu; simp [γu]
      · simp only [γu, hvu, ↓reduceIte, zero_mul]
        exact mul_nonneg hγu (mul_nonneg (by positivity) (by
          split_ifs with hc1
          · exact zero_le_one
          · exact QMC.fkBound_nonneg hb (by have := Finset.Nonempty.card_pos hu_ne; omega) m))
    rcases Nat.lt_trichotomy u.card 1 with hc0 | hc1 | hc2
    · exfalso; have := Finset.Nonempty.card_pos hu_ne; omega
    · simp only [hc1, ↓reduceIte, mul_one] at hterm
      have hmem : u ∈ (nonemptySubsets s).filter fun v ↦ v ⊆ activeCoordSet m w ∧ v.card = 1 :=
        Finset.mem_filter.2 ⟨mem_nonemptySubsets.2 hu_ne, hsub, hc1⟩
      exact hterm.trans ((le_supOrZero
        (f := fun v ↦ γ v * ((b : ℝ) ^ projMinQualityParam b m s P v / (b : ℝ) ^ m))
        hmem).trans (le_max_of_le_right (le_max_left _ _)))
    · simp only [show u.card ≠ 1 by omega, ↓reduceIte] at hterm
      have hmem : u ∈ (nonemptySubsets s).filter fun v ↦ v ⊆ activeCoordSet m w ∧ 2 ≤ v.card :=
        Finset.mem_filter.2 ⟨mem_nonemptySubsets.2 hu_ne, hsub, hc2⟩
      exact hterm.trans ((le_supOrZero
        (f := fun v ↦ γ v * ((b : ℝ) ^ projMinQualityParam b m s P v / (b : ℝ) ^ m *
          QMC.fkBound b v.card m))
        hmem).trans (le_max_of_le_right (le_max_right _ _)))
  · have hdisc_le : NumberTheory.Discrepancy.linfStarDiscrepancy (QMC.projPoints P u) ≤
        ((b ^ m : ℕ) : ℝ) :=
      linfStarDiscrepancy_le_card (QMC.projPoints P u)
    have hcast : ((b ^ m : ℕ) : ℝ) = (b : ℝ) ^ m := by push_cast; rfl
    have hle_gamma : γ u * NumberTheory.Discrepancy.linfStarDiscrepancy (QMC.projPoints P u) /
        ((b ^ m : ℕ) : ℝ) ≤ γ u := by
      rw [hcast] at hdisc_le ⊢
      rw [div_le_iff₀ hbm_pos]
      exact mul_le_mul_of_nonneg_left hdisc_le hγu
    have hmem : u ∈ (nonemptySubsets s).filter fun v ↦ ¬ v ⊆ activeCoordSet m w :=
      Finset.mem_filter.2 ⟨mem_nonemptySubsets.2 hu_ne, hsub⟩
    exact hle_gamma.trans ((le_supOrZero (f := γ) hmem).trans (le_max_left _ _))

/-! ### 3. Termwise bounds `\eqref{AKeq:disc_term_1}`, `\eqref{AKeq:disc_term_2}`,
`\eqref{AKeq:disc_term_3}`, and combined bound `\eqref{AKeq:disc_bound_global_2}` -/

/-- Equation `\eqref{AKeq:disc_term_1}` (elementwise): for product weights `γ` and any subset
`u ⊈ activeCoordSet m w`, `γ u ≤ b^{-m} ∏_{j ∈ u} γ_j (1 + b^{w_j})`. -/
theorem productWeight_le_of_not_subset_active {b m s : ℕ} (hb : 2 ≤ b) (w : Fin s → ℕ)
    {γ1 : Fin s → ℝ} {γ : Finset (Fin s) → ℝ} (hγ : IsProductWeights γ1 γ)
    {u : Finset (Fin s)} (hnot : ¬ u ⊆ activeCoordSet m w) :
    γ u ≤ (1 / (b : ℝ) ^ m) * ∏ j ∈ u, γ1 j * (1 + (b : ℝ) ^ (w j)) := by
  classical
  rw [isProductWeights_iff] at hγ
  have hbpos : (0 : ℝ) < b := by positivity
  have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  obtain ⟨j₀, hj₀u, hj₀not⟩ := Finset.not_subset.1 hnot
  rw [mem_activeCoordSet, not_lt] at hj₀not
  let v := u ∩ activeCoordSet m w
  have hv_union : v ∪ (u \ v) = u := Finset.union_sdiff_of_subset (Finset.inter_subset_left)
  have hv_disj : Disjoint v (u \ v) := Finset.disjoint_sdiff
  have hj₀_sdiff : j₀ ∈ u \ v := by
    simp only [v, Finset.mem_sdiff, Finset.mem_inter, mem_activeCoordSet]
    exact ⟨hj₀u, fun h ↦ by omega⟩
  have hfactor_ge_one : ∀ j : Fin s, 1 ≤ 1 + (b : ℝ) ^ (w j) := fun j ↦ by
    have : (0 : ℝ) ≤ (b : ℝ) ^ (w j) := by positivity
    linarith
  have hprod_ge_one : ∀ S : Finset (Fin s), 1 ≤ ∏ j ∈ S, (1 + (b : ℝ) ^ (w j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha]
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (1 + (b : ℝ) ^ (w a)) * ∏ j ∈ S, (1 + (b : ℝ) ^ (w j)) :=
            mul_le_mul (hfactor_ge_one a) ih zero_le_one (by positivity)
  have hbm_le_prod : (b : ℝ) ^ m ≤ ∏ j ∈ u \ v, (1 + (b : ℝ) ^ (w j)) := by
    have h1 : (b : ℝ) ^ m ≤ 1 + (b : ℝ) ^ (w j₀) := by
      have hpow : (b : ℝ) ^ m ≤ (b : ℝ) ^ (w j₀) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) hj₀not
      linarith
    have h2 : 1 + (b : ℝ) ^ (w j₀) ≤ ∏ j ∈ u \ v, (1 + (b : ℝ) ^ (w j)) := by
      rw [← Finset.mul_prod_erase (u \ v) (fun j ↦ 1 + (b : ℝ) ^ (w j)) hj₀_sdiff]
      exact le_mul_of_one_le_right (by positivity) (hprod_ge_one _)
    exact h1.trans h2
  have hone_le_v : (1 : ℝ) ≤ ∏ j ∈ v, (1 + (b : ℝ) ^ (w j)) := hprod_ge_one v
  have hprod_all : (b : ℝ) ^ m ≤ ∏ j ∈ u, (1 + (b : ℝ) ^ (w j)) := by
    rw [← hv_union, Finset.prod_union hv_disj]
    calc (b : ℝ) ^ m = 1 * (b : ℝ) ^ m := (one_mul _).symm
      _ ≤ (∏ j ∈ v, (1 + (b : ℝ) ^ (w j))) * (∏ j ∈ u \ v, (1 + (b : ℝ) ^ (w j))) :=
          mul_le_mul hone_le_v hbm_le_prod (by positivity) (by positivity)
  rw [hγ.2.2 u, Finset.prod_mul_distrib]
  have hγu_pos : 0 ≤ ∏ j ∈ u, γ1 j := Finset.prod_nonneg fun j _ ↦ (hγ.1 j).le
  calc ∏ j ∈ u, γ1 j
      = (1 / (b : ℝ) ^ m) * ((∏ j ∈ u, γ1 j) * (b : ℝ) ^ m) := by field_simp
    _ ≤ (1 / (b : ℝ) ^ m) * ((∏ j ∈ u, γ1 j) * ∏ j ∈ u, (1 + (b : ℝ) ^ (w j))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_all hγu_pos) (by positivity)

/-- Equation `\eqref{AKeq:disc_term_1}` (maximum over inactive subsets). -/
theorem weightedStarDiscrepancy_inactive_le {b m s : ℕ} (hb : 2 ≤ b) (w : Fin s → ℕ)
    {γ1 : Fin s → ℝ} {γ : Finset (Fin s) → ℝ} (hγ : IsProductWeights γ1 γ) :
    supOrZero ((nonemptySubsets s).filter fun u ↦ ¬ u ⊆ activeCoordSet m w) γ ≤
      supOrZero ((nonemptySubsets s).filter fun u ↦ ¬ u ⊆ activeCoordSet m w)
        (fun u ↦ (1 / (b : ℝ) ^ m) * ∏ j ∈ u, γ1 j * (1 + (b : ℝ) ^ (w j))) := by
  refine supOrZero_mono (fun u _ ↦ hγ.nonneg u) fun u hu ↦ ?_
  exact productWeight_le_of_not_subset_active hb w hγ (Finset.mem_filter.1 hu).2

/-- Equation `\eqref{AKeq:disc_term_2}`: maximum over active singleton subsets `u = {j}`
(`j ∈ activeCoordSet m w`) bounded via Corollary 1. -/
theorem weightedStarDiscrepancy_singleton_active_le {b m s : ℕ} [hp : Fact b.Prime]
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} {tProj : Finset (Fin s) → ℕ}
    (hC : IsProjectedDigitalNet b m s tProj C)
    (w : Fin s → ℕ) (hw : IsReductionIndices w)
    {γ1 : Fin s → ℝ} {γ : Finset (Fin s) → ℝ} (hγ : IsProductWeights γ1 γ) :
    supOrZero ((nonemptySubsets s).filter fun u ↦ u ⊆ activeCoordSet m w ∧ u.card = 1)
      (fun u ↦ γ u * ((b : ℝ) ^ projMinQualityParam b m s
        (QMC.digitalNetPoint b m s (rowReduceMatrices w C)) u / (b : ℝ) ^ m)) ≤
    supOrZero (activeCoordSet m w)
      (fun j ↦ γ1 j * ((b : ℝ) ^ (min m (max (w j) (tProj {j}))) / (b : ℝ) ^ m)) := by
  rw [isProductWeights_iff] at hγ
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  refine supOrZero_le (supOrZero_nonneg fun j _ ↦ mul_nonneg (hγ.1 j).le (by positivity))
    fun u hu ↦ ?_
  obtain ⟨_, hsub, hcard1⟩ := Finset.mem_filter.1 hu
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hcard1
  have hj_act : j ∈ activeCoordSet m w := hsub (Finset.mem_singleton_self j)
  have ht_le := projMinQualityParam_rowReduceMatrices_le hC w hw {j} (Finset.singleton_nonempty j)
  dsimp only at ht_le
  rw [Finset.max'_singleton] at ht_le
  have hγj : γ {j} = γ1 j := by rw [hγ.2.2, Finset.prod_singleton]
  have hpow : (b : ℝ) ^ projMinQualityParam b m s
      (QMC.digitalNetPoint b m s (rowReduceMatrices w C)) {j} ≤
      (b : ℝ) ^ (min m (max (w j) (tProj {j}))) :=
    pow_le_pow_right₀ hb_ge1 ht_le
  have hle : γ {j} * ((b : ℝ) ^ projMinQualityParam b m s
        (QMC.digitalNetPoint b m s (rowReduceMatrices w C)) {j} / (b : ℝ) ^ m) ≤
      γ1 j * ((b : ℝ) ^ (min m (max (w j) (tProj {j}))) / (b : ℝ) ^ m) := by
    rw [hγj]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hbm_pos.le) (hγ.1 j).le
  exact hle.trans (le_supOrZero (f := fun i ↦ γ1 i * ((b : ℝ) ^ (min m (max (w i) (tProj {i}))) /
    (b : ℝ) ^ m)) hj_act)

/-- Equation `\eqref{AKeq:disc_term_3}`: maximum over active multi-index subsets `u ⊆ [s*]` with
`|u| ≥ 2` bounded via Corollary 1. -/
theorem weightedStarDiscrepancy_multi_active_le {b m s : ℕ} [hp : Fact b.Prime]
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} {tProj : Finset (Fin s) → ℕ}
    (hC : IsProjectedDigitalNet b m s tProj C)
    (w : Fin s → ℕ) (hw : IsReductionIndices w)
    {γ1 : Fin s → ℝ} {γ : Finset (Fin s) → ℝ} (hγ : IsProductWeights γ1 γ) :
    supOrZero ((nonemptySubsets s).filter fun u ↦ u ⊆ activeCoordSet m w ∧ 2 ≤ u.card)
      (fun u ↦ γ u * ((b : ℝ) ^ projMinQualityParam b m s
        (QMC.digitalNetPoint b m s (rowReduceMatrices w C)) u / (b : ℝ) ^ m *
        QMC.fkBound b u.card m)) ≤
    supOrZero ((nonemptySubsets s).filter fun u ↦ u ⊆ activeCoordSet m w ∧ 2 ≤ u.card)
      (fun u ↦ if hu : u.Nonempty then
        γ u * ((b : ℝ) ^ (min m (max (w (u.max' hu)) (tProj u))) / (b : ℝ) ^ m *
          QMC.fkBound b u.card m) else 0) := by
  have hb2 : 2 ≤ b := hp.out.two_le
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  refine supOrZero_mono (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · have hprops := (Finset.mem_filter.1 hu).2
    exact mul_nonneg (hγ.nonneg u) (mul_nonneg (by positivity) (QMC.fkBound_nonneg hb2 hprops.2 m))
  · have hu_ne : u.Nonempty := mem_nonemptySubsets.1 (Finset.mem_filter.1 hu).1
    have hprops := (Finset.mem_filter.1 hu).2
    rw [dite_eq_left hu_ne]
    have ht_le := projMinQualityParam_rowReduceMatrices_le hC w hw u hu_ne
    dsimp only at ht_le
    have hpow : (b : ℝ) ^ projMinQualityParam b m s
        (QMC.digitalNetPoint b m s (rowReduceMatrices w C)) u ≤
        (b : ℝ) ^ (min m (max (w (u.max' hu_ne)) (tProj u))) :=
      pow_le_pow_right₀ hb_ge1 ht_le
    have hfk_nn := QMC.fkBound_nonneg hb2 hprops.2 m
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hbm_pos.le) hfk_nn)
      (hγ.nonneg u)

/-- Main Error Bound `\eqref{AKeq:disc_bound_global_2}` (Section 2.3): explicit upper bound on the
weighted star discrepancy of a row-reduced digital net in terms of the original projected quality
parameters `(t_u)`, reduction indices `(w_j)`, and product weights `(γ_j)`. -/
theorem weightedStarDiscrepancy_rowReduced_le {b m s : ℕ} [hp : Fact b.Prime]
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} {tProj : Finset (Fin s) → ℕ}
    (hC : IsProjectedDigitalNet b m s tProj C)
    (w : Fin s → ℕ) (hw : IsReductionIndices w)
    {γ1 : Fin s → ℝ} {γ : Finset (Fin s) → ℝ} (hγ : IsProductWeights γ1 γ) :
    QMC.weightedStarDiscrepancy γ (QMC.digitalNetPoint b m s (rowReduceMatrices w C)) ≤
      max
        (supOrZero ((nonemptySubsets s).filter fun u ↦ ¬ u ⊆ activeCoordSet m w)
          (fun u ↦ (1 / (b : ℝ) ^ m) * ∏ j ∈ u, γ1 j * (1 + (b : ℝ) ^ (w j))))
        (max
          (supOrZero (activeCoordSet m w)
            (fun j ↦ γ1 j * ((b : ℝ) ^ (min m (max (w j) (tProj {j}))) / (b : ℝ) ^ m)))
          (supOrZero ((nonemptySubsets s).filter fun u ↦ u ⊆ activeCoordSet m w ∧ 2 ≤ u.card)
            (fun u ↦ if hu : u.Nonempty then
              γ u * ((b : ℝ) ^ (min m (max (w (u.max' hu)) (tProj u))) / (b : ℝ) ^ m *
                QMC.fkBound b u.card m) else 0))) := by
  have hs := (isProjectedDigitalNet_iff b m s tProj C).1 hC |>.1
  have hsplit := weightedStarDiscrepancy_rowReduced_le_split hp.out.two_le hs
    (QMC.digitalNetPoint_mem_halfOpenUnitCube (rowReduceMatrices w C)) w
    (fun u _ ↦ hγ.nonneg u)
  have ht1 := weightedStarDiscrepancy_inactive_le (m := m) hp.out.two_le w hγ
  have ht2 := weightedStarDiscrepancy_singleton_active_le hC w hw hγ
  have ht3 := weightedStarDiscrepancy_multi_active_le hC w hw hγ
  exact hsplit.trans (max_le_max ht1 (max_le_max ht2 ht3))

end Papers.arxiv_2501_13659
