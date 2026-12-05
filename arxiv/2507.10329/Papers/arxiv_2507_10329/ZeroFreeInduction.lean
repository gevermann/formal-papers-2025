/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the
   probability of intersection", arXiv:2507.10329, https://arxiv.org/abs/2507.10329, DOI:
   https://doi.org/10.1017/s0963548326100492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ConeIntegral
public import PaperLib.Probability.Independence.ProductCoords
public import Papers.arxiv_2507_10329.InductionBase

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Zero-Freeness Induction Step and Theorem 2.3

This module formalizes the general induction step `(3.5)`–`(3.7)` and **Theorem (2.3)** of
Alexander Barvinok, *Computing the probability of intersection*
(`markov.tex`, `arXiv:2507.10329`).

## Main declarations

All declarations live in `Papers.arxiv_2507_10329`:

- `general_step_statementI`, `general_step_statementII`: general induction step `(3.5)`–`(3.7)`
  propagating `StatementI` and `StatementII` from `n + 1` functions to `n + 2` functions.
- `induction_statementI_and_II`: complete inductive proof of `StatementI` and `StatementII` for
  all `n + 1 ≥ 1` under `BarvinokFnHypothesis`.
- `zero_free_prod_integral_ne_zero_of_le`, `zero_free_prod_integral_ne_zero`: **Theorem (2.3)**
  establishing `∫ x, ∏ i : Fin n, f i x ∂Measure.pi μ ≠ 0` under Barvinok's modulus and
  probability bounds (both with `Δ = max 5 (sup Δi)` and for any `Δ ≥ 5` bounding all `Δi i`).

## Source correspondence

- `markov.tex`:
  - Section `(3.5)` (`(3.5.1)`–`(3.5.12)`): private slicing, Markov events, cone-angle, and
    double-integral replacement helpers.
  - Section `(3.6)` (`(3.6.1)`–`(3.6.5)`): `general_step_statementI`.
  - Section `(3.7)` (`(3.7.1)`–`(3.7.7)`): `general_step_statementII`.
  - Section `(2.3)` (`Theorem 2.3`, `(2.3.1)`–`(2.3.2)`): `zero_free_prod_integral_ne_zero`,
    `zero_free_prod_integral_ne_zero_of_le`.

## Formalization Notes

- Section `(2.6)` (`Lemma 2.6`) is used at `(3.5.4)` via the repaired fixed-threshold form
  `prob_slice_ge_le_inv_of_lt` from `Papers.arxiv_2507_10329.Preliminaries`.
-/

public section

namespace Papers.arxiv_2507_10329

open Finset Function MeasureTheory Set
open scoped BigOperators ENNReal

universe u_ι u_Ω

section StepHelpers

private lemma min_pred_of_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    min (a - 1) ((b - 1) + 1) = min a (b + 1) - 1 ∧ 1 ≤ min a (b + 1) := by
  omega

private noncomputable def splitSupport {ι : Type*} [Fintype ι] {n : ℕ}
    (S : Fin (n + 2) → Finset ι) (p : ι → Prop) [DecidablePred p] :
    Fin (n + 1) → Finset {j : ι // ¬ p j} :=
  fun i ↦ @Finset.filter {j : ι // ¬ p j} (fun j ↦ j.1 ∈ S i.castSucc)
    (Classical.decPred _) Finset.univ

private lemma mem_splitSupport {ι : Type*} [Fintype ι] {n : ℕ}
    {S : Fin (n + 2) → Finset ι} {p : ι → Prop} [DecidablePred p]
    {i : Fin (n + 1)} {j : {j : ι // ¬ p j}} :
    j ∈ splitSupport S p i ↔ j.1 ∈ S i.castSucc := by
  simp only [splitSupport, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def splitI {ι : Type*} {n : ℕ}
    (S : Fin (n + 2) → Finset ι) : Finset (Fin (n + 1)) :=
  @Finset.filter (Fin (n + 1))
    (fun i : Fin (n + 1) ↦ ¬ Disjoint (S i.castSucc) (S (Fin.last (n + 1))))
    (Classical.decPred _) Finset.univ

private noncomputable def splitR {ι : Type*} {n : ℕ}
    (S : Fin (n + 2) → Finset ι) (r : Fin (n + 2) → ℕ) : Fin (n + 1) → ℕ :=
  fun i ↦ if i ∈ splitI S then r i.castSucc - 1 else r i.castSucc

private noncomputable def splitDeg {ι : Type*} {n : ℕ}
    (S : Fin (n + 2) → Finset ι) (Δi : Fin (n + 2) → ℕ) : Fin (n + 1) → ℕ :=
  fun i ↦ if i ∈ splitI S then Δi i.castSucc - 1 else Δi i.castSucc

private lemma splitI_card_le {ι : Type*} {Ω : ι → Type*} {n : ℕ}
    {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ} {Δ : ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hcs : CoordSupportBound S r Δi Δ f) :
    (splitI S).card ≤ Δ := by
  classical
  let e : Fin (n + 1) ↪ Fin (n + 2) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  have hsub : (splitI S).map e ⊆ Finset.univ.filter (fun j : Fin (n + 2) ↦
      j ≠ Fin.last (n + 1) ∧ ¬ Disjoint (S (Fin.last (n + 1))) (S j)) := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    have hi_nd : ¬ Disjoint (S i.castSucc) (S (Fin.last (n + 1))) :=
      (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).mp hi |>.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Fin.castSucc_lt_last i).ne, fun hd ↦ hi_nd hd.symm⟩
  calc
    (splitI S).card = ((splitI S).map e).card := (Finset.card_map _).symm
    _ ≤ (Finset.univ.filter (fun j : Fin (n + 2) ↦
          j ≠ Fin.last (n + 1) ∧ ¬ Disjoint (S (Fin.last (n + 1))) (S j))).card :=
        Finset.card_le_card hsub
    _ ≤ Δi (Fin.last (n + 1)) := hcs.conflict_card_le (Fin.last (n + 1))
    _ ≤ Δ := (coordSupportBound_iff.mp hcs).2.2.2.2 (Fin.last (n + 1))

private lemma splitSupport_coordSupportBound {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} {n : ℕ} {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ} {Δ : ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hcs : CoordSupportBound S r Δi Δ f)
    (p : ι → Prop) [DecidablePred p] (hp : ∀ j, p j ↔ j ∈ S (Fin.last (n + 1)))
    (u : Π j : {j : ι // p j}, Ω j.1) :
    CoordSupportBound (splitSupport S p) (splitR S r) (splitDeg S Δi) Δ
      (fun i : Fin (n + 1) ↦ Function.coordSlice p u (f i.castSucc)) := by
  classical
  have hcs' := coordSupportBound_iff.mp hcs
  rw [coordSupportBound_iff]
  refine ⟨hcs'.1, ?_, ?_, ?_, ?_⟩
  · intro i
    have hd : DependsOn (Function.coordSlice p u (f i.castSucc))
        {j : {j : ι // ¬ p j} | j.1 ∈ (S i.castSucc : Set ι)} :=
      Function.dependsOn_coordSlice u (hcs'.2.1 i.castSucc)
    exact hd.mono fun j hj ↦ Finset.mem_coe.mpr (mem_splitSupport.mpr hj)
  · intro i
    by_cases hi : i ∈ splitI S
    · have hnd : ¬ Disjoint (S i.castSucc) (S (Fin.last (n + 1))) :=
        (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).mp hi |>.2
      obtain ⟨j₀, hj₀₁, hj₀₂⟩ := Finset.not_disjoint_iff.mp hnd
      have hpj₀ : p j₀ := (hp j₀).mpr hj₀₂
      have himg : (splitSupport S p i).image Subtype.val ⊆ (S i.castSucc).erase j₀ := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        have hk' : k.1 ∈ S i.castSucc := mem_splitSupport.mp hk
        have hne : k.1 ≠ j₀ := fun heq ↦ k.2 (heq ▸ hpj₀)
        exact Finset.mem_erase.mpr ⟨hne, hk'⟩
      have hcard : (splitSupport S p i).card ≤ (S i.castSucc).card - 1 := by
        calc
          (splitSupport S p i).card = ((splitSupport S p i).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ ((S i.castSucc).erase j₀).card := Finset.card_le_card himg
          _ = (S i.castSucc).card - 1 := Finset.card_erase_of_mem hj₀₁
      have hrle := hcs'.2.2.1 i.castSucc
      dsimp only [splitR]
      simp only [hi, ↓reduceIte]
      omega
    · have himg : (splitSupport S p i).image Subtype.val ⊆ S i.castSucc := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        exact mem_splitSupport.mp hk
      have hcard : (splitSupport S p i).card ≤ (S i.castSucc).card := by
        calc
          (splitSupport S p i).card = ((splitSupport S p i).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (S i.castSucc).card := Finset.card_le_card himg
      dsimp only [splitR]
      simp only [hi, ↓reduceIte]
      exact hcard.trans (hcs'.2.2.1 i.castSucc)
  · intro i
    let e : Fin (n + 1) ↪ Fin (n + 2) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
    let N' := @Finset.filter (Fin (n + 1))
      (fun j ↦ j ≠ i ∧ ¬ Disjoint (splitSupport S p i) (splitSupport S p j))
      (Classical.decPred _) Finset.univ
    let N := Finset.univ.filter
      (fun k : Fin (n + 2) ↦ k ≠ i.castSucc ∧ ¬ Disjoint (S i.castSucc) (S k))
    have hsub : N'.map e ⊆ N := by
      intro k hk
      rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ j).mp hj with
        ⟨_, hjne, hnd⟩
      have hndS : ¬ Disjoint (S i.castSucc) (S j.castSucc) := by
        obtain ⟨c, hc₁, hc₂⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.not_disjoint_iff.mpr
          ⟨c.1, mem_splitSupport.mp hc₁, mem_splitSupport.mp hc₂⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun heq ↦ hjne (Fin.castSucc_injective _ heq), hndS⟩
    have hN : N.card ≤ Δi i.castSucc := hcs.conflict_card_le i.castSucc
    change N'.card ≤ splitDeg S Δi i
    dsimp only [splitDeg]
    by_cases hi : i ∈ splitI S
    · have hlast_mem : Fin.last (n + 1) ∈ N :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Fin.castSucc_lt_last i).ne',
            (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).mp hi |>.2⟩
      have hlast_nmem : Fin.last (n + 1) ∉ N'.map e := by
        simp only [Finset.mem_map, e, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro j _ heq
        exact (Fin.castSucc_lt_last j).ne heq
      have hsub2 : N'.map e ⊆ N.erase (Fin.last (n + 1)) :=
        Finset.subset_erase.mpr ⟨hsub, hlast_nmem⟩
      have hcard : N'.card ≤ N.card - 1 := by
        calc
          N'.card = (N'.map e).card := (Finset.card_map _).symm
          _ ≤ (N.erase (Fin.last (n + 1))).card := Finset.card_le_card hsub2
          _ = N.card - 1 := Finset.card_erase_of_mem hlast_mem
      simp only [hi, ↓reduceIte]
      omega
    · have hcard : N'.card ≤ N.card := (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
      simp only [hi, ↓reduceIte]
      exact hcard.trans hN
  · intro i
    dsimp only [splitDeg]
    split_ifs <;> have := hcs'.2.2.2.2 i.castSucc <;> omega

private lemma splitI_mem_pos_bounds {ι : Type*} {Ω : ι → Type*} {n : ℕ}
    {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ} {Δ : ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hcs : CoordSupportBound S r Δi Δ f)
    {i : Fin (n + 1)} (hi : i ∈ splitI S) :
    1 ≤ r i.castSucc ∧ 1 ≤ Δi i.castSucc ∧
      min (splitR S r i) (splitDeg S Δi i + 1) =
        min (r i.castSucc) (Δi i.castSucc + 1) - 1 ∧
      1 ≤ min (r i.castSucc) (Δi i.castSucc + 1) := by
  classical
  have hcs' := coordSupportBound_iff.mp hcs
  have hnd : ¬ Disjoint (S i.castSucc) (S (Fin.last (n + 1))) :=
    (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).mp hi |>.2
  obtain ⟨_, hj₁, _⟩ := Finset.not_disjoint_iff.mp hnd
  have hr : 1 ≤ r i.castSucc :=
    (Finset.one_le_card.mpr ⟨_, hj₁⟩).trans (hcs'.2.2.1 i.castSucc)
  let N := Finset.univ.filter
    (fun k : Fin (n + 2) ↦ k ≠ i.castSucc ∧ ¬ Disjoint (S i.castSucc) (S k))
  have hlast_mem : Fin.last (n + 1) ∈ N :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.castSucc_lt_last i).ne', hnd⟩
  have hΔi : 1 ≤ Δi i.castSucc :=
    (Finset.one_le_card.mpr ⟨_, hlast_mem⟩).trans (hcs.conflict_card_le i.castSucc)
  dsimp only [splitR, splitDeg]
  simp only [hi, ↓reduceIte]
  exact ⟨hr, hΔi, min_pred_of_pos hr hΔi⟩

private lemma coordSlice_eq_of_not_mem_splitI {ι : Type*}
    {Ω : ι → Type*} {n : ℕ} {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ} {Δ : ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hcs : CoordSupportBound S r Δi Δ f)
    (p : ι → Prop) [DecidablePred p] (hp : ∀ j, p j ↔ j ∈ S (Fin.last (n + 1)))
    {i : Fin (n + 1)} (hi : i ∉ splitI S) (u₁ u₂ : Π j : {j : ι // p j}, Ω j.1)
    (y : Π j : {j : ι // ¬ p j}, Ω j.1) :
    Function.coordSlice p u₁ (f i.castSucc) y = Function.coordSlice p u₂ (f i.castSucc) y := by
  classical
  have hdisj : Disjoint (S i.castSucc) (S (Fin.last (n + 1))) := by
    by_contra hnd
    exact hi ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).mpr
      ⟨Finset.mem_univ _, hnd⟩)
  refine (coordSupportBound_iff.mp hcs).2.1 i.castSucc fun j hj ↦ ?_
  have hj_not : ¬ p j := fun hpj ↦
    Finset.disjoint_left.mp hdisj hj ((hp j).mp hpj)
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj_not]

private lemma prob_coordSlice_lt_of_not_mem_splitI {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (μ j)] {n : ℕ} {S : Fin (n + 2) → Finset ι}
    {r Δi : Fin (n + 2) → ℕ} {Δ : ℕ} {f : Fin (n + 2) → (Π j, Ω j) → ℂ}
    (hf : BarvinokFnHypothesis μ S r Δi Δ f) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ j, p j ↔ j ∈ S (Fin.last (n + 1))) {i : Fin (n + 1)} (hi : i ∉ splitI S)
    (u : Π j : {j : ι // p j}, Ω j.1) :
    (Measure.pi fun j : {j : ι // ¬ p j} ↦ μ j.1).real
        {y | Function.coordSlice p u (f i.castSucc) y ≠ 1} <
      (3 * (Δ : ℝ)) ^ (-3 * ((min (splitR S r i) (splitDeg S Δi i + 1) : ℕ) : ℤ)) := by
  have hf' := barvinokFnHypothesis_iff.mp hf
  let μ₁ := Measure.pi (fun j : {j : ι // p j} ↦ μ j.1)
  let μ₂ := Measure.pi (fun j : {j : ι // ¬ p j} ↦ μ j.1)
  let E : Set (Π j, Ω j) := {x | f i.castSucc x ≠ 1}
  have hE_meas : MeasurableSet E := (hf'.2.1 i.castSucc) (measurableSet_singleton (1 : ℂ)).compl
  have hE_split := measureReal_measurePi_split μ p hE_meas
  have hconst : ∀ u' : Π j : {j : ι // p j}, Ω j.1,
      μ₂.real {y | (Equiv.piEquivPiSubtypeProd p Ω).symm (u', y) ∈ E} =
        μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1} := by
    intro u'
    congr 1
    ext y
    change Function.coordSlice p u' (f i.castSucc) y ≠ 1 ↔
      Function.coordSlice p u (f i.castSucc) y ≠ 1
    rw [coordSlice_eq_of_not_mem_splitI hf'.1 p hp hi u' u y]
  have hint_eq : (Measure.pi μ).real E =
      μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1} := by
    rw [hE_split]
    have hcongr : (∫ u' : Π j : {j : ι // p j}, Ω j.1,
          μ₂.real {y | (Equiv.piEquivPiSubtypeProd p Ω).symm (u', y) ∈ E} ∂μ₁) =
        ∫ _u' : Π j : {j : ι // p j}, Ω j.1,
          μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1} ∂μ₁ :=
      integral_congr_ae (ae_of_all _ hconst)
    change (∫ u' : Π j : {j : ι // p j}, Ω j.1,
        μ₂.real {y | (Equiv.piEquivPiSubtypeProd p Ω).symm (u', y) ∈ E} ∂μ₁) = _
    rw [hcongr, integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul]
  rw [← hint_eq]
  simpa [splitR, splitDeg, hi] using hf'.2.2.2 i.castSucc

private lemma prob_good_event_compl_le {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (μ j)] {n : ℕ} {S : Fin (n + 2) → Finset ι}
    {r Δi : Fin (n + 2) → ℕ} {Δ : ℕ} {f : Fin (n + 2) → (Π j, Ω j) → ℂ}
    (hf : BarvinokFnHypothesis μ S r Δi Δ f) (hne : (S (Fin.last (n + 1))).Nonempty)
    (p : ι → Prop) [DecidablePred p] (hp : ∀ j, p j ↔ j ∈ S (Fin.last (n + 1))) :
    let μ₁ := Measure.pi (fun j : {j : ι // p j} ↦ μ j.1)
    let μ₂ := Measure.pi (fun j : {j : ι // ¬ p j} ↦ μ j.1)
    let A : Set (Π j : {j : ι // p j}, Ω j.1) :=
      {u | ∀ i ∈ splitI S, μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1} <
        (3 * (Δ : ℝ)) ^ (-3 * ((min (splitR S r i) (splitDeg S Δi i + 1) : ℕ) : ℤ))}
    let y₀ : Π j : {j : ι // ¬ p j}, Ω j.1 :=
      fun j ↦ (MeasureTheory.nonempty_of_isProbabilityMeasure (μ j.1)).some
    let B : Set (Π j : {j : ι // p j}, Ω j.1) :=
      {u | f (Fin.last (n + 1)) ((Equiv.piEquivPiSubtypeProd p Ω).symm (u, y₀)) = 1}
    MeasurableSet A ∧ MeasurableSet B ∧
      μ₁.real (Aᶜ ∪ Bᶜ) ≤ 2 / (27 * (Δ : ℝ) ^ 2) ∧ 0 < μ₁.real (A ∩ B) := by
  classical
  have hf' := barvinokFnHypothesis_iff.mp hf
  have hcs' := coordSupportBound_iff.mp hf'.1
  have hΔ5 : (5 : ℝ) ≤ Δ := by exact_mod_cast hcs'.1
  let μ₁ := Measure.pi (fun j : {j : ι // p j} ↦ μ j.1)
  let μ₂ := Measure.pi (fun j : {j : ι // ¬ p j} ↦ μ j.1)
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd Ω p
  have hmp : MeasurePreserving eSplit (Measure.pi μ) (μ₁.prod μ₂) :=
    measurePreserving_piEquivPiSubtypeProd μ p
  let A : Set (Π j : {j : ι // p j}, Ω j.1) :=
    {u | ∀ i ∈ splitI S, μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1} <
      (3 * (Δ : ℝ)) ^ (-3 * ((min (splitR S r i) (splitDeg S Δi i + 1) : ℕ) : ℤ))}
  let y₀ : Π j : {j : ι // ¬ p j}, Ω j.1 :=
    fun j ↦ (MeasureTheory.nonempty_of_isProbabilityMeasure (μ j.1)).some
  let fLast : (Π j : {j : ι // p j}, Ω j.1) → ℂ :=
    fun u ↦ f (Fin.last (n + 1)) ((Equiv.piEquivPiSubtypeProd p Ω).symm (u, y₀))
  let B : Set (Π j : {j : ι // p j}, Ω j.1) := {u | fLast u = 1}
  have hslice_meas : ∀ i : Fin (n + 1),
      Measurable (fun u ↦ μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1}) := by
    intro i
    let E' : Set ((Π j : {j : ι // p j}, Ω j.1) × (Π j : {j : ι // ¬ p j}, Ω j.1)) :=
      eSplit.symm ⁻¹' {x | f i.castSucc x ≠ 1}
    have hE' : MeasurableSet E' :=
      ((hf'.2.1 i.castSucc) (measurableSet_singleton (1 : ℂ)).compl).preimage
        eSplit.symm.measurable
    have heq : (fun u ↦ μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1}) =
        fun u ↦ (μ₂ (Prod.mk u ⁻¹' E')).toReal := by
      ext u
      rfl
    rw [heq]
    exact (measurable_measure_prodMk_left hE').ennreal_toReal
  have hA_meas : MeasurableSet A := by
    have hA_eq : A = ⋂ i ∈ splitI S,
        {u | μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1} <
          (3 * (Δ : ℝ)) ^ (-3 * ((min (splitR S r i) (splitDeg S Δi i + 1) : ℕ) : ℤ))} := by
      ext u; simp [A]
    rw [hA_eq]
    refine MeasurableSet.biInter (splitI S).countable_toSet fun i _ ↦ ?_
    exact (hslice_meas i) measurableSet_Iio
  have hfLast_meas : Measurable fLast := by
    change Measurable (f (Fin.last (n + 1)) ∘ eSplit.symm ∘ (fun u ↦ (u, y₀)))
    exact (hf'.2.1 (Fin.last (n + 1))).comp (eSplit.symm.measurable.comp measurable_prodMk_right)
  have hB_meas : MeasurableSet B := hfLast_meas (measurableSet_singleton (1 : ℂ))
  have hA_compl : μ₁.real Aᶜ ≤ 1 / (27 * (Δ : ℝ) ^ 2) := by
    have hAc : Aᶜ = ⋃ i ∈ splitI S,
        {u | (3 * (Δ : ℝ)) ^ (-3 * ((min (splitR S r i) (splitDeg S Δi i + 1) : ℕ) : ℤ)) ≤
          μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1}} := by
      ext u
      simp [A]
    have hterm : ∀ i ∈ splitI S,
        μ₁.real {u |
          (3 * (Δ : ℝ)) ^ (-3 * ((min (splitR S r i) (splitDeg S Δi i + 1) : ℕ) : ℤ)) ≤
            μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1}} ≤
          (27 * (Δ : ℝ) ^ 3)⁻¹ := by
      intro i hi
      let c : ℝ := (3 * (Δ : ℝ)) ^ (-3 * ((min (splitR S r i) (splitDeg S Δi i + 1) : ℕ) : ℤ))
      let τ : ℝ := 27 * (Δ : ℝ) ^ 3
      let E' : Set ((Π j : {j : ι // p j}, Ω j.1) × (Π j : {j : ι // ¬ p j}, Ω j.1)) :=
        eSplit.symm ⁻¹' {x | f i.castSucc x ≠ 1}
      have hE_meas : MeasurableSet {x : Π j, Ω j | f i.castSucc x ≠ 1} :=
        (hf'.2.1 i.castSucc) (measurableSet_singleton (1 : ℂ)).compl
      have hE'_meas : MeasurableSet E' := hE_meas.preimage eSplit.symm.measurable
      have hc_pos : 0 < c := by positivity
      have hτ_pos : 0 < τ := by positivity
      have hprod_eq : (μ₁.prod μ₂).real E' = (Measure.pi μ).real {x | f i.castSucc x ≠ 1} := by
        rw [measureReal_def, measureReal_def, hmp.symm.measure_preimage hE_meas.nullMeasurableSet]
      have hmin_eq := splitI_mem_pos_bounds hf'.1 hi
      have hexp_eq : (-3 * ((min (splitR S r i) (splitDeg S Δi i + 1) : ℕ) : ℤ)) - 3 =
          -3 * ((min (r i.castSucc) (Δi i.castSucc + 1) : ℕ) : ℤ) := by
        omega
      have hcdiv : c / τ =
          (3 * (Δ : ℝ)) ^ (-3 * ((min (r i.castSucc) (Δi i.castSucc + 1) : ℕ) : ℤ)) := by
        have h3Δ0 : 3 * (Δ : ℝ) ≠ 0 := by positivity
        have hτ_pow : τ = (3 * (Δ : ℝ)) ^ (3 : ℤ) := by
          dsimp [τ]
          rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
          ring
        dsimp [c]
        rw [hτ_pow, div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ h3Δ0, ← sub_eq_add_neg, hexp_eq]
      have hbound : (μ₁.prod μ₂).real E' < c / τ := by
        rw [hprod_eq, hcdiv]
        exact hf'.2.2.2 i.castSucc
      have hm := prob_slice_ge_le_inv_of_lt hE'_meas hc_pos hτ_pos hbound
      have hset_eq : {u | c ≤ μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1}} =
          {ω₁ | c ≤ μ₂.real (Prod.mk ω₁ ⁻¹' E')} := by
        ext u
        rfl
      rwa [hset_eq]
    calc
      μ₁.real Aᶜ = μ₁.real (⋃ i ∈ splitI S,
          {u | (3 * (Δ : ℝ)) ^ (-3 * ((min (splitR S r i) (splitDeg S Δi i + 1) : ℕ) : ℤ)) ≤
            μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1}}) := by rw [hAc]
      _ ≤ ∑ i ∈ splitI S, μ₁.real
          {u | (3 * (Δ : ℝ)) ^ (-3 * ((min (splitR S r i) (splitDeg S Δi i + 1) : ℕ) : ℤ)) ≤
            μ₂.real {y | Function.coordSlice p u (f i.castSucc) y ≠ 1}} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ splitI S, (27 * (Δ : ℝ) ^ 3)⁻¹ := Finset.sum_le_sum hterm
      _ = ((splitI S).card : ℝ) * (27 * (Δ : ℝ) ^ 3)⁻¹ := by simp
      _ ≤ (Δ : ℝ) * (27 * (Δ : ℝ) ^ 3)⁻¹ := by
          gcongr
          exact_mod_cast splitI_card_le hf'.1
      _ = 1 / (27 * (Δ : ℝ) ^ 2) := by
          have hΔ0 : (Δ : ℝ) ≠ 0 := by linarith
          field_simp
  have hB_compl : μ₁.real Bᶜ ≤ 1 / (27 * (Δ : ℝ) ^ 2) := by
    have hr_last : 1 ≤ r (Fin.last (n + 1)) :=
      (Finset.one_le_card.mpr hne).trans (hcs'.2.2.1 (Fin.last (n + 1)))
    have hmin_last : 1 ≤ min (r (Fin.last (n + 1))) (Δi (Fin.last (n + 1)) + 1) :=
      le_min hr_last (Nat.succ_pos _)
    have hprob_last : (Measure.pi μ).real {x | f (Fin.last (n + 1)) x ≠ 1} <
        (3 * (Δ : ℝ)) ^ (-3 : ℤ) := by
      have hexp : (-3 * ((min (r (Fin.last (n + 1))) (Δi (Fin.last (n + 1)) + 1) : ℕ) : ℤ)) ≤
          (-3 : ℤ) := by omega
      exact (hf'.2.2.2 (Fin.last (n + 1))).trans_le (zpow_le_zpow_right₀ (by linarith) hexp)
    have hpre_eq : eSplit.symm ⁻¹' {x | f (Fin.last (n + 1)) x ≠ 1} = Bᶜ ×ˢ Set.univ := by
      ext ⟨u, y⟩
      have hdep_eq : f (Fin.last (n + 1)) (eSplit.symm (u, y)) = fLast u := by
        refine hcs'.2.1 (Fin.last (n + 1)) fun j hj ↦ ?_
        have hpj : p j := (hp j).mpr hj
        simp [eSplit, hpj]
      simp [B, hdep_eq]
    have hE_last_meas : MeasurableSet {x : Π j, Ω j | f (Fin.last (n + 1)) x ≠ 1} :=
      (hf'.2.1 (Fin.last (n + 1))) (measurableSet_singleton (1 : ℂ)).compl
    have hB_eq : μ₁.real Bᶜ = (Measure.pi μ).real {x | f (Fin.last (n + 1)) x ≠ 1} := by
      have heq_m : (Measure.pi μ).real {x | f (Fin.last (n + 1)) x ≠ 1} =
          (μ₁.prod μ₂).real (eSplit.symm ⁻¹' {x | f (Fin.last (n + 1)) x ≠ 1}) := by
        rw [measureReal_def, measureReal_def,
          hmp.symm.measure_preimage hE_last_meas.nullMeasurableSet]
      rw [heq_m, hpre_eq, measureReal_prod_prod, probReal_univ, mul_one]
    have hcube : (3 * (Δ : ℝ)) ^ (-3 : ℤ) ≤ 1 / (27 * (Δ : ℝ) ^ 2) := by
      rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, one_div]
      refine inv_anti₀ (by positivity) ?_
      have : (3 * (Δ : ℝ)) ^ 3 = 27 * (Δ : ℝ) ^ 3 := by ring
      nlinarith
    exact hB_eq.symm ▸ hprob_last.le.trans hcube
  have hcompl : μ₁.real (Aᶜ ∪ Bᶜ) ≤ 2 / (27 * (Δ : ℝ) ^ 2) := by
    calc
      μ₁.real (Aᶜ ∪ Bᶜ) ≤ μ₁.real Aᶜ + μ₁.real Bᶜ := measureReal_union_le _ _
      _ ≤ 1 / (27 * (Δ : ℝ) ^ 2) + 1 / (27 * (Δ : ℝ) ^ 2) := add_le_add hA_compl hB_compl
      _ = 2 / (27 * (Δ : ℝ) ^ 2) := by ring
  have hAB_pos : 0 < μ₁.real (A ∩ B) := by
    have hcompl_AB : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := Set.compl_inter A B
    have heq : μ₁.real (A ∩ B) = 1 - μ₁.real (Aᶜ ∪ Bᶜ) := by
      rw [← hcompl_AB, measureReal_compl (hA_meas.inter hB_meas), probReal_univ]
      ring
    have hlt1 : 2 / (27 * (Δ : ℝ) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  exact ⟨hA_meas, hB_meas, hcompl, hAB_pos⟩

private lemma integrable_prod_on_split {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (p : ι → Prop) [DecidablePred p] {k : ℕ} {g : Fin k → (Π j, Ω j) → ℂ}
    (hm : ∀ i, Measurable (g i)) {C : ℝ} (hb : ∀ i x, ‖g i x‖ ≤ C) :
    Integrable
      (fun q : (Π j : {j : ι // p j}, Ω j.1) × (Π j : {j : ι // ¬ p j}, Ω j.1) ↦
        ∏ i : Fin k, g i ((MeasurableEquiv.piEquivPiSubtypeProd Ω p).symm q))
      ((Measure.pi fun j : {j : ι // p j} ↦ μ j.1).prod
        (Measure.pi fun j : {j : ι // ¬ p j} ↦ μ j.1)) := by
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd Ω p
  have hmeas : Measurable (fun q : (Π j : {j : ι // p j}, Ω j.1) ×
      (Π j : {j : ι // ¬ p j}, Ω j.1) ↦ ∏ i : Fin k, g i (eSplit.symm q)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (hm i).comp eSplit.symm.measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C ^ k) (ae_of_all _ fun q ↦ ?_)
  calc
    ‖∏ i : Fin k, g i (eSplit.symm q)‖
        ≤ ∏ i : Fin k, ‖g i (eSplit.symm q)‖ := norm_prod_le _ _
    _ ≤ ∏ _i : Fin k, C := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hb i _)
    _ = C ^ k := by simp

private lemma tail_norm_integral_le {Ω₁ : Type*} [MeasurableSpace Ω₁] (μ₁ : Measure Ω₁)
    [IsProbabilityMeasure μ₁] {AB : Set Ω₁} (hAB : MeasurableSet AB) (hAB_pos : 0 < μ₁.real AB)
    {Δ : ℕ} (hΔ5 : (5 : ℝ) ≤ Δ)
    (hratio : 3 * μ₁.real ABᶜ / μ₁.real AB ≤ 6 / (27 * (Δ : ℝ) ^ 2 - 2))
    {φ ψ : Ω₁ → ℂ} (hφ : Integrable φ μ₁) (hψ : Integrable ψ μ₁) {C : ℝ} (hC : 0 ≤ C)
    (hcone : Real.cos (1 / (Δ : ℝ)) * ∫ u in AB, ‖φ u‖ ∂μ₁ ≤ ‖∫ u in AB, φ u ∂μ₁‖)
    (hpt : ∀ u₁ ∈ AB, ∀ u₂ : Ω₁, ‖ψ u₂‖ ≤ 3 * C * ‖φ u₁‖) :
    ∫ u in ABᶜ, ‖ψ u‖ ∂μ₁ ≤
      C * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) * (1 / Real.cos (1 / (Δ : ℝ))) *
        ‖∫ u in AB, φ u ∂μ₁‖ := by
  have hint_compl : IntegrableOn (fun u ↦ ‖ψ u‖) ABᶜ μ₁ := hψ.norm.integrableOn
  have hint_AB : IntegrableOn (fun u ↦ ‖φ u‖) AB μ₁ := hφ.norm.integrableOn
  have hpt_int : ∀ u₁ ∈ AB, ∫ u₂ in ABᶜ, ‖ψ u₂‖ ∂μ₁ ≤ μ₁.real ABᶜ * (3 * C * ‖φ u₁‖) := by
    intro u₁ hu₁
    calc
      ∫ u₂ in ABᶜ, ‖ψ u₂‖ ∂μ₁ ≤ ∫ _u₂ in ABᶜ, 3 * C * ‖φ u₁‖ ∂μ₁ :=
        setIntegral_mono_on hint_compl integrableOn_const hAB.compl (fun u₂ _ ↦ hpt u₁ hu₁ u₂)
      _ = μ₁.real ABᶜ * (3 * C * ‖φ u₁‖) := by rw [setIntegral_const, smul_eq_mul]
  have hdbl :
      μ₁.real AB * ∫ u₂ in ABᶜ, ‖ψ u₂‖ ∂μ₁ ≤
        (3 * μ₁.real ABᶜ * C) * ∫ u₁ in AB, ‖φ u₁‖ ∂μ₁ := by
    calc
      μ₁.real AB * ∫ u₂ in ABᶜ, ‖ψ u₂‖ ∂μ₁
          = ∫ _u₁ in AB, (∫ u₂ in ABᶜ, ‖ψ u₂‖ ∂μ₁) ∂μ₁ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ u₁ in AB, (μ₁.real ABᶜ * (3 * C * ‖φ u₁‖)) ∂μ₁ :=
          setIntegral_mono_on integrableOn_const
            ((hint_AB.const_mul (μ₁.real ABᶜ * (3 * C))).congr (ae_of_all _ fun _ ↦ by ring))
            hAB hpt_int
      _ = (3 * μ₁.real ABᶜ * C) * ∫ u₁ in AB, ‖φ u₁‖ ∂μ₁ := by
          have : (fun u₁ ↦ μ₁.real ABᶜ * (3 * C * ‖φ u₁‖)) =
              fun u₁ ↦ (3 * μ₁.real ABᶜ * C) * ‖φ u₁‖ := funext fun _ ↦ by ring
          rw [this, integral_const_mul]
  have hstep1 :
      ∫ u₂ in ABᶜ, ‖ψ u₂‖ ∂μ₁ ≤ C * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) * ∫ u₁ in AB, ‖φ u₁‖ ∂μ₁ := by
    have hdiv := (le_div_iff₀' hAB_pos).mpr hdbl
    calc
      ∫ u₂ in ABᶜ, ‖ψ u₂‖ ∂μ₁
          ≤ ((3 * μ₁.real ABᶜ * C) * ∫ u₁ in AB, ‖φ u₁‖ ∂μ₁) / μ₁.real AB := hdiv
      _ = C * (3 * μ₁.real ABᶜ / μ₁.real AB) * ∫ u₁ in AB, ‖φ u₁‖ ∂μ₁ := by ring
      _ ≤ C * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) * ∫ u₁ in AB, ‖φ u₁‖ ∂μ₁ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hC)
            (setIntegral_nonneg hAB fun _ _ ↦ norm_nonneg _)
  have hcos_pos : 0 < Real.cos (1 / (Δ : ℝ)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : (0 : ℝ) < 1 / (Δ : ℝ) := by positivity
      linarith [Real.pi_pos]
    · have : 1 / (Δ : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hΔ5
      linarith [Real.pi_gt_three]
  have hAB_norm : ∫ u₁ in AB, ‖φ u₁‖ ∂μ₁ ≤
      (1 / Real.cos (1 / (Δ : ℝ))) * ‖∫ u₁ in AB, φ u₁ ∂μ₁‖ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hcos_pos]
    exact hcone
  calc
    ∫ u₂ in ABᶜ, ‖ψ u₂‖ ∂μ₁
        ≤ C * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) * ∫ u₁ in AB, ‖φ u₁‖ ∂μ₁ := hstep1
    _ ≤ C * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) *
          ((1 / Real.cos (1 / (Δ : ℝ))) * ‖∫ u₁ in AB, φ u₁ ∂μ₁‖) := by
          refine mul_le_mul_of_nonneg_left hAB_norm ?_
          have : 0 < 27 * (Δ : ℝ) ^ 2 - 2 := by nlinarith
          positivity
    _ = C * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) * (1 / Real.cos (1 / (Δ : ℝ))) *
          ‖∫ u₁ in AB, φ u₁ ∂μ₁‖ := by ring

private lemma split_full_err_le {Ω₁ : Type*} [MeasurableSpace Ω₁] (μ₁ : Measure Ω₁)
    {A B : Set Ω₁} (hAB : MeasurableSet (A ∩ B))
    {Δ : ℕ} (_ : (5 : ℝ) ≤ Δ) {fLast φ : Ω₁ → ℂ} (hφ : Integrable φ μ₁)
    (hfφ : Integrable (fun u ↦ fLast u * φ u) μ₁)
    (hB_eq : ∀ u ∈ B, fLast u = 1) (hfLast_norm : ∀ u, ‖fLast u‖ ≤ 1 + 1 / (6 * (Δ : ℝ)))
    (htail : ∫ u in (A ∩ B)ᶜ, ‖φ u‖ ∂μ₁ ≤
      1 * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) * (1 / Real.cos (1 / (Δ : ℝ))) *
        ‖∫ u in A ∩ B, φ u ∂μ₁‖) :
    ‖(∫ u, fLast u * φ u ∂μ₁) - ∫ u in A ∩ B, φ u ∂μ₁‖ ≤
      (1 + 1 / (6 * (Δ : ℝ))) * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) *
        (1 / Real.cos (1 / (Δ : ℝ))) * ‖∫ u in A ∩ B, φ u ∂μ₁‖ := by
  have hcongr_AB : ∫ u in A ∩ B, fLast u * φ u ∂μ₁ = ∫ u in A ∩ B, φ u ∂μ₁ := by
    refine setIntegral_congr_fun hAB fun u hu ↦ ?_
    rw [hB_eq u hu.2, one_mul]
  have hsplit := integral_add_compl hAB hfφ
  have hdiff : (∫ u, fLast u * φ u ∂μ₁) - ∫ u in A ∩ B, φ u ∂μ₁ =
      ∫ u in (A ∩ B)ᶜ, fLast u * φ u ∂μ₁ := by
    rw [← hsplit, hcongr_AB, add_sub_cancel_left]
  rw [hdiff]
  calc
    ‖∫ u in (A ∩ B)ᶜ, fLast u * φ u ∂μ₁‖
        ≤ ∫ u in (A ∩ B)ᶜ, ‖fLast u * φ u‖ ∂μ₁ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in (A ∩ B)ᶜ, (1 + 1 / (6 * (Δ : ℝ))) * ‖φ u‖ ∂μ₁ := by
        refine setIntegral_mono_on hfφ.norm.integrableOn
          (hφ.norm.integrableOn.const_mul _) hAB.compl fun u _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hfLast_norm u) (norm_nonneg _)
    _ = (1 + 1 / (6 * (Δ : ℝ))) * ∫ u in (A ∩ B)ᶜ, ‖φ u‖ ∂μ₁ := integral_const_mul _ _
    _ ≤ (1 + 1 / (6 * (Δ : ℝ))) *
          (1 * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) * (1 / Real.cos (1 / (Δ : ℝ))) *
            ‖∫ u in A ∩ B, φ u ∂μ₁‖) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (1 + 1 / (6 * (Δ : ℝ))) * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) *
          (1 / Real.cos (1 / (Δ : ℝ))) * ‖∫ u in A ∩ B, φ u ∂μ₁‖ := by ring

end StepHelpers

section GeneralStep

private noncomputable def splitY0 {ι : Type*} {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)] (p : ι → Prop) :
    Π j : {j : ι // ¬ p j}, Ω j.1 :=
  fun j ↦ (MeasureTheory.nonempty_of_isProbabilityMeasure (μ j.1)).some

private noncomputable def splitFLast {ι : Type*} {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)] (p : ι → Prop)
    [DecidablePred p] (g : (Π j, Ω j) → ℂ) : (Π j : {j : ι // p j}, Ω j.1) → ℂ :=
  fun u ↦ g ((Equiv.piEquivPiSubtypeProd p Ω).symm (u, splitY0 μ p))

private noncomputable def splitH {ι : Type*} {Ω : ι → Type*} {n : ℕ} (p : ι → Prop)
    [DecidablePred p] (g : Fin (n + 2) → (Π j, Ω j) → ℂ) :
    (Π j : {j : ι // p j}, Ω j.1) → Fin (n + 1) → (Π j : {j : ι // ¬ p j}, Ω j.1) → ℂ :=
  fun u i ↦ Function.coordSlice p u (g i.castSucc)

private noncomputable def splitPhi {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) {n : ℕ} (p : ι → Prop)
    [DecidablePred p] (g : Fin (n + 2) → (Π j, Ω j) → ℂ) :
    (Π j : {j : ι // p j}, Ω j.1) → ℂ :=
  fun u ↦ ∫ y : Π j : {j : ι // ¬ p j}, Ω j.1, ∏ i : Fin (n + 1), splitH p g u i y
    ∂Measure.pi (fun j : {j : ι // ¬ p j} ↦ μ j.1)

private noncomputable def splitA {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) {n : ℕ} (S : Fin (n + 2) → Finset ι)
    (r Δi : Fin (n + 2) → ℕ) (Δ : ℕ) (p : ι → Prop) [DecidablePred p]
    (f : Fin (n + 2) → (Π j, Ω j) → ℂ) : Set (Π j : {j : ι // p j}, Ω j.1) :=
  let μ₂ := Measure.pi (fun j : {j : ι // ¬ p j} ↦ μ j.1)
  {u | ∀ i ∈ splitI S, μ₂.real {y | splitH p f u i y ≠ 1} <
    (3 * (Δ : ℝ)) ^ (-3 * ((min (splitR S r i) (splitDeg S Δi i + 1) : ℕ) : ℤ))}

private def splitB {ι : Type*} {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)] (p : ι → Prop) [DecidablePred p]
    (g : (Π j, Ω j) → ℂ) : Set (Π j : {j : ι // p j}, Ω j.1) :=
  {u | splitFLast μ p g u = 1}

private lemma split_prod_fLast_integral {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} (p : ι → Prop) [DecidablePred p] (SLast : Finset ι)
    (hp : ∀ j, p j ↔ j ∈ SLast) {g : Fin (n + 2) → (Π j, Ω j) → ℂ}
    (hm : ∀ i, Measurable (g i)) (hdLast : DependsOn (g (Fin.last (n + 1))) (SLast : Set ι))
    {C : ℝ} (hb : ∀ i x, ‖g i x‖ ≤ C) :
    Integrable (fun u ↦ splitFLast μ p (g (Fin.last (n + 1))) u * splitPhi μ p g u)
      (Measure.pi fun j : {j : ι // p j} ↦ μ j.1) ∧
    (∫ x, ∏ i : Fin (n + 2), g i x ∂Measure.pi μ) =
      ∫ u, splitFLast μ p (g (Fin.last (n + 1))) u * splitPhi μ p g u
        ∂Measure.pi (fun j : {j : ι // p j} ↦ μ j.1) := by
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd Ω p
  let μ₂ := Measure.pi (fun j : {j : ι // ¬ p j} ↦ μ j.1)
  have hgLast_eq : ∀ u y,
      g (Fin.last (n + 1)) (eSplit.symm (u, y)) = splitFLast μ p (g (Fin.last (n + 1))) u :=
    fun u y ↦ by
      refine hdLast fun j hj ↦ ?_
      have hpj : p j := (hp j).mpr hj
      simp [eSplit, hpj]
  have hfull_int := integrable_prod_on_split μ p hm hb
  have hprod_eq : ∀ q : (Π j : {j : ι // p j}, Ω j.1) × (Π j : {j : ι // ¬ p j}, Ω j.1),
      (∏ i : Fin (n + 2), g i (eSplit.symm q)) =
        splitFLast μ p (g (Fin.last (n + 1))) q.1 * ∏ i : Fin (n + 1), splitH p g q.1 i q.2 := by
    intro ⟨u, y⟩
    rw [Fin.prod_univ_castSucc, hgLast_eq u y, mul_comm]
    rfl
  refine ⟨?_, ?_⟩
  · have h1 := hfull_int.congr (ae_of_all _ hprod_eq)
    refine h1.integral_prod_left.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only [splitPhi]
    rw [integral_const_mul]
  · rw [integral_measurePi_split μ p hfull_int]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have hprod_u : (fun y : Π j : {j : ι // ¬ p j}, Ω j.1 ↦
          ∏ i : Fin (n + 2), g i ((Equiv.piEquivPiSubtypeProd p Ω).symm (u, y))) =
        fun y ↦ splitFLast μ p (g (Fin.last (n + 1))) u * ∏ i : Fin (n + 1), splitH p g u i y :=
      funext fun y ↦ hprod_eq (u, y)
    rw [hprod_u, integral_const_mul]
    rfl

private lemma split_phi_cone_bounds {n : ℕ} {Δ : ℕ}
    (ih : ∀ {ι' : Type u_ι} [Fintype ι'] {Ω' : ι' → Type u_Ω} [∀ j, MeasurableSpace (Ω' j)]
      (μ' : ∀ j, Measure (Ω' j)) [∀ j, IsProbabilityMeasure (μ' j)]
      (S' : Fin (n + 1) → Finset ι') (r' Δi' : Fin (n + 1) → ℕ)
      (f' : Fin (n + 1) → (Π j, Ω' j) → ℂ),
      BarvinokFnHypothesis μ' S' r' Δi' Δ f' →
      StatementI μ' Δ f' ∧ StatementII μ' S' Δ f')
    {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hf : BarvinokFnHypothesis μ S r Δi Δ f)
    (hne : (S (Fin.last (n + 1))).Nonempty)
    (p : ι → Prop) [DecidablePred p] (hp : ∀ j, p j ↔ j ∈ S (Fin.last (n + 1))) :
    let μ₁ := Measure.pi (fun j : {j : ι // p j} ↦ μ j.1)
    let μ₂f : ∀ j : {j : ι // ¬ p j}, Measure (Ω j.1) := fun j ↦ μ j.1
    let A := splitA μ S r Δi Δ p f
    let B := splitB μ p (f (Fin.last (n + 1)))
    let φ := splitPhi μ p f
    MeasurableSet A ∧ MeasurableSet B ∧ 0 < μ₁.real (A ∩ B) ∧
      3 * μ₁.real (A ∩ B)ᶜ / μ₁.real (A ∩ B) ≤ 6 / (27 * (Δ : ℝ) ^ 2 - 2) ∧
      (∀ u ∈ A, BarvinokFnHypothesis μ₂f (splitSupport S p) (splitR S r) (splitDeg S Δi) Δ
        (splitH p f u)) ∧
      Integrable φ μ₁ ∧
      Real.cos (1 / (Δ : ℝ)) * ∫ u in A ∩ B, ‖φ u‖ ∂μ₁ ≤ ‖∫ u in A ∩ B, φ u ∂μ₁‖ ∧
      (∫ u in A ∩ B, φ u ∂μ₁) ≠ 0 ∧
      (∀ u₁ ∈ A, ∀ u₂ : Π j : {j : ι // p j}, Ω j.1, ‖φ u₂‖ ≤ 3 * ‖φ u₁‖) := by
  classical
  have hf' := barvinokFnHypothesis_iff.mp hf
  have hcs' := coordSupportBound_iff.mp hf'.1
  let μ₁ := Measure.pi (fun j : {j : ι // p j} ↦ μ j.1)
  let μ₂f : ∀ j : {j : ι // ¬ p j}, Measure (Ω j.1) := fun j ↦ μ j.1
  let μ₂ := Measure.pi μ₂f
  let A := splitA μ S r Δi Δ p f
  let B := splitB μ p (f (Fin.last (n + 1)))
  let φ := splitPhi μ p f
  obtain ⟨hA_meas0, hB_meas0, hAB_compl_le0, hAB_pos0⟩ := prob_good_event_compl_le hf hne p hp
  have hA_meas : MeasurableSet A := hA_meas0
  have hB_meas : MeasurableSet B := hB_meas0
  have hAB_compl_le : μ₁.real (Aᶜ ∪ Bᶜ) ≤ 2 / (27 * (Δ : ℝ) ^ 2) := hAB_compl_le0
  have hAB_pos : 0 < μ₁.real (A ∩ B) := hAB_pos0
  have hAB_meas : MeasurableSet (A ∩ B) := hA_meas.inter hB_meas
  have h_hyp : ∀ u ∈ A,
      BarvinokFnHypothesis μ₂f (splitSupport S p) (splitR S r) (splitDeg S Δi) Δ
        (splitH p f u) := by
    intro u hu
    rw [barvinokFnHypothesis_iff]
    refine ⟨splitSupport_coordSupportBound hf'.1 p hp u,
      fun i ↦ measurable_coordSlice p u (hf'.2.1 i.castSucc),
      fun i y ↦ hf'.2.2.1 i.castSucc _,
      fun i ↦ ?_⟩
    by_cases hi : i ∈ splitI S
    · exact hu i hi
    · exact prob_coordSlice_lt_of_not_mem_splitI hf p hp hi u
  have hprod_int := integrable_prod_on_split μ p (fun i ↦ hf'.2.1 i.castSucc)
    (fun i x ↦ hf'.2.2.1 i.castSucc x)
  have hφ_int : Integrable φ μ₁ := hprod_int.integral_prod_left
  have hI_all : ∀ (S₁ : Fin (n + 1) → Finset {j : ι // ¬ p j}) (r₁ Δi₁ : Fin (n + 1) → ℕ)
      (g₁ : Fin (n + 1) → (Π j : {j : ι // ¬ p j}, Ω j.1) → ℂ),
      BarvinokFnHypothesis μ₂f S₁ r₁ Δi₁ Δ g₁ → StatementI μ₂f Δ g₁ :=
    fun S₁ r₁ Δi₁ g₁ hg₁ ↦ (ih μ₂f S₁ r₁ Δi₁ g₁ hg₁).1
  have hφ_cone : ∀ u₁ ∈ A, ∀ u₂ ∈ A,
      φ u₁ ≠ 0 ∧ φ u₂ ≠ 0 ∧ InnerProductGeometry.angle (φ u₁) (φ u₂) ≤ 2 / (Δ : ℝ) := by
    intro u₁ hu₁ u₂ hu₂
    have hrem := remark_angle_replace_finset hI_all (h_hyp u₁ hu₁) (splitI S) (splitH p f u₂)
      (fun i _ ↦ measurable_coordSlice p u₂ (hf'.2.1 i.castSucc))
      (fun i _ ↦
        (coordSupportBound_iff.mp (barvinokFnHypothesis_iff.mp (h_hyp u₂ hu₂)).1).2.1 i)
      (fun i _ x ↦ hf'.2.2.1 i.castSucc _)
      (fun i hi ↦ hu₂ i hi)
    have h_eq : (∫ y, ∏ i : Fin (n + 1),
          (if i ∈ splitI S then splitH p f u₂ i y else splitH p f u₁ i y) ∂μ₂) = φ u₂ := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ splitI S
      · simp [hi]
      · simp only [hi, ↓reduceIte, splitH]
        exact coordSlice_eq_of_not_mem_splitI hf'.1 p hp hi u₁ u₂ y
    rw [h_eq] at hrem
    refine ⟨hrem.1, hrem.2.1, ?_⟩
    have hIcard : ((splitI S).card : ℝ) ≤ Δ := by exact_mod_cast splitI_card_le hf'.1
    have hdiv : 2 * ((splitI S).card : ℝ) / (Δ : ℝ) ^ 2 ≤ 2 / (Δ : ℝ) := by
      calc
        2 * ((splitI S).card : ℝ) / (Δ : ℝ) ^ 2 ≤ 2 * (Δ : ℝ) / (Δ : ℝ) ^ 2 := by gcongr
        _ = 2 / (Δ : ℝ) := by
          have hΔ0 : (Δ : ℝ) ≠ 0 := by
            have : (5 : ℝ) ≤ Δ := by exact_mod_cast hcs'.1
            linarith
          field_simp
    exact hrem.2.2.trans hdiv
  have hcone_AB :
      Real.cos (1 / (Δ : ℝ)) * ∫ u in A ∩ B, ‖φ u‖ ∂μ₁ ≤ ‖∫ u in A ∩ B, φ u ∂μ₁‖ ∧
      (∫ u in A ∩ B, φ u ∂μ₁) ≠ 0 := by
    have hθ₀ : (0 : ℝ) ≤ 2 / (Δ : ℝ) := by positivity
    have hθ₁ : 2 / (Δ : ℝ) < 2 * Real.pi / 3 := by
      have hΔ5 : (5 : ℝ) ≤ Δ := by exact_mod_cast hcs'.1
      have : 2 / (Δ : ℝ) ≤ 2 / 5 := by gcongr
      linarith [Real.pi_gt_three]
    have hne_AB : ∀ u ∈ A ∩ B, φ u ≠ 0 := fun u hu ↦ (hφ_cone u hu.1 u hu.1).1
    have hang_AB : ∀ u₁ ∈ A ∩ B, ∀ u₂ ∈ A ∩ B,
        InnerProductGeometry.angle (φ u₁) (φ u₂) ≤ 2 / (Δ : ℝ) :=
      fun u₁ hu₁ u₂ hu₂ ↦ (hφ_cone u₁ hu₁.1 u₂ hu₂.1).2.2
    have hlower := Complex.mul_integral_norm_le_norm_integral_of_angle_le
      hφ_int.integrableOn hne_AB hθ₀ hθ₁ hang_AB
    have hcos_eq : (2 / (Δ : ℝ)) / 2 = 1 / (Δ : ℝ) := by ring
    rw [hcos_eq] at hlower
    have hpos_meas : 0 < μ₁ (A ∩ B) := by
      by_contra h0
      have hzero : μ₁ (A ∩ B) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have hr0 : μ₁.real (A ∩ B) = 0 := by simp [measureReal_def, hzero]
      linarith
    have hnorm_pos := Complex.norm_integral_pos_of_angle_le
      hpos_meas hφ_int.integrableOn hne_AB hθ₀ hθ₁ hang_AB
    exact ⟨hlower, norm_pos_iff.mp hnorm_pos⟩
  have hratio_le : 3 * μ₁.real (A ∩ B)ᶜ / μ₁.real (A ∩ B) ≤ 6 / (27 * (Δ : ℝ) ^ 2 - 2) := by
    have hΔ5 : (5 : ℝ) ≤ Δ := by exact_mod_cast hcs'.1
    have hcompl_AB : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := Set.compl_inter A B
    have hAB_ge : 1 - 2 / (27 * (Δ : ℝ) ^ 2) ≤ μ₁.real (A ∩ B) := by
      have heq : μ₁.real (A ∩ B) = 1 - μ₁.real (Aᶜ ∪ Bᶜ) := by
        rw [← hcompl_AB, measureReal_compl hAB_meas, probReal_univ]
        ring
      linarith
    have hden_pos : 0 < 1 - 2 / (27 * (Δ : ℝ) ^ 2) := by
      rw [sub_pos, div_lt_one (by positivity)]
      nlinarith
    have h27 : 0 < 27 * (Δ : ℝ) ^ 2 - 2 := by nlinarith
    calc
      3 * μ₁.real (A ∩ B)ᶜ / μ₁.real (A ∩ B)
          ≤ 3 * (2 / (27 * (Δ : ℝ) ^ 2)) / (1 - 2 / (27 * (Δ : ℝ) ^ 2)) := by
            rw [hcompl_AB]
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hAB_compl_le (by norm_num)) hden_pos hAB_ge
      _ = 6 / (27 * (Δ : ℝ) ^ 2 - 2) := by
            have hnz : (Δ : ℝ) ≠ 0 := by linarith
            field_simp
            norm_num
  have hphi_pointwise :
      ∀ u₁ ∈ A, ∀ u₂ : Π j : {j : ι // p j}, Ω j.1, ‖φ u₂‖ ≤ 3 * ‖φ u₁‖ := by
    intro u₁ hu₁ u₂
    have hII_u₁ :=
      (ih μ₂f (splitSupport S p) (splitR S r) (splitDeg S Δi) (splitH p f u₁) (h_hyp u₁ hu₁)).2
    rw [statementII_iff] at hII_u₁
    have hres := hII_u₁ (splitI S) (splitH p f u₂)
      (fun i _ ↦ measurable_coordSlice p u₂ (hf'.2.1 i.castSucc))
      (fun i _ ↦ (Function.dependsOn_coordSlice u₂ (hcs'.2.1 i.castSucc)).mono fun j hj ↦
        Finset.mem_coe.mpr (mem_splitSupport.mpr hj))
      (fun i _ y ↦ hf'.2.2.1 i.castSucc _)
    have heq : (∫ y, ∏ i : Fin (n + 1),
          (if i ∈ splitI S then splitH p f u₂ i y else splitH p f u₁ i y) ∂μ₂) = φ u₂ := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ splitI S
      · simp [hi]
      · simp only [hi, ↓reduceIte, splitH]
        exact coordSlice_eq_of_not_mem_splitI hf'.1 p hp hi u₁ u₂ y
    rw [heq] at hres
    have h1Δ : 1 ≤ 1 + 1 / (Δ : ℝ) := le_add_of_nonneg_right (by positivity)
    have hpow : (1 + 1 / (Δ : ℝ)) ^ (splitI S).card ≤ (1 + 1 / (Δ : ℝ)) ^ Δ :=
      pow_le_pow_right₀ h1Δ (splitI_card_le hf'.1)
    have h3 : (1 + 1 / (Δ : ℝ)) ^ (splitI S).card ≤ 3 :=
      hpow.trans (barvinok_beta_pow_le_three Δ)
    exact hres.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  exact ⟨hA_meas, hB_meas, hAB_pos, hratio_le, h_hyp, hφ_int, hcone_AB.1, hcone_AB.2,
    hphi_pointwise⟩

private lemma step_statementI_core_aux {n : ℕ} {Δ : ℕ}
    (ih : ∀ {ι' : Type u_ι} [Fintype ι'] {Ω' : ι' → Type u_Ω} [∀ j, MeasurableSpace (Ω' j)]
      (μ' : ∀ j, Measure (Ω' j)) [∀ j, IsProbabilityMeasure (μ' j)]
      (S' : Fin (n + 1) → Finset ι') (r' Δi' : Fin (n + 1) → ℕ)
      (f' : Fin (n + 1) → (Π j, Ω' j) → ℂ),
      BarvinokFnHypothesis μ' S' r' Δi' Δ f' →
      StatementI μ' Δ f' ∧ StatementII μ' S' Δ f')
    {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hf : BarvinokFnHypothesis μ S r Δi Δ f)
    (hne : (S (Fin.last (n + 1))).Nonempty)
    (p : ι → Prop) (hp : ∀ j, p j ↔ j ∈ S (Fin.last (n + 1))) :
    StatementI μ Δ f := by
  classical
  have hf' := barvinokFnHypothesis_iff.mp hf
  have hcs' := coordSupportBound_iff.mp hf'.1
  have hΔ5 : (5 : ℝ) ≤ Δ := by exact_mod_cast hcs'.1
  let μ₁ := Measure.pi (fun j : {j : ι // p j} ↦ μ j.1)
  let A := splitA μ S r Δi Δ p f
  let B := splitB μ p (f (Fin.last (n + 1)))
  let φ := splitPhi μ p f
  let fLast := splitFLast μ p (f (Fin.last (n + 1)))
  obtain ⟨hA_meas, hB_meas, hAB_pos, hratio_le, _, hφ_int, hcone_le, hcone_ne, hphi_pt⟩ :=
    split_phi_cone_bounds ih μ hf hne p hp
  have hAB_meas : MeasurableSet (A ∩ B) := hA_meas.inter hB_meas
  obtain ⟨hfφ_int, hsplit_full⟩ :=
    split_prod_fLast_integral μ p (S (Fin.last (n + 1))) hp hf'.2.1 (hcs'.2.1 (Fin.last (n + 1)))
      hf'.2.2.1
  have hprod_int := integrable_prod_on_split μ p (fun i ↦ hf'.2.1 i.castSucc)
    (fun i x ↦ hf'.2.2.1 i.castSucc x)
  have hsplit_init :
      (∫ x, ∏ i : Fin (n + 1), f i.castSucc x ∂Measure.pi μ) = ∫ u, φ u ∂μ₁ := by
    rw [integral_measurePi_split μ p hprod_int]
    rfl
  have hphi_tail := tail_norm_integral_le μ₁ hAB_meas hAB_pos hΔ5 hratio_le hφ_int hφ_int
    zero_le_one hcone_le fun u₁ hu₁ u₂ ↦ by simpa [one_mul] using hphi_pt u₁ hu₁.1 u₂
  have hfull_err := split_full_err_le μ₁ hAB_meas hΔ5 hφ_int hfφ_int (fun _ hu ↦ hu)
    (fun u ↦ hf'.2.2.1 (Fin.last (n + 1)) _) hphi_tail
  have hinit_err :
      ‖(∫ u, φ u ∂μ₁) - ∫ u in A ∩ B, φ u ∂μ₁‖ ≤
        (1 + 1 / (6 * (Δ : ℝ))) * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) *
          (1 / Real.cos (1 / (Δ : ℝ))) * ‖∫ u in A ∩ B, φ u ∂μ₁‖ := by
    have hsplit := integral_add_compl hAB_meas hφ_int
    have hdiff : (∫ u, φ u ∂μ₁) - ∫ u in A ∩ B, φ u ∂μ₁ = ∫ u in (A ∩ B)ᶜ, φ u ∂μ₁ := by
      rw [← hsplit, add_sub_cancel_left]
    rw [hdiff]
    have h1 : ∫ u in (A ∩ B)ᶜ, ‖φ u‖ ∂μ₁ ≤
        (1 + 1 / (6 * (Δ : ℝ))) * ∫ u in (A ∩ B)ᶜ, ‖φ u‖ ∂μ₁ :=
      le_mul_of_one_le_left (setIntegral_nonneg hAB_meas.compl fun _ _ ↦ norm_nonneg _)
        (le_add_of_nonneg_right (by positivity))
    calc
      ‖∫ u in (A ∩ B)ᶜ, φ u ∂μ₁‖ ≤ ∫ u in (A ∩ B)ᶜ, ‖φ u‖ ∂μ₁ := norm_integral_le_integral_norm _
      _ ≤ (1 + 1 / (6 * (Δ : ℝ))) * ∫ u in (A ∩ B)ᶜ, ‖φ u‖ ∂μ₁ := h1
      _ ≤ (1 + 1 / (6 * (Δ : ℝ))) *
            (1 * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) * (1 / Real.cos (1 / (Δ : ℝ))) *
              ‖∫ u in A ∩ B, φ u ∂μ₁‖) :=
          mul_le_mul_of_nonneg_left hphi_tail (by positivity)
      _ = (1 + 1 / (6 * (Δ : ℝ))) * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) *
            (1 / Real.cos (1 / (Δ : ℝ))) * ‖∫ u in A ∩ B, φ u ∂μ₁‖ := by ring
  have hsin := barvinok_step_sin_bound hΔ5
  have hθ₀ : (0 : ℝ) ≤ 1 / (2 * (Δ : ℝ) ^ 2) := by positivity
  have hθ₁ : 1 / (2 * (Δ : ℝ) ^ 2) < Real.pi / 2 := by
    have : 1 / (2 * (Δ : ℝ) ^ 2) ≤ 1 / 50 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith [Real.pi_gt_three]
  have hfull_pert := perturbation_angle_le hcone_ne hθ₀ hθ₁
    (hfull_err.trans (mul_le_mul_of_nonneg_right hsin (norm_nonneg _)))
  have hinit_pert := perturbation_angle_le hcone_ne hθ₀ hθ₁
    (hinit_err.trans (mul_le_mul_of_nonneg_right hsin (norm_nonneg _)))
  have hsum1 : (∫ u in A ∩ B, φ u ∂μ₁) + ((∫ u, fLast u * φ u ∂μ₁) - ∫ u in A ∩ B, φ u ∂μ₁) =
      ∫ u, fLast u * φ u ∂μ₁ := by ring
  have hsum2 : (∫ u in A ∩ B, φ u ∂μ₁) + ((∫ u, φ u ∂μ₁) - ∫ u in A ∩ B, φ u ∂μ₁) =
      ∫ u, φ u ∂μ₁ := by ring
  rw [hsum1] at hfull_pert
  rw [hsum2] at hinit_pert
  rw [statementI_iff, hsplit_full, hsplit_init]
  refine ⟨hfull_pert.1, hinit_pert.1, ?_⟩
  have htri := angle_triangle_complex hfull_pert.1 hcone_ne hinit_pert.1
  rw [InnerProductGeometry.angle_comm (∫ u, fLast u * φ u ∂μ₁) (∫ u in A ∩ B, φ u ∂μ₁)] at htri
  calc
    InnerProductGeometry.angle (∫ u, fLast u * φ u ∂μ₁) (∫ u, φ u ∂μ₁)
        ≤ InnerProductGeometry.angle (∫ u in A ∩ B, φ u ∂μ₁) (∫ u, fLast u * φ u ∂μ₁) +
          InnerProductGeometry.angle (∫ u in A ∩ B, φ u ∂μ₁) (∫ u, φ u ∂μ₁) := htri
    _ ≤ 1 / (2 * (Δ : ℝ) ^ 2) + 1 / (2 * (Δ : ℝ) ^ 2) :=
          add_le_add hfull_pert.2 hinit_pert.2
    _ = 1 / (Δ : ℝ) ^ 2 := by ring

private lemma step_statementI_core {n : ℕ} {Δ : ℕ}
    (ih : ∀ {ι' : Type u_ι} [Fintype ι'] {Ω' : ι' → Type u_Ω} [∀ j, MeasurableSpace (Ω' j)]
      (μ' : ∀ j, Measure (Ω' j)) [∀ j, IsProbabilityMeasure (μ' j)]
      (S' : Fin (n + 1) → Finset ι') (r' Δi' : Fin (n + 1) → ℕ)
      (f' : Fin (n + 1) → (Π j, Ω' j) → ℂ),
      BarvinokFnHypothesis μ' S' r' Δi' Δ f' →
      StatementI μ' Δ f' ∧ StatementII μ' S' Δ f')
    {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hf : BarvinokFnHypothesis μ S r Δi Δ f)
    (hne : (S (Fin.last (n + 1))).Nonempty) :
    StatementI μ Δ f := by
  classical
  exact step_statementI_core_aux ih μ hf hne (fun j ↦ j ∈ S (Fin.last (n + 1))) (fun _ ↦ Iff.rfl)

private lemma step_statementII_core_aux {n : ℕ} {Δ : ℕ}
    (ih : ∀ {ι' : Type u_ι} [Fintype ι'] {Ω' : ι' → Type u_Ω} [∀ j, MeasurableSpace (Ω' j)]
      (μ' : ∀ j, Measure (Ω' j)) [∀ j, IsProbabilityMeasure (μ' j)]
      (S' : Fin (n + 1) → Finset ι') (r' Δi' : Fin (n + 1) → ℕ)
      (f' : Fin (n + 1) → (Π j, Ω' j) → ℂ),
      BarvinokFnHypothesis μ' S' r' Δi' Δ f' →
      StatementI μ' Δ f' ∧ StatementII μ' S' Δ f')
    {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hf : BarvinokFnHypothesis μ S r Δi Δ f)
    (hne : (S (Fin.last (n + 1))).Nonempty)
    (p : ι → Prop) (hp : ∀ j, p j ↔ j ∈ S (Fin.last (n + 1)))
    (T : Finset (Fin (n + 2))) (fHat : Fin (n + 2) → (Π j, Ω j) → ℂ)
    (hlast_T : Fin.last (n + 1) ∈ T) (hm : ∀ i ∈ T, Measurable (fHat i))
    (hd : ∀ i ∈ T, DependsOn (fHat i) (S i : Set ι))
    (hb : ∀ i ∈ T, ∀ x, ‖fHat i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ))) :
    ‖∫ x, ∏ i : Fin (n + 2), (if i ∈ T then fHat i x else f i x) ∂Measure.pi μ‖ ≤
      (1 + 1 / (Δ : ℝ)) ^ T.card * ‖∫ x, ∏ i : Fin (n + 2), f i x ∂Measure.pi μ‖ := by
  classical
  have hf' := barvinokFnHypothesis_iff.mp hf
  have hcs' := coordSupportBound_iff.mp hf'.1
  have hΔ5 : (5 : ℝ) ≤ Δ := by exact_mod_cast hcs'.1
  let μ₁ := Measure.pi (fun j : {j : ι // p j} ↦ μ j.1)
  let μ₂f : ∀ j : {j : ι // ¬ p j}, Measure (Ω j.1) := fun j ↦ μ j.1
  let μ₂ := Measure.pi μ₂f
  let A := splitA μ S r Δi Δ p f
  let B := splitB μ p (f (Fin.last (n + 1)))
  let φ := splitPhi μ p f
  let fLast := splitFLast μ p (f (Fin.last (n + 1)))
  obtain ⟨hA_meas, hB_meas, hAB_pos, hratio_le, h_hyp, hφ_int, hcone_le, _, hphi_pt⟩ :=
    split_phi_cone_bounds ih μ hf hne p hp
  have hAB_meas : MeasurableSet (A ∩ B) := hA_meas.inter hB_meas
  obtain ⟨hfφ_int, hsplit_full⟩ :=
    split_prod_fLast_integral μ p (S (Fin.last (n + 1))) hp hf'.2.1 (hcs'.2.1 (Fin.last (n + 1)))
      hf'.2.2.1
  let T' : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc ∈ T)
  let gHat : Fin (n + 2) → (Π j, Ω j) → ℂ := fun i x ↦ if i ∈ T then fHat i x else f i x
  have hg_meas : ∀ i, Measurable (gHat i) := fun i ↦ by
    by_cases hi : i ∈ T
    · simpa [gHat, hi] using hm i hi
    · simpa [gHat, hi] using hf'.2.1 i
  have hg_norm : ∀ i x, ‖gHat i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ)) := fun i x ↦ by
    by_cases hi : i ∈ T
    · simpa [gHat, hi] using hb i hi x
    · simpa [gHat, hi] using hf'.2.2.1 i x
  have hgLast_eq : gHat (Fin.last (n + 1)) = fHat (Fin.last (n + 1)) := by
    ext x
    simp [gHat, hlast_T]
  let fHatLast := splitFLast μ p (gHat (Fin.last (n + 1)))
  let φHat := splitPhi μ p gHat
  have hhat_sub_int := integrable_prod_on_split μ p (fun i : Fin (n + 1) ↦ hg_meas i.castSucc)
    (fun i x ↦ hg_norm i.castSucc x)
  have hφHat_int : Integrable φHat μ₁ := hhat_sub_int.integral_prod_left
  obtain ⟨hfφHat_int, hsplit_hat⟩ :=
    split_prod_fLast_integral μ p (S (Fin.last (n + 1))) hp hg_meas
      (hgLast_eq ▸ hd (Fin.last (n + 1)) hlast_T) hg_norm
  have hcard : T.card = T'.card + 1 := by
    let e : Fin (n + 1) ↪ Fin (n + 2) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
    have hmap : insert (Fin.last (n + 1)) (T'.map e) = T := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [hlast_T]
      · simp only [Finset.mem_insert, Finset.mem_map, e, Function.Embedding.coeFn_mk]
        constructor
        · rintro (heq | ⟨i', hi', heq⟩)
          · exact absurd heq (Fin.castSucc_lt_last i).ne
          · have hii' : i' = i := Fin.castSucc_injective _ heq
            subst hii'
            exact (Finset.mem_filter.mp hi').2
        · intro hj
          exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    have hnot : Fin.last (n + 1) ∉ T'.map e := by
      simp only [Finset.mem_map, e, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro i _ heq
      exact (Fin.castSucc_lt_last i).ne heq
    rw [← hmap, Finset.card_insert_of_notMem hnot, Finset.card_map]
  have hφHat_AB : ∀ u ∈ A ∩ B, ‖φHat u‖ ≤ (1 + 1 / (Δ : ℝ)) ^ T'.card * ‖φ u‖ := by
    intro u hu
    have hII_u :=
      (ih μ₂f (splitSupport S p) (splitR S r) (splitDeg S Δi)
        (splitH p f u) (h_hyp u hu.1)).2
    rw [statementII_iff] at hII_u
    have hres := hII_u T' (splitH p gHat u)
      (fun i _ ↦ measurable_coordSlice p u (hg_meas i.castSucc))
      (fun i hi ↦ by
        have hiT : i.castSucc ∈ T := (Finset.mem_filter.mp hi).2
        have hd_i : DependsOn (gHat i.castSucc) (S i.castSucc : Set ι) := by
          simpa [gHat, hiT] using hd i.castSucc hiT
        exact (Function.dependsOn_coordSlice u hd_i).mono fun j hj ↦
          Finset.mem_coe.mpr (mem_splitSupport.mpr hj))
      (fun i _ y ↦ hg_norm i.castSucc _)
    have heq : (∫ y, ∏ i : Fin (n + 1),
          (if i ∈ T' then splitH p gHat u i y else splitH p f u i y) ∂μ₂) = φHat u := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i.castSucc ∈ T
      · simp [hi, T']
      · simp [hi, T', splitH, gHat]
    rwa [heq] at hres
  have hφHat_all : ∀ u₁ ∈ A, ∀ u₂ : Π j : {j : ι // p j}, Ω j.1,
      ‖φHat u₂‖ ≤ 3 * (1 + 1 / (Δ : ℝ)) ^ T'.card * ‖φ u₁‖ := by
    intro u₁ hu₁ u₂
    have hII_u₁ :=
      (ih μ₂f (splitSupport S p) (splitR S r) (splitDeg S Δi)
        (splitH p f u₁) (h_hyp u₁ hu₁)).2
    rw [statementII_iff] at hII_u₁
    have hres := hII_u₁ (T' ∪ splitI S) (splitH p gHat u₂)
      (fun i _ ↦ measurable_coordSlice p u₂ (hg_meas i.castSucc))
      (fun i _ ↦ by
        have hd_i : DependsOn (gHat i.castSucc) (S i.castSucc : Set ι) := by
          by_cases hiT : i.castSucc ∈ T
          · simpa [gHat, hiT] using hd i.castSucc hiT
          · simpa [gHat, hiT] using hcs'.2.1 i.castSucc
        exact (Function.dependsOn_coordSlice u₂ hd_i).mono fun j hj ↦
          Finset.mem_coe.mpr (mem_splitSupport.mpr hj))
      (fun i _ y ↦ hg_norm i.castSucc _)
    have heq : (∫ y, ∏ i : Fin (n + 1),
          (if i ∈ T' ∪ splitI S then splitH p gHat u₂ i y else splitH p f u₁ i y) ∂μ₂) =
          φHat u₂ := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ T' ∪ splitI S
      · simp [hi]
      · have hiT : i.castSucc ∉ T := fun ht ↦ hi (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
        have hiI : i ∉ splitI S := fun ht ↦ hi (Finset.mem_union_right _ ht)
        simp only [hi, ↓reduceIte, splitH, gHat, hiT]
        exact coordSlice_eq_of_not_mem_splitI hf'.1 p hp hiI u₁ u₂ y
    rw [heq] at hres
    have h1Δ : 1 ≤ 1 + 1 / (Δ : ℝ) := le_add_of_nonneg_right (by positivity)
    have hpow1 : (1 + 1 / (Δ : ℝ)) ^ (T' ∪ splitI S).card ≤
        (1 + 1 / (Δ : ℝ)) ^ (T'.card + (splitI S).card) :=
      pow_le_pow_right₀ h1Δ (Finset.card_union_le T' (splitI S))
    have hpow2 : (1 + 1 / (Δ : ℝ)) ^ (splitI S).card ≤ 3 :=
      (pow_le_pow_right₀ h1Δ (splitI_card_le hf'.1)).trans (barvinok_beta_pow_le_three Δ)
    have hpow3 : (1 + 1 / (Δ : ℝ)) ^ (T' ∪ splitI S).card ≤
        3 * (1 + 1 / (Δ : ℝ)) ^ T'.card := by
      calc
        (1 + 1 / (Δ : ℝ)) ^ (T' ∪ splitI S).card
            ≤ (1 + 1 / (Δ : ℝ)) ^ (T'.card + (splitI S).card) := hpow1
        _ = (1 + 1 / (Δ : ℝ)) ^ (splitI S).card * (1 + 1 / (Δ : ℝ)) ^ T'.card := by
            rw [pow_add, mul_comm]
        _ ≤ 3 * (1 + 1 / (Δ : ℝ)) ^ T'.card := by gcongr
    exact hres.trans (mul_le_mul_of_nonneg_right hpow3 (norm_nonneg _))
  have hφHat_compl := tail_norm_integral_le μ₁ hAB_meas hAB_pos hΔ5 hratio_le hφ_int hφHat_int
    (by positivity) hcone_le fun u₁ hu₁ u₂ ↦ hφHat_all u₁ hu₁.1 u₂
  have hphi_tail := tail_norm_integral_le μ₁ hAB_meas hAB_pos hΔ5 hratio_le hφ_int hφ_int
    zero_le_one hcone_le fun u₁ hu₁ u₂ ↦ by simpa [one_mul] using hphi_pt u₁ hu₁.1 u₂
  have hfull_err := split_full_err_le μ₁ hAB_meas hΔ5 hφ_int hfφ_int (fun _ hu ↦ hu)
    (fun u ↦ hf'.2.2.1 (Fin.last (n + 1)) _) hphi_tail
  have hcos_pos : 0 < Real.cos (1 / (Δ : ℝ)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : (0 : ℝ) < 1 / (Δ : ℝ) := by positivity
      linarith [Real.pi_pos]
    · have : 1 / (Δ : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hΔ5
      linarith [Real.pi_gt_three]
  have hAB_norm : ∫ u₁ in A ∩ B, ‖φ u₁‖ ∂μ₁ ≤
      (1 / Real.cos (1 / (Δ : ℝ))) * ‖∫ u₁ in A ∩ B, φ u₁ ∂μ₁‖ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hcos_pos]
    exact hcone_le
  have hφHat_AB_int :
      ∫ u in A ∩ B, ‖φHat u‖ ∂μ₁ ≤
        (1 + 1 / (Δ : ℝ)) ^ T'.card * (1 / Real.cos (1 / (Δ : ℝ))) *
          ‖∫ u in A ∩ B, φ u ∂μ₁‖ := by
    calc
      ∫ u in A ∩ B, ‖φHat u‖ ∂μ₁
          ≤ ∫ u in A ∩ B, (1 + 1 / (Δ : ℝ)) ^ T'.card * ‖φ u‖ ∂μ₁ :=
            setIntegral_mono_on hφHat_int.norm.integrableOn (hφ_int.norm.integrableOn.const_mul _)
              hAB_meas hφHat_AB
      _ = (1 + 1 / (Δ : ℝ)) ^ T'.card * ∫ u in A ∩ B, ‖φ u‖ ∂μ₁ := integral_const_mul _ _
      _ ≤ (1 + 1 / (Δ : ℝ)) ^ T'.card *
            ((1 / Real.cos (1 / (Δ : ℝ))) * ‖∫ u in A ∩ B, φ u ∂μ₁‖) :=
            mul_le_mul_of_nonneg_left hAB_norm (by positivity)
      _ = (1 + 1 / (Δ : ℝ)) ^ T'.card * (1 / Real.cos (1 / (Δ : ℝ))) *
            ‖∫ u in A ∩ B, φ u ∂μ₁‖ := by ring
  have hlhs_ub :
      ‖∫ u, fHatLast u * φHat u ∂μ₁‖ ≤
        (1 + 1 / (Δ : ℝ)) ^ T'.card * (1 + 1 / (3 * (Δ : ℝ))) *
          ‖∫ u in A ∩ B, φ u ∂μ₁‖ := by
    have htot : ∫ u, ‖φHat u‖ ∂μ₁ =
        (∫ u in A ∩ B, ‖φHat u‖ ∂μ₁) + ∫ u in (A ∩ B)ᶜ, ‖φHat u‖ ∂μ₁ :=
      (integral_add_compl hAB_meas hφHat_int.norm).symm
    have hnum := barvinok_step_num_bound hΔ5
    calc
      ‖∫ u, fHatLast u * φHat u ∂μ₁‖
          ≤ ∫ u, ‖fHatLast u * φHat u‖ ∂μ₁ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, (1 + 1 / (6 * (Δ : ℝ))) * ‖φHat u‖ ∂μ₁ := by
          refine integral_mono hfφHat_int.norm (hφHat_int.norm.const_mul _) fun u ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hg_norm (Fin.last (n + 1)) _) (norm_nonneg _)
      _ = (1 + 1 / (6 * (Δ : ℝ))) * ∫ u, ‖φHat u‖ ∂μ₁ := integral_const_mul _ _
      _ = (1 + 1 / (6 * (Δ : ℝ))) *
            ((∫ u in A ∩ B, ‖φHat u‖ ∂μ₁) + ∫ u in (A ∩ B)ᶜ, ‖φHat u‖ ∂μ₁) := by rw [htot]
      _ ≤ (1 + 1 / (6 * (Δ : ℝ))) *
            ((1 + 1 / (Δ : ℝ)) ^ T'.card * (1 / Real.cos (1 / (Δ : ℝ))) *
              ‖∫ u in A ∩ B, φ u ∂μ₁‖ +
             (1 + 1 / (Δ : ℝ)) ^ T'.card * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) *
              (1 / Real.cos (1 / (Δ : ℝ))) * ‖∫ u in A ∩ B, φ u ∂μ₁‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hφHat_AB_int hφHat_compl) (by positivity)
      _ = (1 + 1 / (Δ : ℝ)) ^ T'.card *
            ((1 + 1 / (6 * (Δ : ℝ))) * (1 + 6 / (27 * (Δ : ℝ) ^ 2 - 2)) *
              (1 / Real.cos (1 / (Δ : ℝ)))) * ‖∫ u in A ∩ B, φ u ∂μ₁‖ := by ring
      _ ≤ (1 + 1 / (Δ : ℝ)) ^ T'.card * (1 + 1 / (3 * (Δ : ℝ))) *
            ‖∫ u in A ∩ B, φ u ∂μ₁‖ := by gcongr
  have hrhs_lb :
      (1 - 1 / (15 * (Δ : ℝ))) * ‖∫ u in A ∩ B, φ u ∂μ₁‖ ≤
        ‖∫ u, fLast u * φ u ∂μ₁‖ := by
    have hden := barvinok_step_den_bound hΔ5
    have htri : ‖∫ u in A ∩ B, φ u ∂μ₁‖ -
        ‖(∫ u, fLast u * φ u ∂μ₁) - ∫ u in A ∩ B, φ u ∂μ₁‖ ≤
          ‖∫ u, fLast u * φ u ∂μ₁‖ := by
      have h := norm_sub_norm_le (∫ u in A ∩ B, φ u ∂μ₁)
        ((∫ u in A ∩ B, φ u ∂μ₁) - ∫ u, fLast u * φ u ∂μ₁)
      have heq1 : (∫ u in A ∩ B, φ u ∂μ₁) -
          ((∫ u in A ∩ B, φ u ∂μ₁) - ∫ u, fLast u * φ u ∂μ₁) =
            ∫ u, fLast u * φ u ∂μ₁ := by ring
      rw [heq1, norm_sub_rev] at h
      exact h
    calc
      (1 - 1 / (15 * (Δ : ℝ))) * ‖∫ u in A ∩ B, φ u ∂μ₁‖
          = ‖∫ u in A ∩ B, φ u ∂μ₁‖ - (1 / (15 * (Δ : ℝ))) * ‖∫ u in A ∩ B, φ u ∂μ₁‖ := by ring
      _ ≤ ‖∫ u in A ∩ B, φ u ∂μ₁‖ -
            ((1 + 1 / (6 * (Δ : ℝ))) * (6 / (27 * (Δ : ℝ) ^ 2 - 2)) *
              (1 / Real.cos (1 / (Δ : ℝ)))) * ‖∫ u in A ∩ B, φ u ∂μ₁‖ := by gcongr
      _ ≤ ‖∫ u in A ∩ B, φ u ∂μ₁‖ -
            ‖(∫ u, fLast u * φ u ∂μ₁) - ∫ u in A ∩ B, φ u ∂μ₁‖ := by linarith [hfull_err]
      _ ≤ ‖∫ u, fLast u * φ u ∂μ₁‖ := htri
  have h15_pos : 0 < 1 - 1 / (15 * (Δ : ℝ)) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hAB_le_full : ‖∫ u in A ∩ B, φ u ∂μ₁‖ ≤
      (1 - 1 / (15 * (Δ : ℝ)))⁻¹ * ‖∫ u, fLast u * φ u ∂μ₁‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' h15_pos]
    exact hrhs_lb
  have hratio_beta : (1 + 1 / (3 * (Δ : ℝ))) * (1 - 1 / (15 * (Δ : ℝ)))⁻¹ ≤ 1 + 1 / (Δ : ℝ) :=
    (barvinok_step_beta_ratio_lt hΔ5).le
  change ‖∫ x, ∏ i : Fin (n + 2), gHat i x ∂Measure.pi μ‖ ≤ _
  rw [hsplit_hat, hsplit_full, hcard, pow_succ]
  calc
    ‖∫ u, fHatLast u * φHat u ∂μ₁‖
        ≤ (1 + 1 / (Δ : ℝ)) ^ T'.card * (1 + 1 / (3 * (Δ : ℝ))) *
            ‖∫ u in A ∩ B, φ u ∂μ₁‖ := hlhs_ub
    _ ≤ (1 + 1 / (Δ : ℝ)) ^ T'.card * (1 + 1 / (3 * (Δ : ℝ))) *
          ((1 - 1 / (15 * (Δ : ℝ)))⁻¹ * ‖∫ u, fLast u * φ u ∂μ₁‖) :=
          mul_le_mul_of_nonneg_left hAB_le_full (by positivity)
    _ = (1 + 1 / (Δ : ℝ)) ^ T'.card *
          ((1 + 1 / (3 * (Δ : ℝ))) * (1 - 1 / (15 * (Δ : ℝ)))⁻¹) *
          ‖∫ u, fLast u * φ u ∂μ₁‖ := by ring
    _ ≤ (1 + 1 / (Δ : ℝ)) ^ T'.card * (1 + 1 / (Δ : ℝ)) *
          ‖∫ u, fLast u * φ u ∂μ₁‖ := by gcongr

private lemma step_statementII_core {n : ℕ} {Δ : ℕ}
    (ih : ∀ {ι' : Type u_ι} [Fintype ι'] {Ω' : ι' → Type u_Ω} [∀ j, MeasurableSpace (Ω' j)]
      (μ' : ∀ j, Measure (Ω' j)) [∀ j, IsProbabilityMeasure (μ' j)]
      (S' : Fin (n + 1) → Finset ι') (r' Δi' : Fin (n + 1) → ℕ)
      (f' : Fin (n + 1) → (Π j, Ω' j) → ℂ),
      BarvinokFnHypothesis μ' S' r' Δi' Δ f' →
      StatementI μ' Δ f' ∧ StatementII μ' S' Δ f')
    {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hf : BarvinokFnHypothesis μ S r Δi Δ f)
    (hne : (S (Fin.last (n + 1))).Nonempty)
    (T : Finset (Fin (n + 2))) (fHat : Fin (n + 2) → (Π j, Ω j) → ℂ)
    (hlast_T : Fin.last (n + 1) ∈ T) (hm : ∀ i ∈ T, Measurable (fHat i))
    (hd : ∀ i ∈ T, DependsOn (fHat i) (S i : Set ι))
    (hb : ∀ i ∈ T, ∀ x, ‖fHat i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ))) :
    ‖∫ x, ∏ i : Fin (n + 2), (if i ∈ T then fHat i x else f i x) ∂Measure.pi μ‖ ≤
      (1 + 1 / (Δ : ℝ)) ^ T.card * ‖∫ x, ∏ i : Fin (n + 2), f i x ∂Measure.pi μ‖ := by
  classical
  exact step_statementII_core_aux ih μ hf hne (fun j ↦ j ∈ S (Fin.last (n + 1))) (fun _ ↦ Iff.rfl)
    T fHat hlast_T hm hd hb

/-- **General induction step `(3.5)`–`(3.6)` for Statement I**: assuming Statement I and
Statement II for `n + 1` functions across product spaces `(ι', Ω')`, any `n + 2` functions
satisfying `BarvinokFnHypothesis` satisfy `StatementI μ Δ f`. -/
theorem general_step_statementI {n : ℕ} {Δ : ℕ}
    (ih : ∀ {ι' : Type u_ι} [Fintype ι'] {Ω' : ι' → Type u_Ω} [∀ j, MeasurableSpace (Ω' j)]
      (μ' : ∀ j, Measure (Ω' j)) [∀ j, IsProbabilityMeasure (μ' j)]
      (S' : Fin (n + 1) → Finset ι') (r' Δi' : Fin (n + 1) → ℕ)
      (f' : Fin (n + 1) → (Π j, Ω' j) → ℂ),
      BarvinokFnHypothesis μ' S' r' Δi' Δ f' →
      StatementI μ' Δ f' ∧ StatementII μ' S' Δ f')
    {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hf : BarvinokFnHypothesis μ S r Δi Δ f) :
    StatementI μ Δ f := by
  classical
  by_cases hS : S (Fin.last (n + 1)) = ∅
  · have hpref : BarvinokFnHypothesis μ (fun i : Fin (n + 1) ↦ S i.castSucc)
        (fun i ↦ r i.castSucc) (fun i ↦ Δi i.castSucc) Δ (fun i ↦ f i.castSucc) := by
      have hf' := barvinokFnHypothesis_iff.mp hf
      have hcs' := coordSupportBound_iff.mp hf'.1
      rw [barvinokFnHypothesis_iff, coordSupportBound_iff]
      refine ⟨⟨hcs'.1, fun i ↦ hcs'.2.1 i.castSucc, fun i ↦ hcs'.2.2.1 i.castSucc,
        fun i ↦ ?_, fun i ↦ hcs'.2.2.2.2 i.castSucc⟩,
        fun i ↦ hf'.2.1 i.castSucc, fun i x ↦ hf'.2.2.1 i.castSucc x,
        fun i ↦ hf'.2.2.2 i.castSucc⟩
      let e : Fin (n + 1) ↪ Fin (n + 2) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
      have hsub :
          (@Finset.filter (Fin (n + 1))
            (fun j ↦ j ≠ i ∧ ¬ Disjoint (S i.castSucc) (S j.castSucc))
            (Classical.decPred _) Finset.univ).map e ⊆
          Finset.univ.filter (fun k : Fin (n + 2) ↦
            k ≠ i.castSucc ∧ ¬ Disjoint (S i.castSucc) (S k)) := by
        intro k hk
        rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
        rcases (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ j).mp hj with
          ⟨_, hjne, hnd⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun heq ↦ hjne (Fin.castSucc_injective _ heq), hnd⟩
      exact ((Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)).trans
        (hf'.1.conflict_card_le i.castSucc)
    exact trivial_step_statementI hf hS (ih μ _ _ _ _ hpref).1
  · exact step_statementI_core ih μ hf (Finset.nonempty_iff_ne_empty.mpr hS)

/-- **General induction step `(3.5)` and `(3.7)` for Statement II**: assuming Statement I and
Statement II for `n + 1` functions across product spaces `(ι', Ω')`, any `n + 2` functions
satisfying `BarvinokFnHypothesis` satisfy `StatementII μ S Δ f`. -/
theorem general_step_statementII {n : ℕ} {Δ : ℕ}
    (ih : ∀ {ι' : Type u_ι} [Fintype ι'] {Ω' : ι' → Type u_Ω} [∀ j, MeasurableSpace (Ω' j)]
      (μ' : ∀ j, Measure (Ω' j)) [∀ j, IsProbabilityMeasure (μ' j)]
      (S' : Fin (n + 1) → Finset ι') (r' Δi' : Fin (n + 1) → ℕ)
      (f' : Fin (n + 1) → (Π j, Ω' j) → ℂ),
      BarvinokFnHypothesis μ' S' r' Δi' Δ f' →
      StatementI μ' Δ f' ∧ StatementII μ' S' Δ f')
    {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hf : BarvinokFnHypothesis μ S r Δi Δ f) :
    StatementII μ S Δ f := by
  classical
  rw [statementII_iff]
  intro T fHat hm hd hb
  by_cases hT : T = ∅
  · subst hT
    simp
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    let e : Fin (n + 2) ≃ Fin (n + 2) := Equiv.swap i₀ (Fin.last (n + 1))
    let T' : Finset (Fin (n + 2)) := T.map e.toEmbedding
    have hmem_iff : ∀ j : Fin (n + 2), j ∈ T' ↔ e j ∈ T := fun j ↦ by
      simp only [T', Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa [e] using ha
      · intro he
        refine ⟨e j, he, by simp [e]⟩
    have hlast_T' : Fin.last (n + 1) ∈ T' := (hmem_iff _).mpr (by simpa [e] using hi₀)
    have hcard : T'.card = T.card := Finset.card_map _
    have hf_e := hf.reindex e
    have hlhs :
        (∫ x, ∏ i : Fin (n + 2), (if i ∈ T then fHat i x else f i x) ∂Measure.pi μ) =
          ∫ x, ∏ i : Fin (n + 2),
            (if i ∈ T' then (fHat ∘ e) i x else (f ∘ e) i x) ∂Measure.pi μ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      symm
      calc
        (∏ i : Fin (n + 2), (if i ∈ T' then (fHat ∘ e) i x else (f ∘ e) i x))
            = ∏ i : Fin (n + 2), (if e i ∈ T then fHat (e i) x else f (e i) x) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              by_cases hi : i ∈ T'
              · have := (hmem_iff i).mp hi; simp [hi, this]
              · have : e i ∉ T := fun ht ↦ hi ((hmem_iff i).mpr ht)
                simp [hi, this]
        _ = ∏ i : Fin (n + 2), (if i ∈ T then fHat i x else f i x) :=
              Equiv.prod_comp e (fun i ↦ if i ∈ T then fHat i x else f i x)
    have hrhs :
        (∫ x, ∏ i : Fin (n + 2), f i x ∂Measure.pi μ) =
          ∫ x, ∏ i : Fin (n + 2), (f ∘ e) i x ∂Measure.pi μ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact (Equiv.prod_comp e (fun i ↦ f i x)).symm
    rw [hlhs, hrhs, ← hcard]
    by_cases hS : (S ∘ e) (Fin.last (n + 1)) = ∅
    · have hf_epref :
          BarvinokFnHypothesis μ (fun i : Fin (n + 1) ↦ (S ∘ e) i.castSucc)
            (fun i ↦ (r ∘ e) i.castSucc) (fun i ↦ (Δi ∘ e) i.castSucc) Δ
            (fun i ↦ (f ∘ e) i.castSucc) := by
        have hf'_e := barvinokFnHypothesis_iff.mp hf_e
        have hcs'_e := coordSupportBound_iff.mp hf'_e.1
        rw [barvinokFnHypothesis_iff, coordSupportBound_iff]
        refine ⟨⟨hcs'_e.1, fun i ↦ hcs'_e.2.1 i.castSucc, fun i ↦ hcs'_e.2.2.1 i.castSucc,
          fun i ↦ ?_, fun i ↦ hcs'_e.2.2.2.2 i.castSucc⟩,
          fun i ↦ hf'_e.2.1 i.castSucc, fun i x ↦ hf'_e.2.2.1 i.castSucc x,
          fun i ↦ hf'_e.2.2.2 i.castSucc⟩
        let emb : Fin (n + 1) ↪ Fin (n + 2) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
        have hsub :
            (@Finset.filter (Fin (n + 1))
              (fun j ↦ j ≠ i ∧ ¬ Disjoint ((S ∘ e) i.castSucc) ((S ∘ e) j.castSucc))
              (Classical.decPred _) Finset.univ).map emb ⊆
            Finset.univ.filter (fun k : Fin (n + 2) ↦
              k ≠ i.castSucc ∧ ¬ Disjoint ((S ∘ e) i.castSucc) ((S ∘ e) k)) := by
          intro k hk
          rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
          rcases (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ j).mp hj with
            ⟨_, hjne, hnd⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun heq ↦ hjne (Fin.castSucc_injective _ heq), hnd⟩
        exact ((Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)).trans
          (hf'_e.1.conflict_card_le i.castSucc)
      have hII_triv := trivial_step_statementII hf_e hS (ih μ _ _ _ _ hf_epref).2
      rw [statementII_iff] at hII_triv
      exact hII_triv T' (fHat ∘ e)
        (fun i hi ↦ hm (e i) ((hmem_iff i).mp hi))
        (fun i hi ↦ hd (e i) ((hmem_iff i).mp hi))
        (fun i hi ↦ hb (e i) ((hmem_iff i).mp hi))
    · exact step_statementII_core ih μ hf_e (Finset.nonempty_iff_ne_empty.mpr hS)
        T' (fHat ∘ e) hlast_T'
        (fun i hi ↦ hm (e i) ((hmem_iff i).mp hi))
        (fun i hi ↦ hd (e i) ((hmem_iff i).mp hi))
        (fun i hi ↦ hb (e i) ((hmem_iff i).mp hi))

/-- **Complete induction `(3.1)`–`(3.7)`**: for every `n : ℕ` and any `n + 1` functions satisfying
`BarvinokFnHypothesis`, both `StatementI μ Δ f` and `StatementII μ S Δ f` hold. -/
theorem induction_statementI_and_II :
    ∀ (n : ℕ) (Δ : ℕ) {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω}
      [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
      (S : Fin (n + 1) → Finset ι) (r Δi : Fin (n + 1) → ℕ)
      (f : Fin (n + 1) → (Π j, Ω j) → ℂ),
      BarvinokFnHypothesis μ S r Δi Δ f →
      StatementI μ Δ f ∧ StatementII μ S Δ f := by
  intro n
  induction n with
  | zero =>
    intro Δ ι _ Ω _ μ _ S r Δi f hf
    exact ⟨base_case_statementI hf, base_case_statementII hf⟩
  | succ n ih =>
    intro Δ ι _ Ω _ μ _ S r Δi f hf
    have ih' :
        ∀ {ι' : Type u_ι} [Fintype ι'] {Ω' : ι' → Type u_Ω} [∀ j, MeasurableSpace (Ω' j)]
          (μ' : ∀ j, Measure (Ω' j)) [∀ j, IsProbabilityMeasure (μ' j)]
          (S' : Fin (n + 1) → Finset ι') (r' Δi' : Fin (n + 1) → ℕ)
          (f' : Fin (n + 1) → (Π j, Ω' j) → ℂ),
          BarvinokFnHypothesis μ' S' r' Δi' Δ f' →
          StatementI μ' Δ f' ∧ StatementII μ' S' Δ f' := by
      intro ι' _ Ω' _ μ' _ S' r' Δi' f' hf'
      exact ih Δ μ' S' r' Δi' f' hf'
    exact ⟨general_step_statementI ih' μ hf, general_step_statementII ih' μ hf⟩

end GeneralStep

section Theorem23

/-- **Theorem (2.3) (parametric `Δ ≥ 5` bound)**: if `f : Fin n → (Π j, Ω j) → ℂ` satisfies
coordinate bounds `r i`, conflict-degree bounds `Δi i ≤ Δ` with `5 ≤ Δ`, `‖f i x‖ ≤ 1 + 1/(6*Δ)`,
and `(Measure.pi μ).real {x | f i x ≠ 1} < (3 * Δ) ^ (-3 * min (r i) (Δi i + 1))`, then
`∫ x, ∏ i : Fin n, f i x ∂Measure.pi μ ≠ 0`. -/
theorem zero_free_prod_integral_ne_zero_of_le {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} (f : Fin n → (Π j, Ω j) → ℂ) (r Δi : Fin n → ℕ) {Δ : ℕ} (hΔ : 5 ≤ Δ)
    (hΔi_le : ∀ i, Δi i ≤ Δ) (hm : ∀ i, Measurable (f i))
    (hr : ∀ i, (Function.essentialCoordFinset (f i)).card ≤ r i)
    (hΔi : ∀ i,
      ((Function.coordConflictGraph f).toDigraph.outNeighborFinsetIn Finset.univ i).card ≤ Δi i)
    (hb : ∀ i x, ‖f i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ)))
    (hp : ∀ i, (Measure.pi μ).real {x | f i x ≠ 1} <
      (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ))) :
    ∫ x, ∏ i : Fin n, f i x ∂Measure.pi μ ≠ 0 := by
  classical
  cases n with
  | zero =>
    simp [MeasureTheory.probReal_univ]
  | succ m =>
    let S : Fin (m + 1) → Finset ι := fun i ↦ Function.essentialCoordFinset (f i)
    have hcs : CoordSupportBound S r Δi Δ f := by
      rw [coordSupportBound_iff]
      refine ⟨hΔ, ?_, hr, ?_, hΔi_le⟩
      · intro i
        simpa [S] using Function.dependsOn_essentialCoords (f i)
      · intro i
        have hsub :
            @Finset.filter (Fin (m + 1)) (fun j ↦ j ≠ i ∧ ¬ Disjoint (S i) (S j))
              (Classical.decPred _) Finset.univ ⊆
            (Function.coordConflictGraph f).toDigraph.outNeighborFinsetIn Finset.univ i := by
          intro j hj
          rcases (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ j).mp hj with
            ⟨_, hjne, hnd⟩
          rw [Digraph.mem_outNeighborFinsetIn, SimpleGraph.toDigraph_adj,
            Function.coordConflictGraph_adj]
          refine ⟨Finset.mem_univ _, hjne, hjne.symm, ?_⟩
          rw [Function.shareCoord_def, ← Function.coe_essentialCoordFinset (f i),
            ← Function.coe_essentialCoordFinset (f j), Finset.disjoint_coe]
          exact hnd
        exact (Finset.card_le_card hsub).trans (hΔi i)
    have hf : BarvinokFnHypothesis μ S r Δi Δ f := by
      rw [barvinokFnHypothesis_iff]
      exact ⟨hcs, hm, hb, hp⟩
    exact (statementI_iff.mp (induction_statementI_and_II m Δ μ S r Δi f hf).1).1

/-- **Theorem (2.3) (exact `Δ = max 5 (sup Δi)` statement)**: for `n` measurable complex random
variables `f i` on a finite product probability space with `Δ = max 5 (Finset.univ.sup Δi)` and
`μ_i = min (r i) (Δi i + 1)`, if `‖f i x‖ ≤ 1 + 1 / (6 * Δ)` and
`(Measure.pi μ).real {x | f i x ≠ 1} < (3 * Δ) ^ (-3 * μ_i)`, then
`∫ x, ∏ i : Fin n, f i x ∂Measure.pi μ ≠ 0`. -/
theorem zero_free_prod_integral_ne_zero {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} (f : Fin n → (Π j, Ω j) → ℂ) (r Δi : Fin n → ℕ) (hm : ∀ i, Measurable (f i))
    (hr : ∀ i, (Function.essentialCoordFinset (f i)).card ≤ r i)
    (hΔi : ∀ i,
      ((Function.coordConflictGraph f).toDigraph.outNeighborFinsetIn Finset.univ i).card ≤ Δi i)
    (hb : ∀ i x,
      let Δ := max 5 (Finset.univ.sup Δi)
      ‖f i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ)))
    (hp : ∀ i,
      let Δ := max 5 (Finset.univ.sup Δi)
      (Measure.pi μ).real {x | f i x ≠ 1} <
        (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ))) :
    ∫ x, ∏ i : Fin n, f i x ∂Measure.pi μ ≠ 0 := by
  let Δ := max 5 (Finset.univ.sup Δi)
  exact zero_free_prod_integral_ne_zero_of_le μ f r Δi (le_max_left 5 _)
    (fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right 5 _))
    hm hr hΔi hb hp

end Theorem23

end Papers.arxiv_2507_10329
