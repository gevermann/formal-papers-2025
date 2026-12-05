module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Li, Weichan Liu, Bjarne Schülke,
   Wanting Sun, "Infinitely many accumulation points of codegree Turán densities",
   arXiv:2502.13485, https://arxiv.org/abs/2502.13485. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2502_13485.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2502_13485.Sampling

/-!
# Codegree Turán Numbers, Codegree Turán Densities, and the Mubayi–Zhao Limit

This module develops codegree Turán numbers `ex_co(n, ℱ)` and codegree Turán densities `γ(ℱ)` for
`k`-uniform hypergraphs over `TauCeti.UniformHypergraph`, proving the existence of the asymptotic
limit `lim_{n → ∞} ex_co(n, ℱ) / n` via the Mubayi–Zhao subset-sampling concentration theorem:

1. **Family and single-hypergraph codegree Turán numbers**: `codegreeTuranNumber`,
   `singleCodegreeTuranNumber`, extremal attainment, finite-type bounds, monotonicity under family
   inclusion and hypergraph embeddings, and isomorphism invariance.
2. **Codegree Turán density and the Mubayi–Zhao limit**: `codegreeTuranDensity`,
   `singleCodegreeTuranDensity`, `tendsto_codegreeTuranNumber_div_codegreeTuranDensity`,
   `tendsto_singleCodegreeTuranNumber_div`, asymptotic upper/lower criteria, and comparison with the
   ordinary Turán density (`singleCodegreeTuranDensity_le_singleTuranDensity`).
3. **Codegree density spectra**: `codegreeDensitySet` (`Γ^{(k)}`), `finFamilyCodegreeDensitySet`
   (`Γ^{(k)}_fin`), `familyCodegreeDensitySet` (`Γ^{(k)}_∞`), their inclusions, and strict upper
   bound `< 1` for hypergraphs with at least one edge.

## Main declarations

- `Papers.arxiv_2502_13485.codegreeTuranNumber`, `minCodegree_le_codegreeTuranNumber`,
  `minCodegree_le_codegreeTuranNumber_of_fintype`,
  `exists_isFree_minCodegree_eq_codegreeTuranNumber`, `codegreeTuranNumber_le`,
  `codegreeTuranNumber_mono_family`
- `Papers.arxiv_2502_13485.singleCodegreeTuranNumber`,
  `minCodegree_le_singleCodegreeTuranNumber`, `minCodegree_le_singleCodegreeTuranNumber_of_fintype`,
  `singleCodegreeTuranNumber_mono_of_embeds`, `singleCodegreeTuranNumber_congr`
- `Papers.arxiv_2502_13485.codegreeTuranDensity`, `singleCodegreeTuranDensity`,
  `tendsto_codegreeTuranNumber_div_codegreeTuranDensity`, `tendsto_singleCodegreeTuranNumber_div`,
  `codegreeTuranDensity_nonneg`, `codegreeTuranDensity_le_one`,
  `codegreeTuranDensity_mono_family`, `singleCodegreeTuranDensity_congr`,
  `codegreeTuranDensity_le_of_eventually_lt`, `le_codegreeTuranDensity_of_frequently_ge`,
  `singleCodegreeTuranDensity_le_singleTuranDensity`, `singleCodegreeTuranDensity_lt_one`,
  `codegreeTuranDensity_lt_one`
- `Papers.arxiv_2502_13485.codegreeDensitySet`, `finFamilyCodegreeDensitySet`,
  `familyCodegreeDensitySet`, `mem_codegreeDensitySet_of_fintype`,
  `codegreeDensitySet_subset_finFamily`, `finFamilyCodegreeDensitySet_subset_family`,
  `familyCodegreeDensitySet_subset_Ico`, `zero_mem_codegreeDensitySet`

## Source correspondence

All references below refer to `main.tex`
(`arXiv:2502.13485`, 2026-02-03):

- Section 1:
  - Codegree Turán number `ex_co(n, F)` / `ex_co(n, ℱ)`: `codegreeTuranNumber`,
    `singleCodegreeTuranNumber`.
  - Codegree Turán density `γ(F) = lim_{n → ∞} ex_co(n, F) / n` (Mubayi–Zhao limit existence):
    `codegreeTuranDensity`, `singleCodegreeTuranDensity`,
    `tendsto_codegreeTuranNumber_div_codegreeTuranDensity`, `tendsto_singleCodegreeTuranNumber_div`.
  - Inequality `γ(F) ≤ π(F)`: `singleCodegreeTuranDensity_le_singleTuranDensity`.
  - Codegree density sets `Γ^{(k)} ⊆ Γ^{(k)}_fin ⊆ Γ^{(k)}_∞ ⊆ [0, 1)`: `codegreeDensitySet`,
    `finFamilyCodegreeDensitySet`, `familyCodegreeDensitySet`,
    `codegreeDensitySet_subset_finFamily`, `finFamilyCodegreeDensitySet_subset_family`,
    `familyCodegreeDensitySet_subset_Ico`, `singleCodegreeTuranDensity_lt_one`,
    `codegreeTuranDensity_lt_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_13485

open Finset Filter TauCeti TauCeti.UniformHypergraph

/-! ### Auxiliary embedding and freeness transfer helpers -/

section Helpers

private lemma embeds_trans' {k : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph k U} {G : UniformHypergraph k V} {H : UniformHypergraph k W}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩
  rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

private lemma isFree_of_embeds' {k : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))}
    {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k W}
    (h : H₂.IsFree ℱ) (hemb : H₁.Embeds H₂) : H₁.IsFree ℱ :=
  isFree_iff.mpr fun F hF hF₁ ↦ (isFree_iff.mp h) F hF (embeds_trans' hF₁ hemb)

private lemma isFree_singletonFamily_empty {k : ℕ} {V : Type*} [Fintype V]
    {F : UniformHypergraph k V} (hne : F.edges.Nonempty) (n : ℕ) :
    (empty k (Fin n)).IsFree (singletonFamily F) := by
  rw [isFree_singletonFamily_iff]
  intro h
  rcases embeds_iff.mp h with ⟨f, hf⟩
  rcases hne with ⟨e, he⟩
  have himg := (isEmbed_iff.mp hf).2.image_mem he
  rw [edges_empty] at himg
  exact notMem_empty _ himg

end Helpers

/-! ### Codegree Turán number `ex_co(n, ℱ)` -/

section CodegreeTuranNumber

variable {k : ℕ} {U V W : Type*}

/-- The **codegree Turán number** `ex_co(n, ℱ)` of a forbidden family `ℱ` of `k`-uniform
hypergraphs on `n` vertices: the maximum minimum `(k - 1)`-codegree among all `ℱ`-free
`k`-uniform hypergraphs on `Fin n` (and `0` when no `ℱ`-free hypergraph on `Fin n` exists). -/
noncomputable def codegreeTuranNumber (k : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) (n : ℕ) : ℕ :=
  (freeHypergraphs k ℱ n).sup fun H ↦ minCodegree H

/-- Definitional unfolding of `codegreeTuranNumber k ℱ n`. -/
lemma codegreeTuranNumber_def (k : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) (n : ℕ) :
    codegreeTuranNumber k ℱ n = (freeHypergraphs k ℱ n).sup fun H ↦ minCodegree H := by rfl

/-- Any `ℱ`-free `k`-uniform hypergraph on `Fin n` has minimum codegree at most
`codegreeTuranNumber k ℱ n`. -/
theorem minCodegree_le_codegreeTuranNumber {n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))}
    {H : UniformHypergraph k (Fin n)} (hH : H.IsFree ℱ) :
    minCodegree H ≤ codegreeTuranNumber k ℱ n :=
  codegreeTuranNumber_def k ℱ n ▸
    Finset.le_sup (f := fun G : UniformHypergraph k (Fin n) ↦ minCodegree G)
      (mem_freeHypergraphs_iff.mpr hH)

/-- Any `ℱ`-free `k`-uniform hypergraph on a finite type `V` has minimum codegree at most
`codegreeTuranNumber k ℱ |V|`. -/
theorem minCodegree_le_codegreeTuranNumber_of_fintype [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))}
    {H : UniformHypergraph k V} (hH : H.IsFree ℱ) :
    minCodegree H ≤ codegreeTuranNumber k ℱ (Fintype.card V) := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [← minCodegree_mapEquiv (F := H) (e := φ)]
  exact minCodegree_le_codegreeTuranNumber
    (isFree_of_embeds' hH (H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.embeds)

/-- If `(empty k (Fin n)).IsFree ℱ`, some `ℱ`-free `H` on `Fin n` attains
`minCodegree H = codegreeTuranNumber k ℱ n`. -/
theorem exists_isFree_minCodegree_eq_codegreeTuranNumber {n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))} (hempty : (empty k (Fin n)).IsFree ℱ) :
    ∃ H : UniformHypergraph k (Fin n), H.IsFree ℱ ∧ minCodegree H = codegreeTuranNumber k ℱ n := by
  rcases Finset.exists_mem_eq_sup (freeHypergraphs k ℱ n)
    ⟨empty k (Fin n), mem_freeHypergraphs_iff.mpr hempty⟩ (fun G ↦ minCodegree G) with
    ⟨H, hH, hEq⟩
  exact ⟨H, mem_freeHypergraphs_iff.mp hH, by rw [codegreeTuranNumber_def, hEq]⟩

/-- For `1 ≤ k`, `codegreeTuranNumber k ℱ n ≤ n`. -/
theorem codegreeTuranNumber_le (hk : 1 ≤ k) (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m)))
    (n : ℕ) : codegreeTuranNumber k ℱ n ≤ n := by
  rw [codegreeTuranNumber_def]
  exact Finset.sup_le fun H _ ↦ by simpa using minCodegree_le_card (H := H) hk

/-- Enlarging the forbidden family does not increase `codegreeTuranNumber`. -/
theorem codegreeTuranNumber_mono_family {ℱ₁ ℱ₂ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))}
    (hsub : ℱ₁ ⊆ ℱ₂) (n : ℕ) : codegreeTuranNumber k ℱ₂ n ≤ codegreeTuranNumber k ℱ₁ n := by
  rw [codegreeTuranNumber_def, codegreeTuranNumber_def]
  exact Finset.sup_mono fun _ hG ↦ mem_freeHypergraphs_iff.mpr <|
    isFree_iff.mpr fun F hF ↦ (isFree_iff.mp (mem_freeHypergraphs_iff.mp hG)) F (hsub hF)

/-- The **single-hypergraph codegree Turán number** `ex_co(n, F)` for a `k`-uniform hypergraph `F`
on a finite vertex type `V`. -/
noncomputable def singleCodegreeTuranNumber [Fintype V] (F : UniformHypergraph k V) (n : ℕ) : ℕ :=
  codegreeTuranNumber k (singletonFamily F) n

/-- Definitional unfolding of `singleCodegreeTuranNumber F n`. -/
lemma singleCodegreeTuranNumber_def [Fintype V] (F : UniformHypergraph k V) (n : ℕ) :
    singleCodegreeTuranNumber F n = codegreeTuranNumber k (singletonFamily F) n := by rfl

/-- Any `F`-free `k`-uniform hypergraph on `Fin n` has minimum codegree at most
`singleCodegreeTuranNumber F n`. -/
theorem minCodegree_le_singleCodegreeTuranNumber [Fintype V] {n : ℕ}
    {F : UniformHypergraph k V} {H : UniformHypergraph k (Fin n)} (hH : ¬ F.Embeds H) :
    minCodegree H ≤ singleCodegreeTuranNumber F n := by
  rw [singleCodegreeTuranNumber_def]
  exact minCodegree_le_codegreeTuranNumber (isFree_singletonFamily_iff.mpr hH)

/-- Any `F`-free `k`-uniform hypergraph on a finite type `W` has minimum codegree at most
`singleCodegreeTuranNumber F |W|`. -/
theorem minCodegree_le_singleCodegreeTuranNumber_of_fintype [Fintype V] [Fintype W] [DecidableEq W]
    {F : UniformHypergraph k V} {H : UniformHypergraph k W} (hH : ¬ F.Embeds H) :
    minCodegree H ≤ singleCodegreeTuranNumber F (Fintype.card W) := by
  rw [singleCodegreeTuranNumber_def]
  exact minCodegree_le_codegreeTuranNumber_of_fintype (isFree_singletonFamily_iff.mpr hH)

/-- If `F₁.Embeds F₂`, then `singleCodegreeTuranNumber F₁ n ≤ singleCodegreeTuranNumber F₂ n`. -/
theorem singleCodegreeTuranNumber_mono_of_embeds [Fintype U] [Fintype V] [DecidableEq V]
    {F₁ : UniformHypergraph k U} {F₂ : UniformHypergraph k V} (h : F₁.Embeds F₂) (n : ℕ) :
    singleCodegreeTuranNumber F₁ n ≤ singleCodegreeTuranNumber F₂ n := by
  rw [singleCodegreeTuranNumber_def, singleCodegreeTuranNumber_def,
    codegreeTuranNumber_def, codegreeTuranNumber_def]
  refine Finset.sup_mono fun H hH ↦ ?_
  rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH ⊢
  exact fun h₂ ↦ hH (embeds_trans' h h₂)

private lemma singletonFamily_congr' [Fintype U] [Fintype V] {F₁ : UniformHypergraph k U}
    {F₂ : UniformHypergraph k V} (h : F₁.IsIso F₂) : singletonFamily F₁ = singletonFamily F₂ := by
  rcases isIso_iff.mp h with ⟨φ⟩
  ext G
  simp only [singletonFamily_def, Set.mem_ofPred_eq, Fintype.card_congr φ.toEquiv]
  exact ⟨fun ⟨hm, hG⟩ ↦ ⟨hm, h.symm.trans hG⟩, fun ⟨hm, hG⟩ ↦ ⟨hm, h.trans hG⟩⟩

/-- Isomorphic `k`-uniform hypergraphs have equal codegree Turán numbers for every `n`. -/
theorem singleCodegreeTuranNumber_congr [Fintype U] [Fintype V] {F₁ : UniformHypergraph k U}
    {F₂ : UniformHypergraph k V} (h : F₁.IsIso F₂) (n : ℕ) :
    singleCodegreeTuranNumber F₁ n = singleCodegreeTuranNumber F₂ n := by
  rw [singleCodegreeTuranNumber_def, singleCodegreeTuranNumber_def, singletonFamily_congr' h]

end CodegreeTuranNumber

/-! ### Codegree Turán density `γ(ℱ)` and Mubayi–Zhao limit existence -/

section CodegreeTuranDensity

variable {k : ℕ} {U V : Type*}

/-- The **codegree Turán density** `γ(ℱ) = liminf_{n → ∞} ex_co(n, ℱ) / n` of a forbidden family
`ℱ` of `k`-uniform hypergraphs (which equals the limit `lim_{n → ∞} ex_co(n, ℱ) / n` whenever
`2 ≤ k`). -/
noncomputable def codegreeTuranDensity (k : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) : ℝ :=
  liminf (fun n : ℕ ↦ (codegreeTuranNumber k ℱ n : ℝ) / (n : ℝ)) atTop

/-- Definitional unfolding of `codegreeTuranDensity k ℱ`. -/
lemma codegreeTuranDensity_def (k : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    codegreeTuranDensity k ℱ =
      liminf (fun n : ℕ ↦ (codegreeTuranNumber k ℱ n : ℝ) / (n : ℝ)) atTop := by rfl

/-- The **single-hypergraph codegree Turán density** `γ(F)` for a `k`-uniform hypergraph `F` on a
finite vertex type `V`. -/
noncomputable def singleCodegreeTuranDensity [Fintype V] (F : UniformHypergraph k V) : ℝ :=
  codegreeTuranDensity k (singletonFamily F)

/-- Definitional unfolding of `singleCodegreeTuranDensity F`. -/
lemma singleCodegreeTuranDensity_def [Fintype V] (F : UniformHypergraph k V) :
    singleCodegreeTuranDensity F = codegreeTuranDensity k (singletonFamily F) := by rfl

private lemma normalized_codegreeTuranNumber_nonneg (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m)))
    (n : ℕ) : 0 ≤ (codegreeTuranNumber k ℱ n : ℝ) / (n : ℝ) := by positivity

private lemma normalized_codegreeTuranNumber_le_one (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m)))
    (n : ℕ) : (codegreeTuranNumber k ℱ n : ℝ) / (n : ℝ) ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    refine (div_le_one hn0).mpr ?_
    by_cases hk : 1 ≤ k
    · exact_mod_cast codegreeTuranNumber_le hk ℱ n
    · have hk0 : k = 0 := by omega
      subst hk0
      suffices h1 : codegreeTuranNumber 0 ℱ n ≤ 1 by
        exact_mod_cast h1.trans (Nat.pos_of_ne_zero hn)
      rw [codegreeTuranNumber_def]
      refine Finset.sup_le fun H _ ↦ (minCodegree_le_codegree (H := H) (S := ∅) rfl).trans ?_
      rw [codegree_empty]
      have hsub : H.edges ⊆ ({∅} : Finset (Finset (Fin n))) := fun e he ↦
        mem_singleton.mpr (card_eq_zero.mp (H.edge_card e he))
      exact (card_le_card hsub).trans (by simp)

private lemma isBounded_ge_normalized (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦ (codegreeTuranNumber k ℱ n : ℝ) / (n : ℝ)) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall (normalized_codegreeTuranNumber_nonneg ℱ))⟩

private lemma isBounded_le_normalized (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦ (codegreeTuranNumber k ℱ n : ℝ) / (n : ℝ)) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall (normalized_codegreeTuranNumber_le_one ℱ))⟩

private lemma liminf_le_of_eventually_le {u : ℕ → ℝ} {a : ℝ}
    (hb : atTop.IsBoundedUnder (· ≥ ·) u) (h : ∀ᶠ n in atTop, u n ≤ a) :
    liminf u atTop ≤ a :=
  liminf_le_of_le hb fun _ hb' ↦ by
    obtain ⟨n, hn₁, hn₂⟩ := (hb'.and h).exists
    exact hn₁.trans hn₂

/-- **Mubayi–Zhao limit existence**: for every `k ≥ 2` and every forbidden family `ℱ` of `k`-uniform
hypergraphs, the normalized codegree Turán numbers `ex_co(n, ℱ) / n` converge to
`codegreeTuranDensity k ℱ` as `n → ∞`. -/
theorem tendsto_codegreeTuranNumber_div_codegreeTuranDensity (hk : 2 ≤ k)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    Tendsto (fun n : ℕ ↦ (codegreeTuranNumber k ℱ n : ℝ) / (n : ℝ))
      atTop (nhds (codegreeTuranDensity k ℱ)) := by
  have hb_ge := isBounded_ge_normalized ℱ
  have hb_le := isBounded_le_normalized ℱ
  refine tendsto_of_le_liminf_of_limsup_le le_rfl ?_ hb_le hb_ge
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let q : ℝ := codegreeTuranDensity k ℱ + ε
  obtain ⟨m₀, _, hm₀⟩ := exists_powersetCard_induce_codegree_ge hk q (half_pos hε)
  have hfreq : ∃ᶠ m in atTop, (codegreeTuranNumber k ℱ m : ℝ) / (m : ℝ) < q - ε / 2 :=
    frequently_lt_of_liminf_lt hb_le.isCobounded_ge (by
      dsimp only [q]
      rw [← codegreeTuranDensity_def]
      linarith)
  obtain ⟨m, hm_lt, hm_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop (max m₀ 1))).exists
  have hm_m₀ : m₀ ≤ m := (le_max_left _ _).trans hm_ge
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  obtain ⟨N₀, hmN₀, hN₀⟩ := hm₀ hm_m₀
  refine limsup_le_of_le hb_ge.isCobounded_le ?_
  filter_upwards [eventually_ge_atTop (max N₀ (max k 1))] with n hn
  have hn_N₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_k : k ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra! hgt
  have hfree_pos : (freeHypergraphs k ℱ n).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : codegreeTuranNumber k ℱ n = 0 := by simp [codegreeTuranNumber_def, hemp]
    have hq0 : 0 ≤ codegreeTuranDensity k ℱ := le_liminf_of_le hb_le.isCobounded_ge
      (Eventually.of_forall (normalized_codegreeTuranNumber_nonneg ℱ))
    rw [hzero, Nat.cast_zero, zero_div] at hgt
    linarith
  rcases Finset.exists_mem_eq_sup (freeHypergraphs k ℱ n) hfree_pos (fun G ↦ minCodegree G) with
    ⟨H, hHmem, hHeq⟩
  have hHfree : H.IsFree ℱ := mem_freeHypergraphs_iff.mp hHmem
  have hHmin : q * (n : ℝ) ≤ (minCodegree H : ℝ) := by
    have h1 : q * (n : ℝ) < (codegreeTuranNumber k ℱ n : ℝ) := (lt_div_iff₀ hn_pos).mp hgt
    rw [codegreeTuranNumber_def, hHeq] at h1
    exact h1.le
  have hcodeg : ∀ S : Finset (Fin n), #S = k - 1 →
      q * (Fintype.card (Fin n) : ℝ) ≤ (H.codegree S : ℝ) := by
    intro S hS
    rw [Fintype.card_fin]
    exact hHmin.trans (by exact_mod_cast minCodegree_le_codegree (H := H) hS)
  obtain ⟨U, hUm, hUcodeg⟩ := hN₀ H (by simpa using hn_N₀) hcodeg
  have hUcard : Fintype.card ↥U = m := by rw [Fintype.card_coe, (mem_powersetCard.mp hUm).2]
  have hR_min : (q - ε / 2) * (m : ℝ) ≤ (minCodegree (restrictToFinset H U) : ℝ) := by
    have hkm : k - 1 ≤ Fintype.card ↥U := by
      rw [hUcard]; exact (Nat.sub_le k 1).trans ((by omega : k ≤ m₀).trans hm_m₀)
    obtain ⟨S, hScard, hSeq⟩ :=
      exists_codegree_eq_minCodegree (H := restrictToFinset H U) hkm
    rw [← hSeq, codegree_restrictToFinset_eq S]
    have himg_sub : S.image Subtype.val ⊆ U := fun x hx ↦ by
      rcases mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    have himg_card : #(S.image Subtype.val) = k - 1 := by
      rwa [card_image_of_injective S Subtype.val_injective]
    exact hUcodeg (S.image Subtype.val) himg_sub himg_card
  have hR_free : (restrictToFinset H U).IsFree ℱ :=
    isFree_of_embeds' hHfree restrictToFinset_embeds
  have hR_le : (minCodegree (restrictToFinset H U) : ℝ) ≤ (codegreeTuranNumber k ℱ m : ℝ) := by
    exact_mod_cast (minCodegree_le_codegreeTuranNumber_of_fintype hR_free).trans_eq
      (congrArg (codegreeTuranNumber k ℱ) hUcard)
  have hbad : (q - ε / 2) * (m : ℝ) < (q - ε / 2) * (m : ℝ) :=
    hR_min.trans_lt (hR_le.trans_lt ((div_lt_iff₀ hm_pos).mp hm_lt))
  exact lt_irrefl _ hbad

/-- For a single `k`-uniform hypergraph `F` (`2 ≤ k`), `ex_co(n, F) / n → γ(F)` as `n → ∞`. -/
theorem tendsto_singleCodegreeTuranNumber_div (hk : 2 ≤ k) [Fintype V]
    (F : UniformHypergraph k V) :
    Tendsto (fun n : ℕ ↦ (singleCodegreeTuranNumber F n : ℝ) / (n : ℝ))
      atTop (nhds (singleCodegreeTuranDensity F)) :=
  tendsto_codegreeTuranNumber_div_codegreeTuranDensity hk (singletonFamily F)

/-- Every codegree Turán density is nonnegative. -/
theorem codegreeTuranDensity_nonneg (k : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    0 ≤ codegreeTuranDensity k ℱ :=
  le_liminf_of_le (isBounded_le_normalized ℱ).isCobounded_ge
    (Eventually.of_forall (normalized_codegreeTuranNumber_nonneg ℱ))

/-- Every codegree Turán density is at most `1`. -/
theorem codegreeTuranDensity_le_one (k : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) : codegreeTuranDensity k ℱ ≤ 1 :=
  liminf_le_of_eventually_le (isBounded_ge_normalized ℱ)
    (Eventually.of_forall (normalized_codegreeTuranNumber_le_one ℱ))

/-- Enlarging the forbidden family does not increase `codegreeTuranDensity`. -/
theorem codegreeTuranDensity_mono_family (k : ℕ)
    {ℱ₁ ℱ₂ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))} (hsub : ℱ₁ ⊆ ℱ₂) :
    codegreeTuranDensity k ℱ₂ ≤ codegreeTuranDensity k ℱ₁ :=
  liminf_le_liminf
    (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast codegreeTuranNumber_mono_family hsub n) (by positivity))
    (isBounded_ge_normalized ℱ₂)
    (isBounded_le_normalized ℱ₁).isCobounded_ge

/-- Every single-hypergraph codegree Turán density is nonnegative. -/
theorem singleCodegreeTuranDensity_nonneg [Fintype V] (F : UniformHypergraph k V) :
    0 ≤ singleCodegreeTuranDensity F := codegreeTuranDensity_nonneg k (singletonFamily F)

/-- Every single-hypergraph codegree Turán density is at most `1`. -/
theorem singleCodegreeTuranDensity_le_one [Fintype V] (F : UniformHypergraph k V) :
    singleCodegreeTuranDensity F ≤ 1 := codegreeTuranDensity_le_one k (singletonFamily F)

/-- If `F₁.Embeds F₂`, then `singleCodegreeTuranDensity F₁ ≤ singleCodegreeTuranDensity F₂`. -/
theorem singleCodegreeTuranDensity_mono_of_embeds [Fintype U] [Fintype V]
    [DecidableEq V] {F₁ : UniformHypergraph k U} {F₂ : UniformHypergraph k V} (h : F₁.Embeds F₂) :
    singleCodegreeTuranDensity F₁ ≤ singleCodegreeTuranDensity F₂ :=
  liminf_le_liminf
    (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast singleCodegreeTuranNumber_mono_of_embeds h n) (by positivity))
    (isBounded_ge_normalized _)
    (isBounded_le_normalized _).isCobounded_ge

/-- Isomorphic `k`-uniform hypergraphs have equal codegree Turán densities. -/
theorem singleCodegreeTuranDensity_congr [Fintype U] [Fintype V] {F₁ : UniformHypergraph k U}
    {F₂ : UniformHypergraph k V} (h : F₁.IsIso F₂) :
    singleCodegreeTuranDensity F₁ = singleCodegreeTuranDensity F₂ := by
  rw [singleCodegreeTuranDensity_def, singleCodegreeTuranDensity_def, singletonFamily_congr' h]

/-- **Upper-bound criterion**: if `2 ≤ k` and every sufficiently large `ℱ`-free `k`-uniform
hypergraph on `Fin n` has minimum codegree strictly less than `q * n`, then
`codegreeTuranDensity k ℱ ≤ q`. -/
theorem codegreeTuranDensity_le_of_eventually_lt (hk : 2 ≤ k)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ᶠ n in atTop, ∀ H : UniformHypergraph k (Fin n),
      H.IsFree ℱ → (minCodegree H : ℝ) < q * (n : ℝ)) :
    codegreeTuranDensity k ℱ ≤ q := by
  refine le_of_tendsto (tendsto_codegreeTuranNumber_div_codegreeTuranDensity hk ℱ) ?_
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  by_cases hemp : (freeHypergraphs k ℱ n).Nonempty
  · rcases Finset.exists_mem_eq_sup (freeHypergraphs k ℱ n) hemp (fun G ↦ minCodegree G) with
      ⟨H, hHmem, hHeq⟩
    have hlt := hn H (mem_freeHypergraphs_iff.mp hHmem)
    rw [codegreeTuranNumber_def, hHeq]
    exact ((div_lt_iff₀ hn_pos).mpr hlt).le
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [codegreeTuranNumber_def, hemp, sup_empty, Nat.bot_eq_zero, Nat.cast_zero, zero_div]
    exact hq

/-- **Single-hypergraph upper-bound criterion**: if `2 ≤ k` and for all sufficiently large `n`,
every `k`-uniform hypergraph `H` on `Fin n` with `q * n ≤ minCodegree H` embeds `F`, then
`singleCodegreeTuranDensity F ≤ q`. -/
theorem singleCodegreeTuranDensity_le_of_eventually_embeds (hk : 2 ≤ k) [Fintype V]
    {F : UniformHypergraph k V} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ᶠ n in atTop, ∀ H : UniformHypergraph k (Fin n),
      q * (n : ℝ) ≤ (minCodegree H : ℝ) → F.Embeds H) :
    singleCodegreeTuranDensity F ≤ q := by
  refine codegreeTuranDensity_le_of_eventually_lt hk hq ?_
  filter_upwards [h] with n hn H hH
  by_contra! hle
  exact (isFree_singletonFamily_iff.mp hH) (hn H hle)

/-- **Lower-bound criterion**: if `2 ≤ k` and there exist infinitely many `n` admitting an
`ℱ`-free `k`-uniform hypergraph `H` on a finite vertex type `W` of cardinality `n` with
`q * n ≤ minCodegree H`, then `q ≤ codegreeTuranDensity k ℱ`. -/
theorem le_codegreeTuranDensity_of_frequently_ge (hk : 2 ≤ k)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))} {q : ℝ}
    (h : ∀ N : ℕ, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (H : UniformHypergraph k W), N ≤ Fintype.card W ∧ H.IsFree ℱ ∧
      q * (Fintype.card W : ℝ) ≤ (minCodegree H : ℝ)) :
    q ≤ codegreeTuranDensity k ℱ := by
  refine ge_of_tendsto_of_frequently
    (tendsto_codegreeTuranNumber_div_codegreeTuranDensity hk ℱ) ?_
  rw [frequently_atTop]
  intro N
  obtain ⟨W, _, _, H, hNW, hHfree, hHmin⟩ := h (max N 1)
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) :=
    Nat.cast_pos.mpr ((le_max_right N 1).trans hNW)
  refine ⟨Fintype.card W, (le_max_left N 1).trans hNW, ?_⟩
  have hle : (minCodegree H : ℝ) ≤ (codegreeTuranNumber k ℱ (Fintype.card W) : ℝ) := by
    exact_mod_cast minCodegree_le_codegreeTuranNumber_of_fintype hHfree
  exact (le_div_iff₀ hW_pos).mpr (hHmin.trans hle)

private lemma mul_choose_eq_sub_mul_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * n.choose k = (n - (k - 1)) * n.choose (k - 1) := by
  have hkfact : k * (k - 1).factorial = k.factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (Nat.factorial_succ m).symm
  have hnkfact : (n - (k - 1)) * (n - k).factorial = (n - (k - 1)).factorial := by
    have hpos : n - (k - 1) ≠ 0 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hm' : n - k = m := by omega
    rw [hm, hm', Nat.factorial_succ]
  refine Nat.eq_of_mul_eq_mul_right
    (show 0 < (k - 1).factorial * (n - k).factorial by positivity) ?_
  calc k * n.choose k * ((k - 1).factorial * (n - k).factorial)
      = n.choose k * (k * (k - 1).factorial) * (n - k).factorial := by ring
    _ = n.choose k * k.factorial * (n - k).factorial := by rw [hkfact]
    _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hkn
    _ = n.choose (k - 1) * (k - 1).factorial * (n - (k - 1)).factorial :=
        (Nat.choose_mul_factorial_mul_factorial (by omega)).symm
    _ = n.choose (k - 1) * (k - 1).factorial * ((n - (k - 1)) * (n - k).factorial) := by
        rw [hnkfact]
    _ = (n - (k - 1)) * n.choose (k - 1) * ((k - 1).factorial * (n - k).factorial) := by ring

/-- **Codegree Turán density vs ordinary Turán density**: for `2 ≤ k` and any `k`-uniform
hypergraph `F` with at least one edge, `γ(F) ≤ π(F)`. -/
theorem singleCodegreeTuranDensity_le_singleTuranDensity (hk : 2 ≤ k) [Fintype V]
    {F : UniformHypergraph k V} (hne : F.edges.Nonempty) :
    singleCodegreeTuranDensity F ≤ singleTuranDensity F := by
  have h1 : Tendsto (fun n : ℕ ↦ (singleCodegreeTuranNumber F n : ℝ) / (n : ℝ))
      atTop (nhds (singleCodegreeTuranDensity F)) :=
    tendsto_singleCodegreeTuranNumber_div hk F
  have h2 : Tendsto (fun n : ℕ ↦ ((n - (k - 1) : ℕ) : ℝ) / (n : ℝ) *
      ((singleTuranNumber F n : ℝ) / (n.choose k : ℝ)))
      atTop (nhds (1 * singleTuranDensity F)) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((k - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop : Tendsto Nat.cast atTop (atTop : Filter ℝ)))
    have hratio : Tendsto (fun n : ℕ ↦ ((n - (k - 1) : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkm1 : k - 1 ≤ n := by omega
      rw [Nat.cast_sub hkm1, sub_div, div_self hn0]
    exact hratio.mul (tendsto_singleTuranNumber_div_choose F)
  rw [one_mul] at h2
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨H, hHfree, hHeq⟩ :=
    exists_isFree_minCodegree_eq_codegreeTuranNumber (isFree_singletonFamily_empty hne n)
  have hH_not : ¬ F.Embeds H := isFree_singletonFamily_iff.mp hHfree
  have hhand : n.choose (k - 1) * minCodegree H ≤ k * #H.edges := by
    simpa only [Fintype.card_fin] using choose_mul_minCodegree_le (by omega) H
  have hch_eq : k * n.choose k = (n - (k - 1)) * n.choose (k - 1) :=
    mul_choose_eq_sub_mul_choose (by omega) hn
  have hmul : minCodegree H * n.choose k ≤ (n - (k - 1)) * #H.edges := by
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < k)
    calc k * (minCodegree H * n.choose k)
        = minCodegree H * (k * n.choose k) := by ring
      _ = (n - (k - 1)) * (n.choose (k - 1) * minCodegree H) := by rw [hch_eq]; ring
      _ ≤ (n - (k - 1)) * (k * #H.edges) := Nat.mul_le_mul_left _ hhand
      _ = k * ((n - (k - 1)) * #H.edges) := by ring
  have hle_turan : minCodegree H * n.choose k ≤ (n - (k - 1)) * singleTuranNumber F n :=
    hmul.trans (Nat.mul_le_mul_left _ (card_edges_le_singleTuranNumber hH_not))
  have hmulR : (singleCodegreeTuranNumber F n : ℝ) * (n.choose k : ℝ) ≤
      ((n - (k - 1) : ℕ) : ℝ) * (singleTuranNumber F n : ℝ) := by
    rw [singleCodegreeTuranNumber_def, ← hHeq]
    exact_mod_cast hle_turan
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [div_mul_div_comm, div_le_div_iff₀ hn_pos (mul_pos hn_pos hch_pos)]
  calc (singleCodegreeTuranNumber F n : ℝ) * ((n : ℝ) * (n.choose k : ℝ))
      = (singleCodegreeTuranNumber F n : ℝ) * (n.choose k : ℝ) * (n : ℝ) := by ring
    _ ≤ ((n - (k - 1) : ℕ) : ℝ) * (singleTuranNumber F n : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hmulR hn_pos.le

private lemma embeds_complete_of_card_edges_gt {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    {H : UniformHypergraph k (Fin n)}
    (hlt : m.choose k * (n.choose k - #H.edges) < n.choose k) :
    (complete k (Fin m)).Embeds H := by
  let nonEdges : Finset (Finset (Fin n)) := (complete k (Fin n)).edges \ H.edges
  have hsub : H.edges ⊆ (complete k (Fin n)).edges := fun e he ↦
    mem_edges_complete.mpr (H.edge_card e he)
  have hcard_complete : #(complete k (Fin n)).edges = n.choose k := by
    have heq : (complete k (Fin n)).edges = (univ : Finset (Fin n)).powersetCard k := by
      ext e; simp
    rw [heq, card_powersetCard, card_univ, Fintype.card_fin]
  have hne_card : #nonEdges = n.choose k - #H.edges := by
    rw [card_sdiff_of_subset hsub, hcard_complete]
  have hsum_eq : ∑ U ∈ (univ : Finset (Fin n)).powersetCard m,
      #(nonEdges.filter fun e ↦ e ⊆ U) = #nonEdges * (n - k).choose (m - k) := by
    have h1 : ∀ U : Finset (Fin n),
        #(nonEdges.filter fun e ↦ e ⊆ U) = ∑ e ∈ nonEdges, if e ⊆ U then 1 else 0 := fun U ↦ by
      rw [card_eq_sum_ones, sum_filter]
    simp_rw [h1]
    rw [sum_comm]
    have he_cnt : ∀ e ∈ nonEdges,
        (∑ U ∈ (univ : Finset (Fin n)).powersetCard m, if e ⊆ U then 1 else 0) =
          (n - k).choose (m - k) := by
      intro e he
      rw [← sum_filter, ← card_eq_sum_ones]
      have he_card : #e = k := (complete k (Fin n)).edge_card e (sdiff_subset he)
      have hbij : #(((univ : Finset (Fin n)).powersetCard m).filter fun U ↦ e ⊆ U) =
          #((univ \ e).powersetCard (m - k)) := by
        refine card_bij (fun U _ ↦ U \ e) (fun U hU ↦ ?_) (fun U₁ hU₁ U₂ hU₂ hEq ↦ ?_)
          (fun T hT ↦ ?_)
        · rcases mem_filter.mp hU with ⟨hUm, heU⟩
          rw [mem_powersetCard] at hUm ⊢
          exact ⟨subset_sdiff.mpr ⟨subset_univ _, disjoint_sdiff_self_left⟩,
            by rw [card_sdiff_of_subset heU, hUm.2, he_card]⟩
        · have he₁ := (mem_filter.mp hU₁).2
          have he₂ := (mem_filter.mp hU₂).2
          rw [← sdiff_union_of_subset he₁, ← sdiff_union_of_subset he₂, hEq]
        · rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
          have hdisj : Disjoint T e := (subset_sdiff.mp hTsub).2
          refine ⟨T ∪ e, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
            subset_union_right⟩, union_sdiff_cancel_right hdisj⟩
          rw [card_union_of_disjoint hdisj, hTcard, he_card]; omega
      rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ e), card_univ,
        Fintype.card_fin, he_card]
    rw [sum_congr rfl he_cnt, sum_const, smul_eq_mul]
  have hchoose_mul : n.choose m * m.choose k = n.choose k * (n - k).choose (m - k) :=
    Nat.choose_mul hkm
  have hsum_lt : ∑ U ∈ (univ : Finset (Fin n)).powersetCard m,
      #(nonEdges.filter fun e ↦ e ⊆ U) < n.choose m := by
    have hch_pos : 0 < m.choose k := Nat.choose_pos hkm
    refine Nat.lt_of_mul_lt_mul_right (a := m.choose k) ?_
    rw [hsum_eq, hchoose_mul]
    calc #nonEdges * (n - k).choose (m - k) * m.choose k
        = (m.choose k * #nonEdges) * (n - k).choose (m - k) := by ring
      _ < n.choose k * (n - k).choose (m - k) := by
          rw [hne_card]
          exact Nat.mul_lt_mul_of_pos_right hlt (Nat.choose_pos (by omega))
  have hex : ∃ U ∈ (univ : Finset (Fin n)).powersetCard m,
      #(nonEdges.filter fun e ↦ e ⊆ U) = 0 := by
    by_contra! hall
    have hge : n.choose m ≤ ∑ U ∈ (univ : Finset (Fin n)).powersetCard m,
        #(nonEdges.filter fun e ↦ e ⊆ U) := by
      calc n.choose m = ∑ _U ∈ (univ : Finset (Fin n)).powersetCard m, 1 := by
            rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ ∑ U ∈ (univ : Finset (Fin n)).powersetCard m, #(nonEdges.filter fun e ↦ e ⊆ U) :=
            sum_le_sum fun U hU ↦ Nat.pos_of_ne_zero (hall U hU)
    omega
  rcases hex with ⟨U, hUm, hzero⟩
  have hUcard : #U = m := (mem_powersetCard.mp hUm).2
  let eU : Fin m ≃ ↥U := (U.equivFinOfCardEq hUcard).symm
  let f : Fin m → Fin n := fun i ↦ (eU i).1
  have hfinj : Function.Injective f := Subtype.val_injective.comp eU.injective
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have hecard : #(e.image f) = k := by
    rw [card_image_of_injective e hfinj, mem_edges_complete.mp he]
  have heU : e.image f ⊆ U := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact (eU i).2
  by_contra hnot
  have hmem_ne : e.image f ∈ nonEdges.filter fun g ↦ g ⊆ U :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_edges_complete.mpr hecard, hnot⟩, heU⟩
  have hpos : 0 < #(nonEdges.filter fun g ↦ g ⊆ U) := card_pos.mpr ⟨_, hmem_ne⟩
  omega

/-- Every single-hypergraph codegree Turán density is strictly less than `1`. -/
theorem singleCodegreeTuranDensity_lt_one [Fintype V] (F : UniformHypergraph k V) :
    singleCodegreeTuranDensity F < 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hhalf : singleCodegreeTuranDensity F ≤ 1 / 2 := by
      refine liminf_le_of_eventually_le (isBounded_ge_normalized _) ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hle1 : singleCodegreeTuranNumber F n ≤ 1 := by
        rw [singleCodegreeTuranNumber_def, codegreeTuranNumber_def]
        refine Finset.sup_le fun H _ ↦ (minCodegree_le_codegree (H := H) (S := ∅) rfl).trans ?_
        rw [codegree_empty]
        have hsub : H.edges ⊆ ({∅} : Finset (Finset (Fin n))) := fun e he ↦
          mem_singleton.mpr (card_eq_zero.mp (H.edge_card e he))
        exact (card_le_card hsub).trans (by simp)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      exact (div_le_iff₀ hn_pos).mpr (by
        have h2 : (1 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact (by exact_mod_cast hle1 : (singleCodegreeTuranNumber F n : ℝ) ≤ 1).trans h2)
    linarith
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let m : ℕ := max k (Fintype.card V)
    have hkm : k ≤ m := le_max_left _ _
    have hVm : Fintype.card V ≤ m := le_max_right _ _
    have hch_pos : 0 < m.choose k := Nat.choose_pos hkm
    have hF_emb : F.Embeds (complete k (Fin m)) := by
      let φ : V → Fin m := fun v ↦ Fin.castLE hVm (Fintype.equivFin V v)
      have hφ : Function.Injective φ :=
        (Fin.castLE_injective hVm).comp (Fintype.equivFin V).injective
      refine embeds_iff.mpr ⟨φ, isEmbed_iff.mpr ⟨hφ, isHom_iff.mpr fun e he ↦ ?_⟩⟩
      exact mem_edges_complete.mpr (by rw [card_image_of_injective e hφ, F.edge_card e he])
    let q : ℝ := 1 - 1 / (2 * (m.choose k : ℝ))
    have hq_nonneg : 0 ≤ q := by
      have h2 : (2 : ℝ) ≤ 2 * (m.choose k : ℝ) := by
        have : (1 : ℝ) ≤ (m.choose k : ℝ) := by exact_mod_cast hch_pos
        linarith
      have hinv : 1 / (2 * (m.choose k : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2
      dsimp only [q]
      linarith
    have hq_lt : q < 1 := by
      have : 0 < 1 / (2 * (m.choose k : ℝ)) := by positivity
      dsimp only [q]
      linarith
    refine lt_of_le_of_lt (liminf_le_of_eventually_le (isBounded_ge_normalized _) ?_) hq_lt
    filter_upwards [eventually_ge_atTop (max m (2 * k * m.choose k))] with n hn
    have hmn : m ≤ n := (le_max_left _ _).trans hn
    have h2kn : 2 * k * m.choose k ≤ n := (le_max_right _ _).trans hn
    have hkn : k ≤ n := hkm.trans hmn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hemp : (freeHypergraphs k (singletonFamily F) n).Nonempty
    · rcases Finset.exists_mem_eq_sup (freeHypergraphs k (singletonFamily F) n) hemp
          (fun G ↦ minCodegree G) with ⟨H, hHmem, hHeq⟩
      have hHfree : ¬ F.Embeds H := isFree_singletonFamily_iff.mp (mem_freeHypergraphs_iff.mp hHmem)
      have hlt_min : (minCodegree H : ℝ) < q * (n : ℝ) := by
        by_contra! hge
        have hdiff_real : (n : ℝ) - (minCodegree H : ℝ) ≤
            (n : ℝ) / (2 * (m.choose k : ℝ)) := by
          have h1 : q * (n : ℝ) = (n : ℝ) - (n : ℝ) / (2 * (m.choose k : ℝ)) := by
            dsimp only [q]; ring
          linarith
        have hHle_card : minCodegree H ≤ n := by simpa using minCodegree_le_card (H := H) hk
        have hHle_sub : minCodegree H ≤ n - (k - 1) := by
          have hkm1 : k - 1 ≤ Fintype.card (Fin n) := by
            simp only [Fintype.card_fin]
            omega
          simpa only [Fintype.card_fin] using minCodegree_le_card_sub (H := H) hk hkm1
        have hdiff_nat : 2 * m.choose k * (n - minCodegree H) ≤ n := by
          have hmulR : 2 * (m.choose k : ℝ) * ((n : ℝ) - (minCodegree H : ℝ)) ≤ (n : ℝ) :=
            ((le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m.choose k : ℝ))).mp
              hdiff_real).trans_eq' (by ring)
          exact_mod_cast (by
            rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hHle_card] :
            ((2 * m.choose k * (n - minCodegree H) : ℕ) : ℝ) ≤ (n : ℝ))
        have hlt_sub : m.choose k * (n - (k - 1) - minCodegree H) < n - (k - 1) := by
          have h2km : 2 * (k - 1) < n := by
            have h1 : 2 * (k - 1) < 2 * k := by omega
            have h2 : 2 * k ≤ 2 * k * m.choose k := Nat.le_mul_of_pos_right _ hch_pos
            omega
          have hstep : 2 * (m.choose k * (n - (k - 1) - minCodegree H)) ≤ n := by
            calc 2 * (m.choose k * (n - (k - 1) - minCodegree H))
                ≤ 2 * (m.choose k * (n - minCodegree H)) := by gcongr; omega
              _ = 2 * m.choose k * (n - minCodegree H) := by ring
              _ ≤ n := hdiff_nat
          omega
        have hhand : n.choose (k - 1) * minCodegree H ≤ k * #H.edges := by
          simpa only [Fintype.card_fin] using choose_mul_minCodegree_le hk H
        have hch_eq : k * n.choose k = (n - (k - 1)) * n.choose (k - 1) :=
          mul_choose_eq_sub_mul_choose hk hkn
        have hk_diff : k * (n.choose k - #H.edges) ≤
            (n - (k - 1) - minCodegree H) * n.choose (k - 1) := by
          have hE_le : #H.edges ≤ n.choose k := by simpa using H.card_edges_le
          zify [hE_le, hHle_sub]
          have h1 : (n.choose (k - 1) : ℤ) * (minCodegree H : ℤ) ≤ (k : ℤ) * (#H.edges : ℤ) := by
            exact_mod_cast hhand
          have h2 : (k : ℤ) * (n.choose k : ℤ) =
              ((n : ℤ) - ((k : ℤ) - 1)) * (n.choose (k - 1) : ℤ) := by
            have : (k - 1 : ℕ) ≤ n := by omega
            have hk1 : 1 ≤ (k : ℤ) := by exact_mod_cast hk
            have hchZ : (k : ℤ) * (n.choose k : ℤ) =
                ((n - (k - 1) : ℕ) : ℤ) * (n.choose (k - 1) : ℤ) := by exact_mod_cast hch_eq
            rwa [Nat.cast_sub (by omega), Nat.cast_sub hk, Nat.cast_one] at hchZ
          linarith
        have hmul_lt : m.choose k * (n.choose k - #H.edges) < n.choose k := by
          refine Nat.lt_of_mul_lt_mul_left (a := k) ?_
          calc k * (m.choose k * (n.choose k - #H.edges))
              = m.choose k * (k * (n.choose k - #H.edges)) := by ring
            _ ≤ m.choose k * ((n - (k - 1) - minCodegree H) * n.choose (k - 1)) :=
                Nat.mul_le_mul_left _ hk_diff
            _ = (m.choose k * (n - (k - 1) - minCodegree H)) * n.choose (k - 1) := by ring
            _ < (n - (k - 1)) * n.choose (k - 1) :=
                Nat.mul_lt_mul_of_pos_right hlt_sub (Nat.choose_pos (by omega))
            _ = k * n.choose k := hch_eq.symm
        exact hHfree (embeds_trans' hF_emb (embeds_complete_of_card_edges_gt hkm hmn hmul_lt))
      rw [codegreeTuranNumber_def, hHeq]
      exact ((div_lt_iff₀ hn_pos).mpr hlt_min).le
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [codegreeTuranNumber_def, hemp, sup_empty, Nat.bot_eq_zero, Nat.cast_zero, zero_div]
      exact hq_nonneg

/-- Every nonempty forbidden family of `k`-uniform hypergraphs has `codegreeTuranDensity k ℱ < 1`.
-/
theorem codegreeTuranDensity_lt_one (k : ℕ)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))} (hne : ℱ.Nonempty) :
    codegreeTuranDensity k ℱ < 1 := by
  rcases hne with ⟨⟨m, F⟩, hF⟩
  have hle : codegreeTuranDensity k ℱ ≤ singleCodegreeTuranDensity F := by
    refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      (isBounded_ge_normalized _) (isBounded_le_normalized _).isCobounded_ge
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Finset.sup_mono fun H hH ↦ mem_freeHypergraphs_iff.mpr <|
      isFree_singletonFamily_iff.mpr fun hemb ↦
        (isFree_iff.mp (mem_freeHypergraphs_iff.mp hH)) ⟨m, F⟩ hF hemb :
      codegreeTuranNumber k ℱ n ≤ singleCodegreeTuranNumber F n)
  exact hle.trans_lt (singleCodegreeTuranDensity_lt_one F)

end CodegreeTuranDensity

/-! ### Codegree Turán density spectra `Γ^{(k)}`, `Γ^{(k)}_fin`, and `Γ^{(k)}_∞` -/

section CodegreeDensitySets

/-- The **single-hypergraph codegree Turán density spectrum** `Γ^{(k)} = {γ(F) | F is a k-graph}`.
-/
def codegreeDensitySet (k : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (m : ℕ) (F : UniformHypergraph k (Fin m)), singleCodegreeTuranDensity F = x}

/-- Definitional unfolding of `codegreeDensitySet k`. -/
lemma codegreeDensitySet_def (k : ℕ) :
    codegreeDensitySet k =
      {x : ℝ | ∃ (m : ℕ) (F : UniformHypergraph k (Fin m)), singleCodegreeTuranDensity F = x} := by
  rfl

/-- Any `k`-uniform hypergraph `F` on a finite vertex type `V` realizes `γ(F) ∈ Γ^{(k)}`. -/
theorem mem_codegreeDensitySet_of_fintype {k : ℕ} {V : Type*} [Fintype V]
    (F : UniformHypergraph k V) : singleCodegreeTuranDensity F ∈ codegreeDensitySet k := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨Fintype.card V, F.mapEquiv φ, ?_⟩
  exact singleCodegreeTuranDensity_congr (isIso_iff.mpr ⟨(F.isoMapEquiv φ).symm⟩)

/-- The **finite-family codegree Turán density spectrum**
`Γ^{(k)}_fin = {γ(ℱ) | ℱ is a finite nonempty family of k-graphs}`. -/
def finFamilyCodegreeDensitySet (k : ℕ) : Set ℝ :=
  {x : ℝ | ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph k (Fin m)),
    ℱ.Nonempty ∧ codegreeTuranDensity k (ℱ : Set _) = x}

/-- Definitional unfolding of `finFamilyCodegreeDensitySet k`. -/
lemma finFamilyCodegreeDensitySet_def (k : ℕ) :
    finFamilyCodegreeDensitySet k =
      {x : ℝ | ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph k (Fin m)),
        ℱ.Nonempty ∧ codegreeTuranDensity k (ℱ : Set _) = x} := by rfl

/-- The **arbitrary-family codegree Turán density spectrum**
`Γ^{(k)}_∞ = {γ(ℱ) | ℱ is a nonempty family of k-graphs}`. -/
def familyCodegreeDensitySet (k : ℕ) : Set ℝ :=
  {x : ℝ | ∃ ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m)),
    ℱ.Nonempty ∧ codegreeTuranDensity k ℱ = x}

/-- Definitional unfolding of `familyCodegreeDensitySet k`. -/
lemma familyCodegreeDensitySet_def (k : ℕ) :
    familyCodegreeDensitySet k =
      {x : ℝ | ∃ ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m)),
        ℱ.Nonempty ∧ codegreeTuranDensity k ℱ = x} := by rfl

/-- Every single-hypergraph codegree Turán density belongs to `Γ^{(k)}_fin`:
`Γ^{(k)} ⊆ Γ^{(k)}_fin`. -/
theorem codegreeDensitySet_subset_finFamily (k : ℕ) :
    codegreeDensitySet k ⊆ finFamilyCodegreeDensitySet k := by
  rintro x ⟨m, F, rfl⟩
  let ℱ : Finset (Σ d : ℕ, UniformHypergraph k (Fin d)) := {⟨m, F⟩}
  refine ⟨ℱ, Finset.singleton_nonempty _, ?_⟩
  have hfree : ∀ n : ℕ, freeHypergraphs k (ℱ : Set _) n =
      freeHypergraphs k (singletonFamily F) n := fun n ↦ by
    ext H
    rw [mem_freeHypergraphs_iff, mem_freeHypergraphs_iff, isFree_singletonFamily_iff, isFree_iff]
    dsimp only [ℱ]
    rw [Finset.coe_singleton]
    simp only [Set.mem_singleton_iff, forall_eq]
  have hnum : ∀ n : ℕ, codegreeTuranNumber k (ℱ : Set _) n =
      codegreeTuranNumber k (singletonFamily F) n := fun n ↦ by
    rw [codegreeTuranNumber_def, codegreeTuranNumber_def, hfree n]
  rw [singleCodegreeTuranDensity_def, codegreeTuranDensity_def, codegreeTuranDensity_def]
  congr 2
  funext n
  rw [hnum n]

/-- Every finite-family codegree Turán density belongs to `Γ^{(k)}_∞`:
`Γ^{(k)}_fin ⊆ Γ^{(k)}_∞`. -/
theorem finFamilyCodegreeDensitySet_subset_family (k : ℕ) :
    finFamilyCodegreeDensitySet k ⊆ familyCodegreeDensitySet k := by
  rintro x ⟨ℱ, hne, hEq⟩
  exact ⟨(ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))), Finset.coe_nonempty.mpr hne, hEq⟩

/-- Every codegree Turán density of a nonempty family lies in `[0, 1)`:
`Γ^{(k)}_∞ ⊆ Set.Ico 0 1`. -/
theorem familyCodegreeDensitySet_subset_Ico (k : ℕ) :
    familyCodegreeDensitySet k ⊆ Set.Ico 0 1 := by
  rintro x ⟨ℱ, hne, rfl⟩
  exact ⟨codegreeTuranDensity_nonneg k ℱ, codegreeTuranDensity_lt_one k hne⟩

/-- Non-vacuity witness: `0 ∈ Γ^{(k)}` for every `k : ℕ`, realized by a single-edge `k`-uniform
hypergraph `complete k (Fin k)`. -/
theorem zero_mem_codegreeDensitySet (k : ℕ) : (0 : ℝ) ∈ codegreeDensitySet k := by
  refine ⟨k, complete k (Fin k), ?_⟩
  refine le_antisymm ?_ (singleCodegreeTuranDensity_nonneg _)
  refine liminf_le_of_eventually_le (isBounded_ge_normalized _) ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hzero : singleCodegreeTuranNumber (complete k (Fin k)) n = 0 := by
    rw [singleCodegreeTuranNumber_def, codegreeTuranNumber_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
    rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
    suffices hemp : H.edges = ∅ by
      have : H = empty k (Fin n) := by ext e; simp [hemp]
      rw [this, minCodegree_empty]
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, he⟩
    let eFin : Fin k ≃ ↥e := (e.equivFinOfCardEq (H.edge_card e he)).symm
    let f : Fin k → Fin n := fun i ↦ (eFin i).1
    refine hH (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨Subtype.val_injective.comp eFin.injective,
      isHom_iff.mpr fun a ha ↦ ?_⟩⟩)
    have himg : a.image f = e := by
      rw [Finset.eq_univ_of_card a (by simpa using mem_edges_complete.mp ha)]
      ext x
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eFin i).2, fun hx ↦ ⟨eFin.symm ⟨x, hx⟩, by simp [f]⟩⟩
    rwa [himg]
  rw [← singleCodegreeTuranNumber_def, hzero, Nat.cast_zero, zero_div]

end CodegreeDensitySets

end Papers.arxiv_2502_13485
