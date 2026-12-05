module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
   "On Fair and Tolerant Colorings of Graphs", arXiv:2511.14871,
   https://arxiv.org/abs/2511.14871 (2025-11-21). Original paper copyright (c) 2025
   Saeed Shaebani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2511_14871.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Fair and Tolerant Colorings of Disconnected Graphs

This module formalizes Subsection 2.1 (*The Case of Disconnected Graphs*, `lines 301–556`) of
Saeed Shaebani, *On Fair and Tolerant Colorings of Graphs* (`arXiv:2511.14871`,
`FAT_3rd_Edition_Arxiv.tex`), strictly inside
`namespace Papers.arxiv_2511_14871` on the canonical disjoint-clique families
`uniformDisjointCliquesGraph` (`SimpleGraph.sigmaGraph`) and `splitDisjointCliquesGraph`
(`SimpleGraph.sigmaGraph` and `SimpleGraph.sum`) from `Papers.arxiv_2511_14871.Defs`:

1. **Disconnected disjoint-clique families**:
   * `uniformDisjointCliquesGraph m k`: disjoint union of `m` cliques of order `k` on
     `Σ _ : Fin m, Fin k`, with disconnectedness (`1 < m`, `0 < k`), exact chromatic number `k`
     (`0 < m`), and exact FAT chromatic number `m` (`2 ≤ k`, `k < m`).
   * `splitDisjointCliquesGraph L₁ L₂`: disjoint union of `L₁ - 1` cliques of order `L₁` and one
     clique of order `L₂` on `(Σ _ : Fin (L₁ - 1), Fin L₁) ⊕ Fin L₂`, with disconnectedness
     (`1 < L₁`, `L₁ < L₂`), exact chromatic number `L₂` (`L₁ ≤ L₂`), and exact FAT chromatic number
     `L₁` (`1 < L₁`, `L₁ < L₂`).
2. **Prescribed $(\chi, \chi^{\mathrm{FAT}})$ pairs on disconnected graphs**:
   * Theorem 2.1: for every `0 < L₁ < L₂`, there exists a finite
     nonempty disconnected graph `G` with `G.chromaticNumber = L₁` and
     `G.fatChromaticNumber = L₂`.
   * Theorem 2.2: for every `1 < L₁ < L₂`, there exists a finite
     nonempty disconnected graph `G` with `G.fatChromaticNumber = L₁` and
     `G.chromaticNumber = L₂`.
3. **Divergence, non-boundedness, unbounded gaps, and sharpness of $1 < L_1$**:
   * Remark 2 (`\label{Q1}`–`\label{Q5}` for disconnected graphs): sequences with constant $\chi$
     and diverging $\chi^{\mathrm{FAT}}$ (and conversely for constant $\chi^{\mathrm{FAT}} > 1$
     and diverging $\chi$), nonexistence of functional bounds across `Type` and `Type u`, and
     unbounded signed differences in both directions within disconnected graphs.
   * Question 6 and Remark 3: nonexistence of finite nonempty disconnected graphs
     with $\chi^{\mathrm{FAT}}(G) = 1$, refuting Theorem 2.2 without `1 < L₁`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2511_14871`:

* `not_connected_uniformDisjointCliquesGraph`
* `chromaticNumber_uniformDisjointCliquesGraph`
* `fatChromaticNumber_uniformDisjointCliquesGraph`
* `not_connected_splitDisjointCliquesGraph`
* `chromaticNumber_splitDisjointCliquesGraph`
* `fatChromaticNumber_splitDisjointCliquesGraph`
* `exists_not_connected_chromaticNumber_eq_and_fatChromaticNumber_eq`
* `exists_not_connected_fatChromaticNumber_eq_and_chromaticNumber_eq`
* `exists_seq_not_connected_chromaticNumber_eq_tendsto_fatChromaticNumber`
* `not_exists_bound_fatChromaticNumber_of_chromaticNumber_not_connected_univ`
* `not_exists_bound_fatChromaticNumber_of_chromaticNumber_not_connected`
* `exists_seq_not_connected_fatChromaticNumber_eq_tendsto_chromaticNumber`
* `not_exists_bound_chromaticNumber_of_fatChromaticNumber_not_connected_univ`
* `not_exists_bound_chromaticNumber_of_fatChromaticNumber_not_connected`
* `unbounded_fatChromaticNumber_sub_chromaticNumber_not_connected`
* `unbounded_chromaticNumber_sub_fatChromaticNumber_not_connected`
* `not_exists_not_connected_fatChromaticNumber_eq_one`
* `not_exists_not_connected_fatChromaticNumber_eq_one_and_chromaticNumber_eq`
* `not_exists_not_connected_fatChromaticNumber_one_lt_chromaticNumber`
* `disconnected_intended_domain_witnesses`
-/

public section

namespace Papers.arxiv_2511_14871

open Function SimpleGraph

/-! ### 1. Shared Isolated-Clique Upper-Bound Criterion -/

section IsolatedCliqueBound

private lemma card_le_of_isolated_clique_and_component_reps {V : Type*}
    {G : SimpleGraph V} {k m r : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m)
    {φ : Fin k → V} (hφ_inj : Injective φ)
    (hφ_adj : ∀ (j : Fin k) (w : V), G.Adj (φ j) w ↔ ∃ j' : Fin k, j' ≠ j ∧ φ j' = w)
    {rep : Fin m → V} (hrep : ∀ v : V, ∃ i : Fin m, v = rep i ∨ G.Adj v (rep i))
    (hcol : G.IsFairTolerantColorable r) : r ≤ m := by
  classical
  obtain ⟨c, α', β', hc⟩ := isFairTolerantColorable_iff.mp hcol
  by_cases hall : ∀ b : Fin r, ∃ j : Fin k, c (φ j) = b
  · have hle : r ≤ k := by
      simpa using Fintype.card_le_of_surjective (fun j : Fin k ↦ c (φ j)) hall
    exact hle.trans hkm
  · push Not at hall
    obtain ⟨b, hb⟩ := hall
    let j₀ : Fin k := ⟨0, by omega⟩
    have hns_eq : G.neighborSet (φ j₀) =
        ((Finset.univ.erase j₀).image φ : Finset V) := by
      ext w
      simp only [mem_neighborSet, hφ_adj j₀ w, Finset.coe_image, Finset.mem_coe,
        Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_image]
    have hdeg : (G.neighborSet (φ j₀)).ncard = k - 1 := by
      rw [hns_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hφ_inj,
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    have hdeg_pos : 0 < (G.neighborSet (φ j₀)).ncard := by omega
    have hinter_zero : G.neighborInterCard (φ j₀) (c ⁻¹' {b}) = 0 := by
      rw [neighborInterCard_eq_zero_iff (hc.neighborSet_finite (φ j₀))]
      refine Set.disjoint_right.mpr fun w hw hcw ↦ ?_
      obtain ⟨j', _, rfl⟩ := (hφ_adj j₀ w).mp hw
      exact hb j' hcw
    have hα_eq : (0 : ℝ) = α' * ((k - 1 : ℕ) : ℝ) := by
      simpa [hinter_zero, hdeg] using hc.neighborInterCard_of_ne (φ j₀) b (hb j₀)
    have hk_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hα0 : α' = 0 := by nlinarith
    have hrel := hc.beta_add_sub_one_mul_alpha_eq_one hdeg_pos
    rw [hα0, mul_zero, add_zero] at hrel
    have hsurj_rep : Surjective (fun i : Fin m ↦ c (rep i)) := fun x ↦ by
      obtain ⟨v, rfl⟩ := hc.surjective x
      obtain ⟨i, rfl | hadj⟩ := hrep v
      · exact ⟨i, rfl⟩
      · exact ⟨i, (hc.eq_of_adj_of_beta_eq_one hrel hadj).symm⟩
    simpa using Fintype.card_le_of_surjective (fun i : Fin m ↦ c (rep i)) hsurj_rep

end IsolatedCliqueBound

/-! ### 2. Uniform Disjoint Cliques Graph -/

section UniformDisjointCliques

private lemma fst_eq_of_reachable_sigmaGraph {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) {x y : Σ i, W i}
    (hr : (sigmaGraph G).Reachable x y) : x.1 = y.1 := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact hadj.1.trans ih

/-- Whenever `1 < m` and `0 < k`, `uniformDisjointCliquesGraph m k` is disconnected. -/
theorem not_connected_uniformDisjointCliquesGraph {m k : ℕ} (hm : 1 < m) (hk : 0 < k) :
    ¬ (uniformDisjointCliquesGraph m k).Connected := fun hconn ↦ by
  have heq := fst_eq_of_reachable_sigmaGraph _
    (hconn.preconnected ⟨⟨0, by omega⟩, ⟨0, hk⟩⟩ ⟨⟨1, hm⟩, ⟨0, hk⟩⟩)
  exact absurd (congrArg Fin.val heq) (by simp)

/-- For every `0 < m` and `k : ℕ`, `uniformDisjointCliquesGraph m k` has chromatic number `k`. -/
theorem chromaticNumber_uniformDisjointCliquesGraph {m k : ℕ} (hm : 0 < m) :
    (uniformDisjointCliquesGraph m k).chromaticNumber = k := by
  refine le_antisymm ?_ ?_
  · refine Colorable.chromaticNumber_le ⟨Coloring.mk Sigma.snd fun {u v} hadj ↦ ?_⟩
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    rw [uniformDisjointCliquesGraph_def, sigmaGraph_adj_mk] at hadj
    obtain ⟨rfl, hab⟩ := hadj
    exact hab
  · let emb : (⊤ : SimpleGraph (Fin k)) →g uniformDisjointCliquesGraph m k :=
      ⟨fun j ↦ ⟨⟨0, hm⟩, j⟩, fun hadj ↦ ⟨rfl, hadj⟩⟩
    simpa using chromaticNumber_mono_of_hom emb

/-- When `2 ≤ k` and `k < m`, the FAT chromatic number of `uniformDisjointCliquesGraph m k`
equals `m`. -/
theorem fatChromaticNumber_uniformDisjointCliquesGraph {m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) :
    (uniformDisjointCliquesGraph m k).fatChromaticNumber = m := by
  refine le_antisymm ?_ ?_
  · refine fatChromaticNumber_le_of_forall fun r hr ↦ ?_
    let i₀ : Fin m := ⟨0, by omega⟩
    let j₀ : Fin k := ⟨0, by omega⟩
    refine card_le_of_isolated_clique_and_component_reps hk hkm.le
      (φ := fun j ↦ ⟨i₀, j⟩) (fun _ _ h ↦ by cases h; rfl)
      (fun j w ↦ ?_) (rep := fun i ↦ ⟨i, j₀⟩) (fun v ↦ ?_) hr
    · rcases w with ⟨i, a⟩
      rw [uniformDisjointCliquesGraph_def, sigmaGraph_adj_mk]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl, hja⟩
        exact ⟨a, hja.symm, rfl⟩
      · rintro ⟨j', hj', heq⟩
        cases heq
        exact ⟨rfl, hj'.symm⟩
    · rcases v with ⟨i, a⟩
      refine ⟨i, ?_⟩
      by_cases ha : a = j₀
      · left; subst ha; rfl
      · right; exact ⟨rfl, ha⟩
  · have hsurj : Surjective (Sigma.fst : (Σ _ : Fin m, Fin k) → Fin m) :=
      fun i ↦ ⟨⟨i, ⟨0, by omega⟩⟩, rfl⟩
    have hc : (uniformDisjointCliquesGraph m k).IsFairTolerantColoringWith Sigma.fst 0 1 :=
      isFairTolerantColoringWith_of_adj_imp_eq hsurj (fun _ ↦ Set.toFinite _) fun _ _ h ↦ h.1
    exact (isFairTolerantColorable_iff.mpr ⟨Sigma.fst, 0, 1, hc⟩).le_fatChromaticNumber

end UniformDisjointCliques

/-! ### 3. Split Disjoint Cliques Graph -/

section SplitDisjointCliques

/-- Whenever `1 < L₁` and `L₁ < L₂`, `splitDisjointCliquesGraph L₁ L₂` is disconnected. -/
theorem not_connected_splitDisjointCliquesGraph {L₁ L₂ : ℕ} (hL₁ : 1 < L₁) (hL : L₁ < L₂) :
    ¬ (splitDisjointCliquesGraph L₁ L₂).Connected := by
  have : Nonempty (Σ _ : Fin (L₁ - 1), Fin L₁) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  have : Nonempty (Fin L₂) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.not_connected_sum

/-- Whenever `L₁ ≤ L₂`, `splitDisjointCliquesGraph L₁ L₂` has chromatic number `L₂`. -/
theorem chromaticNumber_splitDisjointCliquesGraph {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    (splitDisjointCliquesGraph L₁ L₂).chromaticNumber = L₂ := by
  have hleft : (uniformDisjointCliquesGraph (L₁ - 1) L₁).chromaticNumber ≤ L₁ := by
    refine Colorable.chromaticNumber_le ⟨Coloring.mk Sigma.snd fun {u v} hadj ↦ ?_⟩
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    rw [uniformDisjointCliquesGraph_def, sigmaGraph_adj_mk] at hadj
    obtain ⟨rfl, hab⟩ := hadj
    exact hab
  rw [splitDisjointCliquesGraph_def, SimpleGraph.chromaticNumber_sum, chromaticNumber_top,
    Fintype.card_fin]
  exact max_eq_right (hleft.trans (Nat.cast_le.mpr hL))

/-- When `1 < L₁` and `L₁ < L₂`, the FAT chromatic number of `splitDisjointCliquesGraph L₁ L₂`
equals `L₁`. -/
theorem fatChromaticNumber_splitDisjointCliquesGraph {L₁ L₂ : ℕ}
    (hL₁ : 1 < L₁) (hL : L₁ < L₂) :
    (splitDisjointCliquesGraph L₁ L₂).fatChromaticNumber = L₁ := by
  refine le_antisymm ?_ ?_
  · refine fatChromaticNumber_le_of_forall fun r hr ↦ ?_
    let i₀ : Fin (L₁ - 1) := ⟨0, by omega⟩
    let j₀ : Fin L₁ := ⟨0, by omega⟩
    let u₀ : Fin L₂ := ⟨0, by omega⟩
    let rep : Fin L₁ → (Σ _ : Fin (L₁ - 1), Fin L₁) ⊕ Fin L₂ := fun i ↦
      if hi : i.val < L₁ - 1 then .inl ⟨⟨i.val, hi⟩, j₀⟩ else .inr u₀
    refine card_le_of_isolated_clique_and_component_reps (by omega) le_rfl
      (φ := fun j ↦ .inl ⟨i₀, j⟩) (fun _ _ h ↦ by cases h; rfl)
      (fun j w ↦ ?_) (rep := rep) (fun v ↦ ?_) hr
    · rcases w with ⟨i, a⟩ | u
      · rw [splitDisjointCliquesGraph_def, sum_adj_inl, uniformDisjointCliquesGraph_def,
          sigmaGraph_adj_mk]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl, hja⟩
          exact ⟨a, hja.symm, rfl⟩
        · rintro ⟨j', hj', heq⟩
          cases heq
          exact ⟨rfl, hj'.symm⟩
      · simp [splitDisjointCliquesGraph_def]
    · rcases v with ⟨i, a⟩ | u
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        have hrep_eq : rep ⟨i.val, by omega⟩ = .inl ⟨i, j₀⟩ := by
          simp only [rep, i.isLt, ↓reduceDIte, Fin.eta]
        rw [hrep_eq]
        by_cases ha : a = j₀
        · left; subst ha; rfl
        · right; exact sum_adj_inl.mpr ⟨rfl, ha⟩
      · refine ⟨⟨L₁ - 1, by omega⟩, ?_⟩
        have hrep_eq : rep ⟨L₁ - 1, by omega⟩ = .inr u₀ := by
          simp only [rep, lt_self_iff_false, ↓reduceDIte]
        rw [hrep_eq]
        by_cases hu : u = u₀
        · left; exact congrArg Sum.inr hu
        · right; exact sum_adj_inr.mpr hu
  · let compColor : (Σ _ : Fin (L₁ - 1), Fin L₁) ⊕ Fin L₂ → Fin L₁
      | .inl u => ⟨u.1.val, by omega⟩
      | .inr _ => ⟨L₁ - 1, by omega⟩
    have hsurj : Surjective compColor := fun c ↦ by
      by_cases hc : c.val < L₁ - 1
      · exact ⟨.inl ⟨⟨c.val, hc⟩, ⟨0, by omega⟩⟩, Fin.ext rfl⟩
      · refine ⟨.inr ⟨0, by omega⟩, Fin.ext ?_⟩
        dsimp [compColor]; omega
    have hconst : ∀ ⦃x y : (Σ _ : Fin (L₁ - 1), Fin L₁) ⊕ Fin L₂⦄,
        (splitDisjointCliquesGraph L₁ L₂).Adj x y → compColor x = compColor y := by
      intro x y hadj
      rcases x with u | u <;> rcases y with v | v
      · rw [splitDisjointCliquesGraph_def, sum_adj_inl] at hadj
        simp only [compColor, hadj.1]
      · simp [splitDisjointCliquesGraph_def] at hadj
      · simp [splitDisjointCliquesGraph_def] at hadj
      · rfl
    have hc : (splitDisjointCliquesGraph L₁ L₂).IsFairTolerantColoringWith compColor 0 1 :=
      isFairTolerantColoringWith_of_adj_imp_eq hsurj (fun _ ↦ Set.toFinite _) hconst
    exact (isFairTolerantColorable_iff.mpr ⟨compColor, 0, 1, hc⟩).le_fatChromaticNumber

end SplitDisjointCliques

/-! ### 4. Prescribed Chromatic and FAT Chromatic Numbers on Disconnected Graphs -/

section MainTheorems

/-- Theorem 2.1: for every pair of positive integers `L₁ < L₂`, there
exists a finite nonempty disconnected simple graph `G` with `G.chromaticNumber = L₁` and
`G.fatChromaticNumber = L₂`. -/
theorem exists_not_connected_chromaticNumber_eq_and_fatChromaticNumber_eq
    {L₁ L₂ : ℕ} (hL₁ : 0 < L₁) (hL : L₁ < L₂) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      ¬ G.Connected ∧ G.chromaticNumber = L₁ ∧ G.fatChromaticNumber = L₂ := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hL₁) with rfl | hL₁_gt
  · have : Nonempty (Fin L₂) := ⟨⟨0, by omega⟩⟩
    refine ⟨Fin L₂, inferInstance, inferInstance, ⊥, fun hconn ↦ ?_, ?_, ?_⟩
    · obtain ⟨p⟩ := hconn.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
      cases p with
      | cons hadj _ => exact hadj
    · rw [Nat.cast_one, chromaticNumber_bot]
    · rw [fatChromaticNumber_bot_fintype, Fintype.card_fin]
  · refine ⟨Σ _ : Fin L₂, Fin L₁, inferInstance, ⟨⟨⟨0, by omega⟩, ⟨0, hL₁⟩⟩⟩,
      uniformDisjointCliquesGraph L₂ L₁,
      not_connected_uniformDisjointCliquesGraph (by omega) hL₁,
      chromaticNumber_uniformDisjointCliquesGraph (by omega),
      fatChromaticNumber_uniformDisjointCliquesGraph hL₁_gt hL⟩

/-- Theorem 2.2: for every pair of integers `1 < L₁ < L₂`, there exists a
finite nonempty disconnected simple graph `G` with `G.fatChromaticNumber = L₁` and
`G.chromaticNumber = L₂`. -/
theorem exists_not_connected_fatChromaticNumber_eq_and_chromaticNumber_eq
    {L₁ L₂ : ℕ} (hL₁ : 1 < L₁) (hL : L₁ < L₂) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      ¬ G.Connected ∧ G.fatChromaticNumber = L₁ ∧ G.chromaticNumber = L₂ :=
  ⟨(Σ _ : Fin (L₁ - 1), Fin L₁) ⊕ Fin L₂, inferInstance, ⟨.inr ⟨0, by omega⟩⟩,
    splitDisjointCliquesGraph L₁ L₂,
    not_connected_splitDisjointCliquesGraph hL₁ hL,
    fatChromaticNumber_splitDisjointCliquesGraph hL₁ hL,
    chromaticNumber_splitDisjointCliquesGraph hL.le⟩

end MainTheorems

/-! ### 5. Divergence, Unboundedness, and Sharpness Within Disconnected Graphs -/

section QuestionsAndRemarks

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : G.Connected) : H.Connected := by
  have hne : Nonempty W := ⟨φ hG.nonempty.some⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hG (φ.symm u) (φ.symm v)
  rw [← φ.apply_symm_apply u, ← φ.apply_symm_apply v]
  exact ⟨p.map φ.toHom⟩

/-- For every positive integer `L`, there exists a sequence of finite nonempty disconnected graphs
with constant chromatic number `L` whose FAT chromatic numbers diverge to `+∞`
(Remark 2, Questions `\label{Q2}` and `\label{Q4}`). -/
theorem exists_seq_not_connected_chromaticNumber_eq_tendsto_fatChromaticNumber
    {L : ℕ} (hL : 0 < L) :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, Nonempty (V n))
      (G : ∀ n, SimpleGraph (V n)),
      (∀ n, ¬ (G n).Connected) ∧ (∀ n, (G n).chromaticNumber = L) ∧
        Filter.Tendsto (fun n ↦ (G n).fatChromaticNumber) Filter.atTop Filter.atTop := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hL) with rfl | hL_gt
  · have hne : ∀ n : ℕ, Nonempty (Fin (n + 2)) := fun n ↦ ⟨⟨0, by omega⟩⟩
    refine ⟨fun n ↦ Fin (n + 2), inferInstance, hne, fun _ ↦ ⊥,
      fun n hconn ↦ ?_, fun n ↦ ?_, ?_⟩
    · obtain ⟨p⟩ := hconn.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
      cases p with
      | cons hadj _ => exact hadj
    · have : Nonempty (Fin (n + 2)) := hne n
      rw [Nat.cast_one, chromaticNumber_bot]
    · refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ ?_⟩
      rw [fatChromaticNumber_bot_fintype, Fintype.card_fin]; omega
  · refine ⟨fun n ↦ Σ _ : Fin (L + n + 1), Fin L, inferInstance,
      fun n ↦ ⟨⟨⟨0, by omega⟩, ⟨0, hL⟩⟩⟩,
      fun n ↦ uniformDisjointCliquesGraph (L + n + 1) L,
      fun n ↦ not_connected_uniformDisjointCliquesGraph (by omega) hL,
      fun n ↦ chromaticNumber_uniformDisjointCliquesGraph (by omega),
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ ?_⟩⟩
    rw [fatChromaticNumber_uniformDisjointCliquesGraph hL_gt (by omega)]; omega

/-- Universe-polymorphic negative resolution of Question `\label{Q2}` on disconnected graphs: for
every universe `u`, no function `f : ℕ → ℝ` upper-bounds `G.fatChromaticNumber` in terms of
`G.chromaticNumber.toNat` across all finite nonempty disconnected simple graphs `G` on `Type u`. -/
theorem not_exists_bound_fatChromaticNumber_of_chromaticNumber_not_connected_univ.{u} :
    ¬ ∃ f : ℕ → ℝ, ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      ¬ G.Connected → (G.fatChromaticNumber : ℝ) ≤ f G.chromaticNumber.toNat := by
  rintro ⟨f, hf⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (f 2) 2)
  have hm_gt2 : 2 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_right (f 2) 2) hm)
  let G : SimpleGraph (ULift.{u} (Σ _ : Fin m, Fin 2)) :=
    (uniformDisjointCliquesGraph m 2).comap ULift.down
  let φ : G ≃g uniformDisjointCliquesGraph m 2 :=
    { Equiv.ulift with map_rel_iff' := Iff.rfl }
  have hne : Nonempty (ULift.{u} (Σ _ : Fin m, Fin 2)) :=
    ⟨ULift.up ⟨⟨0, by omega⟩, ⟨0, by decide⟩⟩⟩
  have hdis : ¬ G.Connected := fun hconn ↦
    not_connected_uniformDisjointCliquesGraph (by omega) (by decide) (connected_of_iso φ hconn)
  have hle := hf (ULift.{u} (Σ _ : Fin m, Fin 2)) G hdis
  rw [φ.fatChromaticNumber_eq, fatChromaticNumber_uniformDisjointCliquesGraph le_rfl hm_gt2,
    chromaticNumber_congr φ, chromaticNumber_uniformDisjointCliquesGraph (by omega),
    ENat.toNat_natCast] at hle
  linarith [lt_of_le_of_lt (le_max_left (f 2) 2) hm]

/-- No function `f : ℕ → ℝ` upper-bounds `G.fatChromaticNumber` in terms of
`G.chromaticNumber.toNat` across all finite nonempty disconnected simple graphs `G`
(Remark 2, Question `\label{Q2}`). -/
theorem not_exists_bound_fatChromaticNumber_of_chromaticNumber_not_connected :
    ¬ ∃ f : ℕ → ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      ¬ G.Connected → (G.fatChromaticNumber : ℝ) ≤ f G.chromaticNumber.toNat :=
  not_exists_bound_fatChromaticNumber_of_chromaticNumber_not_connected_univ.{0}

/-- For every integer `L > 1`, there exists a sequence of finite nonempty disconnected graphs with
constant FAT chromatic number `L` whose chromatic numbers diverge to `+∞`
(Remark 2, Questions `\label{Q3}` and `\label{Q5}`). -/
theorem exists_seq_not_connected_fatChromaticNumber_eq_tendsto_chromaticNumber
    {L : ℕ} (hL : 1 < L) :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, Nonempty (V n))
      (H : ∀ n, SimpleGraph (V n)),
      (∀ n, ¬ (H n).Connected) ∧ (∀ n, (H n).fatChromaticNumber = L) ∧
        Filter.Tendsto (fun n ↦ (H n).chromaticNumber.toNat) Filter.atTop Filter.atTop := by
  refine ⟨fun n ↦ (Σ _ : Fin (L - 1), Fin L) ⊕ Fin (L + n + 1), inferInstance,
    fun n ↦ ⟨.inr ⟨0, by omega⟩⟩,
    fun n ↦ splitDisjointCliquesGraph L (L + n + 1),
    fun n ↦ not_connected_splitDisjointCliquesGraph hL (by omega),
    fun n ↦ fatChromaticNumber_splitDisjointCliquesGraph hL (by omega),
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ ?_⟩⟩
  rw [chromaticNumber_splitDisjointCliquesGraph (by omega), ENat.toNat_natCast]; omega

/-- Universe-polymorphic negative resolution of Question `\label{Q3}` on disconnected graphs: for
every universe `u`, no function `g : ℕ → ℝ` upper-bounds `G.chromaticNumber.toNat` in terms of
`G.fatChromaticNumber` across all finite nonempty disconnected simple graphs `G` on `Type u`. -/
theorem not_exists_bound_chromaticNumber_of_fatChromaticNumber_not_connected_univ.{u} :
    ¬ ∃ g : ℕ → ℝ, ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      ¬ G.Connected → (G.chromaticNumber.toNat : ℝ) ≤ g G.fatChromaticNumber := by
  rintro ⟨g, hg⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (g 2) 2)
  have hm_gt2 : 2 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_right (g 2) 2) hm)
  let H : SimpleGraph (ULift.{u} ((Σ _ : Fin (2 - 1), Fin 2) ⊕ Fin m)) :=
    (splitDisjointCliquesGraph 2 m).comap ULift.down
  let φ : H ≃g splitDisjointCliquesGraph 2 m :=
    { Equiv.ulift with map_rel_iff' := Iff.rfl }
  have hne : Nonempty (ULift.{u} ((Σ _ : Fin (2 - 1), Fin 2) ⊕ Fin m)) :=
    ⟨ULift.up (.inr ⟨0, by omega⟩)⟩
  have hdis : ¬ H.Connected := fun hconn ↦
    not_connected_splitDisjointCliquesGraph (by decide) hm_gt2 (connected_of_iso φ hconn)
  have hle := hg (ULift.{u} ((Σ _ : Fin (2 - 1), Fin 2) ⊕ Fin m)) H hdis
  rw [φ.fatChromaticNumber_eq, fatChromaticNumber_splitDisjointCliquesGraph (by decide) hm_gt2,
    chromaticNumber_congr φ, chromaticNumber_splitDisjointCliquesGraph hm_gt2.le,
    ENat.toNat_natCast] at hle
  linarith [lt_of_le_of_lt (le_max_left (g 2) 2) hm]

/-- No function `g : ℕ → ℝ` upper-bounds `G.chromaticNumber.toNat` in terms of
`G.fatChromaticNumber` across all finite nonempty disconnected simple graphs `G`
(Remark 2, Question `\label{Q3}`). -/
theorem not_exists_bound_chromaticNumber_of_fatChromaticNumber_not_connected :
    ¬ ∃ g : ℕ → ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      ¬ G.Connected → (G.chromaticNumber.toNat : ℝ) ≤ g G.fatChromaticNumber :=
  not_exists_bound_chromaticNumber_of_fatChromaticNumber_not_connected_univ.{0}

/-- The signed gap `(G.fatChromaticNumber : ℤ) - (G.chromaticNumber.toNat : ℤ)` is unbounded above
across finite nonempty disconnected simple graphs (Remark 2, Question `\label{Q1}`). -/
theorem unbounded_fatChromaticNumber_sub_chromaticNumber_not_connected (M : ℤ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      ¬ G.Connected ∧ M < (G.fatChromaticNumber : ℤ) - (G.chromaticNumber.toNat : ℤ) := by
  let L₂ : ℕ := (max M 0).toNat + 3
  obtain ⟨V, hfin, hne, G, hdis, hchi, hfat⟩ :=
    exists_not_connected_chromaticNumber_eq_and_fatChromaticNumber_eq (L₁ := 2) (L₂ := L₂)
      (by decide) (by omega)
  refine ⟨V, hfin, hne, G, hdis, ?_⟩
  rw [hchi, hfat, ENat.toNat_natCast]
  omega

/-- The signed gap `(H.chromaticNumber.toNat : ℤ) - (H.fatChromaticNumber : ℤ)` is unbounded above
across finite nonempty disconnected simple graphs (Remark 2, Question `\label{Q1}`). -/
theorem unbounded_chromaticNumber_sub_fatChromaticNumber_not_connected (M : ℤ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V),
      ¬ H.Connected ∧ M < (H.chromaticNumber.toNat : ℤ) - (H.fatChromaticNumber : ℤ) := by
  let L₂ : ℕ := (max M 0).toNat + 3
  obtain ⟨V, hfin, hne, H, hdis, hfat, hchi⟩ :=
    exists_not_connected_fatChromaticNumber_eq_and_chromaticNumber_eq (L₁ := 2) (L₂ := L₂)
      (by decide) (by omega)
  refine ⟨V, hfin, hne, H, hdis, ?_⟩
  rw [hchi, hfat, ENat.toNat_natCast]
  omega

/-- No finite nonempty disconnected simple graph has FAT chromatic number equal to `1`
(Remark 3, `lines 550–555`). -/
theorem not_exists_not_connected_fatChromaticNumber_eq_one :
    ¬ ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      ¬ G.Connected ∧ G.fatChromaticNumber = 1 := by
  rintro ⟨V, _, _, G, hdis, hfat⟩
  have hgt := one_lt_fatChromaticNumber_of_not_connected hdis
  omega

/-- For every `L₂ : ℕ`, no finite nonempty disconnected simple graph `G` satisfies
`G.fatChromaticNumber = 1` and `G.chromaticNumber = L₂` (Question `\label{Q6}` and Remark 3). -/
theorem not_exists_not_connected_fatChromaticNumber_eq_one_and_chromaticNumber_eq (L₂ : ℕ) :
    ¬ ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      ¬ G.Connected ∧ G.fatChromaticNumber = 1 ∧ G.chromaticNumber = L₂ := by
  rintro ⟨V, hfin, hne, G, hdis, hfat, -⟩
  exact not_exists_not_connected_fatChromaticNumber_eq_one ⟨V, hfin, hne, G, hdis, hfat⟩

/-- Negative resolution of Question `\label{Q6}`: Theorem 2.2 fails
without the hypothesis `1 < L₁`. -/
theorem not_exists_not_connected_fatChromaticNumber_one_lt_chromaticNumber :
    ¬ ∀ (L₁ L₂ : ℕ), 0 < L₁ → L₁ < L₂ →
      ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
        ¬ G.Connected ∧ G.fatChromaticNumber = L₁ ∧ G.chromaticNumber = L₂ := by
  intro h
  exact not_exists_not_connected_fatChromaticNumber_eq_one_and_chromaticNumber_eq 2
    (h 1 2 (by decide) (by decide))

end QuestionsAndRemarks

/-! ### 6. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete intended-domain witnesses for the two disconnected clique constructions:
`uniformDisjointCliquesGraph 3 2` ($3$ disjoint copies of $K_2$, with
$\chi = 2 < 3 = \chi^{\mathrm{FAT}}$) and `splitDisjointCliquesGraph 2 3` ($K_2 \sqcup K_3$, with
$\chi^{\mathrm{FAT}} = 2 < 3 = \chi$). -/
theorem disconnected_intended_domain_witnesses :
    (¬ (uniformDisjointCliquesGraph 3 2).Connected ∧
      (uniformDisjointCliquesGraph 3 2).chromaticNumber = 2 ∧
      (uniformDisjointCliquesGraph 3 2).fatChromaticNumber = 3) ∧
    (¬ (splitDisjointCliquesGraph 2 3).Connected ∧
      (splitDisjointCliquesGraph 2 3).fatChromaticNumber = 2 ∧
      (splitDisjointCliquesGraph 2 3).chromaticNumber = 3) :=
  ⟨⟨not_connected_uniformDisjointCliquesGraph (by decide) (by decide),
    chromaticNumber_uniformDisjointCliquesGraph (by decide),
    fatChromaticNumber_uniformDisjointCliquesGraph (by decide) (by decide)⟩,
   ⟨not_connected_splitDisjointCliquesGraph (by decide) (by decide),
    fatChromaticNumber_splitDisjointCliquesGraph (by decide) (by decide),
    chromaticNumber_splitDisjointCliquesGraph (by decide)⟩⟩

end Witnesses

end Papers.arxiv_2511_14871
