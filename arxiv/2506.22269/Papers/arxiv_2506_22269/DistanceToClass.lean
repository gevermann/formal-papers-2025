module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Dvořák, Dušan Knop, Michal Opler,
   Jan Pokorný, Ondřej Suchý, Krisztina Szilágyi, "Density of Traceable Graphs",
   arXiv:2506.22269v1, https://arxiv.org/abs/2506.22269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.DistanceToClass
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Papers.arxiv_2506_22269.Cographs
import Papers.arxiv_2506_22269.Preliminaries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Edge Density via Distance to Hereditary Graph Classes

This module formalizes Lemma 15, the logarithmic remark, and Corollaries/Theorems 16–19 of
*Density of Traceable Graphs* (`arXiv:2506.22269v1`, Section 3):

1. `transforming_to_distance_to_pi` (`lem:transforming_to_distance_to_pi`, Lemma 15):
   lifting quadratic lower bounds `D * n^2` on a hereditary class `ℋ` to `(D / 4) * n^2 / (α + 1)`
   for graphs at distance `≤ α` from `ℋ` with `n ≥ 2 * n₀ * max α 1` (`1 ≤ n₀`).
2. `transforming_to_distance_to_pi_log` (Remark L509):
   lifting logarithmic lower bounds `D * n * log_b n` to `(D / 2) * n * log_b (n / (2 * (α + 1)))`.
3. `lower_bound_cvdn` (`cor:lower_bound_cvdn`, Corollary 16) and `upper_bound_cvdn`
   (`thm:upper_bound_cvdn`, Theorem 17):
   tight `Θ(n^2 / (cvdn(G) + 1))` density bounds for bounded cluster vertex deletion number.
4. `lower_bound_dtcog` (`cor:lower_bound_dtcog`, Corollary 18),
   `not_lower_bound_dtcog_without_traceable`, and `upper_bound_dtcog`
   (`thm:upper_bound_dtcog`, Theorem 19): tight `Θ(n log(n / (d + 1)))` bounds for
   bounded distance to cographs, including the counterexample on `Fin 8` showing
   `HasHamiltonianPath` cannot be omitted in `cor:lower_bound_dtcog`.

## Main declarations

- `Papers.arxiv_2506_22269.transforming_to_distance_to_pi`
- `Papers.arxiv_2506_22269.transforming_to_distance_to_pi_log`
- `Papers.arxiv_2506_22269.lower_bound_cvdn`
- `Papers.arxiv_2506_22269.upper_bound_cvdn`
- `Papers.arxiv_2506_22269.lower_bound_dtcog`
- `Papers.arxiv_2506_22269.not_lower_bound_dtcog_without_traceable`
- `Papers.arxiv_2506_22269.upper_bound_dtcog`

## Source correspondence

- `main.tex`:
  - `lem:transforming_to_distance_to_pi` (L495–507, Lemma 15):
    `transforming_to_distance_to_pi`.
  - Logarithmic remark (L509): `transforming_to_distance_to_pi_log`.
  - `cor:lower_bound_cvdn` (L511–516, Corollary 16): `lower_bound_cvdn`.
  - `thm:upper_bound_cvdn` (L518–523, Theorem 17): `upper_bound_cvdn`.
  - `cor:lower_bound_dtcog` (L525–531, Corollary 18): `lower_bound_dtcog` and
    counterexample `not_lower_bound_dtcog_without_traceable`.
  - `thm:upper_bound_dtcog` (L533–539, Theorem 19): `upper_bound_dtcog`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for Corollary 18
(`cor:lower_bound_dtcog`, `main.tex:525-528`), which omits the traceable hypothesis and fails on
the edgeless cograph on `Fin 8` (`not_lower_bound_dtcog_without_traceable`).
-/

public section

namespace Papers.arxiv_2506_22269

open Finset SimpleGraph

/-! ### 1. General Transformation to Distance to a Hereditary Class -/

section DistanceReduction

universe u

private lemma isModulator_induce_empty_of_exists {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hℋ : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      ℋ K₁ → Nonempty (K₂ ↪g K₁) → ℋ K₂)
    (hPi : ∃ (W : Type u) (H : SimpleGraph W), ℋ H)
    {V : Type u} (G : SimpleGraph V) : ℋ (G.induce (∅ : Set V)) := by
  obtain ⟨W, H, hH⟩ := hPi
  let f : G.induce (∅ : Set V) ↪g H :=
    { toFun := fun x ↦ False.elim x.2
      inj' := fun x ↦ False.elim x.2
      map_rel_iff' := fun {x} ↦ False.elim x.2 }
  exact hℋ hH ⟨f⟩

private lemma list_count_map_bool_eq_card_filter_fin {α : Type*}
    (l : List α) (f : α → Bool) (b : Bool) :
    (l.map f).count b =
      ((Finset.univ : Finset (Fin l.length)).filter fun i ↦ f l[i] = b).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.count_cons, ih, Fin.univ_succ, Finset.filter_cons]
    by_cases hfa : f a = b
    · simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, beq_iff_eq, hfa,
        ↓reduceIte]
      rw [Finset.card_cons, Finset.filter_map, Finset.card_map]
      simp
    · simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, beq_iff_eq, hfa,
        ↓reduceIte, add_zero]
      rw [Finset.filter_map, Finset.card_map]
      simp

private theorem modulator_large_runs {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hℋ : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      ℋ K₁ → Nonempty (K₂ ↪g K₁) → ℋ K₂)
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {α n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hα : 1 ≤ α) (hScard : S.card ≤ α)
    (hS : G.IsModulator ℋ (S : Set V)) (hham : G.HasHamiltonianPath)
    (hn : 2 * n₀ * α ≤ Fintype.card V) :
    ∃ (ℓ : ℕ) (largeIdx : Finset (Fin ℓ)) (B_of : Fin ℓ → Finset V),
      largeIdx.Nonempty ∧ largeIdx.card ≤ α + 1 ∧
      (∀ i ∈ largeIdx, n₀ ≤ (B_of i).card) ∧
      (∀ i ∈ largeIdx, (G.induce (B_of i : Set V)).HasHamiltonianPath) ∧
      (∀ i ∈ largeIdx, ℋ (G.induce (B_of i : Set V))) ∧
      ((Fintype.card V : ℝ) / 2 ≤ ∑ i ∈ largeIdx, ((B_of i).card : ℝ)) ∧
      ∑ i ∈ largeIdx, (G.induce (B_of i : Set V)).edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  obtain ⟨u₀, v₀, p, hp⟩ := hham
  let c : V → Bool := fun v ↦ decide (v ∈ S)
  let runs := contiguousRuns c p.support
  let ℓ := runs.length
  let B_of : Fin ℓ → Finset V := fun i ↦ runs[i].2.toFinset
  let badIdx : Finset (Fin ℓ) := (Finset.univ : Finset (Fin ℓ)).filter fun i ↦ runs[i].1 = true
  let goodIdx : Finset (Fin ℓ) := (Finset.univ : Finset (Fin ℓ)).filter fun i ↦ runs[i].1 = false
  let largeIdx : Finset (Fin ℓ) := goodIdx.filter fun i ↦ n₀ ≤ (B_of i).card
  have hB_disj : Pairwise fun i j : Fin ℓ ↦ Disjoint (B_of i) (B_of j) :=
    contiguousRuns_blocks_disjoint_fin c hp.isPath.support_nodup
  have hbad_le : badIdx.card ≤ S.card := by
    let pick : Fin ℓ → V := fun i ↦
      runs[i].2.head (contiguousRuns_mem_spec c p.support runs[i] (List.getElem_mem _)).1
    have hinj : Set.InjOn pick badIdx := by
      intro i _ j _ hij
      by_contra hne
      have hi_mem : pick i ∈ B_of i := List.mem_toFinset.mpr (List.head_mem _)
      have hj_mem : pick j ∈ B_of j := List.mem_toFinset.mpr (List.head_mem _)
      exact Finset.disjoint_left.mp (hB_disj hne) hi_mem (hij ▸ hj_mem)
    have himg : badIdx.image pick ⊆ S := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      have htrue : runs[i].1 = true := (Finset.mem_filter.mp hi).2
      have hspec := (contiguousRuns_mem_spec c p.support runs[i] (List.getElem_mem _)).2
        (pick i) (List.head_mem _)
      rw [htrue] at hspec
      simpa [c] using hspec
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have hchain_bool : (runs.map Prod.fst).IsChain (· ≠ ·) :=
    (List.isChain_map Prod.fst).mpr (contiguousRuns_isChain_ne c p.support)
  have hcount_rel := list_isChain_ne_count_bool (runs.map Prod.fst) hchain_bool
  have hbad_eq : (runs.map Prod.fst).count true = badIdx.card :=
    list_count_map_bool_eq_card_filter_fin runs Prod.fst true
  have hgood_eq : (runs.map Prod.fst).count false = goodIdx.card :=
    list_count_map_bool_eq_card_filter_fin runs Prod.fst false
  have hgood_le : goodIdx.card ≤ α + 1 := by omega
  have hgood_biUnion : goodIdx.biUnion B_of = Finset.univ \ S := by
    ext v
    simp only [Finset.mem_biUnion, goodIdx, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨i, hi, hvi⟩
      have hspec := (contiguousRuns_mem_spec c p.support runs[i] (List.getElem_mem _)).2
        v (List.mem_toFinset.mp hvi)
      rw [hi] at hspec
      simpa [c] using hspec
    · intro hv
      have hsupp : v ∈ p.support := hp.mem_support v
      rw [← mem_biUnion_contiguousRuns_iff c p.support v, Finset.mem_biUnion] at hsupp
      obtain ⟨i, _, hvi⟩ := hsupp
      have hspec := (contiguousRuns_mem_spec c p.support runs[i] (List.getElem_mem _)).2
        v (List.mem_toFinset.mp hvi)
      have hcv : c v = false := by simp [c, hv]
      exact ⟨i, hspec.symm.trans hcv, hvi⟩
  have hsum_good : ∑ i ∈ goodIdx, (B_of i).card = Fintype.card V - S.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hB_disj hij), hgood_biUnion,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hlarge_le : largeIdx.card ≤ α + 1 :=
    (Finset.card_filter_le _ _).trans hgood_le
  have hsmall_bound : ∀ i ∈ goodIdx \ largeIdx, (B_of i).card ≤ n₀ - 1 := by
    intro i hi
    rw [Finset.mem_sdiff] at hi
    have hnot : ¬ (n₀ ≤ (B_of i).card) := fun h ↦ hi.2 (Finset.mem_filter.mpr ⟨hi.1, h⟩)
    omega
  have hlarge_ne : largeIdx.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsdiff_eq : goodIdx \ largeIdx = goodIdx := by simp [hempty]
    have hle1 : ∑ i ∈ goodIdx, (B_of i).card ≤ goodIdx.card * (n₀ - 1) := by
      calc
        ∑ i ∈ goodIdx, (B_of i).card ≤ ∑ _i ∈ goodIdx, (n₀ - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ hsmall_bound i ?_
          simpa [hsdiff_eq] using hi
        _ = goodIdx.card * (n₀ - 1) := by simp [mul_comm]
    have hle2 : Fintype.card V - S.card ≤ (α + 1) * (n₀ - 1) :=
      (hsum_good ▸ hle1).trans (Nat.mul_le_mul_right _ hgood_le)
    have h1 : (α + 1) * (n₀ - 1) + α < 2 * n₀ * α := by
      have hn01 : n₀ - 1 + 1 = n₀ := Nat.sub_add_cancel hn₀
      nlinarith
    omega
  have hsmall_card : (goodIdx \ largeIdx).card ≤ α := by
    have hsub : largeIdx ⊆ goodIdx := Finset.filter_subset _ _
    have hpos : 1 ≤ largeIdx.card := hlarge_ne.card_pos
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  have hsum_split :
      ∑ i ∈ largeIdx, (B_of i).card + ∑ i ∈ goodIdx \ largeIdx, (B_of i).card =
        ∑ i ∈ goodIdx, (B_of i).card := by
    have hsub : largeIdx ⊆ goodIdx := Finset.filter_subset _ _
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  have hsum_small_le : ∑ i ∈ goodIdx \ largeIdx, (B_of i).card ≤ α * (n₀ - 1) := by
    calc
      ∑ i ∈ goodIdx \ largeIdx, (B_of i).card ≤ ∑ _i ∈ goodIdx \ largeIdx, (n₀ - 1) :=
        Finset.sum_le_sum hsmall_bound
      _ = (goodIdx \ largeIdx).card * (n₀ - 1) := by simp [mul_comm]
      _ ≤ α * (n₀ - 1) := Nat.mul_le_mul_right _ hsmall_card
  have hsum_large_nat : Fintype.card V - α * n₀ ≤ ∑ i ∈ largeIdx, (B_of i).card := by
    have h1 : Fintype.card V - S.card - α * (n₀ - 1) ≤ ∑ i ∈ largeIdx, (B_of i).card := by omega
    have h2 : Fintype.card V - α * n₀ ≤ Fintype.card V - S.card - α * (n₀ - 1) := by
      have hn0_eq : α * n₀ = α + α * (n₀ - 1) := by
        calc
          α * n₀ = α * ((n₀ - 1) + 1) := by rw [Nat.sub_add_cancel hn₀]
          _ = α + α * (n₀ - 1) := by ring
      omega
    exact h2.trans h1
  have hsum_large_R : (Fintype.card V : ℝ) / 2 ≤ ∑ i ∈ largeIdx, ((B_of i).card : ℝ) := by
    have hn_ge : 2 * (α * n₀) ≤ Fintype.card V := by nlinarith
    have hcast : ((Fintype.card V - α * n₀ : ℕ) : ℝ) ≤
        ((∑ i ∈ largeIdx, (B_of i).card : ℕ) : ℝ) := by exact_mod_cast hsum_large_nat
    rw [Nat.cast_sub (by omega : α * n₀ ≤ Fintype.card V)] at hcast
    push_cast at hcast ⊢
    have hn_geR : 2 * ((α : ℝ) * (n₀ : ℝ)) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_ge
    linarith
  have hlarge_ge_n₀ : ∀ i ∈ largeIdx, n₀ ≤ (B_of i).card := fun i hi ↦
    (Finset.mem_filter.mp hi).2
  have hlarge_ham : ∀ i ∈ largeIdx, (G.induce (B_of i : Set V)).HasHamiltonianPath := by
    intro i _
    have hne := (contiguousRuns_mem_spec c p.support runs[i] (List.getElem_mem _)).1
    have hnd := (contiguousRuns_blocks_nodup c hp.isPath.support_nodup).1
      runs[i] (List.getElem_mem _)
    have hch := (contiguousRuns_blocks_isChain c p.isChain_adj_support).1
      runs[i] (List.getElem_mem _)
    exact hasHamiltonianPath_induce_of_isChain runs[i].2 hne hnd hch
  have hlarge_class : ∀ i ∈ largeIdx, ℋ (G.induce (B_of i : Set V)) := by
    intro i hi
    have hi_good : i ∈ goodIdx := (Finset.mem_filter.mp hi).1
    have hfalse : runs[i].1 = false := (Finset.mem_filter.mp hi_good).2
    have hdisj : ∀ v ∈ B_of i, v ∉ S := by
      intro v hv
      have hspec := (contiguousRuns_mem_spec c p.support runs[i] (List.getElem_mem _)).2
        v (List.mem_toFinset.mp hv)
      rw [hfalse] at hspec
      simpa [c] using hspec
    let f : G.induce (B_of i : Set V) ↪g G.induce (S : Set V)ᶜ :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_coe.not.mpr (hdisj x.1 x.2)⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
        map_rel_iff' := Iff.rfl }
    exact hℋ (isModulator_iff.mp hS) ⟨f⟩
  let blockEdges : Fin ℓ → Finset (Sym2 V) := fun i ↦
    (G.induce (B_of i : Set V)).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hblock_sub : ∀ i ∈ largeIdx, blockEdges i ⊆ G.edgeFinset := by
    intro i _ e he
    rw [Finset.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with
    | _ x y => rw [mem_edgeFinset] at he' ⊢; simpa using he'
  have hblock_disj : Pairwise fun i j : Fin ℓ ↦ Disjoint (blockEdges i) (blockEdges j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    rw [Finset.mem_map] at hei hej
    obtain ⟨e₁, _, rfl⟩ := hei
    obtain ⟨e₂, _, heq⟩ := hej
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at heq
        have ha₁ : a₁.1 ∈ B_of i := a₁.2
        have ha₂ : a₁.1 ∈ B_of j := by
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
          · exact h ▸ a₂.2
          · exact h ▸ b₂.2
        exact Finset.disjoint_left.mp (hB_disj hij) ha₁ ha₂
  have hedge_sum :
      ∑ i ∈ largeIdx, (G.induce (B_of i : Set V)).edgeFinset.card ≤ G.edgeFinset.card := by
    have hsub : largeIdx.biUnion blockEdges ⊆ G.edgeFinset :=
      Finset.biUnion_subset.mpr hblock_sub
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hblock_disj hij)] at hcard
    simpa [blockEdges, Finset.card_map] using hcard
  exact ⟨ℓ, largeIdx, B_of, hlarge_ne, hlarge_le, hlarge_ge_n₀, hlarge_ham, hlarge_class,
    hsum_large_R, hedge_sum⟩

/-- **Lemma 15** (`lem:transforming_to_distance_to_pi`, `arXiv:2506.22269v1`, Section 3):
Any quadratic edge lower bound `D * m^2` on traceable graphs in a nonempty hereditary class `ℋ`
lifts to `(D / 4) * n^2 / (α + 1)` on traceable graphs at vertex deletion distance `≤ α` from
`ℋ` having `n ≥ 2 * n₀ * max α 1` vertices (`1 ≤ n₀`). -/
theorem transforming_to_distance_to_pi {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hℋ : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      ℋ K₁ → Nonempty (K₂ ↪g K₁) → ℋ K₂)
    (hPi : ∃ (W : Type u) (H : SimpleGraph W), ℋ H)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {D : ℝ}
    (hpi : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      ℋ H → H.HasHamiltonianPath → n₀ ≤ Fintype.card W →
        D * (Fintype.card W : ℝ) ^ 2 ≤ (H.edgeFinset.card : ℝ))
    {α : ℕ} {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdist : G.distanceToClass ℋ ≤ α) (hham : G.HasHamiltonianPath)
    (hn : 2 * n₀ * max α 1 ≤ Fintype.card V) :
    (D / 4) * (Fintype.card V : ℝ) ^ 2 / ((α : ℝ) + 1) ≤ (G.edgeFinset.card : ℝ) := by
  by_cases hD : 0 ≤ D
  · have h0 : ℋ (G.induce (∅ : Set V)) := isModulator_induce_empty_of_exists hℋ hPi G
    by_cases hα0 : α = 0
    · subst hα0
      have hG : ℋ G := by
        have hdist0 : G.distanceToClass ℋ = 0 := Nat.eq_zero_of_le_zero hdist
        exact (distanceToClass_eq_zero_iff
          (fun e h ↦ (iso_iff_of_embedding_closed hℋ e).mp h) h0).mp hdist0
      have hn_ge : n₀ ≤ Fintype.card V := by
        have : max 0 1 = 1 := by decide
        rw [this, mul_one] at hn
        omega
      have hG_lb := hpi G hG hham hn_ge
      have hdiv : (D / 4) * (Fintype.card V : ℝ) ^ 2 / ((0 : ℝ) + 1) ≤
          D * (Fintype.card V : ℝ) ^ 2 := by
        have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by positivity
        linarith [mul_nonneg hD hn0]
      simpa using hdiv.trans hG_lb
    · have hα1 : 1 ≤ α := by omega
      have hmax : max α 1 = α := Nat.max_eq_left hα1
      rw [hmax] at hn
      obtain ⟨S, hScard, hSmod⟩ := (distanceToClass_le_iff h0).mp hdist
      obtain ⟨ℓ, largeIdx, B_of, hne, hcard_le, hge_n₀, hham_i, hclass_i, hsum_R, hedge⟩ :=
        modulator_large_runs hℋ hn₀ hα1 hScard hSmod hham hn
      have hsub_lb : ∀ i ∈ largeIdx,
          D * ((B_of i).card : ℝ) ^ 2 ≤ ((G.induce (B_of i : Set V)).edgeFinset.card : ℝ) := by
        intro i hi
        have := hpi (G.induce (B_of i : Set V)) (hclass_i i hi) (hham_i i hi)
          (by simpa [Fintype.card_coe] using hge_n₀ i hi)
        simpa [Fintype.card_coe] using this
      have hj := jensen_sq largeIdx hne (fun i ↦ ((B_of i).card : ℝ))
      have hℓpos : (0 : ℝ) < (largeIdx.card : ℝ) := by exact_mod_cast hne.card_pos
      have hℓ_leR : (largeIdx.card : ℝ) ≤ (α : ℝ) + 1 := by exact_mod_cast hcard_le
      have hsum_nonneg : (0 : ℝ) ≤ ∑ i ∈ largeIdx, ((B_of i).card : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hquad_lb :
        (Fintype.card V : ℝ) ^ 2 / (4 * ((α : ℝ) + 1)) ≤
          ∑ i ∈ largeIdx, ((B_of i).card : ℝ) ^ 2 := by
        have h1 : (Fintype.card V : ℝ) ^ 2 / (4 * (largeIdx.card : ℝ)) ≤
            (largeIdx.card : ℝ) *
              ((∑ i ∈ largeIdx, ((B_of i).card : ℝ)) / (largeIdx.card : ℝ)) ^ 2 := by
          have hsq : (Fintype.card V : ℝ) ^ 2 ≤
              4 * (∑ i ∈ largeIdx, ((B_of i).card : ℝ)) ^ 2 := by
            have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
            nlinarith
          rw [div_le_iff₀ (by positivity)]
          have heq :
              (largeIdx.card : ℝ) *
                  ((∑ i ∈ largeIdx, ((B_of i).card : ℝ)) / (largeIdx.card : ℝ)) ^ 2 *
                  (4 * (largeIdx.card : ℝ)) =
                4 * (∑ i ∈ largeIdx, ((B_of i).card : ℝ)) ^ 2 := by
            field_simp
          linarith
        have h2 : (Fintype.card V : ℝ) ^ 2 / (4 * ((α : ℝ) + 1)) ≤
            (Fintype.card V : ℝ) ^ 2 / (4 * (largeIdx.card : ℝ)) := by
          gcongr
        exact h2.trans (h1.trans hj)
      have hchain : (D / 4) * (Fintype.card V : ℝ) ^ 2 / ((α : ℝ) + 1) ≤
          ∑ i ∈ largeIdx, D * ((B_of i).card : ℝ) ^ 2 := by
        calc
          (D / 4) * (Fintype.card V : ℝ) ^ 2 / ((α : ℝ) + 1)
              = D * ((Fintype.card V : ℝ) ^ 2 / (4 * ((α : ℝ) + 1))) := by
                field_simp
          _ ≤ D * ∑ i ∈ largeIdx, ((B_of i).card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hquad_lb hD
          _ = ∑ i ∈ largeIdx, D * ((B_of i).card : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
      have hsum_edges : ∑ i ∈ largeIdx, D * ((B_of i).card : ℝ) ^ 2 ≤
          (G.edgeFinset.card : ℝ) := by
        have h1 : ∑ i ∈ largeIdx, D * ((B_of i).card : ℝ) ^ 2 ≤
            ∑ i ∈ largeIdx, ((G.induce (B_of i : Set V)).edgeFinset.card : ℝ) :=
          Finset.sum_le_sum hsub_lb
        have h2 : (∑ i ∈ largeIdx, ((G.induce (B_of i : Set V)).edgeFinset.card : ℝ)) ≤
            (G.edgeFinset.card : ℝ) := by exact_mod_cast hedge
        exact h1.trans h2
      exact hchain.trans hsum_edges
  · have hDneg : D < 0 := lt_of_not_ge hD
    have hLHS : (D / 4) * (Fintype.card V : ℝ) ^ 2 / ((α : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by positivity)
    exact hLHS.trans (Nat.cast_nonneg _)

/-- **Logarithmic Remark to Lemma 15** (`arXiv:2506.22269v1`, Section 3, L509):
Any edge lower bound `D * m * Real.logb b m` (`1 < b`, `1 ≤ n₀`, `0 ≤ D`) on traceable graphs
in a nonempty hereditary class `ℋ` lifts to `(D / 2) * n * Real.logb b (n / (2 * (α + 1)))`
on traceable graphs at distance `≤ α` from `ℋ` having `n ≥ 2 * n₀ * max α 1` vertices. -/
theorem transforming_to_distance_to_pi_log {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hℋ : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      ℋ K₁ → Nonempty (K₂ ↪g K₁) → ℋ K₂)
    (hPi : ∃ (W : Type u) (H : SimpleGraph W), ℋ H)
    {b : ℝ} (hb : 1 < b) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {D : ℝ} (hD : 0 ≤ D)
    (hpi : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      ℋ H → H.HasHamiltonianPath → n₀ ≤ Fintype.card W →
        D * (Fintype.card W : ℝ) * Real.logb b (Fintype.card W : ℝ) ≤ (H.edgeFinset.card : ℝ))
    {α : ℕ} {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdist : G.distanceToClass ℋ ≤ α) (hham : G.HasHamiltonianPath)
    (hn : 2 * n₀ * max α 1 ≤ Fintype.card V) :
    (D / 2) * (Fintype.card V : ℝ) *
        Real.logb b ((Fintype.card V : ℝ) / (2 * ((α : ℝ) + 1))) ≤
      (G.edgeFinset.card : ℝ) := by
  have h0 : ℋ (G.induce (∅ : Set V)) := isModulator_induce_empty_of_exists hℋ hPi G
  by_cases hα0 : α = 0
  · subst hα0
    have hG : ℋ G := by
      have hdist0 : G.distanceToClass ℋ = 0 := Nat.eq_zero_of_le_zero hdist
      exact (distanceToClass_eq_zero_iff
        (fun e h ↦ (iso_iff_of_embedding_closed hℋ e).mp h) h0).mp hdist0
    have hmax : max 0 1 = 1 := by decide
    rw [hmax, mul_one] at hn
    have hn_ge : n₀ ≤ Fintype.card V := by omega
    have hG_lb := hpi G hG hham hn_ge
    have hn2 : 2 ≤ Fintype.card V := by omega
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
    have hlog_le : Real.logb b ((Fintype.card V : ℝ) / (2 * ((0 : ℝ) + 1))) ≤
        Real.logb b (Fintype.card V : ℝ) := by
      refine Real.logb_le_logb_of_le hb (by positivity) ?_
      linarith
    have hlog_nonneg : 0 ≤ Real.logb b (Fintype.card V : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
      have := Real.logb_le_logb_of_le hb (by norm_num) h1
      simpa using this
    have hhalf : (D / 2) * (Fintype.card V : ℝ) *
        Real.logb b ((Fintype.card V : ℝ) / (2 * ((0 : ℝ) + 1))) ≤
        D * (Fintype.card V : ℝ) * Real.logb b (Fintype.card V : ℝ) := by
      have h1 : (D / 2) * (Fintype.card V : ℝ) *
          Real.logb b ((Fintype.card V : ℝ) / (2 * ((0 : ℝ) + 1))) ≤
          (D / 2) * (Fintype.card V : ℝ) * Real.logb b (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have h2 : (D / 2) * (Fintype.card V : ℝ) * Real.logb b (Fintype.card V : ℝ) ≤
          D * (Fintype.card V : ℝ) * Real.logb b (Fintype.card V : ℝ) := by
        have hpos : 0 ≤ D * (Fintype.card V : ℝ) * Real.logb b (Fintype.card V : ℝ) := by
          positivity
        linarith
      exact h1.trans h2
    simpa using hhalf.trans hG_lb
  · have hα1 : 1 ≤ α := by omega
    have hmax : max α 1 = α := Nat.max_eq_left hα1
    rw [hmax] at hn
    obtain ⟨S, hScard, hSmod⟩ := (distanceToClass_le_iff h0).mp hdist
    obtain ⟨ℓ, largeIdx, B_of, hne, hcard_le, hge_n₀, hham_i, hclass_i, hsum_R, hedge⟩ :=
      modulator_large_runs hℋ hn₀ hα1 hScard hSmod hham hn
    have hsub_lb : ∀ i ∈ largeIdx,
        D * ((B_of i).card : ℝ) * Real.logb b ((B_of i).card : ℝ) ≤
          ((G.induce (B_of i : Set V)).edgeFinset.card : ℝ) := by
      intro i hi
      have := hpi (G.induce (B_of i : Set V)) (hclass_i i hi) (hham_i i hi)
        (by simpa [Fintype.card_coe] using hge_n₀ i hi)
      simpa [Fintype.card_coe] using this
    let M : ℝ := ∑ i ∈ largeIdx, ((B_of i).card : ℝ)
    let L : ℝ := (largeIdx.card : ℝ)
    have hL_pos : 0 < L := by dsimp [L]; exact_mod_cast hne.card_pos
    have hL_le : L ≤ (α : ℝ) + 1 := by dsimp [L]; exact_mod_cast hcard_le
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have : 1 ≤ Fintype.card V := by nlinarith
      exact_mod_cast this
    have hM_avg : 1 ≤ M / L := by
      rw [le_div_iff₀ hL_pos, one_mul]
      have h1 : ∀ i ∈ largeIdx, (1 : ℝ) ≤ ((B_of i).card : ℝ) := fun i hi ↦ by
        exact_mod_cast hn₀.trans (hge_n₀ i hi)
      calc
        L = ∑ _i ∈ largeIdx, (1 : ℝ) := by simp [L]
        _ ≤ M := Finset.sum_le_sum h1
    have hlog_avg_nonneg : 0 ≤ Real.logb b (M / L) := by
      have := Real.logb_le_logb_of_le hb (by norm_num : (0 : ℝ) < 1) hM_avg
      simpa using this
    have hj := jensen_mul_logb hb largeIdx hne (fun i ↦ ((B_of i).card : ℝ))
      (fun _ _ ↦ by positivity)
    change L * ((M / L) * Real.logb b (M / L)) ≤
        ∑ i ∈ largeIdx, ((B_of i).card : ℝ) * Real.logb b ((B_of i).card : ℝ) at hj
    have hM_eq : L * ((M / L) * Real.logb b (M / L)) = M * Real.logb b (M / L) := by
      field_simp
    rw [hM_eq] at hj
    have harg_le : (Fintype.card V : ℝ) / (2 * ((α : ℝ) + 1)) ≤ M / L := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      have hM_ge : (Fintype.card V : ℝ) / 2 ≤ M := hsum_R
      calc
        (Fintype.card V : ℝ) * L ≤ (Fintype.card V : ℝ) * ((α : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hL_le hn_pos.le
        _ = ((Fintype.card V : ℝ) / 2) * (2 * ((α : ℝ) + 1)) := by ring
        _ ≤ M * (2 * ((α : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hM_ge (by positivity)
    have hlog_le : Real.logb b ((Fintype.card V : ℝ) / (2 * ((α : ℝ) + 1))) ≤
        Real.logb b (M / L) :=
      Real.logb_le_logb_of_le hb (by positivity) harg_le
    have hprod_le :
        ((Fintype.card V : ℝ) / 2) * Real.logb b ((Fintype.card V : ℝ) / (2 * ((α : ℝ) + 1))) ≤
          M * Real.logb b (M / L) := by
      by_cases hneg : Real.logb b ((Fintype.card V : ℝ) / (2 * ((α : ℝ) + 1))) ≤ 0
      · have hL0 : ((Fintype.card V : ℝ) / 2) *
            Real.logb b ((Fintype.card V : ℝ) / (2 * ((α : ℝ) + 1))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
        have hM0 : 0 ≤ M := by linarith
        exact hL0.trans (mul_nonneg hM0 hlog_avg_nonneg)
      · push Not at hneg
        exact mul_le_mul hsum_R hlog_le hneg.le (by linarith)
    have hchain :
        (D / 2) * (Fintype.card V : ℝ) *
            Real.logb b ((Fintype.card V : ℝ) / (2 * ((α : ℝ) + 1))) ≤
          ∑ i ∈ largeIdx, D * ((B_of i).card : ℝ) * Real.logb b ((B_of i).card : ℝ) := by
      calc
        (D / 2) * (Fintype.card V : ℝ) *
            Real.logb b ((Fintype.card V : ℝ) / (2 * ((α : ℝ) + 1)))
            = D * (((Fintype.card V : ℝ) / 2) *
                Real.logb b ((Fintype.card V : ℝ) / (2 * ((α : ℝ) + 1)))) := by ring
        _ ≤ D * (M * Real.logb b (M / L)) := mul_le_mul_of_nonneg_left hprod_le hD
        _ ≤ D * ∑ i ∈ largeIdx, ((B_of i).card : ℝ) * Real.logb b ((B_of i).card : ℝ) :=
          mul_le_mul_of_nonneg_left hj hD
        _ = ∑ i ∈ largeIdx, D * ((B_of i).card : ℝ) * Real.logb b ((B_of i).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_edges :
        ∑ i ∈ largeIdx, D * ((B_of i).card : ℝ) * Real.logb b ((B_of i).card : ℝ) ≤
          (G.edgeFinset.card : ℝ) := by
      have h1 :
          ∑ i ∈ largeIdx, D * ((B_of i).card : ℝ) * Real.logb b ((B_of i).card : ℝ) ≤
            ∑ i ∈ largeIdx, ((G.induce (B_of i : Set V)).edgeFinset.card : ℝ) :=
        Finset.sum_le_sum hsub_lb
      have h2 : (∑ i ∈ largeIdx, ((G.induce (B_of i : Set V)).edgeFinset.card : ℝ)) ≤
          (G.edgeFinset.card : ℝ) := by exact_mod_cast hedge
      exact h1.trans h2
    exact hchain.trans hsum_edges

end DistanceReduction

/-! ### 2. Cluster Vertex Deletion Number -/

section ClusterVertexDeletion

/-- **Corollary 16** (`cor:lower_bound_cvdn`, `arXiv:2506.22269v1`, Section 3):
Any traceable finite graph `G` on `n ≥ 4 * max G.clusterVertexDeletionNumber 1` vertices has at
least `n^2 / (16 * (G.clusterVertexDeletionNumber + 1))` edges. -/
theorem lower_bound_cvdn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hham : G.HasHamiltonianPath)
    (hn : 4 * max G.clusterVertexDeletionNumber 1 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) ^ 2 / (16 * ((G.clusterVertexDeletionNumber : ℝ) + 1)) ≤
      (G.edgeFinset.card : ℝ) := by
  have hpi : ∀ {W : Type _} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.IsClusterGraph → H.HasHamiltonianPath → 2 ≤ Fintype.card W →
        (1 / 4 : ℝ) * (Fintype.card W : ℝ) ^ 2 ≤ (H.edgeFinset.card : ℝ) := by
    intro W _ _ H _ hcl hH_ham hW
    rw [hcl.card_edgeFinset_of_hasHamiltonianPath hH_ham]
    have hchoose : ((Fintype.card W).choose 2 : ℝ) =
        (Fintype.card W : ℝ) * ((Fintype.card W : ℝ) - 1) / 2 := by
      have h := Nat.choose_two_right (Fintype.card W)
      have hev : 2 ∣ Fintype.card W * (Fintype.card W - 1) :=
        (Nat.even_mul_pred_self (Fintype.card W)).two_dvd
      have hcast : ((Fintype.card W).choose 2 : ℝ) =
          ((Fintype.card W * (Fintype.card W - 1) : ℕ) : ℝ) / 2 := by
        rw [h, Nat.cast_div hev (by norm_num)]
        norm_num
      rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card W)]
      norm_num
    rw [hchoose]
    have hWR : (2 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast hW
    nlinarith
  have hred := transforming_to_distance_to_pi (fun {_ _ _ _} ↦ isClusterGraph_of_embedding)
    ⟨ULift (Fin 1), ⊤, isClusterGraph_top⟩ (by decide : 1 ≤ 2)
    hpi (le_refl (G.distanceToClass IsClusterGraph)) hham
    (by simpa [clusterVertexDeletionNumber_def] using hn)
  rw [← clusterVertexDeletionNumber_def] at hred
  have hpos : (G.clusterVertexDeletionNumber : ℝ) + 1 ≠ 0 := by positivity
  linarith [show (1 / 4 : ℝ) / 4 * (Fintype.card V : ℝ) ^ 2 /
      ((G.clusterVertexDeletionNumber : ℝ) + 1) =
      (Fintype.card V : ℝ) ^ 2 / (16 * ((G.clusterVertexDeletionNumber : ℝ) + 1)) by
    field_simp; ring]

private abbrev cvdnUpperV (d k : ℕ) : Type := (Fin (d + 1) × Fin k) ⊕ Fin d

private def cvdnUpperGraph (d k : ℕ) : SimpleGraph (cvdnUpperV d k) where
  Adj a b := match a, b with
    | .inl x, .inl y => x.1 = y.1 ∧ x.2 ≠ y.2
    | .inr i, .inl y =>
      (y.1 = i.castSucc ∧ y.2.val = k - 1) ∨ (y.1 = i.succ ∧ y.2.val = 0)
    | .inl x, .inr i =>
      (x.1 = i.castSucc ∧ x.2.val = k - 1) ∨ (x.1 = i.succ ∧ x.2.val = 0)
    | .inr _, .inr _ => False
  symm.symm a b h := by
    cases a <;> cases b <;> simp only at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
  loopless.irrefl a h := by
    cases a <;> simp only at h
    · exact h.2 rfl

private instance instDecidableRelCvdnUpperGraph (d k : ℕ) :
    DecidableRel (cvdnUpperGraph d k).Adj := fun a b ↦ by
  cases a <;> cases b <;> dsimp [cvdnUpperGraph] <;> exact inferInstance

private lemma cvdnUpperGraph_isModulator {d k : ℕ} :
    (cvdnUpperGraph d k).IsModulator IsClusterGraph (Set.range Sum.inr) := by
  rw [isModulator_iff, isClusterGraph_iff]
  rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz hne
  rcases x with x | i
  · rcases y with y | j
    · rcases z with z | m
      · simp only [induce_adj, cvdnUpperGraph] at hxy hyz ⊢
        exact ⟨hxy.1.trans hyz.1, fun hxz ↦
          hne (Subtype.ext (congrArg Sum.inl (Prod.ext (hxy.1.trans hyz.1) hxz)))⟩
      · exact False.elim (hz ⟨m, rfl⟩)
    · exact False.elim (hy ⟨j, rfl⟩)
  · exact False.elim (hx ⟨i, rfl⟩)

private def cvdnPrefixWalk (d k : ℕ) : ∀ m : ℕ, m ≤ d + 1 → List (cvdnUpperV d k)
  | 0, _ => []
  | 1, _ => (List.finRange k).map fun j ↦ .inl (⟨0, by omega⟩, j)
  | m + 2, hm =>
    cvdnPrefixWalk d k (m + 1) (by omega) ++ [.inr ⟨m, by omega⟩] ++
      ((List.finRange k).map fun j ↦ .inl (⟨m + 1, hm⟩, j))

private lemma cvdnUpperGraph_hasHamiltonianPath (d k : ℕ) (hk : 2 ≤ k) :
    (cvdnUpperGraph d k).HasHamiltonianPath := by
  let block : Fin (d + 1) → List (cvdnUpperV d k) := fun i ↦
    (List.finRange k).map fun j ↦ .inl (i, j)
  let l := cvdnPrefixWalk d k (d + 1) (le_refl _)
  have hfin_ne : List.finRange k ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have hblock_ne : ∀ i : Fin (d + 1), block i ≠ [] := fun i ↦ by
    dsimp only [block]
    rw [ne_eq, List.map_eq_nil_iff]
    exact hfin_ne
  have hblock_nd : ∀ i : Fin (d + 1), (block i).Nodup := fun i ↦
    (List.nodup_finRange k).map fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
  have hblock_chain : ∀ i : Fin (d + 1), (block i).IsChain (cvdnUpperGraph d k).Adj := fun i ↦ by
    dsimp [block]
    rw [List.isChain_map, List.isChain_iff_getElem]
    intro idx hidx
    simp only [List.getElem_finRange]
    exact ⟨rfl, by simp [Fin.ext_iff]⟩
  have hfin_head : (List.finRange k).head? = some ⟨0, by omega⟩ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
    simp [List.getElem_finRange]
  have hfin_last : (List.finRange k).getLast? = some ⟨k - 1, by omega⟩ := by
    rw [List.getLast?_eq_some_getLast hfin_ne, List.getLast_eq_getElem]
    simp [List.getElem_finRange]
  have hwalk_spec : ∀ m (hm : m ≤ d + 1), 1 ≤ m →
      cvdnPrefixWalk d k m hm ≠ [] ∧
      (cvdnPrefixWalk d k m hm).Nodup ∧
      (cvdnPrefixWalk d k m hm).IsChain (cvdnUpperGraph d k).Adj ∧
      (cvdnPrefixWalk d k m hm).getLast? = some (.inl (⟨m - 1, by omega⟩, ⟨k - 1, by omega⟩)) ∧
      (∀ x : cvdnUpperV d k, x ∈ cvdnPrefixWalk d k m hm ↔
        (∃ i : Fin (d + 1), ∃ j : Fin k, i.val < m ∧ x = .inl (i, j)) ∨
        (∃ i : Fin d, i.val + 1 < m ∧ x = .inr i)) := by
    intro m hm hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      refine ⟨hblock_ne _, hblock_nd _, hblock_chain _, ?_, ?_⟩
      · dsimp only [cvdnPrefixWalk]
        rw [List.getLast?_map, hfin_last]
        rfl
      · intro x
        dsimp only [cvdnPrefixWalk]
        rw [List.mem_map]
        constructor
        · rintro ⟨j, _, rfl⟩
          exact Or.inl ⟨⟨0, by omega⟩, j, show (0 : ℕ) < 1 from Nat.zero_lt_one, rfl⟩
        · rintro (⟨i, j, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · have hi0 : i = 0 := Fin.ext (by dsimp; omega)
            subst hi0
            exact ⟨j, List.mem_finRange j, rfl⟩
          · omega
    | succ m hm_ge ih =>
      have hm_le : m ≤ d + 1 := by omega
      obtain ⟨ih_ne, ih_nd, ih_ch, ih_last, ih_mem⟩ := ih hm_le
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      let mid : cvdnUpperV d k := .inr ⟨m', by omega⟩
      let cur := block ⟨m' + 1, hm⟩
      have hcur_ne := hblock_ne ⟨m' + 1, hm⟩
      have hcur_nd := hblock_nd ⟨m' + 1, hm⟩
      have hcur_ch := hblock_chain ⟨m' + 1, hm⟩
      have hcur_head : cur.head? = some (.inl (⟨m' + 1, hm⟩, ⟨0, by omega⟩)) := by
        dsimp only [cur, block]
        rw [List.head?_map, hfin_head]
        rfl
      have hcur_last : cur.getLast? = some (.inl (⟨m' + 1, hm⟩, ⟨k - 1, by omega⟩)) := by
        dsimp only [cur, block]
        rw [List.getLast?_map, hfin_last]
        rfl
      have hnot_mid : mid ∉ cvdnPrefixWalk d k (m' + 1) hm_le := by
        intro hmem
        rcases (ih_mem mid).mp hmem with ⟨i, j, _, heq⟩ | ⟨i, hi, heq⟩
        · simp [mid] at heq
        · have hval : m' = i.val := congrArg Fin.val (Sum.inr.inj heq)
          omega
      have hdisj_cur : ∀ a ∈ cvdnPrefixWalk d k (m' + 1) hm_le ++ [mid], a ∉ cur := by
        intro a ha hac
        simp only [cur, block, List.mem_map, List.mem_finRange, true_and] at hac
        obtain ⟨j, rfl⟩ := hac
        rcases List.mem_append.mp ha with ha1 | ha2
        · rcases (ih_mem _).mp ha1 with ⟨i, j', hi, heq⟩ | ⟨i, _, heq⟩
          · have hval : m' + 1 = i.val := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj heq)).1
            omega
          · simp at heq
        · simp [mid] at ha2
      have hnd_all : (cvdnPrefixWalk d k (m' + 1) hm_le ++ [mid] ++ cur).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_append.mpr ⟨ih_nd, List.nodup_singleton _, fun a ha b hb hab ↦ by
          rw [List.mem_singleton] at hb; subst hb; subst hab; exact hnot_mid ha⟩,
          hcur_nd, fun a ha b hb hab ↦ hdisj_cur a ha (hab ▸ hb)⟩
      have hadj1 : ∀ x ∈ (cvdnPrefixWalk d k (m' + 1) hm_le).getLast?,
          ∀ y ∈ ([mid] : List _).head?, (cvdnUpperGraph d k).Adj x y := by
        intro x hx y hy
        rw [ih_last, Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        rw [← hx, ← hy]
        refine Or.inl ⟨Fin.ext rfl, rfl⟩
      have hch_mid_cur : (mid :: cur).IsChain (cvdnUpperGraph d k).Adj := by
        refine List.isChain_cons.mpr ⟨fun y hy ↦ ?_, hcur_ch⟩
        rw [hcur_head, Option.mem_some_iff] at hy
        rw [← hy]
        exact Or.inr ⟨Fin.ext (by simp), rfl⟩
      have hch_all :
          (cvdnPrefixWalk d k (m' + 1) hm_le ++ [mid] ++ cur).IsChain (cvdnUpperGraph d k).Adj := by
        rw [List.append_assoc]
        refine List.isChain_append.mpr ⟨ih_ch, hch_mid_cur, ?_⟩
        intro x hx y hy
        simp only [List.cons_append, List.head?_cons, Option.mem_some_iff] at hy
        exact hadj1 x hx y (by simp [hy])
      have hlast_all : (cvdnPrefixWalk d k (m' + 1) hm_le ++ [mid] ++ cur).getLast? =
          some (.inl (⟨m' + 1, hm⟩, ⟨k - 1, by omega⟩)) := by
        rw [List.getLast?_append_of_ne_nil _ hcur_ne]
        exact hcur_last
      have hmem_all :
          ∀ x : cvdnUpperV d k, x ∈ cvdnPrefixWalk d k (m' + 1) hm_le ++ [mid] ++ cur ↔
            (∃ i : Fin (d + 1), ∃ j : Fin k, i.val < m' + 2 ∧ x = .inl (i, j)) ∨
            (∃ i : Fin d, i.val + 1 < m' + 2 ∧ x = .inr i) := by
        intro x
        constructor
        · intro hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · rcases List.mem_append.mp hx1 with hx1a | hx1b
            · rcases (ih_mem _).mp hx1a with ⟨i, j, hi, rfl⟩ | ⟨i, hi, rfl⟩
              · exact Or.inl ⟨i, j, by omega, rfl⟩
              · exact Or.inr ⟨i, by omega, rfl⟩
            · rw [List.mem_singleton] at hx1b
              subst hx1b
              exact Or.inr ⟨⟨m', by omega⟩, by dsimp; omega, rfl⟩
          · simp only [cur, block, List.mem_map, List.mem_finRange, true_and] at hx2
            obtain ⟨j, rfl⟩ := hx2
            exact Or.inl ⟨⟨m' + 1, hm⟩, j, by dsimp; omega, rfl⟩
        · rintro (⟨i, j, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · by_cases him : i.val < m' + 1
            · exact List.mem_append_left _ (List.mem_append_left _
                ((ih_mem _).mpr (Or.inl ⟨i, j, him, rfl⟩)))
            · have hieq : i = ⟨m' + 1, hm⟩ := Fin.ext (by dsimp; omega)
              subst hieq
              exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
          · by_cases him : i.val + 1 < m' + 1
            · exact List.mem_append_left _ (List.mem_append_left _
                ((ih_mem _).mpr (Or.inr ⟨i, him, rfl⟩)))
            · have hieq : i = ⟨m', by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hieq]
              exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      refine ⟨?_, hnd_all, hch_all, hlast_all, hmem_all⟩
      change cvdnPrefixWalk d k (m' + 1) hm_le ++ [mid] ++ cur ≠ []
      intro h
      exact hcur_ne (List.append_eq_nil_iff.mp h).2
  obtain ⟨hl_ne, hl_nd, hl_ch, _, hl_mem⟩ := hwalk_spec (d + 1) (le_refl _) (by omega)
  let p := Walk.ofSupport l hl_ne hl_ch
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact hl_nd
  refine ⟨l.head hl_ne, l.getLast hl_ne, p, hp_path.isHamiltonian_of_mem fun x ↦ ?_⟩
  rw [Walk.support_ofSupport, hl_mem]
  cases x with
  | inl ij => exact Or.inl ⟨ij.1, ij.2, ij.1.isLt, rfl⟩
  | inr i => exact Or.inr ⟨i, Nat.succ_lt_succ i.isLt, rfl⟩

private lemma cvdnUpperGraph_card_edgeFinset_le (d k : ℕ) (hk : 2 ≤ k) :
    (cvdnUpperGraph d k).edgeFinset.card ≤ (d + 1) * k.choose 2 + 2 * d := by
  let G := cvdnUpperGraph d k
  let cliquePart : Fin (d + 1) → Finset (Sym2 (cvdnUpperV d k)) := fun i ↦
    ((⊤ : SimpleGraph (Fin k)).edgeFinset).map
      ⟨Sym2.map (fun j ↦ .inl (i, j)),
        Sym2.map.injective fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩
  let leftBridges : Finset (Sym2 (cvdnUpperV d k)) :=
    (Finset.univ : Finset (Fin d)).image fun i ↦
      s(.inr i, .inl (i.castSucc, ⟨k - 1, by omega⟩))
  let rightBridges : Finset (Sym2 (cvdnUpperV d k)) :=
    (Finset.univ : Finset (Fin d)).image fun i ↦
      s(.inr i, .inl (i.succ, ⟨0, by omega⟩))
  have hsub : G.edgeFinset ⊆ (Finset.univ.biUnion cliquePart) ∪ leftBridges ∪ rightBridges := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := (G.mem_edgeSet).mp ((mem_edgeFinset).mp he)
      rcases a with a | i
      · rcases b with b | j <;> dsimp [G, cvdnUpperGraph] at hadj
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_univ a.1, ?_⟩))
          refine Finset.mem_map.mpr ⟨s(a.2, b.2),
            by rw [mem_edgeFinset, mem_edgeSet]; exact hadj.2, ?_⟩
          dsimp only [Function.Embedding.coeFn_mk]
          rw [Sym2.map_mk]
          exact congrArg₂ (fun x y ↦ s(Sum.inl x, Sum.inl y))
            (Prod.ext rfl rfl) (Prod.ext hadj.1 rfl)
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩))
            rw [Sym2.eq_swap]
            refine congrArg (fun x ↦ s(Sum.inl x, Sum.inr j)) ?_
            exact Prod.ext h1.symm (Fin.ext h2.symm)
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
            rw [Sym2.eq_swap]
            refine congrArg (fun x ↦ s(Sum.inl x, Sum.inr j)) ?_
            exact Prod.ext h1.symm (Fin.ext h2.symm)
      · rcases b with b | j
        · dsimp [G, cvdnUpperGraph] at hadj
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩))
            refine congrArg (fun x ↦ s(Sum.inr i, Sum.inl x)) ?_
            exact Prod.ext h1.symm (Fin.ext h2.symm)
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩)
            refine congrArg (fun x ↦ s(Sum.inr i, Sum.inl x)) ?_
            exact Prod.ext h1.symm (Fin.ext h2.symm)
        · exact False.elim hadj
  have hc_clique : ∀ i : Fin (d + 1), (cliquePart i).card = k.choose 2 := fun i ↦ by
    dsimp only [cliquePart]
    rw [Finset.card_map, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hc_union : (Finset.univ.biUnion cliquePart).card ≤ (d + 1) * k.choose 2 := by
    calc
      (Finset.univ.biUnion cliquePart).card ≤ ∑ i : Fin (d + 1), (cliquePart i).card :=
        Finset.card_biUnion_le
      _ = ∑ _i : Fin (d + 1), k.choose 2 := Finset.sum_congr rfl fun i _ ↦ hc_clique i
      _ = (d + 1) * k.choose 2 := by simp
  have hc_left : leftBridges.card ≤ d := (Finset.card_image_le).trans (by simp)
  have hc_right : rightBridges.card ≤ d := (Finset.card_image_le).trans (by simp)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega)))

/-- **Theorem 17** (`thm:upper_bound_cvdn`, `arXiv:2506.22269v1`, Section 3):
For every `d : ℕ` and infinitely many `n`, there exists a traceable graph `G` on `n` vertices
with `G.clusterVertexDeletionNumber ≤ d` and at most `3 * n^2 / (d + 1)` edges. -/
theorem upper_bound_cvdn (d : ℕ) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ G.HasHamiltonianPath ∧ G.clusterVertexDeletionNumber ≤ d ∧
        (G.edgeFinset.card : ℝ) ≤ 3 * (n : ℝ) ^ 2 / ((d : ℝ) + 1) := by
  let k := max 2 N
  have hk2 : 2 ≤ k := le_max_left 2 N
  have hkN : N ≤ k := le_max_right 2 N
  let n := (d + 1) * k + d
  let G₀ := cvdnUpperGraph d k
  let eEquiv : cvdnUpperV d k ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin])
  let G : SimpleGraph (Fin n) := G₀.comap eEquiv.symm
  let instDec : DecidableRel G.Adj := fun a b ↦
    decidable_of_iff (G₀.Adj (eEquiv.symm a) (eEquiv.symm b)) (by simp [G])
  let eIso : G₀ ≃g G :=
    { toFun := eEquiv
      invFun := eEquiv.symm
      left_inv := eEquiv.symm_apply_apply
      right_inv := eEquiv.apply_symm_apply
      map_rel_iff' := by simp [G] }
  have hnN : N ≤ n := hkN.trans (by dsimp [n]; nlinarith)
  have hham : G.HasHamiltonianPath :=
    eIso.hasHamiltonianPath_iff.mp (cvdnUpperGraph_hasHamiltonianPath d k hk2)
  have hcvdn : G.clusterVertexDeletionNumber ≤ d := by
    rw [← eIso.clusterVertexDeletionNumber_eq, clusterVertexDeletionNumber_def]
    let S : Finset (cvdnUpperV d k) := Finset.univ.image Sum.inr
    have hS : G₀.IsModulator IsClusterGraph (S : Set (cvdnUpperV d k)) := by
      have hEq : (S : Set (cvdnUpperV d k)) = Set.range Sum.inr := by
        ext x; simp [S]
      rw [hEq]
      exact cvdnUpperGraph_isModulator
    have hScard : S.card ≤ d := (Finset.card_image_le).trans (by simp)
    exact hS.distanceToClass_le.trans hScard
  have hedge_eq : G.edgeFinset.card = G₀.edgeFinset.card := by
    let fSym : Sym2 (cvdnUpperV d k) ≃ Sym2 (Fin n) :=
      { toFun := Sym2.map eEquiv
        invFun := Sym2.map eEquiv.symm
        left_inv := fun s ↦ by induction s using Sym2.ind with | _ x y => simp
        right_inv := fun s ↦ by induction s using Sym2.ind with | _ x y => simp }
    refine Finset.card_bij (fun s _ ↦ fSym.symm s) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ fSym.symm.injective h)
      (fun s hs ↦ ⟨fSym s, ?_, fSym.symm_apply_apply s⟩)
    · induction s using Sym2.ind with
      | _ x y => rw [mem_edgeFinset] at hs ⊢; simpa [fSym, G] using hs
    · induction s using Sym2.ind with
      | _ x y => rw [mem_edgeFinset] at hs ⊢; simpa [fSym, G] using hs
  have hedge_nat : G.edgeFinset.card ≤ (d + 1) * k.choose 2 + 2 * d := by
    rw [hedge_eq]
    exact cvdnUpperGraph_card_edgeFinset_le d k hk2
  have hchoose : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have h := Nat.choose_two_right k
    have hev : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    have hcast : (k.choose 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
      rw [h, Nat.cast_div hev (by norm_num)]
      norm_num
    rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  have hedge_R : (G.edgeFinset.card : ℝ) ≤ 3 * (n : ℝ) ^ 2 / ((d : ℝ) + 1) := by
    have hcast : (G.edgeFinset.card : ℝ) ≤ ((d : ℝ) + 1) * (k.choose 2 : ℝ) + 2 * (d : ℝ) := by
      exact_mod_cast hedge_nat
    rw [hchoose] at hcast
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hn_eq : (n : ℝ) = ((d : ℝ) + 1) * (k : ℝ) + (d : ℝ) := by exact_mod_cast rfl
    have hbound : ((d : ℝ) + 1) * ((k : ℝ) * ((k : ℝ) - 1) / 2) + 2 * (d : ℝ) ≤
        3 * (n : ℝ) ^ 2 / ((d : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have hdn : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by dsimp [n]; omega : d ≤ n)
      have hdk_le : ((d : ℝ) + 1) * (k : ℝ) ≤ (n : ℝ) := by
        rw [hn_eq]; linarith
      have hd1_le : 2 * ((d : ℝ) + 1) ≤ (n : ℝ) := by
        have : 2 * ((d : ℝ) + 1) ≤ ((d : ℝ) + 1) * (k : ℝ) := by nlinarith
        linarith
      have hq1 : ((d : ℝ) + 1) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2) ≤ (n : ℝ) ^ 2 := by
        have hkk : (k : ℝ) * ((k : ℝ) - 1) / 2 ≤ (k : ℝ) ^ 2 := by nlinarith
        have hsq : ((d : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 = (((d : ℝ) + 1) * (k : ℝ)) ^ 2 := by ring
        have hle1 : ((d : ℝ) + 1) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2) ≤
            ((d : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hkk (by positivity)
        have hle2 : (((d : ℝ) + 1) * (k : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
        linarith
      have hq2 : 2 * (d : ℝ) * ((d : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hn2_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      rw [show (((d : ℝ) + 1) * ((k : ℝ) * ((k : ℝ) - 1) / 2) + 2 * (d : ℝ)) * ((d : ℝ) + 1) =
          ((d : ℝ) + 1) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2) + 2 * (d : ℝ) * ((d : ℝ) + 1) by
        ring]
      linarith
    exact hcast.trans hbound
  exact ⟨n, G, instDec, hnN, hham, hcvdn, hedge_R⟩

end ClusterVertexDeletion

/-! ### 3. Distance to Cograph -/

section DistanceToCograph

/-- **Corollary 18** (`cor:lower_bound_dtcog`, `arXiv:2506.22269v1`, Section 3; with the omitted
traceability hypothesis restored):
Every traceable finite graph `G` on `n ≥ 4 * max (G.distanceToClass IsCograph) 1` vertices has at
least `(1 / 8) * n * Real.logb 2 (n / (2 * (G.distanceToClass IsCograph + 1)))` edges. -/
theorem lower_bound_dtcog {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hham : G.HasHamiltonianPath)
    (hn : 4 * max (G.distanceToClass IsCograph) 1 ≤ Fintype.card V) :
    (1 / 8 : ℝ) * (Fintype.card V : ℝ) *
        Real.logb 2 ((Fintype.card V : ℝ) / (2 * ((G.distanceToClass IsCograph : ℝ) + 1))) ≤
      (G.edgeFinset.card : ℝ) := by
  have hpi : ∀ {W : Type _} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.IsCograph → H.HasHamiltonianPath → 2 ≤ Fintype.card W →
        (1 / 4 : ℝ) * (Fintype.card W : ℝ) * Real.logb 2 (Fintype.card W : ℝ) ≤
          (H.edgeFinset.card : ℝ) := by
    intro W _ _ H _ hcog hH_ham _
    exact lower_bound_cograph hH_ham hcog
  have hred := transforming_to_distance_to_pi_log (fun {_ _ _ _} ↦ isCograph_of_embedding)
    ⟨ULift (Fin 1), ⊤, isCograph_top⟩ (by norm_num : (1 : ℝ) < 2) (by decide : 1 ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hpi (le_refl (G.distanceToClass IsCograph)) hham hn
  linarith [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num]

/-- Counterexample showing that `cor:lower_bound_dtcog` (`main.tex:525-528`) fails if the
traceability hypothesis is omitted: the edgeless cograph `⊥` on `Fin 8` has distance `0` to
cographs, satisfies `8 ≥ 4 * max 0 1`, yet has `0 < 2 = (1 / 8) * 8 * log₂ (8 / 2)` edges. -/
theorem not_lower_bound_dtcog_without_traceable :
    let G : SimpleGraph (Fin 8) := ⊥
    4 * max (G.distanceToClass IsCograph) 1 ≤ Fintype.card (Fin 8) ∧
    ¬ ((1 / 8 : ℝ) * (Fintype.card (Fin 8) : ℝ) *
        Real.logb 2 ((Fintype.card (Fin 8) : ℝ) / (2 * ((G.distanceToClass IsCograph : ℝ) + 1))) ≤
      (G.edgeFinset.card : ℝ)) := by
  intro G
  have hdist : G.distanceToClass IsCograph = 0 :=
    distanceToClass_eq_zero_of_closed (fun e h ↦ (Iso.isCograph_iff e).mp h)
      isCograph_bot
  have hedge : G.edgeFinset.card = 0 := by simp [G]
  refine ⟨by simp [hdist], ?_⟩
  rw [hdist, hedge]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_zero, zero_add, mul_one]
  have hlog : Real.logb 2 (8 / 2) = 2 := by
    rw [show (8 : ℝ) / 2 = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb, Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
    norm_num
  rw [hlog]
  norm_num

private def dtcogUpperGraph (d k : ℕ) (H : SimpleGraph (Fin k))
    (uStart uEnd : Fin k) : SimpleGraph (cvdnUpperV d k) where
  Adj a b := match a, b with
    | .inl x, .inl y => x.1 = y.1 ∧ H.Adj x.2 y.2
    | .inr i, .inl y =>
      (y.1 = i.castSucc ∧ y.2 = uEnd) ∨ (y.1 = i.succ ∧ y.2 = uStart)
    | .inl x, .inr i =>
      (x.1 = i.castSucc ∧ x.2 = uEnd) ∨ (x.1 = i.succ ∧ x.2 = uStart)
    | .inr _, .inr _ => False
  symm.symm a b h := by
    cases a <;> cases b <;> simp only at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
  loopless.irrefl a h := by
    cases a <;> simp only at h
    · exact H.loopless.irrefl _ h.2

private instance instDecidableRelDtcogUpperGraph (d k : ℕ) (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] (uStart uEnd : Fin k) :
    DecidableRel (dtcogUpperGraph d k H uStart uEnd).Adj := fun a b ↦ by
  cases a <;> cases b <;> dsimp [dtcogUpperGraph] <;> exact inferInstance

private lemma dtcogUpperGraph_isModulator {d k : ℕ} {H : SimpleGraph (Fin k)}
    (hH : H.IsCograph) (uStart uEnd : Fin k) :
    (dtcogUpperGraph d k H uStart uEnd).IsModulator IsCograph (Set.range Sum.inr) := by
  rw [isModulator_iff, isCograph_iff_forall_four]
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩ ⟨hab, hbc, hce, hnac, hnae, hnbe⟩
  rcases a with a | i
  · rcases b with b | i
    · rcases c with c | i
      · rcases e with e | i
        · simp only [induce_adj, dtcogUpperGraph] at hab hbc hce hnac hnae hnbe
          have h1 : a.1 = b.1 := hab.1
          have h2 : b.1 = c.1 := hbc.1
          have h3 : c.1 = e.1 := hce.1
          exact (isCograph_iff_forall_four.mp hH) a.2 b.2 c.2 e.2
            ⟨hab.2, hbc.2, hce.2,
              fun hac ↦ hnac ⟨h1.trans h2, hac⟩,
              fun hae ↦ hnae ⟨h1.trans (h2.trans h3), hae⟩,
              fun hbe ↦ hnbe ⟨h2.trans h3, hbe⟩⟩
        · exact False.elim (he ⟨i, rfl⟩)
      · exact False.elim (hc ⟨i, rfl⟩)
    · exact False.elim (hb ⟨i, rfl⟩)
  · exact False.elim (ha ⟨i, rfl⟩)

private def dtcogPrefixWalk (d k : ℕ) (sup : List (Fin k)) :
    ∀ m : ℕ, m ≤ d + 1 → List (cvdnUpperV d k)
  | 0, _ => []
  | 1, _ => sup.map fun j ↦ .inl (⟨0, by omega⟩, j)
  | m + 2, hm =>
    dtcogPrefixWalk d k sup (m + 1) (by omega) ++ [.inr ⟨m, by omega⟩] ++
      (sup.map fun j ↦ .inl (⟨m + 1, hm⟩, j))

private lemma dtcogUpperGraph_hasHamiltonianPath (d k : ℕ) {H : SimpleGraph (Fin k)}
    {uStart uEnd : Fin k} {pH : H.Walk uStart uEnd} (hpH : pH.IsHamiltonian) :
    (dtcogUpperGraph d k H uStart uEnd).HasHamiltonianPath := by
  let block : Fin (d + 1) → List (cvdnUpperV d k) := fun i ↦
    pH.support.map fun j ↦ .inl (i, j)
  let l := dtcogPrefixWalk d k pH.support (d + 1) (le_refl _)
  have hp_ne : pH.support ≠ [] := Walk.support_ne_nil pH
  have hp_nd : pH.support.Nodup := hpH.isPath.support_nodup
  have hblock_ne : ∀ i : Fin (d + 1), block i ≠ [] := fun i ↦ by
    dsimp only [block]
    rw [ne_eq, List.map_eq_nil_iff]
    exact hp_ne
  have hblock_nd : ∀ i : Fin (d + 1), (block i).Nodup := fun i ↦
    hp_nd.map fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
  have hblock_chain : ∀ i : Fin (d + 1),
      (block i).IsChain (dtcogUpperGraph d k H uStart uEnd).Adj := fun i ↦ by
    dsimp [block]
    rw [List.isChain_map]
    exact pH.isChain_adj_support.imp fun _ _ h ↦ ⟨rfl, h⟩
  have hp_head : pH.support.head? = some uStart := by
    rw [List.head?_eq_some_head hp_ne, Walk.head_support]
  have hp_last : pH.support.getLast? = some uEnd := by
    rw [List.getLast?_eq_some_getLast hp_ne, Walk.getLast_support]
  have hwalk_spec : ∀ m (hm : m ≤ d + 1), 1 ≤ m →
      dtcogPrefixWalk d k pH.support m hm ≠ [] ∧
      (dtcogPrefixWalk d k pH.support m hm).Nodup ∧
      (dtcogPrefixWalk d k pH.support m hm).IsChain (dtcogUpperGraph d k H uStart uEnd).Adj ∧
      (dtcogPrefixWalk d k pH.support m hm).getLast? = some (.inl (⟨m - 1, by omega⟩, uEnd)) ∧
      (∀ x : cvdnUpperV d k, x ∈ dtcogPrefixWalk d k pH.support m hm ↔
        (∃ i : Fin (d + 1), ∃ j : Fin k, i.val < m ∧ x = .inl (i, j)) ∨
        (∃ i : Fin d, i.val + 1 < m ∧ x = .inr i)) := by
    intro m hm hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      refine ⟨hblock_ne _, hblock_nd _, hblock_chain _, ?_, ?_⟩
      · dsimp only [dtcogPrefixWalk]
        rw [List.getLast?_map, hp_last]
        rfl
      · intro x
        dsimp only [dtcogPrefixWalk]
        rw [List.mem_map]
        constructor
        · rintro ⟨j, _, rfl⟩
          exact Or.inl ⟨⟨0, by omega⟩, j, show (0 : ℕ) < 1 from Nat.zero_lt_one, rfl⟩
        · rintro (⟨i, j, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · have hi0 : i = 0 := Fin.ext (by dsimp; omega)
            subst hi0
            exact ⟨j, hpH.mem_support j, rfl⟩
          · omega
    | succ m hm_ge ih =>
      have hm_le : m ≤ d + 1 := by omega
      obtain ⟨ih_ne, ih_nd, ih_ch, ih_last, ih_mem⟩ := ih hm_le
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      let mid : cvdnUpperV d k := .inr ⟨m', by omega⟩
      let cur := block ⟨m' + 1, hm⟩
      have hcur_ne := hblock_ne ⟨m' + 1, hm⟩
      have hcur_nd := hblock_nd ⟨m' + 1, hm⟩
      have hcur_ch := hblock_chain ⟨m' + 1, hm⟩
      have hcur_head : cur.head? = some (.inl (⟨m' + 1, hm⟩, uStart)) := by
        dsimp only [cur, block]
        rw [List.head?_map, hp_head]
        rfl
      have hcur_last : cur.getLast? = some (.inl (⟨m' + 1, hm⟩, uEnd)) := by
        dsimp only [cur, block]
        rw [List.getLast?_map, hp_last]
        rfl
      have hnot_mid : mid ∉ dtcogPrefixWalk d k pH.support (m' + 1) hm_le := by
        intro hmem
        rcases (ih_mem mid).mp hmem with ⟨i, j, _, heq⟩ | ⟨i, hi, heq⟩
        · simp [mid] at heq
        · have hval : m' = i.val := congrArg Fin.val (Sum.inr.inj heq)
          omega
      have hdisj_cur :
          ∀ a ∈ dtcogPrefixWalk d k pH.support (m' + 1) hm_le ++ [mid], a ∉ cur := by
        intro a ha hac
        simp only [cur, block, List.mem_map] at hac
        obtain ⟨j, _, rfl⟩ := hac
        rcases List.mem_append.mp ha with ha1 | ha2
        · rcases (ih_mem _).mp ha1 with ⟨i, j', hi, heq⟩ | ⟨i, _, heq⟩
          · have hval : m' + 1 = i.val := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj heq)).1
            omega
          · simp at heq
        · simp [mid] at ha2
      have hnd_all : (dtcogPrefixWalk d k pH.support (m' + 1) hm_le ++ [mid] ++ cur).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_append.mpr ⟨ih_nd, List.nodup_singleton _, fun a ha b hb hab ↦ by
          rw [List.mem_singleton] at hb; subst hb; subst hab; exact hnot_mid ha⟩,
          hcur_nd, fun a ha b hb hab ↦ hdisj_cur a ha (hab ▸ hb)⟩
      have hadj1 : ∀ x ∈ (dtcogPrefixWalk d k pH.support (m' + 1) hm_le).getLast?,
          ∀ y ∈ ([mid] : List _).head?, (dtcogUpperGraph d k H uStart uEnd).Adj x y := by
        intro x hx y hy
        rw [ih_last, Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        rw [← hx, ← hy]
        exact Or.inl ⟨Fin.ext rfl, rfl⟩
      have hch_mid_cur : (mid :: cur).IsChain (dtcogUpperGraph d k H uStart uEnd).Adj := by
        refine List.isChain_cons.mpr ⟨fun y hy ↦ ?_, hcur_ch⟩
        rw [hcur_head, Option.mem_some_iff] at hy
        rw [← hy]
        exact Or.inr ⟨Fin.ext (by simp), rfl⟩
      have hch_all :
          (dtcogPrefixWalk d k pH.support (m' + 1) hm_le ++ [mid] ++ cur).IsChain
            (dtcogUpperGraph d k H uStart uEnd).Adj := by
        rw [List.append_assoc]
        refine List.isChain_append.mpr ⟨ih_ch, hch_mid_cur, ?_⟩
        intro x hx y hy
        simp only [List.cons_append, List.head?_cons, Option.mem_some_iff] at hy
        exact hadj1 x hx y (by simp [hy])
      have hlast_all :
          (dtcogPrefixWalk d k pH.support (m' + 1) hm_le ++ [mid] ++ cur).getLast? =
            some (.inl (⟨m' + 1, hm⟩, uEnd)) := by
        rw [List.getLast?_append_of_ne_nil _ hcur_ne]
        exact hcur_last
      have hmem_all :
          ∀ x : cvdnUpperV d k,
            x ∈ dtcogPrefixWalk d k pH.support (m' + 1) hm_le ++ [mid] ++ cur ↔
              (∃ i : Fin (d + 1), ∃ j : Fin k, i.val < m' + 2 ∧ x = .inl (i, j)) ∨
              (∃ i : Fin d, i.val + 1 < m' + 2 ∧ x = .inr i) := by
        intro x
        constructor
        · intro hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · rcases List.mem_append.mp hx1 with hx1a | hx1b
            · rcases (ih_mem _).mp hx1a with ⟨i, j, hi, rfl⟩ | ⟨i, hi, rfl⟩
              · exact Or.inl ⟨i, j, by omega, rfl⟩
              · exact Or.inr ⟨i, by omega, rfl⟩
            · rw [List.mem_singleton] at hx1b
              subst hx1b
              exact Or.inr ⟨⟨m', by omega⟩, by dsimp; omega, rfl⟩
          · simp only [cur, block, List.mem_map] at hx2
            obtain ⟨j, _, rfl⟩ := hx2
            exact Or.inl ⟨⟨m' + 1, hm⟩, j, by dsimp; omega, rfl⟩
        · rintro (⟨i, j, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · by_cases him : i.val < m' + 1
            · exact List.mem_append_left _ (List.mem_append_left _
                ((ih_mem _).mpr (Or.inl ⟨i, j, him, rfl⟩)))
            · have hieq : i = ⟨m' + 1, hm⟩ := Fin.ext (by dsimp; omega)
              subst hieq
              exact List.mem_append_right _ (List.mem_map.mpr ⟨j, hpH.mem_support j, rfl⟩)
          · by_cases him : i.val + 1 < m' + 1
            · exact List.mem_append_left _ (List.mem_append_left _
                ((ih_mem _).mpr (Or.inr ⟨i, him, rfl⟩)))
            · have hieq : i = ⟨m', by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hieq]
              exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      refine ⟨?_, hnd_all, hch_all, hlast_all, hmem_all⟩
      change dtcogPrefixWalk d k pH.support (m' + 1) hm_le ++ [mid] ++ cur ≠ []
      intro h
      exact hcur_ne (List.append_eq_nil_iff.mp h).2
  obtain ⟨hl_ne, hl_nd, hl_ch, _, hl_mem⟩ := hwalk_spec (d + 1) (le_refl _) (by omega)
  let p := Walk.ofSupport l hl_ne hl_ch
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact hl_nd
  refine ⟨l.head hl_ne, l.getLast hl_ne, p, hp_path.isHamiltonian_of_mem fun x ↦ ?_⟩
  rw [Walk.support_ofSupport, hl_mem]
  cases x with
  | inl ij => exact Or.inl ⟨ij.1, ij.2, ij.1.isLt, rfl⟩
  | inr i => exact Or.inr ⟨i, Nat.succ_lt_succ i.isLt, rfl⟩

private lemma dtcogUpperGraph_card_edgeFinset_le (d k : ℕ) (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] (uStart uEnd : Fin k) :
    (dtcogUpperGraph d k H uStart uEnd).edgeFinset.card ≤ (d + 1) * H.edgeFinset.card + 2 * d := by
  let G := dtcogUpperGraph d k H uStart uEnd
  let copyPart : Fin (d + 1) → Finset (Sym2 (cvdnUpperV d k)) := fun i ↦
    H.edgeFinset.map
      ⟨Sym2.map (fun j ↦ .inl (i, j)),
        Sym2.map.injective fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩
  let leftBridges : Finset (Sym2 (cvdnUpperV d k)) :=
    (Finset.univ : Finset (Fin d)).image fun i ↦ s(.inr i, .inl (i.castSucc, uEnd))
  let rightBridges : Finset (Sym2 (cvdnUpperV d k)) :=
    (Finset.univ : Finset (Fin d)).image fun i ↦ s(.inr i, .inl (i.succ, uStart))
  have hsub : G.edgeFinset ⊆ (Finset.univ.biUnion copyPart) ∪ leftBridges ∪ rightBridges := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := (G.mem_edgeSet).mp ((mem_edgeFinset).mp he)
      rcases a with a | i
      · rcases b with b | j <;> dsimp [G, dtcogUpperGraph] at hadj
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_univ a.1, ?_⟩))
          refine Finset.mem_map.mpr ⟨s(a.2, b.2),
            by rw [mem_edgeFinset, mem_edgeSet]; exact hadj.2, ?_⟩
          dsimp only [Function.Embedding.coeFn_mk]
          rw [Sym2.map_mk]
          exact congrArg₂ (fun x y ↦ s(Sum.inl x, Sum.inl y))
            (Prod.ext rfl rfl) (Prod.ext hadj.1 rfl)
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩))
            rw [Sym2.eq_swap]
            refine congrArg (fun x ↦ s(Sum.inl x, Sum.inr j)) ?_
            exact Prod.ext h1.symm h2.symm
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
            rw [Sym2.eq_swap]
            refine congrArg (fun x ↦ s(Sum.inl x, Sum.inr j)) ?_
            exact Prod.ext h1.symm h2.symm
      · rcases b with b | j
        · dsimp [G, dtcogUpperGraph] at hadj
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩))
            refine congrArg (fun x ↦ s(Sum.inr i, Sum.inl x)) ?_
            exact Prod.ext h1.symm h2.symm
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩)
            refine congrArg (fun x ↦ s(Sum.inr i, Sum.inl x)) ?_
            exact Prod.ext h1.symm h2.symm
        · exact False.elim hadj
  have hc_copy : ∀ i : Fin (d + 1), (copyPart i).card = H.edgeFinset.card := fun i ↦ by
    dsimp only [copyPart]
    exact Finset.card_map _
  have hc_union : (Finset.univ.biUnion copyPart).card ≤ (d + 1) * H.edgeFinset.card := by
    calc
      (Finset.univ.biUnion copyPart).card ≤ ∑ i : Fin (d + 1), (copyPart i).card :=
        Finset.card_biUnion_le
      _ = ∑ _i : Fin (d + 1), H.edgeFinset.card := Finset.sum_congr rfl fun i _ ↦ hc_copy i
      _ = (d + 1) * H.edgeFinset.card := by simp
  have hc_left : leftBridges.card ≤ d := (Finset.card_image_le).trans (by simp)
  have hc_right : rightBridges.card ≤ d := (Finset.card_image_le).trans (by simp)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega)))

/-- **Theorem 19** (`thm:upper_bound_dtcog`, `arXiv:2506.22269v1`, Section 3):
For every `d : ℕ` and infinitely many `n`, there exists a traceable graph `G` on `n` vertices
with `G.distanceToClass IsCograph ≤ d` and at most `3 * n * Real.log (n / (d + 1))` edges
(hence also at most `3 * n * Real.logb 2 (n / (d + 1))` edges). -/
theorem upper_bound_dtcog (d : ℕ) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ G.HasHamiltonianPath ∧ G.distanceToClass IsCograph ≤ d ∧
        (G.edgeFinset.card : ℝ) ≤ 3 * (n : ℝ) * Real.log ((n : ℝ) / ((d : ℝ) + 1)) ∧
        (G.edgeFinset.card : ℝ) ≤ 3 * (n : ℝ) * Real.logb 2 ((n : ℝ) / ((d : ℝ) + 1)) := by
  let m := max 3 N
  have hm3 : 3 ≤ m := le_max_left 3 N
  have hmN : N ≤ m := le_max_right 3 N
  obtain ⟨H, instDecH, hH_ham, hH_cog, hH_edge⟩ := exists_traceable_cograph_pow_two_sub_one m
  obtain ⟨uStart, uEnd, pH, hpH⟩ := hH_ham
  let k := 2 ^ (m + 1) - 1
  have hk_ge_7 : 7 ≤ k := by
    have hpow : 16 ≤ 2 ^ (m + 1) := by
      have : 2 ^ 4 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith [show 2 ^ 4 = 16 by norm_num]
    omega
  let n := (d + 1) * k + d
  let G₀ := dtcogUpperGraph d k H uStart uEnd
  let eEquiv : cvdnUpperV d k ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin])
  let G : SimpleGraph (Fin n) := G₀.comap eEquiv.symm
  let instDec : DecidableRel G.Adj := fun a b ↦
    decidable_of_iff (G₀.Adj (eEquiv.symm a) (eEquiv.symm b)) (by simp [G])
  let eIso : G₀ ≃g G :=
    { toFun := eEquiv
      invFun := eEquiv.symm
      left_inv := eEquiv.symm_apply_apply
      right_inv := eEquiv.apply_symm_apply
      map_rel_iff' := by simp [G] }
  have hnN : N ≤ n := by
    have hmk : m < k := by
      have h1 : m < 2 ^ m := Nat.lt_pow_self (by norm_num : 1 < 2)
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) - 1 := by
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ']
        omega
      omega
    have hk_le_n : k ≤ n := by dsimp [n]; nlinarith
    omega
  have hham : G.HasHamiltonianPath :=
    eIso.hasHamiltonianPath_iff.mp (dtcogUpperGraph_hasHamiltonianPath d k hpH)
  have hdtcog : G.distanceToClass IsCograph ≤ d := by
    rw [← eIso.distanceToClass_eq (fun e h ↦ (Iso.isCograph_iff e).mp h)]
    let S : Finset (cvdnUpperV d k) := Finset.univ.image Sum.inr
    have hS : G₀.IsModulator IsCograph (S : Set (cvdnUpperV d k)) := by
      have hEq : (S : Set (cvdnUpperV d k)) = Set.range Sum.inr := by
        ext x; simp [S]
      rw [hEq]
      exact dtcogUpperGraph_isModulator hH_cog uStart uEnd
    have hScard : S.card ≤ d := (Finset.card_image_le).trans (by simp)
    exact hS.distanceToClass_le.trans hScard
  have hedge_eq : G.edgeFinset.card = G₀.edgeFinset.card := by
    let fSym : Sym2 (cvdnUpperV d k) ≃ Sym2 (Fin n) :=
      { toFun := Sym2.map eEquiv
        invFun := Sym2.map eEquiv.symm
        left_inv := fun s ↦ by induction s using Sym2.ind with | _ x y => simp
        right_inv := fun s ↦ by induction s using Sym2.ind with | _ x y => simp }
    refine Finset.card_bij (fun s _ ↦ fSym.symm s) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ fSym.symm.injective h)
      (fun s hs ↦ ⟨fSym s, ?_, fSym.symm_apply_apply s⟩)
    · induction s using Sym2.ind with
      | _ x y => rw [mem_edgeFinset] at hs ⊢; simpa [fSym, G] using hs
    · induction s using Sym2.ind with
      | _ x y => rw [mem_edgeFinset] at hs ⊢; simpa [fSym, G] using hs
  have hedge_nat : G.edgeFinset.card ≤ (d + 1) * (m * k) + 2 * d := by
    rw [hedge_eq]
    have h1 := dtcogUpperGraph_card_edgeFinset_le d k H uStart uEnd
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (d + 1) hH_edge) _)
  have hpow_le_k : 2 ^ m ≤ k := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    dsimp [k]
    rw [pow_succ']
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hn_ge_dk : ((d : ℝ) + 1) * (k : ℝ) ≤ (n : ℝ) := by
    have : (d + 1) * k ≤ n := by dsimp [n]; omega
    exact_mod_cast this
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_lt : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog_ge_m : (m : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) / ((d : ℝ) + 1)) := by
    have hk_le_div : (2 : ℝ) ^ m ≤ (n : ℝ) / ((d : ℝ) + 1) := by
      have h1 : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hpow_le_k
      have h2 : (k : ℝ) ≤ (n : ℝ) / ((d : ℝ) + 1) := by
        rw [le_div_iff₀ hd_pos]
        linarith
      exact h1.trans h2
    have hlog := Real.log_le_log (by positivity) hk_le_div
    rwa [Real.log_pow] at hlog
  have hm_le_2log : (m : ℝ) ≤ 2 * Real.log ((n : ℝ) / ((d : ℝ) + 1)) := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    nlinarith
  have hlog_ge_one : 1 ≤ Real.log ((n : ℝ) / ((d : ℝ) + 1)) := by
    have h2pow : (2 : ℝ) ^ (2 : ℕ) ≤ (k : ℝ) := by
      have : 4 ≤ k := by omega
      exact_mod_cast this
    have hk_le_div : (4 : ℝ) ≤ (n : ℝ) / ((d : ℝ) + 1) := by
      have h1 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
      have h2 : (k : ℝ) ≤ (n : ℝ) / ((d : ℝ) + 1) := by
        rw [le_div_iff₀ hd_pos]
        linarith
      exact h1.trans h2
    have hlog := Real.log_le_log (by positivity) hk_le_div
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have h2d_le_n : 2 * (d : ℝ) ≤ (n : ℝ) := by
    have : 2 * d ≤ n := by dsimp [n]; nlinarith
    exact_mod_cast this
  have hedge_R : (G.edgeFinset.card : ℝ) ≤ 3 * (n : ℝ) * Real.log ((n : ℝ) / ((d : ℝ) + 1)) := by
    have hcast : (G.edgeFinset.card : ℝ) ≤ ((d : ℝ) + 1) * (k : ℝ) * (m : ℝ) + 2 * (d : ℝ) := by
      have h := (hedge_nat : G.edgeFinset.card ≤ (d + 1) * (m * k) + 2 * d)
      have hcast' : ((G.edgeFinset.card : ℕ) : ℝ) ≤
          (((d + 1) * (m * k) + 2 * d : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hcast'
      linarith
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have h1 : ((d : ℝ) + 1) * (k : ℝ) * (m : ℝ) ≤
        (n : ℝ) * (2 * Real.log ((n : ℝ) / ((d : ℝ) + 1))) := by
      calc
        ((d : ℝ) + 1) * (k : ℝ) * (m : ℝ) ≤ (n : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hn_ge_dk hm0
        _ ≤ (n : ℝ) * (2 * Real.log ((n : ℝ) / ((d : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hm_le_2log (by positivity)
    have h2 : 2 * (d : ℝ) ≤ (n : ℝ) * Real.log ((n : ℝ) / ((d : ℝ) + 1)) := by
      calc
        2 * (d : ℝ) ≤ (n : ℝ) * 1 := by linarith
        _ ≤ (n : ℝ) * Real.log ((n : ℝ) / ((d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hlog_ge_one (by positivity)
    linarith
  have hedge_logb :
      (G.edgeFinset.card : ℝ) ≤ 3 * (n : ℝ) * Real.logb 2 ((n : ℝ) / ((d : ℝ) + 1)) := by
    have hlog_le_logb : Real.log ((n : ℝ) / ((d : ℝ) + 1)) ≤
        Real.logb 2 ((n : ℝ) / ((d : ℝ) + 1)) := by
      rw [Real.logb]
      exact le_div_self (by linarith) (Real.log_pos (by norm_num)) hlog2_lt.le
    have h3n : 0 ≤ 3 * (n : ℝ) := by positivity
    exact hedge_R.trans (mul_le_mul_of_nonneg_left hlog_le_logb h3n)
  exact ⟨n, G, instDec, hnN, hham, hdtcog, hedge_R, hedge_logb⟩

end DistanceToCograph

end Papers.arxiv_2506_22269
