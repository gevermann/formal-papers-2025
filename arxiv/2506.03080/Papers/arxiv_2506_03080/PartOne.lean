module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Bjarne Schülke, "Hypergraphs
   accumulate infinitely often", arXiv:2506.03080, https://arxiv.org/abs/2506.03080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03080.Constructions
public import PaperLib.Combinatorics.Hypergraph.Expansion
public import PaperLib.Combinatorics.Hypergraph.Supersaturation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict Monotonicity and Limit Points of Glued Ladder Turán Densities (`arXiv:2506.03080`)

Formalization of Section 3, Part I (`main.tex`, lines 648–705)
under standard Lean axioms:

1. **Base identification (`ℓ = 1`)**: isomorphism `GL^{(k)}(s, 1) ≅ G_s^{(k)}` and Mubayi's
   exact Turán density formula for `uniformGluedLadder k s 1`.
2. **Base step (`ℓ = 1 < ℓ = 2`)**: the two-level balanced `(s - 1)`-partite / `k`-partite
   witness showing
   `singleTuranDensity (uniformGluedLadder k s 1) < singleTuranDensity (uniformGluedLadder k s 2)`.
3. **Inductive step (`ℓ ≥ 1`)**: strict monotonicity of
   `singleTuranDensity (uniformGluedLadder k s ℓ)` in `ℓ` via single-vertex blow-up
   supersaturation on `gluedLadder`.
4. **Accumulation limits `alphaLimit k s`**: convergence of `π(GL(s, ℓ + 1))` to `alphaLimit k s`,
   bounds `0 ≤ alphaLimit k s < 1`, and unbounded growth in `s` (`∃ s' > s, α_s < α_{s'}`).

## Source correspondence

- `main.tex`, Section 3, Subsection "Part I" (lines 648–705).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03080

open Finset Filter TauCeti TauCeti.UniformHypergraph

/-! ### 1. Base identification `GL(s, 1) ≅ G_s^{(k)}` and Mubayi value -/

section BaseIso

private def pairEquivTopEdge (s : ℕ) :
    Fin (s.choose 2) ≃ ↥(⊤ : SimpleGraph (Fin s)).edgeFinset :=
  (pairEnum s).trans
    { toFun := fun p ↦ ⟨s(p.1.1, p.1.2), (⊤ : SimpleGraph (Fin s)).mem_edgeFinset.mpr p.2.ne⟩
      invFun := fun e ↦
        ⟨Sym2.lift ⟨fun u v ↦ (min u v, max u v),
            fun u v ↦ Prod.ext (min_comm u v) (max_comm u v)⟩ e.1, by
          obtain ⟨u, v, huv⟩ : ∃ u v : Fin s, e.1 = s(u, v) :=
            Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) e.1
          have hne : u ≠ v :=
            (SimpleGraph.top_adj u v).mp ((⊤ : SimpleGraph (Fin s)).mem_edgeFinset.mp (huv ▸ e.2))
          rw [huv, Sym2.lift_mk]
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · simp [min_eq_left hlt.le, max_eq_right hlt.le, hlt]
          · simp [min_eq_right hlt.le, max_eq_left hlt.le, hlt]⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext (by
        simp [min_eq_left p.2.le]) (by simp [max_eq_right p.2.le]))
      right_inv := fun ⟨e, he⟩ ↦ by
        revert he
        refine Sym2.ind (fun u v he ↦ ?_) e
        apply Subtype.ext
        dsimp only
        rw [Sym2.lift_mk]
        rcases le_total u v with h | h
        · simp [min_eq_left h, max_eq_right h]
        · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap] }

private lemma pairEquivTopEdge_val {s : ℕ} (r : Fin (s.choose 2)) :
    (pairEquivTopEdge s r).1 = s((pairEnum s r).1.1, (pairEnum s r).1.2) := rfl

private def glOneIsoEquiv {k s : ℕ} (hk : 3 ≤ k) :
    GluedLadderVertex k s (fun _ ↦ 1) ≃
      (Fin s ⊕ (↥(⊤ : SimpleGraph (Fin s)).edgeFinset × Fin (k - 2))) where
  toFun
    | .base x => Sum.inl x
    | .startPriv r j => Sum.inr (pairEquivTopEdge s r, ⟨j.1, by omega⟩)
    | .rung _ i _ => Fin.elim0 i
    | .term r => Sum.inr (pairEquivTopEdge s r, ⟨k - 3, by omega⟩)
  invFun
    | Sum.inl x => .base x
    | Sum.inr (ed, m) =>
      if hm : m.1 < k - 3 then .startPriv ((pairEquivTopEdge s).symm ed) ⟨m.1, hm⟩
      else .term ((pairEquivTopEdge s).symm ed)
  left_inv x := by
    cases x with
    | base x => rfl
    | startPriv r j => simp [j.isLt]
    | rung _ i _ => exact Fin.elim0 i
    | term r => simp
  right_inv y := by
    rcases y with x | ⟨ed, m⟩
    · rfl
    · dsimp only
      by_cases hm : m.1 < k - 3
      · simp [hm]
      · have hm' : m.1 = k - 3 := by have := m.isLt; omega
        simp only [hm, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Equiv.apply_symm_apply, true_and]
        exact Fin.ext hm'.symm

private def glOneEdge {k s : ℕ} (r : Fin (s.choose 2)) :
    Finset (GluedLadderVertex k s (fun _ ↦ 1)) :=
  (insert (Sum.inr ()) (ladderRung k 1 ⟨0, Nat.zero_lt_one⟩)).image
    (ladderEmbed k s (fun _ ↦ 1) r)

private lemma mem_edges_glOne_iff {k s : ℕ} (hk : 3 ≤ k)
    {e : Finset (GluedLadderVertex k s (fun _ ↦ 1))} :
    e ∈ (uniformGluedLadder k s 1).edges ↔ ∃ r : Fin (s.choose 2), glOneEdge r = e := by
  rw [mem_edges_uniformGluedLadder_iff hk le_rfl]
  refine ⟨fun ⟨r, e₀, he₀, he⟩ ↦ ?_,
    fun ⟨r, hr⟩ ↦ ⟨r, insert (Sum.inr ()) (ladderRung k 1 ⟨0, Nat.zero_lt_one⟩), ?_, hr⟩⟩
  · rw [mem_edges_ladder_iff (by omega) le_rfl] at he₀
    rcases he₀ with ⟨i, _, _⟩ | rfl
    · exact Fin.elim0 i
    · exact ⟨r, he⟩
  · rw [mem_edges_ladder_iff (by omega) le_rfl]; exact Or.inr rfl

private lemma mem_glOneEdge_iff {k s : ℕ} (hk : 3 ≤ k) {r : Fin (s.choose 2)}
    {v : GluedLadderVertex k s (fun _ ↦ 1)} :
    v ∈ glOneEdge r ↔
      v = .term r ∨ (∃ j : Fin (k - 3), v = .startPriv r j) ∨
        v = .base (pairEnum s r).1.1 ∨ v = .base (pairEnum s r).1.2 := by
  simp only [glOneEdge, mem_image, mem_insert, mem_ladderRung_iff]
  constructor
  · rintro ⟨x, rfl | ⟨j, rfl⟩, rfl⟩
    · left; exact ladderEmbed_inr k s (fun _ ↦ 1) r
    · by_cases hj1 : j.1 < k - 3
      · right; left; exact ⟨⟨j.1, hj1⟩, ladderEmbed_inl_zero_lt rfl hj1⟩
      · by_cases hj2 : j.1 = k - 3
        · right; right; left; exact ladderEmbed_inl_zero_fst rfl hj2
        · have hj3 : j.1 = k - 2 := by have := j.isLt; omega
          right; right; right; exact ladderEmbed_inl_zero_snd hk rfl hj3
  · rintro (rfl | ⟨j, rfl⟩ | rfl | rfl)
    · exact ⟨Sum.inr (), Or.inl rfl, ladderEmbed_inr k s (fun _ ↦ 1) r⟩
    · refine ⟨Sum.inl (⟨0, Nat.zero_lt_one⟩, ⟨j.1, by omega⟩),
        Or.inr ⟨⟨j.1, by omega⟩, rfl⟩, ?_⟩
      exact ladderEmbed_inl_zero_lt rfl j.isLt
    · refine ⟨Sum.inl (⟨0, Nat.zero_lt_one⟩, ⟨k - 3, by omega⟩),
        Or.inr ⟨⟨k - 3, by omega⟩, rfl⟩, ?_⟩
      exact ladderEmbed_inl_zero_fst rfl rfl
    · refine ⟨Sum.inl (⟨0, Nat.zero_lt_one⟩, ⟨k - 2, by omega⟩),
        Or.inr ⟨⟨k - 2, by omega⟩, rfl⟩, ?_⟩
      exact ladderEmbed_inl_zero_snd hk rfl rfl

private lemma glOneEdge_map_eq {k s : ℕ} (hk : 3 ≤ k) (r : Fin (s.choose 2)) :
    (glOneEdge r).map (glOneIsoEquiv hk (s := s)).toEmbedding =
      (pairEquivTopEdge s r).1.toFinset.image Sum.inl ∪
        (univ : Finset (Fin (k - 2))).image (fun i ↦ Sum.inr (pairEquivTopEdge s r, i)) := by
  ext y
  rw [Finset.mem_map_equiv]
  rcases y with x | ⟨ed, m⟩
  · have hsym : (glOneIsoEquiv hk (s := s)).symm (Sum.inl x) = .base x := rfl
    rw [hsym, mem_glOneEdge_iff hk]
    simp only [mem_union, mem_image, mem_univ, true_and, Sum.inl.injEq, exists_eq_right]
    constructor
    · rintro (h | ⟨j, h⟩ | h | h)
      · cases h
      · cases h
      · left; rw [GluedLadderVertex.base.inj h, pairEquivTopEdge_val, Sym2.mem_toFinset]
        exact Sym2.mem_mk_left _ _
      · left; rw [GluedLadderVertex.base.inj h, pairEquivTopEdge_val, Sym2.mem_toFinset]
        exact Sym2.mem_mk_right _ _
    · rintro (hx | ⟨_, hEq⟩)
      · have hmem : x ∈ (pairEquivTopEdge s r).1 := Sym2.mem_toFinset.mp hx
        rw [pairEquivTopEdge_val, Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl
        · right; right; left; rfl
        · right; right; right; rfl
      · exact absurd hEq Sum.inr_ne_inl
  · by_cases hm : m.1 < k - 3
    · have hsym : (glOneIsoEquiv hk (s := s)).symm (Sum.inr (ed, m)) =
          .startPriv ((pairEquivTopEdge s).symm ed) ⟨m.1, hm⟩ := by
        simp [glOneIsoEquiv, hm]
      rw [hsym, mem_glOneEdge_iff hk]
      simp only [mem_union, mem_image, mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · rintro (h | ⟨j, h⟩ | h | h)
        · cases h
        · have hsr := (GluedLadderVertex.startPriv.inj h).1
          right; exact ⟨m, (((pairEquivTopEdge s).symm_apply_eq).mp hsr).symm, rfl⟩
        · cases h
        · cases h
      · rintro (⟨_, _, hEq⟩ | ⟨i, hed, _⟩)
        · exact absurd hEq Sum.inl_ne_inr
        · right; left; refine ⟨⟨m.1, hm⟩, ?_⟩
          subst hed; simp
    · have hm' : m.1 = k - 3 := by have := m.isLt; omega
      have hsym : (glOneIsoEquiv hk (s := s)).symm (Sum.inr (ed, m)) =
          .term ((pairEquivTopEdge s).symm ed) := by
        simp [glOneIsoEquiv, hm]
      rw [hsym, mem_glOneEdge_iff hk]
      simp only [mem_union, mem_image, mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · rintro (h | ⟨j, h⟩ | h | h)
        · have hsr := GluedLadderVertex.term.inj h
          right; exact ⟨m, (((pairEquivTopEdge s).symm_apply_eq).mp hsr).symm, rfl⟩
        · cases h
        · cases h
        · cases h
      · rintro (⟨_, _, hEq⟩ | ⟨i, hed, _⟩)
        · exact absurd hEq Sum.inl_ne_inr
        · left; subst hed; simp

/-- For `3 ≤ k`, the uniform glued ladder `GL^{(k)}(s, 1)` is isomorphic to the `k`-uniform
expansion of `K_s`. -/
theorem uniformGluedLadder_one_isIso_uniformExpansion_top {k s : ℕ} (hk : 3 ≤ k) :
    (uniformGluedLadder k s 1).IsIso ((⊤ : SimpleGraph (Fin s)).uniformExpansion k) := by
  refine isIso_iff.mpr ⟨⟨glOneIsoEquiv hk, fun e _ ↦ ?_⟩⟩
  rw [mem_edges_glOne_iff hk, SimpleGraph.mem_edges_uniformExpansion_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨by omega, pairEquivTopEdge s r, ?_⟩, fun ⟨_, ed, hed⟩ ↦ ?_⟩
  · subst hr; exact (glOneEdge_map_eq hk r).symm
  · refine ⟨(pairEquivTopEdge s).symm ed, ?_⟩
    apply Finset.map_injective (glOneIsoEquiv hk (s := s)).toEmbedding
    rw [glOneEdge_map_eq hk, Equiv.apply_symm_apply, hed]

/-- For `3 ≤ k < s`, the Turán density of `GL^{(k)}(s, 1)` equals Mubayi's value
`(∏ i ∈ Finset.range k, (s - 1 - i)) / (s - 1) ^ k`. -/
theorem singleTuranDensity_uniformGluedLadder_one {k s : ℕ} (hk : 3 ≤ k) (hks : k < s) :
    singleTuranDensity (uniformGluedLadder k s 1) =
      (∏ i ∈ Finset.range k, ((s : ℝ) - 1 - (i : ℝ))) / ((s : ℝ) - 1) ^ k := by
  rw [singleTuranDensity_congr (uniformGluedLadder_one_isIso_uniformExpansion_top hk)]
  exact SimpleGraph.singleTuranDensity_uniformExpansion_top_fin_eq_prod (by omega) hks

end BaseIso

/-! ### 2. Base case `ℓ = 1`: `π(GL(s, 1)) < π(GL(s, 2))` -/

section BaseStrict

private noncomputable def twoLevelWitness (k s t : ℕ) :
    UniformHypergraph k (Fin (s - 1) × Fin k × Fin t) where
  edges := by
    classical
    exact (univ : Finset (Fin (s - 1) × Fin k × Fin t)).powersetCard k |>.filter fun e ↦
      (∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.1 ≠ y.1) ∨
      (∃ i : Fin (s - 1), (∀ x ∈ e, x.1 = i) ∧ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.2.1 ≠ y.2.1)
  edge_card _ he := by
    classical
    exact (mem_powersetCard.mp (mem_filter.mp he).1).2

private lemma mem_edges_twoLevelWitness_iff {k s t : ℕ}
    {e : Finset (Fin (s - 1) × Fin k × Fin t)} :
    e ∈ (twoLevelWitness k s t).edges ↔
      #e = k ∧
        ((∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.1 ≠ y.1) ∨
          (∃ i : Fin (s - 1), (∀ x ∈ e, x.1 = i) ∧ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.2.1 ≠ y.2.1)) := by
  classical
  change e ∈ (univ.powersetCard k |>.filter _) ↔ _
  rw [mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨_, hcard⟩, h⟩ ↦ ⟨hcard, h⟩, fun ⟨hcard, h⟩ ↦ ⟨⟨subset_univ _, hcard⟩, h⟩⟩

private lemma card_edges_twoLevelWitness {k s t : ℕ} (hk : 3 ≤ k) :
    #(twoLevelWitness k s t).edges = (s - 1).choose k * (k * t) ^ k + (s - 1) * t ^ k := by
  classical
  let U := (univ : Finset (Fin (s - 1) × Fin k × Fin t)).powersetCard k
  let E1 := U.filter fun e ↦ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.1 ≠ y.1
  let E2 := U.filter fun e ↦
    ∃ i : Fin (s - 1), (∀ x ∈ e, x.1 = i) ∧ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.2.1 ≠ y.2.1
  have hU : (twoLevelWitness k s t).edges = E1 ∪ E2 := by
    ext e
    simp only [mem_edges_twoLevelWitness_iff, mem_union, mem_filter, mem_powersetCard, subset_univ,
      true_and, E1, E2, U]
    tauto
  have hdisj : Disjoint E1 E2 := disjoint_left.mpr fun e he1 he2 ↦ by
    rcases mem_filter.mp he1 with ⟨heU, h1⟩
    rcases mem_filter.mp he2 with ⟨_, i, hi, _⟩
    have hcard : 1 < #e := by rw [(mem_powersetCard.mp heU).2]; omega
    rcases one_lt_card.mp hcard with ⟨x, hx, y, hy, hxy⟩
    exact h1 x hx y hy hxy ((hi x hx).trans (hi y hy).symm)
  have hE1 : #E1 = (s - 1).choose k * (k * t) ^ k := by
    let P := (univ : Finset (Fin (s - 1))).powersetCard k
    have hproj : ∀ e ∈ E1, e.image Prod.fst ∈ P := fun e he ↦ by
      rcases mem_filter.mp he with ⟨heU, h1⟩
      refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
      rw [card_image_of_injOn fun x hx y hy hEq ↦ by
        by_contra hne; exact h1 x hx y hy hne hEq]
      exact (mem_powersetCard.mp heU).2
    rw [card_eq_sum_card_fiberwise hproj]
    have hfib : ∀ S ∈ P, #{e ∈ E1 | e.image Prod.fst = S} = (k * t) ^ k := fun S hS ↦ by
      have hScard : #S = k := (mem_powersetCard.mp hS).2
      have hbij : #{e ∈ E1 | e.image Prod.fst = S} = #(univ : Finset (↥S → Fin k × Fin t)) := by
        symm
        refine card_bij (fun g _ ↦ S.attach.image fun i ↦ (i.1, g i)) ?_ ?_ ?_
        · intro g _
          have hinj : Function.Injective (fun i : ↥S ↦ (i.1, g i)) :=
            fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).1
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, ?_⟩
          · rw [card_image_of_injective _ hinj, card_attach, hScard]
          · intro x hx y hy hxy h1eq
            rcases mem_image.mp hx with ⟨a, _, rfl⟩
            rcases mem_image.mp hy with ⟨b, _, rfl⟩
            exact hxy (congrArg (fun u ↦ (u.1, g u)) (Subtype.ext h1eq))
          · ext a
            simp only [mem_image, mem_attach, true_and, Subtype.exists]
            exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hb2⟩ ↦ hb2 ▸ hb,
              fun ha ↦ ⟨(a, g ⟨a, ha⟩), ⟨a, ha, rfl⟩, rfl⟩⟩
        · intro g₁ _ g₂ _ hEq
          funext i
          have hmem : (i.1, g₁ i) ∈ S.attach.image fun j ↦ (j.1, g₂ j) :=
            hEq ▸ mem_image_of_mem _ (mem_attach _ i)
          rcases mem_image.mp hmem with ⟨j, _, hj⟩
          have hij : j = i := Subtype.ext (Prod.mk.inj hj).1
          subst hij; exact (Prod.mk.inj hj).2.symm
        · intro e he
          rcases mem_filter.mp he with ⟨heE1, heS⟩
          rcases mem_filter.mp heE1 with ⟨_, h1⟩
          have hex : ∀ i : ↥S, ∃ x ∈ e, x.1 = i.1 := fun i ↦ mem_image.mp (heS ▸ i.2)
          let g : ↥S → Fin k × Fin t := fun i ↦ (hex i).choose.2
          refine ⟨g, mem_univ g, ?_⟩
          ext x
          simp only [mem_image, mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨a, ha, rfl⟩
            have hspec := (hex ⟨a, ha⟩).choose_spec
            have hEq : (a, g ⟨a, ha⟩) = (hex ⟨a, ha⟩).choose :=
              Prod.ext hspec.2.symm rfl
            rw [hEq]; exact hspec.1
          · intro hx
            have ha : x.1 ∈ S := heS ▸ mem_image_of_mem _ hx
            refine ⟨x.1, ha, ?_⟩
            have hspec := (hex ⟨x.1, ha⟩).choose_spec
            have hxeq : (hex ⟨x.1, ha⟩).choose = x := by
              by_contra hne
              exact h1 _ hspec.1 x hx hne hspec.2
            exact Prod.ext rfl (by simp only [g, hxeq])
      rw [hbij, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_coe, hScard]
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  have hE2 : #E2 = (s - 1) * t ^ k := by
    have hbij : #E2 = #(univ : Finset (Fin (s - 1) × (Fin k → Fin t))) := by
      symm
      refine card_bij (fun p _ ↦ (univ : Finset (Fin k)).image fun j ↦ (p.1, j, p.2 j)) ?_ ?_ ?_
      · intro p _
        have hinj : Function.Injective (fun j : Fin k ↦ (p.1, j, p.2 j)) :=
          fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, p.1, ?_, ?_⟩
        · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
        · intro x hx; rcases mem_image.mp hx with ⟨j, _, rfl⟩; rfl
        · intro x hx y hy hxy
          rcases mem_image.mp hx with ⟨j₁, _, rfl⟩
          rcases mem_image.mp hy with ⟨j₂, _, rfl⟩
          intro hEq; apply hxy; congr 1; simp only at hEq; subst hEq; rfl
      · intro p₁ _ p₂ _ hEq
        have hk0 : 0 < k := by omega
        have hmem0 : (p₁.1, ⟨0, hk0⟩, p₁.2 ⟨0, hk0⟩) ∈
            (univ : Finset (Fin k)).image fun j ↦ (p₂.1, j, p₂.2 j) :=
          hEq ▸ mem_image_of_mem _ (mem_univ _)
        rcases mem_image.mp hmem0 with ⟨_, _, h0⟩
        have hfst : p₁.1 = p₂.1 := (Prod.mk.inj h0).1.symm
        refine Prod.ext hfst (funext fun j ↦ ?_)
        have hmemj : (p₁.1, j, p₁.2 j) ∈
            (univ : Finset (Fin k)).image fun j' ↦ (p₂.1, j', p₂.2 j') :=
          hEq ▸ mem_image_of_mem _ (mem_univ _)
        rcases mem_image.mp hmemj with ⟨j', _, hj'⟩
        have hjEq := Prod.mk.inj (Prod.mk.inj hj').2
        exact hjEq.1 ▸ hjEq.2.symm
      · intro e he
        rcases mem_filter.mp he with ⟨heU, i, hi, hinj⟩
        have hecard : #e = k := (mem_powersetCard.mp heU).2
        have himg : e.image (fun x ↦ x.2.1) = univ := by
          refine eq_univ_of_card _ ?_
          rw [card_image_of_injOn fun x hx y hy hEq ↦ by
            by_contra hne; exact hinj x hx y hy hne hEq, hecard, Fintype.card_fin]
        have hex : ∀ j : Fin k, ∃ x ∈ e, x.2.1 = j := fun j ↦
          mem_image.mp (himg.symm ▸ mem_univ j)
        let g : Fin k → Fin t := fun j ↦ (hex j).choose.2.2
        refine ⟨(i, g), mem_univ _, ?_⟩
        ext x
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          have hspec := (hex j).choose_spec
          have hEq : (i, j, g j) = (hex j).choose :=
            Prod.ext (hi _ hspec.1).symm (Prod.ext hspec.2.symm rfl)
          rw [hEq]; exact hspec.1
        · intro hx
          refine ⟨x.2.1, ?_⟩
          have hspec := (hex x.2.1).choose_spec
          have hxeq : (hex x.2.1).choose = x := by
            by_contra hne; exact hinj _ hspec.1 x hx hne hspec.2
          exact Prod.ext (hi x hx).symm (Prod.ext rfl (by simp only [g, hxeq]))
    rw [hbij, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
  rw [hU, card_union_of_disjoint hdisj, hE1, hE2]

private lemma not_embeds_uniformGluedLadder_two_twoLevelWitness {k s t : ℕ}
    (hk : 3 ≤ k) (hks : k < s) :
    ¬ (uniformGluedLadder k s 2).Embeds (twoLevelWitness k s t) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let c : Fin s → Fin (s - 1) := fun x ↦ (f (.base x)).1
  obtain ⟨x₁, x₂, hxne, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt c
    (by simp only [Fintype.card_fin]; omega : Fintype.card (Fin (s - 1)) < Fintype.card (Fin s))
  wlog hlt : x₁ < x₂ generalizing x₁ x₂
  · exact this x₂ x₁ hxne.symm hceq.symm (lt_of_le_of_ne (not_lt.mp hlt) hxne.symm)
  let r : Fin (s.choose 2) := (pairEnum s).symm ⟨(x₁, x₂), hlt⟩
  have hr1 : (pairEnum s r).1.1 = x₁ := by simp [r]
  have hr2 : (pairEnum s r).1.2 = x₂ := by simp [r]
  let i₀ : Fin (s - 1) := c x₁
  have hcx₁ : (f (.base x₁)).1 = i₀ := rfl
  have hcx₂ : (f (.base x₂)).1 = i₀ := hceq.symm
  let emb := ladderEmbed k s (fun _ ↦ 2) r
  have hemb_inj : Function.Injective (f ∘ emb) :=
    hfinj.comp (ladderEmbed_injective hk (fun _ ↦ 2) r)
  let R₀ : Finset (Fin (s - 1) × Fin k × Fin t) :=
    (ladderRung k 2 ⟨0, by omega⟩).image (f ∘ emb)
  have hR₀_card : #R₀ = k - 1 := by
    rw [card_image_of_injective _ hemb_inj, ladderRung_def,
      card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2), card_univ,
      Fintype.card_fin]
  have hb1_mem : f (.base x₁) ∈ R₀ := by
    refine mem_image.mpr ⟨Sum.inl (⟨0, by omega⟩, ⟨k - 3, by omega⟩),
      mem_ladderRung_iff.mpr ⟨⟨k - 3, by omega⟩, rfl⟩, ?_⟩
    dsimp only [Function.comp_apply, emb]; rw [ladderEmbed_inl_zero_fst rfl rfl, hr1]
  have hb2_mem : f (.base x₂) ∈ R₀ := by
    refine mem_image.mpr ⟨Sum.inl (⟨0, by omega⟩, ⟨k - 2, by omega⟩),
      mem_ladderRung_iff.mpr ⟨⟨k - 2, by omega⟩, rfl⟩, ?_⟩
    dsimp only [Function.comp_apply, emb]; rw [ladderEmbed_inl_zero_snd hk rfl rfl, hr2]
  have hb_ne : f (.base x₁) ≠ f (.base x₂) :=
    hfinj.ne (fun h ↦ hxne (GluedLadderVertex.base.inj h))
  have hstep_within : ∀ j : Fin (k - 1),
      let u := f (emb (Sum.inl (⟨1, by omega⟩, j)))
      u.1 = i₀ ∧ u.2.1 ∉ R₀.image (fun p ↦ p.2.1) := fun j ↦ by
    let e₀ : Finset ((Fin 2 × Fin (k - 1)) ⊕ Unit) :=
      insert (Sum.inl (⟨1, by omega⟩, j)) (ladderRung k 2 ⟨0, by omega⟩)
    have he₀ : e₀ ∈ (ladder k 2).edges :=
      (mem_edges_ladder_iff (by omega) (by omega)).mpr (Or.inl ⟨⟨0, by omega⟩, j, rfl⟩)
    have he_img : (e₀.image emb).image f ∈ (twoLevelWitness k s t).edges :=
      (isHom_iff.mp hfhom) (e₀.image emb)
        ((mem_edges_uniformGluedLadder_iff hk (by omega)).mpr ⟨r, e₀, he₀, rfl⟩)
    rw [image_image] at he_img
    have hR₀_sub : R₀ ⊆ e₀.image (f ∘ emb) := by
      intro p hp; rcases mem_image.mp hp with ⟨v, hv, rfl⟩
      exact mem_image_of_mem _ (mem_insert_of_mem hv)
    have hu_mem : f (emb (Sum.inl (⟨1, by omega⟩, j))) ∈ e₀.image (f ∘ emb) :=
      mem_image_of_mem _ (mem_insert_self _ _)
    rcases (mem_edges_twoLevelWitness_iff.mp he_img).2 with hbetween | ⟨i, hi, hdiff⟩
    · exact absurd (hcx₁.trans hcx₂.symm)
        (hbetween _ (hR₀_sub hb1_mem) _ (hR₀_sub hb2_mem) hb_ne)
    · have hi_eq : i = i₀ := (hi _ (hR₀_sub hb1_mem)).symm.trans hcx₁
      refine ⟨(hi _ hu_mem).trans hi_eq, fun hmem ↦ ?_⟩
      rcases mem_image.mp hmem with ⟨w, hwR, hw2⟩
      have hne_uw : f (emb (Sum.inl (⟨1, by omega⟩, j))) ≠ w := by
        intro hEq
        rcases mem_image.mp hwR with ⟨v, hvR, hvw⟩
        have hv_eq := hemb_inj (hEq.trans hvw.symm)
        rw [← hv_eq] at hvR
        rcases mem_ladderRung_iff.mp hvR with ⟨_, hcontra⟩
        have hv0 := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hcontra)).1
        simp at hv0
      exact hdiff _ hu_mem _ (hR₀_sub hwR) hne_uw hw2.symm
  let u₀ := f (emb (Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩)))
  let u₁ := f (emb (Sum.inl (⟨1, by omega⟩, ⟨1, by omega⟩)))
  have hu₀_not : u₀.2.1 ∉ R₀.image (fun p ↦ p.2.1) := (hstep_within ⟨0, by omega⟩).2
  have hu₁_not : u₁.2.1 ∉ R₀.image (fun p ↦ p.2.1) := (hstep_within ⟨1, by omega⟩).2
  have hR₀_img_inj : Set.InjOn (fun p : Fin (s - 1) × Fin k × Fin t ↦ p.2.1) R₀ := by
    let e₀ : Finset ((Fin 2 × Fin (k - 1)) ⊕ Unit) :=
      insert (Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩)) (ladderRung k 2 ⟨0, by omega⟩)
    have he₀ : e₀ ∈ (ladder k 2).edges :=
      (mem_edges_ladder_iff (by omega) (by omega)).mpr (Or.inl ⟨⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩)
    have he_img : (e₀.image emb).image f ∈ (twoLevelWitness k s t).edges :=
      (isHom_iff.mp hfhom) (e₀.image emb)
        ((mem_edges_uniformGluedLadder_iff hk (by omega)).mpr ⟨r, e₀, he₀, rfl⟩)
    rw [image_image] at he_img
    have hR₀_sub : R₀ ⊆ e₀.image (f ∘ emb) := fun p hp ↦ by
      rcases mem_image.mp hp with ⟨v, hv, rfl⟩; exact mem_image_of_mem _ (mem_insert_of_mem hv)
    rcases (mem_edges_twoLevelWitness_iff.mp he_img).2 with hbetween | ⟨_, _, hdiff⟩
    · exact absurd (hcx₁.trans hcx₂.symm)
        (hbetween _ (hR₀_sub hb1_mem) _ (hR₀_sub hb2_mem) hb_ne)
    · exact fun p hp q hq hEq ↦ by
        by_contra hne; exact hdiff p (hR₀_sub hp) q (hR₀_sub hq) hne hEq
  have hcomp_card : #((univ : Finset (Fin k)) \ R₀.image (fun p ↦ p.2.1)) ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_image_of_injOn hR₀_img_inj, hR₀_card]
    omega
  have hu_snd : u₀.2.1 = u₁.2.1 := card_le_one.mp hcomp_card u₀.2.1
    (mem_sdiff.mpr ⟨mem_univ _, hu₀_not⟩) u₁.2.1 (mem_sdiff.mpr ⟨mem_univ _, hu₁_not⟩)
  let eterm₀ : Finset ((Fin 2 × Fin (k - 1)) ⊕ Unit) :=
    insert (Sum.inr ()) (ladderRung k 2 ⟨1, by omega⟩)
  have heterm₀ : eterm₀ ∈ (ladder k 2).edges :=
    (mem_edges_ladder_iff (by omega) (by omega)).mpr (Or.inr rfl)
  have heterm : (eterm₀.image emb).image f ∈ (twoLevelWitness k s t).edges :=
    (isHom_iff.mp hfhom) (eterm₀.image emb)
      ((mem_edges_uniformGluedLadder_iff hk (by omega)).mpr ⟨r, eterm₀, heterm₀, rfl⟩)
  rw [image_image] at heterm
  have hu₀_mem : u₀ ∈ eterm₀.image (f ∘ emb) :=
    mem_image_of_mem _ (mem_insert_of_mem (mem_ladderRung_iff.mpr ⟨⟨0, by omega⟩, rfl⟩))
  have hu₁_mem : u₁ ∈ eterm₀.image (f ∘ emb) :=
    mem_image_of_mem _ (mem_insert_of_mem (mem_ladderRung_iff.mpr ⟨⟨1, by omega⟩, rfl⟩))
  have hu_ne : u₀ ≠ u₁ := fun hEq ↦ by
    have := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj (hemb_inj hEq))).2
    simp at this
  rcases (mem_edges_twoLevelWitness_iff.mp heterm).2 with hbetween | ⟨_, _, hdiff⟩
  · exact hbetween u₀ hu₀_mem u₁ hu₁_mem hu_ne
      ((hstep_within ⟨0, by omega⟩).1.trans (hstep_within ⟨1, by omega⟩).1.symm)
  · exact hdiff u₀ hu₀_mem u₁ hu₁_mem hu_ne hu_snd

/-- For `3 ≤ k < s`, `π(GL(s, 1)) < π(GL(s, 2))`. -/
theorem singleTuranDensity_uniformGluedLadder_one_lt_two {k s : ℕ} (hk : 3 ≤ k) (hks : k < s) :
    singleTuranDensity (uniformGluedLadder k s 1) <
      singleTuranDensity (uniformGluedLadder k s 2) := by
  have h1 : singleTuranDensity (uniformGluedLadder k s 1) =
      ((s - 1).choose k : ℝ) * (k.factorial : ℝ) / ((s : ℝ) - 1) ^ k := by
    rw [singleTuranDensity_congr (uniformGluedLadder_one_isIso_uniformExpansion_top hk)]
    exact SimpleGraph.singleTuranDensity_uniformExpansion_top_fin (by omega) hks
  let δ : ℝ := (k.factorial : ℝ) * ((s : ℝ) - 1) / (((s : ℝ) - 1) * (k : ℝ)) ^ k
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 4 ≤ s)
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hmul_top : Tendsto (fun t : ℕ ↦ (s - 1) * (k * t)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun t ht ↦ calc
      b ≤ t := ht
      _ ≤ k * t := Nat.le_mul_of_pos_left t (by omega)
      _ ≤ (s - 1) * (k * t) := Nat.le_mul_of_pos_left (k * t) (by omega)⟩
  have hle : ((s - 1).choose k : ℝ) * (k.factorial : ℝ) / ((s : ℝ) - 1) ^ k + δ ≤
      singleTuranDensity (uniformGluedLadder k s 2) := by
    refine ge_of_tendsto ((tendsto_factorial_mul_singleTuranNumber_div_pow
      (uniformGluedLadder k s 2)).comp hmul_top) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hfree : ¬ (uniformGluedLadder k s 2).Embeds (twoLevelWitness k s t) :=
      not_embeds_uniformGluedLadder_two_twoLevelWitness hk hks
    have hnum : (s - 1).choose k * (k * t) ^ k + (s - 1) * t ^ k ≤
        singleTuranNumber (uniformGluedLadder k s 2) ((s - 1) * (k * t)) := by
      rw [← card_edges_twoLevelWitness hk]
      simpa only [Fintype.card_prod, Fintype.card_fin] using
        card_edges_le_singleTuranNumber_of_fintype hfree
    have hs1_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    have hden : (((s - 1) * (k * t) : ℕ) : ℝ) = ((s : ℝ) - 1) * ((k : ℝ) * (t : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, hs1_cast]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    dsimp only [Function.comp_apply, δ]
    calc ((s - 1).choose k : ℝ) * (k.factorial : ℝ) / ((s : ℝ) - 1) ^ k +
          (k.factorial : ℝ) * ((s : ℝ) - 1) / (((s : ℝ) - 1) * (k : ℝ)) ^ k
        = (k.factorial : ℝ) * (((s - 1).choose k : ℝ) * ((k : ℝ) * (t : ℝ)) ^ k +
            ((s : ℝ) - 1) * (t : ℝ) ^ k) / (((s : ℝ) - 1) * ((k : ℝ) * (t : ℝ))) ^ k := by
          simp only [mul_pow]
          field_simp [hs1_pos.ne', hk_pos.ne', ht_pos.ne']
      _ ≤ (k.factorial : ℝ) *
            (singleTuranNumber (uniformGluedLadder k s 2) ((s - 1) * (k * t)) : ℝ) /
            (((s - 1) * (k * t) : ℕ) : ℝ) ^ k := by
          rw [hden]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          have hnat : ((s - 1).choose k : ℝ) * ((k : ℝ) * (t : ℝ)) ^ k +
              ((s - 1 : ℕ) : ℝ) * (t : ℝ) ^ k ≤
              (singleTuranNumber (uniformGluedLadder k s 2) ((s - 1) * (k * t)) : ℝ) := by
            exact_mod_cast hnum
          rwa [hs1_cast] at hnat
  linarith

end BaseStrict

/-! ### 3. Inductive step `ℓ ≥ 1`: `π(GL(s, ℓ)) < π(GL(s, ℓ + 1))` -/

section InductiveStep

private lemma gluedLadder_nonempty_edges {k s : ℕ} {ℓ : Fin (s.choose 2) → ℕ}
    (hk : 3 ≤ k) (hks : k < s) (hℓ : ∀ r, 1 ≤ ℓ r) :
    (gluedLadder k s ℓ).edges.Nonempty := by
  have hN : 1 ≤ s.choose 2 := by
    have : 4 ≤ s := by omega
    calc 1 ≤ (2 : ℕ).choose 2 := by decide
      _ ≤ s.choose 2 := Nat.choose_le_choose 2 (by omega)
  let r₀ : Fin (s.choose 2) := ⟨0, hN⟩
  let e₀ : Finset ((Fin (ℓ r₀) × Fin (k - 1)) ⊕ Unit) :=
    insert (Sum.inr ()) (ladderRung k (ℓ r₀) ⟨ℓ r₀ - 1, Nat.sub_lt (hℓ r₀) Nat.one_pos⟩)
  refine ⟨e₀.image (ladderEmbed k s ℓ r₀), (mem_edges_gluedLadder_iff hk hℓ).mpr ⟨r₀, e₀, ?_, rfl⟩⟩
  rw [mem_edges_ladder_iff (by omega) (hℓ r₀)]; exact Or.inr rfl

private lemma stepLen_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {N : ℕ} (r : ℕ) (i : Fin N) :
    1 ≤ (if i.1 < r then ℓ else ℓ - 1) := by split_ifs <;> omega

private lemma no_subset_of_cloneSet_in_edges {k s ℓ r n : ℕ}
    (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hr : r < s.choose 2)
    (stepLen : ℕ → Fin (s.choose 2) → ℕ)
    (hstep : ∀ r' i, stepLen r' i = if i.1 < r' then ℓ else ℓ - 1)
    (H : UniformHypergraph k (Fin n))
    (hHfree : (gluedLadder k s (stepLen (r + 1))).IsHomFree H)
    {f₀ : {u : GluedLadderVertex k s (stepLen r) // u ≠ .term ⟨r, hr⟩} → Fin n}
    {T : Finset (Fin n)} (hTne : T.Nonempty)
    (hhom : ∀ t ∈ T, (gluedLadder k s (stepLen r)).IsHom H
      (fun u ↦ if hu : u = .term ⟨r, hr⟩ then t else f₀ ⟨u, hu⟩)) :
    ∀ S ⊆ T, #S = k - 1 → ∀ e ∈ H.edges, ¬ S ⊆ e := by
  intro S hST hScard e heH hSe
  have hecard : #e = k := H.edge_card e heH
  have hdiff_card : #(e \ S) = 1 := by rw [card_sdiff_of_subset hSe, hecard, hScard]; omega
  rcases card_eq_one.mp hdiff_card with ⟨w, hw_eq⟩
  have he_eq : insert w S = e := by
    rw [← singleton_union, ← hw_eq, sdiff_union_of_subset hSe]
  let ψ : Fin (k - 1) ≃ ↥S := (S.equivFinOfCardEq hScard).symm
  let r₀ : Fin (s.choose 2) := ⟨r, hr⟩
  have h_pos0 : ∀ i, 1 ≤ stepLen r i := fun i ↦ by rw [hstep]; exact stepLen_pos hℓ r i
  have h_pos1 : ∀ i, 1 ≤ stepLen (r + 1) i := fun i ↦ by rw [hstep]; exact stepLen_pos hℓ (r + 1) i
  have hstep_r0 : stepLen r r₀ = ℓ - 1 := by simp [hstep, r₀]
  have hstep_r1 : stepLen (r + 1) r₀ = ℓ := by simp [hstep, r₀]
  let φ : GluedLadderVertex k s (stepLen (r + 1)) → Fin n
    | .base x => f₀ ⟨.base x, by simp⟩
    | .startPriv i j => f₀ ⟨.startPriv i j, by simp⟩
    | .rung i p j =>
      if hi : i = r₀ then
        if hp : p.1 < ℓ - 2 then
          f₀ ⟨.rung r₀ ⟨p.1, by rw [hstep_r0]; omega⟩ j, by simp⟩
        else (ψ j).1
      else
        f₀ ⟨.rung i ⟨p.1, Nat.lt_of_lt_of_eq p.isLt (congrArg (· - 1) (by
          have hne : i.1 ≠ r := fun h ↦ hi (Fin.ext h)
          rw [hstep, hstep]; split_ifs <;> first | rfl | omega))⟩ j, by simp⟩
    | .term i => if hi : i = r₀ then w else f₀ ⟨.term i, fun h ↦ hi (GluedLadderVertex.term.inj h)⟩
  let g₀ (t : Fin n) : GluedLadderVertex k s (stepLen r) → Fin n :=
    fun u ↦ if hu : u = .term r₀ then t else f₀ ⟨u, hu⟩
  rcases hTne with ⟨t₀, ht₀⟩
  have h_inl_agree : ∀ (i : Fin (s.choose 2)) (q₁ : Fin (stepLen (r + 1) i))
      (q₀ : Fin (stepLen r i)) (j' : Fin (k - 1)) (t : Fin n),
      q₁.1 = q₀.1 → (i = r₀ → q₁.1 < ℓ - 1) →
      φ (ladderEmbed k s (stepLen (r + 1)) i (Sum.inl (q₁, j'))) =
        g₀ t (ladderEmbed k s (stepLen r) i (Sum.inl (q₀, j'))) := by
    intro i q₁ q₀ j' t hq hq_lt
    by_cases hq0 : q₁.1 = 0
    · have hq0' : q₀.1 = 0 := hq ▸ hq0
      by_cases hj1 : j'.1 < k - 3
      · rw [ladderEmbed_inl_zero_lt hq0 hj1, ladderEmbed_inl_zero_lt hq0' hj1]; simp [φ, g₀]
      · by_cases hj2 : j'.1 = k - 3
        · rw [ladderEmbed_inl_zero_fst hq0 hj2, ladderEmbed_inl_zero_fst hq0' hj2]; simp [φ, g₀]
        · have hj3 : j'.1 = k - 2 := by have := j'.isLt; omega
          rw [ladderEmbed_inl_zero_snd hk hq0 hj3, ladderEmbed_inl_zero_snd hk hq0' hj3]
          simp [φ, g₀]
    · have hq0' : 0 < q₀.1 := by omega
      rw [ladderEmbed_inl_pos (by omega), ladderEmbed_inl_pos hq0']
      by_cases hi : i = r₀
      · subst hi
        have hlt2 : q₁.1 - 1 < ℓ - 2 := by have := hq_lt rfl; omega
        have hne_term : (GluedLadderVertex.rung r₀
            ⟨q₀.1 - 1, Nat.sub_lt_sub_right hq0' q₀.isLt⟩ j' :
            GluedLadderVertex k s (stepLen r)) ≠ GluedLadderVertex.term r₀ := by simp
        dsimp only [φ, g₀]
        rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true hlt2),
          dite_eq_right_of_eq_false (eq_false hne_term)]
        exact congrArg f₀ (Subtype.ext (congrArg (fun p ↦ GluedLadderVertex.rung r₀ p j')
          (Fin.ext (by dsimp; omega))))
      · have hne_term : (GluedLadderVertex.rung i
            ⟨q₀.1 - 1, Nat.sub_lt_sub_right hq0' q₀.isLt⟩ j' :
            GluedLadderVertex k s (stepLen r)) ≠ GluedLadderVertex.term r₀ := by simp
        dsimp only [φ, g₀]
        rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hne_term)]
        exact congrArg f₀ (Subtype.ext (congrArg (fun p ↦ GluedLadderVertex.rung i p j')
          (Fin.ext (by dsimp; omega))))
  refine (isHomFree_iff.mp hHfree) φ (isHom_iff.mpr fun e₁ he₁ ↦ ?_)
  rcases (mem_edges_gluedLadder_iff hk h_pos1).mp he₁ with ⟨i, e₀, he₀, rfl⟩
  rw [image_image]
  by_cases hi : i = r₀
  · subst hi
    rw [mem_edges_ladder_iff (by omega) (h_pos1 r₀)] at he₀
    rcases he₀ with ⟨p, j, rfl⟩ | rfl
    · have hp_lt : p.1 < ℓ - 1 := Nat.lt_of_lt_of_eq p.isLt (congrArg (· - 1) hstep_r1)
      by_cases hp : p.1 < ℓ - 2
      · let e₀' : Finset ((Fin (stepLen r r₀) × Fin (k - 1)) ⊕ Unit) :=
          insert (Sum.inl (⟨p.1 + 1, by rw [hstep_r0]; omega⟩, j))
            (ladderRung k (stepLen r r₀) ⟨p.1, by rw [hstep_r0]; omega⟩)
        have he₀' : e₀' ∈ (ladder k (stepLen r r₀)).edges :=
          (mem_edges_ladder_iff (by omega) (h_pos0 r₀)).mpr
            (Or.inl ⟨⟨p.1, by rw [hstep_r0]; omega⟩, j, rfl⟩)
        have he_img : e₀'.image (g₀ t₀ ∘ ladderEmbed k s (stepLen r) r₀) ∈ H.edges := by
          rw [← image_image]
          exact (isHom_iff.mp (hhom t₀ ht₀)) _
            ((mem_edges_gluedLadder_iff hk h_pos0).mpr ⟨r₀, e₀', he₀', rfl⟩)
        convert he_img using 1
        ext z
        simp only [mem_image, mem_insert, mem_ladderRung_iff, Function.comp_apply, e₀']
        constructor
        · rintro ⟨v, rfl | ⟨j', rfl⟩, rfl⟩
          · refine ⟨_, Or.inl rfl, ?_⟩
            exact (h_inl_agree r₀ _ _ j t₀ rfl (fun _ ↦ by dsimp; omega)).symm
          · refine ⟨_, Or.inr ⟨j', rfl⟩, ?_⟩
            exact (h_inl_agree r₀ _ _ j' t₀ rfl (fun _ ↦ by dsimp; omega)).symm
        · rintro ⟨v, rfl | ⟨j', rfl⟩, rfl⟩
          · refine ⟨_, Or.inl rfl, ?_⟩
            exact h_inl_agree r₀ _ _ j t₀ rfl (fun _ ↦ by dsimp; omega)
          · refine ⟨_, Or.inr ⟨j', rfl⟩, ?_⟩
            exact h_inl_agree r₀ _ _ j' t₀ rfl (fun _ ↦ by dsimp; omega)
      · have hp_eq : p.1 = ℓ - 2 := by omega
        let t : Fin n := (ψ j).1
        have htT : t ∈ T := hST (ψ j).2
        let e₀' : Finset ((Fin (stepLen r r₀) × Fin (k - 1)) ⊕ Unit) :=
          insert (Sum.inr ())
            (ladderRung k (stepLen r r₀) ⟨stepLen r r₀ - 1, Nat.sub_lt (h_pos0 r₀) Nat.one_pos⟩)
        have he₀' : e₀' ∈ (ladder k (stepLen r r₀)).edges :=
          (mem_edges_ladder_iff (by omega) (h_pos0 r₀)).mpr (Or.inr rfl)
        have he_img : e₀'.image (g₀ t ∘ ladderEmbed k s (stepLen r) r₀) ∈ H.edges := by
          rw [← image_image]
          exact (isHom_iff.mp (hhom t htT)) _
            ((mem_edges_gluedLadder_iff hk h_pos0).mpr ⟨r₀, e₀', he₀', rfl⟩)
        convert he_img using 1
        ext z
        simp only [mem_image, mem_insert, mem_ladderRung_iff, Function.comp_apply, e₀']
        have h_next : φ (ladderEmbed k s (stepLen (r + 1)) r₀
            (Sum.inl (⟨p.1 + 1, Nat.add_lt_of_lt_sub p.isLt⟩, j))) = t := by
          rw [ladderEmbed_inl_pos (by dsimp; omega)]
          dsimp only [φ]
          have hnot_lt : ¬ (p.1 + 1 - 1 < ℓ - 2) := by omega
          rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_right_of_eq_false (eq_false hnot_lt)]
        have h_term : g₀ t (ladderEmbed k s (stepLen r) r₀ (Sum.inr ())) = t := by
          rw [ladderEmbed_inr]; simp [g₀]
        constructor
        · rintro ⟨v, rfl | ⟨j', rfl⟩, rfl⟩
          · exact ⟨Sum.inr (), Or.inl rfl, h_term.trans h_next.symm⟩
          · refine ⟨_, Or.inr ⟨j', rfl⟩, ?_⟩
            exact (h_inl_agree r₀ _ _ j' t (by dsimp; rw [hstep_r0]; omega)
              (fun _ ↦ by dsimp; omega)).symm
        · rintro ⟨v, rfl | ⟨j', rfl⟩, rfl⟩
          · exact ⟨_, Or.inl rfl, h_next.trans h_term.symm⟩
          · refine ⟨_, Or.inr ⟨j', rfl⟩, ?_⟩
            exact h_inl_agree r₀ _ _ j' t (by dsimp; rw [hstep_r0]; omega)
              (fun _ ↦ by dsimp; omega)
    · have himg : (insert (Sum.inr ())
          (ladderRung k (stepLen (r + 1) r₀)
            ⟨stepLen (r + 1) r₀ - 1, Nat.sub_lt (h_pos1 r₀) Nat.one_pos⟩)).image
          (φ ∘ ladderEmbed k s (stepLen (r + 1)) r₀) = insert w S := by
        ext z
        simp only [mem_image, mem_insert, mem_ladderRung_iff, Function.comp_apply]
        have h_last : ∀ j' : Fin (k - 1),
            φ (ladderEmbed k s (stepLen (r + 1)) r₀ (Sum.inl
              (⟨stepLen (r + 1) r₀ - 1, Nat.sub_lt (h_pos1 r₀) Nat.one_pos⟩, j'))) =
            (ψ j').1 := fun j' ↦ by
          rw [ladderEmbed_inl_pos (by dsimp; rw [hstep_r1]; omega)]
          dsimp only [φ]
          have hnot_lt : ¬ (stepLen (r + 1) r₀ - 1 - 1 < ℓ - 2) := by rw [hstep_r1]; omega
          rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_right_of_eq_false (eq_false hnot_lt)]
        constructor
        · rintro ⟨v, rfl | ⟨j', rfl⟩, rfl⟩
          · rw [ladderEmbed_inr]; left; simp [φ]
          · rw [h_last j']; right; exact (ψ j').2
        · rintro (rfl | hzS)
          · refine ⟨Sum.inr (), Or.inl rfl, ?_⟩; rw [ladderEmbed_inr]; simp [φ]
          · refine ⟨Sum.inl (_, ψ.symm ⟨z, hzS⟩), Or.inr ⟨ψ.symm ⟨z, hzS⟩, rfl⟩, ?_⟩
            rw [h_last]; simp
      rw [himg, he_eq]; exact heH
  · have h_len_eq : stepLen (r + 1) i = stepLen r i := by
      have hne : i.1 ≠ r := fun h ↦ hi (Fin.ext h)
      rw [hstep, hstep]; split_ifs <;> first | rfl | omega
    have h_inr_agree : φ (ladderEmbed k s (stepLen (r + 1)) i (Sum.inr ())) =
        g₀ t₀ (ladderEmbed k s (stepLen r) i (Sum.inr ())) := by
      rw [ladderEmbed_inr, ladderEmbed_inr]; simp [φ, g₀, hi]
    rw [mem_edges_ladder_iff (by omega) (h_pos1 i)] at he₀
    rcases he₀ with ⟨p, j, rfl⟩ | rfl
    · let e₀' : Finset ((Fin (stepLen r i) × Fin (k - 1)) ⊕ Unit) :=
        insert (Sum.inl (⟨p.1 + 1, by have := p.isLt; omega⟩, j))
          (ladderRung k (stepLen r i) ⟨p.1, by have := p.isLt; omega⟩)
      have he₀' : e₀' ∈ (ladder k (stepLen r i)).edges :=
        (mem_edges_ladder_iff (by omega) (h_pos0 i)).mpr
          (Or.inl ⟨⟨p.1, by have := p.isLt; omega⟩, j, rfl⟩)
      have he_img : e₀'.image (g₀ t₀ ∘ ladderEmbed k s (stepLen r) i) ∈ H.edges := by
        rw [← image_image]
        exact (isHom_iff.mp (hhom t₀ ht₀)) _
          ((mem_edges_gluedLadder_iff hk h_pos0).mpr ⟨i, e₀', he₀', rfl⟩)
      convert he_img using 1
      ext z
      simp only [mem_image, mem_insert, mem_ladderRung_iff, Function.comp_apply, e₀']
      constructor
      · rintro ⟨v, rfl | ⟨j', rfl⟩, rfl⟩
        · exact ⟨_, Or.inl rfl, (h_inl_agree i _ _ j t₀ rfl (fun h ↦ absurd h hi)).symm⟩
        · exact ⟨_, Or.inr ⟨j', rfl⟩, (h_inl_agree i _ _ j' t₀ rfl (fun h ↦ absurd h hi)).symm⟩
      · rintro ⟨v, rfl | ⟨j', rfl⟩, rfl⟩
        · exact ⟨_, Or.inl rfl, h_inl_agree i _ _ j t₀ rfl (fun h ↦ absurd h hi)⟩
        · exact ⟨_, Or.inr ⟨j', rfl⟩, h_inl_agree i _ _ j' t₀ rfl (fun h ↦ absurd h hi)⟩
    · let e₀' : Finset ((Fin (stepLen r i) × Fin (k - 1)) ⊕ Unit) :=
        insert (Sum.inr ())
          (ladderRung k (stepLen r i) ⟨stepLen r i - 1, Nat.sub_lt (h_pos0 i) Nat.one_pos⟩)
      have he₀' : e₀' ∈ (ladder k (stepLen r i)).edges :=
        (mem_edges_ladder_iff (by omega) (h_pos0 i)).mpr (Or.inr rfl)
      have he_img : e₀'.image (g₀ t₀ ∘ ladderEmbed k s (stepLen r) i) ∈ H.edges := by
        rw [← image_image]
        exact (isHom_iff.mp (hhom t₀ ht₀)) _
          ((mem_edges_gluedLadder_iff hk h_pos0).mpr ⟨i, e₀', he₀', rfl⟩)
      convert he_img using 1
      ext z
      simp only [mem_image, mem_insert, mem_ladderRung_iff, Function.comp_apply, e₀']
      constructor
      · rintro ⟨v, rfl | ⟨j', rfl⟩, rfl⟩
        · exact ⟨_, Or.inl rfl, h_inr_agree.symm⟩
        · exact ⟨_, Or.inr ⟨j', rfl⟩,
            (h_inl_agree i _ _ j' t₀ (by dsimp; omega) (fun h ↦ absurd h hi)).symm⟩
      · rintro ⟨v, rfl | ⟨j', rfl⟩, rfl⟩
        · exact ⟨_, Or.inl rfl, h_inr_agree⟩
        · exact ⟨_, Or.inr ⟨j', rfl⟩,
            h_inl_agree i _ _ j' t₀ (by dsimp; omega) (fun h ↦ absurd h hi)⟩

private def embedGLSucc (k s ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hk : 3 ≤ k) :
    GluedLadderVertex k s (fun _ ↦ ℓ) → GluedLadderVertex k s (fun _ ↦ ℓ + 1)
  | .base x => .base x
  | .startPriv r j => .startPriv r j
  | .rung r i j => .rung r ⟨i.1, by omega⟩ j
  | .term r => .rung r ⟨ℓ - 1, by omega⟩ ⟨0, by omega⟩

private lemma embedGLSucc_injective {k s ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hk : 3 ≤ k) :
    Function.Injective (embedGLSucc k s ℓ hℓ hk) := by
  intro x₁ x₂ hEq
  cases x₁ <;> cases x₂ <;> dsimp only [embedGLSucc] at hEq <;>
    first
    | exact congrArg GluedLadderVertex.base (GluedLadderVertex.base.inj hEq)
    | (rcases GluedLadderVertex.startPriv.inj hEq with ⟨rfl, rfl⟩; rfl)
    | (rcases GluedLadderVertex.rung.inj hEq with ⟨rfl, hi, hj⟩; cases hj;
        exact congrArg (fun a ↦ GluedLadderVertex.rung _ a _)
          (Fin.ext (by simpa using congrArg Fin.val (eq_of_heq hi))))
    | (rcases GluedLadderVertex.rung.inj hEq with ⟨rfl, hi, _⟩;
        have hv := congrArg Fin.val (eq_of_heq hi); dsimp at hv; omega)
    | exact congrArg GluedLadderVertex.term (GluedLadderVertex.rung.inj hEq).1
    | cases hEq

private lemma embedGLSucc_edge_form {k s ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ)
    {e : Finset (GluedLadderVertex k s (fun _ ↦ ℓ))}
    (he : e ∈ (uniformGluedLadder k s ℓ).edges) :
    ∃ (r' : Fin (s.choose 2)) (i : Fin ℓ) (j : Fin (k - 1)),
      e.image (embedGLSucc k s ℓ hℓ hk) =
        insert (ladderEmbed k s (fun _ ↦ ℓ + 1) r' (Sum.inl (⟨i.1 + 1, by omega⟩, j)))
          ((ladderRung k (ℓ + 1) ⟨i.1, by omega⟩).image
            (ladderEmbed k s (fun _ ↦ ℓ + 1) r')) := by
  rw [mem_edges_uniformGluedLadder_iff hk hℓ] at he
  rcases he with ⟨r', e₀, he₀, rfl⟩
  rw [mem_edges_ladder_iff (by omega) hℓ] at he₀
  have h_inl : ∀ (q₁ : Fin ℓ) (q₂ : Fin (ℓ + 1)) (j' : Fin (k - 1)), q₁.1 = q₂.1 →
      embedGLSucc k s ℓ hℓ hk (ladderEmbed k s (fun _ ↦ ℓ) r' (Sum.inl (q₁, j'))) =
        ladderEmbed k s (fun _ ↦ ℓ + 1) r' (Sum.inl (q₂, j')) := by
    intro q₁ q₂ j' hq
    by_cases hq0 : q₁.1 = 0
    · have hq0' : q₂.1 = 0 := hq ▸ hq0
      by_cases hj1 : j'.1 < k - 3
      · rw [ladderEmbed_inl_zero_lt hq0 hj1, ladderEmbed_inl_zero_lt hq0' hj1]; rfl
      · by_cases hj2 : j'.1 = k - 3
        · rw [ladderEmbed_inl_zero_fst hq0 hj2, ladderEmbed_inl_zero_fst hq0' hj2]; rfl
        · have hj3 : j'.1 = k - 2 := by have := j'.isLt; omega
          rw [ladderEmbed_inl_zero_snd hk hq0 hj3, ladderEmbed_inl_zero_snd hk hq0' hj3]; rfl
    · rw [ladderEmbed_inl_pos (by omega), ladderEmbed_inl_pos (by omega)]
      dsimp only [embedGLSucc]
      congr 1; exact Fin.ext (by dsimp; omega)
  rcases he₀ with ⟨p, j, rfl⟩ | rfl
  · refine ⟨r', ⟨p.1, by omega⟩, j, ?_⟩
    rw [image_image]; ext z
    simp only [mem_image, mem_insert, mem_ladderRung_iff, Function.comp_apply]
    constructor
    · rintro ⟨v, rfl | ⟨j', rfl⟩, rfl⟩
      · left; exact h_inl _ _ j rfl
      · right; refine ⟨_, ⟨j', rfl⟩, (h_inl _ _ j' rfl).symm⟩
    · rintro (rfl | ⟨v, ⟨j', rfl⟩, rfl⟩)
      · refine ⟨_, Or.inl rfl, h_inl _ _ j rfl⟩
      · refine ⟨_, Or.inr ⟨j', rfl⟩, h_inl _ _ j' rfl⟩
  · refine ⟨r', ⟨ℓ - 1, by omega⟩, ⟨0, by omega⟩, ?_⟩
    rw [image_image]; ext z
    simp only [mem_image, mem_insert, mem_ladderRung_iff, Function.comp_apply]
    have h_term : embedGLSucc k s ℓ hℓ hk (ladderEmbed k s (fun _ ↦ ℓ) r' (Sum.inr ())) =
        ladderEmbed k s (fun _ ↦ ℓ + 1) r' (Sum.inl (⟨ℓ - 1 + 1, by omega⟩, ⟨0, by omega⟩)) := by
      rw [ladderEmbed_inr, ladderEmbed_inl_pos (by dsimp; omega)]
      rfl
    constructor
    · rintro ⟨v, rfl | ⟨j', rfl⟩, rfl⟩
      · left; exact h_term
      · right; refine ⟨_, ⟨j', rfl⟩, (h_inl _ _ j' rfl).symm⟩
    · rintro (rfl | ⟨v, ⟨j', rfl⟩, rfl⟩)
      · exact ⟨Sum.inr (), Or.inl rfl, h_term⟩
      · exact ⟨_, Or.inr ⟨j', rfl⟩, h_inl _ _ j' rfl⟩

private lemma not_embeds_augmented_gluedLadder {k s ℓ n m : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ)
    (H : UniformHypergraph k (Fin n))
    (hGL_free : ¬ (uniformGluedLadder k s ℓ).Embeds H)
    (T : Finset (Fin n)) (ι : Fin (k * m) → Fin n) (hι_inj : Function.Injective ι)
    (hι_mem : ∀ x, ι x ∈ T)
    (hno_sub : ∀ S ⊆ T, #S = k - 1 → ∀ e ∈ H.edges, ¬ S ⊆ e) :
    let E_add : Finset (Finset (Fin n)) := (balancedPartite k (k * m)).edges.image (Finset.image ι)
    let H' : UniformHypergraph k (Fin n) :=
      ⟨H.edges ∪ E_add, fun e he ↦ by
        rcases mem_union.mp he with heH | heA
        · exact H.edge_card e heH
        · rcases mem_image.mp heA with ⟨e₀, he₀, rfl⟩
          rw [card_image_of_injective _ hι_inj]
          exact (balancedPartite k (k * m)).edge_card e₀ he₀⟩
    ¬ (uniformGluedLadder k s (ℓ + 1)).Embeds H' := by
  classical
  intro E_add H' hemb
  rcases embeds_iff.mp hemb with ⟨g, hg⟩
  rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
  let color (v : Fin n) : Fin k :=
    if h : ∃ x : Fin (k * m), ι x = v then ⟨h.choose.1 % k, Nat.mod_lt _ (by omega)⟩
    else ⟨0, by omega⟩
  have hcolor_ι : ∀ x : Fin (k * m), color (ι x) = ⟨x.1 % k, Nat.mod_lt _ (by omega)⟩ := by
    intro x
    have hex : ∃ y : Fin (k * m), ι y = ι x := ⟨x, rfl⟩
    simp only [color, hex, ↓reduceDIte]
    exact Fin.ext (congrArg (fun y : Fin (k * m) ↦ y.1 % k) (hι_inj hex.choose_spec))
  have hEadd_prop : ∀ e ∈ E_add, e ⊆ T ∧ Set.InjOn color (e : Set (Fin n)) := fun e he ↦ by
    rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
    have he₀p := (mem_edges_balancedPartite_iff.mp he₀).2
    refine ⟨fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ hceq ↦ ?_⟩
    · rcases mem_image.mp hv with ⟨x, _, rfl⟩; exact hι_mem x
    · rcases mem_image.mp hv₁ with ⟨x₁, hx₁, rfl⟩
      rcases mem_image.mp hv₂ with ⟨x₂, hx₂, rfl⟩
      rw [hcolor_ι x₁, hcolor_ι x₂] at hceq
      exact congrArg ι (he₀p hx₁ hx₂ (congrArg Fin.val hceq))
  have hnot_hom : ¬ (uniformGluedLadder k s ℓ).IsHom H (g ∘ embedGLSucc k s ℓ hℓ hk) := by
    intro hhom
    exact hGL_free (embeds_iff.mpr ⟨g ∘ embedGLSucc k s ℓ hℓ hk,
      isEmbed_iff.mpr ⟨hginj.comp (embedGLSucc_injective hℓ hk), hhom⟩⟩)
  rw [isHom_iff] at hnot_hom; push Not at hnot_hom
  rcases hnot_hom with ⟨e₀, he₀, he₀_not⟩
  rw [← image_image] at he₀_not
  rcases embedGLSucc_edge_form hk hℓ he₀ with ⟨r', i, j₀, himg⟩
  rw [himg] at he₀_not
  let emb := ladderEmbed k s (fun _ ↦ ℓ + 1) r'
  have hemb_inj : Function.Injective (g ∘ emb) :=
    hginj.comp (ladderEmbed_injective hk (fun _ ↦ ℓ + 1) r')
  let edgeOf : Fin (k - 1) → Finset (GluedLadderVertex k s (fun _ ↦ ℓ + 1)) := fun j ↦
    insert (emb (Sum.inl (⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩, j)))
      ((ladderRung k (ℓ + 1) ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩).image emb)
  have hedgeOf_mem : ∀ j : Fin (k - 1), edgeOf j ∈ (uniformGluedLadder k s (ℓ + 1)).edges :=
    fun j ↦ (mem_edges_uniformGluedLadder_iff hk (by omega)).mpr ⟨r',
      insert (Sum.inl (⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩, j))
        (ladderRung k (ℓ + 1) ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩),
      (mem_edges_ladder_iff (by omega) (by omega)).mpr (Or.inl ⟨i, j, rfl⟩),
      by rw [image_insert]⟩
  let S' : Finset (Fin n) := ((ladderRung k (ℓ + 1) ⟨i.1, by omega⟩).image emb).image g
  have hS'_card : #S' = k - 1 := by
    dsimp only [S']
    rw [image_image, card_image_of_injective _ hemb_inj, ladderRung_def,
      card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2), card_univ,
      Fintype.card_fin]
  have he₀_add : (edgeOf j₀).image g ∈ E_add := by
    have hmemH' : (edgeOf j₀).image g ∈ H'.edges := (isHom_iff.mp hghom) _ (hedgeOf_mem j₀)
    rcases mem_union.mp hmemH' with hH | hA
    · exact absurd hH (by simpa [edgeOf, emb] using he₀_not)
    · exact hA
  have hS'_sub_ej : ∀ j : Fin (k - 1), S' ⊆ (edgeOf j).image g := fun j ↦ by
    dsimp only [S', edgeOf]; rw [image_image, image_insert]
    intro v hv; exact mem_insert_of_mem (by rw [image_image]; exact hv)
  have hS'_T : S' ⊆ T := (hS'_sub_ej j₀).trans (hEadd_prop _ he₀_add).1
  have hS'_inj : Set.InjOn color (S' : Set (Fin n)) :=
    (hEadd_prop _ he₀_add).2.mono (by exact_mod_cast hS'_sub_ej j₀)
  have hv_prop : ∀ j : Fin (k - 1),
      let v := g (emb (Sum.inl (⟨i.1 + 1, by omega⟩, j)))
      v ∈ T ∧ color v ∉ S'.image color := fun j ↦ by
    have hmemH' : (edgeOf j).image g ∈ H'.edges := (isHom_iff.mp hghom) _ (hedgeOf_mem j)
    have h_notH : (edgeOf j).image g ∉ H.edges := fun hH ↦
      hno_sub S' hS'_T hS'_card _ hH (hS'_sub_ej j)
    have hA : (edgeOf j).image g ∈ E_add :=
      Or.elim (mem_union.mp hmemH') (fun hH ↦ absurd hH h_notH) id
    have hv_mem : g (emb (Sum.inl (⟨i.1 + 1, by omega⟩, j))) ∈ (edgeOf j).image g :=
      mem_image_of_mem _ (mem_insert_self _ _)
    refine ⟨(hEadd_prop _ hA).1 hv_mem, fun hc ↦ ?_⟩
    rcases mem_image.mp hc with ⟨w, hwS, hcw⟩
    have hw_mem : w ∈ (edgeOf j).image g := hS'_sub_ej j hwS
    have hne : g (emb (Sum.inl (⟨i.1 + 1, by omega⟩, j))) ≠ w := by
      intro hEq
      rcases mem_image.mp hwS with ⟨u, hu, huw⟩
      rcases mem_image.mp hu with ⟨x, hxR, rfl⟩
      have hx_eq := hemb_inj (hEq.trans huw.symm)
      rw [← hx_eq] at hxR
      rcases mem_ladderRung_iff.mp hxR with ⟨_, hcontra⟩
      have hv0 := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hcontra)).1
      simp at hv0
    exact hne ((hEadd_prop _ hA).2 hv_mem hw_mem hcw.symm)
  have hcomp_card : #((univ : Finset (Fin k)) \ S'.image color) ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_image_of_injOn hS'_inj, hS'_card]
    omega
  let v₀ := g (emb (Sum.inl (⟨i.1 + 1, by omega⟩, ⟨0, by omega⟩)))
  let v₁ := g (emb (Sum.inl (⟨i.1 + 1, by omega⟩, ⟨1, by omega⟩)))
  have hc_eq : color v₀ = color v₁ := card_le_one.mp hcomp_card (color v₀)
    (mem_sdiff.mpr ⟨mem_univ _, (hv_prop ⟨0, by omega⟩).2⟩) (color v₁)
    (mem_sdiff.mpr ⟨mem_univ _, (hv_prop ⟨1, by omega⟩).2⟩)
  have hv_ne : v₀ ≠ v₁ := fun hEq ↦ by
    have := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj (hemb_inj hEq))).2
    simp at this
  let R_next : Finset (Fin n) := ((ladderRung k (ℓ + 1) ⟨i.1 + 1, by omega⟩).image emb).image g
  have hR_card : #R_next = k - 1 := by
    dsimp only [R_next]
    rw [image_image, card_image_of_injective _ hemb_inj, ladderRung_def,
      card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2), card_univ,
      Fintype.card_fin]
  have hR_T : R_next ⊆ T := fun z hz ↦ by
    dsimp only [R_next] at hz
    rw [image_image] at hz; rcases mem_image.mp hz with ⟨x, hxR, rfl⟩
    rcases mem_ladderRung_iff.mp hxR with ⟨j', rfl⟩
    exact (hv_prop j').1
  have hv₀_mem : v₀ ∈ R_next := by
    dsimp only [R_next]; rw [image_image]
    exact mem_image_of_mem _ (mem_ladderRung_iff.mpr ⟨⟨0, by omega⟩, rfl⟩)
  have hv₁_mem : v₁ ∈ R_next := by
    dsimp only [R_next]; rw [image_image]
    exact mem_image_of_mem _ (mem_ladderRung_iff.mpr ⟨⟨1, by omega⟩, rfl⟩)
  let e_next₀ : Finset ((Fin (ℓ + 1) × Fin (k - 1)) ⊕ Unit) :=
    if hlt : i.1 + 1 < ℓ then
      insert (Sum.inl (⟨i.1 + 2, by omega⟩, ⟨0, by omega⟩))
        (ladderRung k (ℓ + 1) ⟨i.1 + 1, by omega⟩)
    else
      insert (Sum.inr ()) (ladderRung k (ℓ + 1) ⟨i.1 + 1, by omega⟩)
  have he_next₀ : e_next₀ ∈ (ladder k (ℓ + 1)).edges := by
    dsimp only [e_next₀]; split_ifs with hlt
    · exact (mem_edges_ladder_iff (by omega) (by omega)).mpr
        (Or.inl ⟨⟨i.1 + 1, by omega⟩, ⟨0, by omega⟩, rfl⟩)
    · have hi_eq : i.1 + 1 = (ℓ + 1) - 1 := by omega
      rw [mem_edges_ladder_iff (by omega) (by omega)]; right
      congr 2; exact Fin.ext hi_eq
  have he_next : (e_next₀.image emb).image g ∈ H'.edges := (isHom_iff.mp hghom) _
    ((mem_edges_uniformGluedLadder_iff hk (by omega)).mpr ⟨r', e_next₀, he_next₀, rfl⟩)
  have hR_sub : R_next ⊆ (e_next₀.image emb).image g := fun z hz ↦ by
    dsimp only [R_next] at hz
    rw [image_image] at hz ⊢
    rcases mem_image.mp hz with ⟨x, hxR, rfl⟩
    refine mem_image_of_mem _ ?_
    dsimp only [e_next₀]; split_ifs <;> exact mem_insert_of_mem hxR
  have he_next_add : (e_next₀.image emb).image g ∈ E_add := by
    have hnotH : (e_next₀.image emb).image g ∉ H.edges := fun hH ↦
      hno_sub R_next hR_T hR_card _ hH hR_sub
    exact Or.elim (mem_union.mp he_next) (fun hH ↦ absurd hH hnotH) id
  exact hv_ne ((hEadd_prop _ he_next_add).2 (hR_sub hv₀_mem) (hR_sub hv₁_mem) hc_eq)

private lemma singleTuranDensity_uniformGluedLadder_step {k s ℓ : ℕ}
    (hk : 3 ≤ k) (hks : k < s) (hℓ : 2 ≤ ℓ)
    (ih : singleTuranDensity (uniformGluedLadder k s (ℓ - 1)) <
      singleTuranDensity (uniformGluedLadder k s ℓ)) :
    singleTuranDensity (uniformGluedLadder k s ℓ) <
      singleTuranDensity (uniformGluedLadder k s (ℓ + 1)) := by
  classical
  let N := s.choose 2
  have hN : 1 ≤ N := by
    have : 4 ≤ s := by omega
    calc 1 ≤ (2 : ℕ).choose 2 := by decide
      _ ≤ s.choose 2 := Nat.choose_le_choose 2 (by omega)
  let stepLen (r : ℕ) (i : Fin N) : ℕ := if i.1 < r then ℓ else ℓ - 1
  have hstep0 : stepLen 0 = fun _ ↦ ℓ - 1 := by funext i; simp [stepLen]
  have hstepN : stepLen N = fun _ ↦ ℓ := by funext i; simp [stepLen, i.isLt]
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun r ↦
    singleTuranDensity (gluedLadder k s (stepLen r)) < singleTuranDensity (uniformGluedLadder k s ℓ)
  have h0S : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by
    rw [hstep0, ← uniformGluedLadder_def]; exact ih⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  let r : ℕ := S.max' hSne
  have hrS : r ∈ S := max'_mem S hSne
  have hr_le : r ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hrS).1)
  have hr_lt_dens : singleTuranDensity (gluedLadder k s (stepLen r)) <
      singleTuranDensity (uniformGluedLadder k s ℓ) := (mem_filter.mp hrS).2
  have hr_ne_N : r ≠ N := fun hEq ↦ by
    rw [hEq, hstepN, ← uniformGluedLadder_def] at hr_lt_dens
    exact lt_irrefl _ hr_lt_dens
  have hr : r < N := lt_of_le_of_ne hr_le hr_ne_N
  have hr1_not : r + 1 ∉ S := fun hmem ↦ by
    have := le_max' S (r + 1) hmem; omega
  have hr1_ge : singleTuranDensity (uniformGluedLadder k s ℓ) ≤
      singleTuranDensity (gluedLadder k s (stepLen (r + 1))) := by
    by_contra hlt; push Not at hlt
    exact hr1_not (mem_filter.mpr ⟨mem_range.mpr (by omega), hlt⟩)
  have hr1_le : singleTuranDensity (gluedLadder k s (stepLen (r + 1))) ≤
      singleTuranDensity (uniformGluedLadder k s ℓ) := by
    rw [uniformGluedLadder_def]
    exact singleTuranDensity_mono_of_embeds (gluedLadder_embeds_of_le (stepLen_pos hℓ (r + 1))
      fun i ↦ by dsimp only [stepLen]; split_ifs <;> omega)
  let F₀ := gluedLadder k s (stepLen r)
  let F₁ := gluedLadder k s (stepLen (r + 1))
  have hpi1 : singleTuranDensity F₁ = singleTuranDensity (uniformGluedLadder k s ℓ) :=
    le_antisymm hr1_le hr1_ge
  let π₀ := singleTuranDensity F₀
  let π₁ := singleTuranDensity F₁
  have hη : 0 < π₁ - π₀ := by dsimp only [π₀, π₁]; rw [hpi1]; linarith
  obtain ⟨ε₁, hε₁, n₀, hsup⟩ := exists_embeds_blowupVertex_ceil.{0} F₀ (half_pos hη)
  let ε₂ : ℝ := (ε₁ / ((k : ℝ) + 1)) ^ k / 2
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_singleTuranNumber_div_choose (uniformGluedLadder k s (ℓ + 1))) ε₂ hε₂
  let M_n : ℕ := Nat.ceil ((k : ℝ) * ((k : ℝ) + 1) / ε₁)
  let n : ℕ := max (max n₀ n₁) (max k M_n)
  have hn_n₀ : n₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_n₁ : n₁ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn_k : k ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn_M : M_n ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn_k
  have hF₁_ne : F₁.edges.Nonempty := gluedLadder_nonempty_edges hk hks (stepLen_pos hℓ (r + 1))
  have hF₁_empty : F₁.IsHomFree (empty k (Fin n)) := isHomFree_iff.mpr fun φ hφ ↦ by
    rcases hF₁_ne with ⟨e, he⟩
    have hedge := (isHom_iff.mp hφ) e he
    rw [edges_empty] at hedge; exact notMem_empty _ hedge
  obtain ⟨H, hHfree, hHcard⟩ := exists_isHomFree_card_edges_eq_homTuranNumber hF₁_empty
  have hH_ge_π₁ : π₁ * (n.choose k : ℝ) ≤ (#H.edges : ℝ) := by
    have hle := homTuranDensity_le_homTuranNumber_div_choose F₁ hn_k
    rw [homTuranDensity_eq_singleTuranDensity] at hle
    rw [hHcard]
    exact (le_div_iff₀ hchoose_pos).mp hle
  have hH_ge_sup : (π₀ + (π₁ - π₀) / 2) * (n.choose k : ℝ) ≤ (#H.edges : ℝ) := by
    have hlt : π₀ + (π₁ - π₀) / 2 ≤ π₁ := by linarith
    exact (mul_le_mul_of_nonneg_right hlt hchoose_pos.le).trans hH_ge_π₁
  let r₀ : Fin N := ⟨r, hr⟩
  have hblow_emb : (F₀.blowupVertex (.term r₀) ⌈ε₁ * (n : ℝ)⌉₊).Embeds H := by
    have h := hsup (.term r₀) H (by simpa only [Fintype.card_fin] using hn_n₀)
      (by simpa only [Fintype.card_fin] using hH_ge_sup)
    rwa [Fintype.card_fin] at h
  obtain ⟨f₀, T, _, hTcard, _, hThom⟩ := exists_of_embeds_blowupVertex hblow_emb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hn_k)
  have hεn_ge : (k : ℝ) * ((k : ℝ) + 1) ≤ ε₁ * (n : ℝ) := by
    have h1 : (k : ℝ) * ((k : ℝ) + 1) / ε₁ ≤ (M_n : ℝ) := Nat.le_ceil _
    have h2 : (M_n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_M
    exact (div_le_iff₀ hε₁).mp (h1.trans h2) |>.trans_eq (mul_comm _ _)
  have hT_ge : k * (k + 1) ≤ #T := by
    rw [hTcard]; exact_mod_cast (by
      have hceil : (k * (k + 1) : ℝ) ≤ (⌈ε₁ * (n : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast hεn_ge.trans (Nat.le_ceil _)
      exact_mod_cast hceil : (k * (k + 1) : ℕ) ≤ ⌈ε₁ * (n : ℝ)⌉₊)
  have hTne : T.Nonempty := card_pos.mp (by nlinarith)
  have hno_sub :=
    no_subset_of_cloneSet_in_edges hk hℓ hr stepLen (fun _ _ ↦ rfl) H hHfree hTne hThom
  let m : ℕ := #T / k
  have hm_ge : k + 1 ≤ m := by
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; exact hT_ge
  let eT : Fin (#T) ≃ ↥T := (T.equivFinOfCardEq rfl).symm
  let ι : Fin (k * m) → Fin n := fun x ↦
    (eT ⟨x.1, lt_of_lt_of_le x.isLt (Nat.mul_div_le #T k)⟩).1
  have hι_inj : Function.Injective ι := fun x₁ x₂ hEq ↦ by
    have h1 := eT.injective (Subtype.ext hEq)
    exact Fin.ext (congrArg (Fin.val : Fin (#T) → ℕ) h1)
  have hι_mem : ∀ x, ι x ∈ T := fun x ↦ (eT _).2
  let E_add : Finset (Finset (Fin n)) := (balancedPartite k (k * m)).edges.image (Finset.image ι)
  let H' : UniformHypergraph k (Fin n) :=
    ⟨H.edges ∪ E_add, fun e he ↦ by
      rcases mem_union.mp he with heH | heA
      · exact H.edge_card e heH
      · rcases mem_image.mp heA with ⟨e₀, he₀, rfl⟩
        rw [card_image_of_injective _ hι_inj]
        exact (balancedPartite k (k * m)).edge_card e₀ he₀⟩
  have hdisj_add : Disjoint H.edges E_add := disjoint_left.mpr fun e heH heA ↦ by
    rcases mem_image.mp heA with ⟨e₀, he₀, rfl⟩
    have hecard : #(e₀.image ι) = k := by
      rw [card_image_of_injective _ hι_inj]
      exact (balancedPartite k (k * m)).edge_card e₀ he₀
    rcases card_pos.mp (by omega : 0 < #(e₀.image ι)) with ⟨x, hx⟩
    refine hno_sub ((e₀.image ι).erase x) ?_ ?_ (e₀.image ι) heH (erase_subset x _)
    · intro y hy; rcases mem_image.mp (erase_subset x _ hy) with ⟨a, _, rfl⟩; exact hι_mem a
    · rw [card_erase_of_mem hx, hecard]
  have hEadd_card : #E_add = m ^ k := by
    have himg_inj : Function.Injective (Finset.image ι) := fun A B hAB ↦ by
      ext x
      have hx : ι x ∈ A.image ι ↔ ι x ∈ B.image ι := by rw [hAB]
      simpa only [mem_image, hι_inj.eq_iff, exists_eq_right] using hx
    rw [card_image_of_injective _ himg_inj, card_edges_balancedPartite_mul (by omega) m]
  have hH'_card : #H'.edges = #H.edges + m ^ k := by
    change #(H.edges ∪ E_add) = #H.edges + m ^ k
    rw [card_union_of_disjoint hdisj_add, hEadd_card]
  have hF₁_emb_GL : F₁.Embeds (uniformGluedLadder k s ℓ) := by
    have hstep1_le : ∀ i : Fin N, stepLen (r + 1) i ≤ ℓ := fun i ↦ by
      dsimp only [stepLen]; split_ifs <;> omega
    rw [uniformGluedLadder_def]
    exact gluedLadder_embeds_of_le (stepLen_pos hℓ (r + 1)) hstep1_le
  have hGL_free_H : ¬ (uniformGluedLadder k s ℓ).Embeds H := fun hemb ↦ by
    obtain ⟨f, hf⟩ := embeds_iff.mp hF₁_emb_GL
    obtain ⟨g, hg⟩ := embeds_iff.mp hemb
    exact hHfree.not_embeds (hg.comp hf).embeds
  have hGL1_free : ¬ (uniformGluedLadder k s (ℓ + 1)).Embeds H' :=
    not_embeds_augmented_gluedLadder hk (by omega) H hGL_free_H T ι hι_inj hι_mem hno_sub
  have hm_real : ε₁ * (n : ℝ) < ((k : ℝ) + 1) * (m : ℝ) := by
    have hlt_div : #T < k * m + k := by
      have := Nat.lt_mul_div_succ #T (by omega : 0 < k)
      dsimp only [m]; linarith
    have hkm_lt : #T < (k + 1) * m := by nlinarith
    have hT_real : ε₁ * (n : ℝ) ≤ (#T : ℝ) := by
      rw [hTcard]; exact Nat.le_ceil _
    have hkm_real : (#T : ℝ) < ((k : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hkm_lt
    linarith
  have hm_pow_gt : ε₂ * (n.choose k : ℝ) < (m : ℝ) ^ k := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hratio : (ε₁ / ((k : ℝ) + 1)) * (n : ℝ) < (m : ℝ) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hk1_pos]; linarith [mul_comm (m : ℝ) ((k : ℝ) + 1)]
    have hpow1 : (ε₁ / ((k : ℝ) + 1)) ^ k * (n : ℝ) ^ k < (m : ℝ) ^ k := by
      rw [← mul_pow]
      exact pow_lt_pow_left₀ hratio (by positivity) (by omega)
    have hchoose_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
    have hpow_half : ε₂ * (n : ℝ) ^ k < (ε₁ / ((k : ℝ) + 1)) ^ k * (n : ℝ) ^ k := by
      have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
      calc ε₂ * (n : ℝ) ^ k
          = ((ε₁ / ((k : ℝ) + 1)) ^ k * (n : ℝ) ^ k) / 2 := by dsimp only [ε₂]; ring
        _ < (ε₁ / ((k : ℝ) + 1)) ^ k * (n : ℝ) ^ k :=
          half_lt_self (mul_pos (by positivity) hn_pow_pos)
    have hpow_ch : ε₂ * (n.choose k : ℝ) ≤ ε₂ * (n : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hchoose_le hε₂.le
    linarith
  have hH'_gt : (π₁ + ε₂) * (n.choose k : ℝ) < (#H'.edges : ℝ) := by
    have hcast : (#H'.edges : ℝ) = (#H.edges : ℝ) + (m : ℝ) ^ k := by exact_mod_cast hH'_card
    rw [hcast]; linarith
  have h_ex_ge : (#H'.edges : ℝ) ≤ (singleTuranNumber (uniformGluedLadder k s (ℓ + 1)) n : ℝ) := by
    exact_mod_cast card_edges_le_singleTuranNumber hGL1_free
  have hn₁_bound := hn₁ n hn_n₁
  rw [Real.dist_eq, abs_lt] at hn₁_bound
  have hdiv_gt : π₁ + ε₂ <
      (singleTuranNumber (uniformGluedLadder k s (ℓ + 1)) n : ℝ) / (n.choose k : ℝ) := by
    rw [lt_div_iff₀ hchoose_pos]; linarith
  have h_final : π₁ + ε₂ < singleTuranDensity (uniformGluedLadder k s (ℓ + 1)) + ε₂ :=
    lt_trans hdiv_gt (by linarith [hn₁_bound.2])
  dsimp only [π₁] at h_final
  rw [hpi1] at h_final
  linarith

/-- For `3 ≤ k < s` and `1 ≤ ℓ`, `π(GL(s, ℓ)) < π(GL(s, ℓ + 1))`. -/
theorem singleTuranDensity_uniformGluedLadder_lt_succ {k s ℓ : ℕ}
    (hk : 3 ≤ k) (hks : k < s) (hℓ : 1 ≤ ℓ) :
    singleTuranDensity (uniformGluedLadder k s ℓ) <
      singleTuranDensity (uniformGluedLadder k s (ℓ + 1)) := by
  induction ℓ with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hℓ with hm | hm
    · have hm0 : m = 0 := by omega
      subst hm0; exact singleTuranDensity_uniformGluedLadder_one_lt_two hk hks
    · have hm1 : 1 ≤ m := by omega
      exact singleTuranDensity_uniformGluedLadder_step hk hks (by omega : 2 ≤ m + 1) (ih hm1)

/-- For `3 ≤ k < s`, the sequence `ℓ ↦ π(GL(s, ℓ + 1))` is strictly increasing. -/
theorem strictMono_singleTuranDensity_uniformGluedLadder {k s : ℕ} (hk : 3 ≤ k) (hks : k < s) :
    StrictMono (fun ℓ : ℕ ↦ singleTuranDensity (uniformGluedLadder k s (ℓ + 1))) :=
  strictMono_nat_of_lt_succ fun ℓ ↦ singleTuranDensity_uniformGluedLadder_lt_succ hk hks (by omega)

end InductiveStep

/-! ### 4. Limit `alphaLimit k s` and growth in `s` -/

section AlphaLimit

/-- The accumulation limit `α_s := sup_ℓ π(GL^{(k)}(s, ℓ + 1))`. -/
noncomputable def alphaLimit (k s : ℕ) : ℝ :=
  ⨆ ℓ : ℕ, singleTuranDensity (uniformGluedLadder k s (ℓ + 1))

/-- Definitional unfolding of `alphaLimit k s`. -/
lemma alphaLimit_def (k s : ℕ) :
    alphaLimit k s = ⨆ ℓ : ℕ, singleTuranDensity (uniformGluedLadder k s (ℓ + 1)) := by rfl

private lemma bddAbove_singleTuranDensity_uniformGluedLadder (k s : ℕ) :
    BddAbove (Set.range fun ℓ : ℕ ↦ singleTuranDensity (uniformGluedLadder k s (ℓ + 1))) :=
  ⟨1, Set.forall_mem_range.mpr fun _ ↦ singleTuranDensity_le_one _⟩

/-- For `3 ≤ k < s`, `π(GL(s, ℓ + 1)) → alphaLimit k s` as `ℓ → ∞`. -/
theorem tendsto_singleTuranDensity_uniformGluedLadder {k s : ℕ} (hk : 3 ≤ k) (hks : k < s) :
    Filter.Tendsto (fun ℓ : ℕ ↦ singleTuranDensity (uniformGluedLadder k s (ℓ + 1)))
      Filter.atTop (nhds (alphaLimit k s)) := by
  rw [alphaLimit_def]
  exact tendsto_atTop_ciSup (strictMono_singleTuranDensity_uniformGluedLadder hk hks).monotone
    (bddAbove_singleTuranDensity_uniformGluedLadder k s)

/-- For `3 ≤ k < s` and `1 ≤ ℓ`, `π(GL(s, ℓ)) < alphaLimit k s`. -/
theorem singleTuranDensity_uniformGluedLadder_lt_alphaLimit {k s ℓ : ℕ}
    (hk : 3 ≤ k) (hks : k < s) (hℓ : 1 ≤ ℓ) :
    singleTuranDensity (uniformGluedLadder k s ℓ) < alphaLimit k s := by
  have hlt := singleTuranDensity_uniformGluedLadder_lt_succ hk hks hℓ
  have hle : singleTuranDensity (uniformGluedLadder k s (ℓ + 1)) ≤ alphaLimit k s := by
    rw [alphaLimit_def]
    exact le_ciSup (bddAbove_singleTuranDensity_uniformGluedLadder k s) ℓ
  exact lt_of_lt_of_le hlt hle

/-- `alphaLimit k s` is nonnegative for all `k` and `s`. -/
theorem alphaLimit_nonneg (k s : ℕ) : 0 ≤ alphaLimit k s := by
  rw [alphaLimit_def]
  exact le_trans (singleTuranDensity_nonneg (uniformGluedLadder k s 1))
    (le_ciSup (bddAbove_singleTuranDensity_uniformGluedLadder k s) 0)

private lemma singleTuranDensity_complete_lt_one {k M : ℕ} (hkM : k ≤ M) :
    singleTuranDensity (complete k (Fin M)) ≤ 1 - 1 / (M.choose k : ℝ) := by
  have hch_pos : 1 ≤ M.choose k := Nat.choose_pos hkM
  have hch_real : (0 : ℝ) < (M.choose k : ℝ) := by exact_mod_cast hch_pos
  have hnum_le : singleTuranNumber (complete k (Fin M)) M ≤ M.choose k - 1 := by
    rw [singleTuranNumber_def, turanNumber_def]
    refine Finset.sup_le fun H hH ↦ ?_
    rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
    have hcard_lt : #H.edges < M.choose k := by
      refine lt_of_le_of_ne (by simpa using H.card_edges_le) fun hEq ↦ hH ?_
      have hsub : H.edges ⊆ (complete k (Fin M)).edges := fun e he ↦
        mem_edges_complete.mpr (H.edge_card e he)
      have hfull : H.edges = (complete k (Fin M)).edges :=
        eq_of_subset_of_card_le hsub (by rw [card_edges_complete, Fintype.card_fin, hEq])
      exact embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_iff.mpr fun e he ↦ by
        rwa [image_id, hfull]⟩⟩
    omega
  calc singleTuranDensity (complete k (Fin M))
      ≤ (singleTuranNumber (complete k (Fin M)) M : ℝ) / (M.choose k : ℝ) :=
        singleTuranDensity_le_singleTuranNumber_div_choose (complete k (Fin M)) hkM
    _ ≤ ((M.choose k - 1 : ℕ) : ℝ) / (M.choose k : ℝ) := by gcongr
    _ = 1 - 1 / (M.choose k : ℝ) := by
        rw [Nat.cast_sub hch_pos, Nat.cast_one, sub_div, div_self hch_real.ne']

/-- For `3 ≤ k < s`, `alphaLimit k s < 1`. -/
theorem alphaLimit_lt_one {k s : ℕ} (hk : 3 ≤ k) (hks : k < s) : alphaLimit k s < 1 := by
  let M : ℕ := s + s.choose 2 * (2 * k - 4)
  have hkM : k ≤ M := by omega
  have hch_pos : (0 : ℝ) < (M.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkM
  have hbound : ∀ ℓ : ℕ, singleTuranDensity (uniformGluedLadder k s (ℓ + 1)) ≤
      1 - 1 / (M.choose k : ℝ) := fun ℓ ↦ by
    obtain ⟨φ, hφ⟩ := uniformGluedLadder_isHom_complete (k := k) (s := s) (ℓ := ℓ + 1) hk (by omega)
    have hemb := embeds_uniformBlowup_of_isHom hφ
    have hcard_pos : 1 ≤ Fintype.card (GluedLadderVertex k s (fun _ ↦ ℓ + 1)) :=
      Fintype.card_pos_iff.mpr ⟨.base ⟨0, by omega⟩⟩
    calc singleTuranDensity (uniformGluedLadder k s (ℓ + 1))
        ≤ singleTuranDensity ((complete k (Fin M)).uniformBlowup
            (Fintype.card (GluedLadderVertex k s (fun _ ↦ ℓ + 1)))) :=
          singleTuranDensity_mono_of_embeds hemb
      _ = singleTuranDensity (complete k (Fin M)) :=
          singleTuranDensity_uniformBlowup (complete k (Fin M)) hcard_pos
      _ ≤ 1 - 1 / (M.choose k : ℝ) := singleTuranDensity_complete_lt_one hkM
  have hci : alphaLimit k s ≤ 1 - 1 / (M.choose k : ℝ) := by
    rw [alphaLimit_def]; exact ciSup_le hbound
  linarith [div_pos one_pos hch_pos]

/-- For `3 ≤ k < s`, there exists `s' > s` with `alphaLimit k s < alphaLimit k s'`. -/
theorem exists_alphaLimit_lt_alphaLimit {k s : ℕ} (hk : 3 ≤ k) (hks : k < s) :
    ∃ s' : ℕ, s < s' ∧ alphaLimit k s < alphaLimit k s' := by
  have hlt1 : alphaLimit k s < 1 := alphaLimit_lt_one hk hks
  have hsub_top : Tendsto (fun s' : ℕ ↦ (s' : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hprod_aux : ∀ m : ℕ, Tendsto
      (fun s' : ℕ ↦ ∏ i ∈ Finset.range m, (1 - (i : ℝ) / ((s' : ℝ) - 1))) atTop (nhds 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub
        ((tendsto_const_nhds (x := (m : ℝ))).div_atTop hsub_top)
      rw [sub_zero] at hsub
      simpa [prod_range_succ] using ih.mul hsub
  have hprod_lim := hprod_aux k
  have hdens_lim : Tendsto (fun s' : ℕ ↦
      (∏ i ∈ Finset.range k, ((s' : ℝ) - 1 - (i : ℝ))) / ((s' : ℝ) - 1) ^ k) atTop (nhds 1) := by
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with s' hs'
    have hs1 : (s' : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hs'
      linarith
    calc ∏ i ∈ Finset.range k, (1 - (i : ℝ) / ((s' : ℝ) - 1))
        = ∏ i ∈ Finset.range k, (((s' : ℝ) - 1 - (i : ℝ)) / ((s' : ℝ) - 1)) :=
          prod_congr rfl fun i _ ↦ by rw [sub_div, div_self hs1]
      _ = (∏ i ∈ Finset.range k, ((s' : ℝ) - 1 - (i : ℝ))) /
            (∏ _i ∈ Finset.range k, ((s' : ℝ) - 1)) := prod_div_distrib _ _
      _ = (∏ i ∈ Finset.range k, ((s' : ℝ) - 1 - (i : ℝ))) / ((s' : ℝ) - 1) ^ k := by
          rw [prod_const, card_range]
  have hev_gt : ∀ᶠ s' : ℕ in atTop,
      alphaLimit k s < (∏ i ∈ Finset.range k, ((s' : ℝ) - 1 - (i : ℝ))) / ((s' : ℝ) - 1) ^ k :=
    hdens_lim.eventually (isOpen_Ioi.mem_nhds hlt1)
  obtain ⟨s', hs'_gt, hlt_s'⟩ := (hev_gt.and (eventually_gt_atTop s)).exists
  refine ⟨s', hlt_s', ?_⟩
  rw [← singleTuranDensity_uniformGluedLadder_one hk (by omega : k < s')] at hs'_gt
  exact lt_trans hs'_gt (singleTuranDensity_uniformGluedLadder_lt_alphaLimit hk (by omega) le_rfl)

end AlphaLimit

end Papers.arxiv_2506_03080
