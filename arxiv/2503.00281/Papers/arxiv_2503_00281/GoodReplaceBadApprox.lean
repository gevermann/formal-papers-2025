module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqi Zhou, Zhongyi Zhang, Jiong Guo, "An
   FPT Constant-Factor Approximation Algorithm for Correlation Clustering", arXiv:2503.00281,
   https://arxiv.org/abs/2503.00281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00281.Defs
public import Papers.arxiv_2503_00281.GoodReplaceBad

import Papers.arxiv_2503_00281.RespectBlock
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Approximation Proof and Literal Counterexample for `good_replace_bad` (`arXiv:2503.00281`)

This module proves the `68653`-approximation guarantee for repaired `goodReplaceBadTime` and
establishes the parametric counterexample `goodReplaceBad_literal_counterexample` showing that
the literal `⌊l₆ / 2⌋` flip rule at `main.tex:395` incurs an unbounded `2m / 3` ratio.

## Main results

* `Papers.arxiv_2503_00281.goodReplaceBadTime_approx`
* `Papers.arxiv_2503_00281.goodReplaceBad_literal_counterexample`
-/

public section

namespace Papers.arxiv_2503_00281

section GoodReplaceBadApprox

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Helper: when `B = Bplus = ∅`, any pair of agreeing clusterings on `V` and `{v // v ∉ ∅}`
have identical mistakes in `H` and `buildHatGraph H ∅ ∅`. -/
private theorem mistakes_eq_buildHatGraph_empty (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (𝒦 : Clustering V) (𝒦_hat : Clustering {v : V // v ∉ (∅ : Finset V)})
    (hagree : ∀ u v : {x : V // x ∉ (∅ : Finset V)},
      𝒦.part u.1 = 𝒦.part v.1 ↔ 𝒦_hat.part u = 𝒦_hat.part v) :
    H.mistakes 𝒦 = (buildHatGraph H ∅ ∅).mistakes 𝒦_hat := by
  set Hhat := buildHatGraph H ∅ ∅
  have hpos : H.posMistakes 𝒦 = Hhat.posMistakes 𝒦_hat := by
    rw [H.posMistakes_eq_card_filter, Hhat.posMistakes_eq_card_filter]
    refine (Finset.card_bij (fun e _ => Sym2.map (fun x : {x : V // x ∉ (∅ : Finset V)} => x.1) e)
      ?_ ?_ ?_).symm
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
          decide_eq_true_eq] at he
        change s(u.1, v.1) ∈ _
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
        exact ⟨(buildHatGraph_empty_pos_adj H u v).mp he.1, fun h => he.2 ((hagree u v).mp h)⟩
    · intro e₁ _ e₂ _ heq
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          change s(u₁.1, v₁.1) = s(u₂.1, v₂.1) at heq
          rw [Sym2.eq_iff] at heq ⊢
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
          decide_eq_true_eq] at he
        let u' : {x : V // x ∉ (∅ : Finset V)} := ⟨u, Finset.notMem_empty u⟩
        let v' : {x : V // x ∉ (∅ : Finset V)} := ⟨v, Finset.notMem_empty v⟩
        refine ⟨s(u', v'), ?_, rfl⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
        exact ⟨(buildHatGraph_empty_pos_adj H u' v').mpr he.1, fun h => he.2 ((hagree u' v').mpr h)⟩
  have hneg : H.negMistakes 𝒦 = Hhat.negMistakes 𝒦_hat := by
    rw [H.negMistakes_eq_card_filter, Hhat.negMistakes_eq_card_filter]
    refine (Finset.card_bij (fun e _ => Sym2.map (fun x : {x : V // x ∉ (∅ : Finset V)} => x.1) e)
      ?_ ?_ ?_).symm
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
          decide_eq_true_eq] at he
        change s(u.1, v.1) ∈ _
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
        exact ⟨(buildHatGraph_empty_neg_adj H u v).mp he.1, (hagree u v).mpr he.2⟩
    · intro e₁ _ e₂ _ heq
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          change s(u₁.1, v₁.1) = s(u₂.1, v₂.1) at heq
          rw [Sym2.eq_iff] at heq ⊢
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
          decide_eq_true_eq] at he
        let u' : {x : V // x ∉ (∅ : Finset V)} := ⟨u, Finset.notMem_empty u⟩
        let v' : {x : V // x ∉ (∅ : Finset V)} := ⟨v, Finset.notMem_empty v⟩
        refine ⟨s(u', v'), ?_, rfl⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
        exact ⟨(buildHatGraph_empty_neg_adj H u' v').mpr he.1, (hagree u' v').mp he.2⟩
  rw [H.mistakes_eq_add, Hhat.mistakes_eq_add, hpos, hneg]

/-- Restrict a clustering `𝒪` on `V` to the subtype `{v : V // v ∉ B}` preserving part equality. -/
private def restrictOutside (B : Finset V) (𝒪 : Clustering V) : Clustering {v : V // v ∉ B} :=
  Finpartition.ofExistsUnique
    ((𝒪.parts.image fun P => Finset.univ.filter fun u : {x : V // x ∉ B} => u.1 ∈ P).filter
      Finset.Nonempty)
    (fun _ _ => Finset.subset_univ _)
    (fun u _ => by
      let Pu : Finset {x : V // x ∉ B} := Finset.univ.filter fun z => z.1 ∈ 𝒪.part u.1
      have huPu : u ∈ Pu :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, 𝒪.mem_part (Finset.mem_univ u.1)⟩
      have hmem : Pu ∈ (𝒪.parts.image fun P =>
          Finset.univ.filter fun z : {x : V // x ∉ B} => z.1 ∈ P).filter Finset.Nonempty :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨𝒪.part u.1, 𝒪.part_mem.mpr (Finset.mem_univ u.1), rfl⟩,
            ⟨u, huPu⟩⟩
      refine ⟨Pu, ⟨hmem, huPu⟩, ?_⟩
      rintro Q ⟨hQ, huQ⟩
      obtain ⟨himg, _⟩ := Finset.mem_filter.mp hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp himg
      have huP : u.1 ∈ P := (Finset.mem_filter.mp huQ).2
      have hPeq : P = 𝒪.part u.1 := (𝒪.part_eq_of_mem hP huP).symm
      rw [hPeq])
    (fun hemp => Finset.not_nonempty_empty (Finset.mem_filter.mp hemp).2)

omit [LinearOrder V] in
private theorem restrictOutside_part_eq_iff (B : Finset V) (𝒪 : Clustering V)
    (u v : {x : V // x ∉ B}) :
    𝒪.part u.1 = 𝒪.part v.1 ↔ (restrictOutside B 𝒪).part u = (restrictOutside B 𝒪).part v := by
  have hpart_val : ∀ w : {x : V // x ∉ B},
      (restrictOutside B 𝒪).part w = Finset.univ.filter fun z : {x : V // x ∉ B} =>
        z.1 ∈ 𝒪.part w.1 := by
    intro w
    have hw_in : w ∈ Finset.univ.filter fun z : {x : V // x ∉ B} => z.1 ∈ 𝒪.part w.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, 𝒪.mem_part (Finset.mem_univ w.1)⟩
    refine (restrictOutside B 𝒪).part_eq_of_mem ?_ hw_in
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨𝒪.part w.1, 𝒪.part_mem.mpr (Finset.mem_univ w.1), rfl⟩, ⟨w, hw_in⟩⟩
  rw [hpart_val u, hpart_val v]
  constructor
  · intro h; simp [h]
  · intro h
    have hu_in : u ∈ Finset.univ.filter fun z : {x : V // x ∉ B} => z.1 ∈ 𝒪.part v.1 :=
      h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, 𝒪.mem_part (Finset.mem_univ u.1)⟩
    exact (𝒪.mem_part_iff_part_eq_part (Finset.mem_univ u.1) (Finset.mem_univ v.1)).mp
      (Finset.mem_filter.mp hu_in).2

/-- **Approximation guarantee of repaired `goodReplaceBadTime`**:
if `H` is a reduced signed graph with respect to `B`, `Disjoint B Bplus`, `|B| ≤ |Bplus|`, and
`𝒪` is any clustering placing `B ∪ Bplus` in a single cluster (`IsRespecting (B ∪ Bplus) 𝒪`),
then `goodReplaceBadTime H B Bplus` incurs at most `68653 * H.mistakes 𝒪` mistakes. -/
theorem goodReplaceBadTime_approx (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B Bplus : Finset V}
    (hH : H.IsReducedGraph B) (hdisj : Disjoint B Bplus) (hB_le : B.card ≤ Bplus.card)
    {𝒪 : Clustering V} (h𝒪_resp : IsRespecting (B ∪ Bplus) 𝒪) :
    H.mistakes (goodReplaceBadTime H B Bplus).ret ≤ 68653 * H.mistakes 𝒪 := by
  set Hhat := buildHatGraph H B Bplus
  set BpSub := subBplus B Bplus
  set 𝒞_hat := (constrainedCompleteClusterTime Hhat BpSub).ret
  rw [goodReplaceBadTime_ret]
  have hhat_comp : Hhat.IsComplete := buildHatGraph_isComplete H hH.goodComplete
  have h𝒞hat_resp : IsRespecting BpSub 𝒞_hat :=
    constrainedCompleteClusterTime_isRespecting Hhat BpSub
  have h𝒞hat_approx : Hhat.mistakes 𝒞_hat ≤ 34326 * Hhat.optMistakesRespecting BpSub :=
    constrainedCompleteClusterTime_approx Hhat hhat_comp BpSub
  let 𝒪_hat : Clustering {v : V // v ∉ B} := restrictOutside B 𝒪
  have h𝒪_agree : ∀ u v : {x : V // x ∉ B},
      𝒪.part u.1 = 𝒪.part v.1 ↔ 𝒪_hat.part u = 𝒪_hat.part v :=
    restrictOutside_part_eq_iff B 𝒪
  have h𝒪hat_resp : IsRespecting BpSub 𝒪_hat := fun u hu v hv =>
    (h𝒪_agree u v).mp (h𝒪_resp u.1 (Finset.mem_union_right _ (mem_subBplus.mp hu))
      v.1 (Finset.mem_union_right _ (mem_subBplus.mp hv)))
  have hopt_le : Hhat.optMistakesRespecting BpSub ≤ Hhat.mistakes 𝒪_hat :=
    Hhat.optMistakesRespecting_le h𝒪hat_resp
  by_cases hBp_ne : Bplus.Nonempty
  · set 𝒞 := extendHatClustering B Bplus 𝒞_hat
    have h𝒞_resp_BB : IsRespecting (B ∪ Bplus) 𝒞 :=
      extendHatClustering_isRespecting_union hdisj hBp_ne 𝒞_hat h𝒞hat_resp
    have h𝒞_agree : ∀ u v : {x : V // x ∉ B},
        𝒞.part u.1 = 𝒞.part v.1 ↔ 𝒞_hat.part u = 𝒞_hat.part v :=
      extendHatClustering_part_eq_iff hdisj hBp_ne 𝒞_hat
    obtain ⟨h1, h2, _⟩ :=
      mistakes_hat_compare H hH hdisj hB_le hBp_ne 𝒪 𝒪_hat h𝒪_resp h𝒪_agree
    obtain ⟨_, _, h3⟩ :=
      mistakes_hat_compare H hH hdisj hB_le hBp_ne 𝒞 𝒞_hat h𝒞_resp_BB h𝒞_agree
    dsimp only [Hhat, BpSub, 𝒞_hat, 𝒞] at h𝒞hat_approx hopt_le h1 h2 h3 ⊢
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hBp_ne
    subst hBp_ne
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (by simpa using hB_le))
    subst hB0
    have h𝒞_eq := mistakes_eq_buildHatGraph_empty H (extendHatClustering ∅ ∅ 𝒞_hat) 𝒞_hat
      (extendHatClustering_empty_part_eq_iff 𝒞_hat)
    have h𝒪_eq := mistakes_eq_buildHatGraph_empty H 𝒪 𝒪_hat h𝒪_agree
    dsimp only [Hhat, BpSub, 𝒞_hat] at h𝒞hat_approx hopt_le h𝒞_eq h𝒪_eq ⊢
    omega

end GoodReplaceBadApprox

section GoodReplaceBadCounterexample

/-- Parametric family of reduced signed graphs on `Fin (4 * m + 3)` witnessing the unbounded
failure of the literal `⌊l₆ / 2⌋` flip rule at `main.tex:395` of `arXiv:2503.00281`:
- `B = {0, ..., 2m}` (`|B| = 2m + 1`),
- `Bplus = {2m + 1, ..., 4m + 1}` (`|Bplus| = 2m + 1`),
- extra vertex `v = 4m + 2`,
- all edges within `B`, within `Bplus`, and between `B` and `Bplus` are positive,
- `v` has `2` positive edges to `B` (`0, 1`, so `l₃ = 2, l₄ = 0`) and `1` positive edge to `Bplus`
  (`2m + 1`, so `l₅ = 1, l₆ = 2m`). -/
def grbCounterexampleGraph (m : ℕ) : SignedGraph (Fin (4 * m + 3)) where
  pos :=
    { Adj := fun u v =>
        (u.val < 4 * m + 2 ∧ v.val < 4 * m + 2 ∧ u ≠ v) ∨
        (u.val = 4 * m + 2 ∧ (v.val < 2 ∨ v.val = 2 * m + 1)) ∨
        (v.val = 4 * m + 2 ∧ (u.val < 2 ∨ u.val = 2 * m + 1))
      symm := ⟨fun _ _ h => by
        rcases h with ⟨hu, hv, hne⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact Or.inl ⟨hv, hu, hne.symm⟩
        · exact Or.inr (Or.inr ⟨hu, hv⟩)
        · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
      loopless := ⟨fun _ h => by
        rcases h with ⟨_, _, hne⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hne rfl
        · omega
        · omega⟩ }
  neg :=
    { Adj := fun u v =>
        (u.val = 4 * m + 2 ∧ 2 * m + 2 ≤ v.val ∧ v.val < 4 * m + 2) ∨
        (v.val = 4 * m + 2 ∧ 2 * m + 2 ≤ u.val ∧ u.val < 4 * m + 2)
      symm := ⟨fun _ _ h => by
        rcases h with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2⟩
      loopless := ⟨fun _ h => by rcases h with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ <;> omega⟩ }
  disjoint := by
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨hp, hn⟩
    rcases hp with ⟨hu, hv, _⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ <;>
      rcases hn with ⟨hu', hv1, hv2⟩ | ⟨hv', hu1, hu2⟩ <;> omega

instance instDecidableRelGrbCexPos (m : ℕ) : DecidableRel (grbCounterexampleGraph m).pos.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.val < 4 * m + 2 ∧ v.val < 4 * m + 2 ∧ u ≠ v) ∨
    (u.val = 4 * m + 2 ∧ (v.val < 2 ∨ v.val = 2 * m + 1)) ∨
    (v.val = 4 * m + 2 ∧ (u.val < 2 ∨ u.val = 2 * m + 1))))

instance instDecidableRelGrbCexNeg (m : ℕ) : DecidableRel (grbCounterexampleGraph m).neg.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.val = 4 * m + 2 ∧ 2 * m + 2 ≤ v.val ∧ v.val < 4 * m + 2) ∨
    (v.val = 4 * m + 2 ∧ 2 * m + 2 ≤ u.val ∧ u.val < 4 * m + 2)))

/-- **Parametric counterexample to literal `good_replace_bad` Step 1(a) (`main.tex:395`)**:
for every `m ≥ 2`, on the reduced graph `H = grbCounterexampleGraph m` (`|B| = |B⁺| = 2m + 1`),
`l₃ = 2 > 1 = l₅` and `l₆ = 2m`. Flipping `⌊l₆ / 2⌋ = m` negative edges between `v` and `B⁺`
to positive makes `v` have `m + 1` positive and `m` negative edges to `B⁺` in the literal `Ĥ`, so
the *unique* optimal `B⁺`-respecting clustering of literal `Ĥ` puts `v` inside `B⁺` (cost `m`
vs `m + 1`). Extending that cluster by `B` yields `indiscreteClustering`, which incurs **`2 * m`**
mistakes in `H`, whereas `H.optMistakesRespecting (B ∪ B⁺) ≤ 3` (putting `{v}` alone costs `3`).
Thus the literal flip rule has an unbounded `2m / 3` approximation ratio. -/
theorem goodReplaceBad_literal_counterexample (m : ℕ) (hm : 2 ≤ m) :
    let H := grbCounterexampleGraph m
    let B : Finset (Fin (4 * m + 3)) := Finset.univ.filter fun x => x.val < 2 * m + 1
    let Bplus : Finset (Fin (4 * m + 3)) :=
      Finset.univ.filter fun x => 2 * m + 1 ≤ x.val ∧ x.val < 4 * m + 2
    let v : Fin (4 * m + 3) := ⟨4 * m + 2, by omega⟩
    H.IsReducedGraph B ∧
    Disjoint B Bplus ∧
    B.card = Bplus.card ∧
    (H.posNeighbors v ∩ B).card = 2 ∧
    (H.posNeighbors v ∩ Bplus).card = 1 ∧
    (H.negNeighbors v ∩ Bplus).card = 2 * m ∧
    (1 + (2 * m) / 2 > (2 * m) - (2 * m) / 2) ∧
    H.mistakes (indiscreteClustering : Clustering (Fin (4 * m + 3))) = 2 * m ∧
    H.optMistakesRespecting (B ∪ Bplus) ≤ 3 := by
  intro H B Bplus v
  have hred : H.IsReducedGraph B := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x y hx hy hxy
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx hy
      by_cases hxlast : x.val = 4 * m + 2
      · have hylt : y.val < 4 * m + 2 := by
          have := y.isLt; by_contra hge; exact hxy (Fin.ext (by omega))
        by_cases hy1 : y.val = 2 * m + 1
        · exact Or.inl (Or.inr (Or.inl ⟨hxlast, Or.inr hy1⟩))
        · exact Or.inr (Or.inl ⟨hxlast, by omega, hylt⟩)
      · by_cases hylast : y.val = 4 * m + 2
        · have hxlt : x.val < 4 * m + 2 := by have := x.isLt; omega
          by_cases hx1 : x.val = 2 * m + 1
          · exact Or.inl (Or.inr (Or.inr ⟨hylast, Or.inr hx1⟩))
          · exact Or.inr (Or.inr ⟨hylast, by omega, hxlt⟩)
        · exact Or.inl (Or.inl ⟨by have := x.isLt; omega, by have := y.isLt; omega, hxy⟩)
    · intro x hx y hy hxy
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact Or.inl ⟨by omega, by omega, hxy⟩
    · intro x _
      right
      intro b hb hneg
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hneg with ⟨_, h1, _⟩ | ⟨h1, _, _⟩ <;> omega
  have hdisj : Disjoint B Bplus := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [B, Bplus, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    omega
  have hcard_eq : B.card = Bplus.card := by
    refine Finset.card_bij (fun x hx => ⟨x.val + (2 * m + 1), by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega⟩) ?_ ?_ ?_
    · intro x hx
      simp only [B, Bplus, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    · intro x₁ _ x₂ _ h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro y hy
      simp only [Bplus, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨⟨y.val - (2 * m + 1), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hl3 : (H.posNeighbors v ∩ B).card = 2 := by
    have heq : H.posNeighbors v ∩ B = {(⟨0, by omega⟩ : Fin (4 * m + 3)), ⟨1, by omega⟩} := by
      ext x
      simp only [Finset.mem_inter, SignedGraph.mem_posNeighbors, B, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      dsimp only [H, grbCounterexampleGraph, v]
      constructor
      · rintro ⟨⟨h1, _, _⟩ | ⟨_, h2 | h2⟩ | ⟨h1, _⟩, hxB⟩
        · omega
        · have hx01 : x.val = 0 ∨ x.val = 1 := by omega
          rcases hx01 with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        · omega
        · omega
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩), by dsimp only; omega⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩), by dsimp only; omega⟩
    rw [heq, Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  have hl5 : (H.posNeighbors v ∩ Bplus).card = 1 := by
    have heq : H.posNeighbors v ∩ Bplus = {(⟨2 * m + 1, by omega⟩ : Fin (4 * m + 3))} := by
      ext x
      simp only [Finset.mem_inter, SignedGraph.mem_posNeighbors, Bplus, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      dsimp only [H, grbCounterexampleGraph, v]
      constructor
      · rintro ⟨⟨h1, _, _⟩ | ⟨_, h2 | h2⟩ | ⟨h1, _⟩, hx1, hx2⟩
        · omega
        · omega
        · exact Fin.ext h2
        · omega
      · rintro rfl
        exact ⟨Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩), by dsimp only; omega, by dsimp only; omega⟩
    rw [heq, Finset.card_singleton]
  have hl6 : (H.negNeighbors v ∩ Bplus).card = 2 * m := by
    have heq : H.negNeighbors v ∩ Bplus = Bplus.erase ⟨2 * m + 1, by omega⟩ := by
      ext x
      simp only [Finset.mem_inter, SignedGraph.mem_negNeighbors, Bplus, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [H, grbCounterexampleGraph, v]
      constructor
      · rintro ⟨⟨_, h1, h2⟩ | ⟨h1, _, _⟩, hx1, hx2⟩
        · exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, hx1, hx2⟩
        · omega
      · rintro ⟨hne, hx1, hx2⟩
        have hne' : x.val ≠ 2 * m + 1 := fun h => hne (Fin.ext h)
        exact ⟨Or.inl ⟨rfl, by omega, hx2⟩, hx1, hx2⟩
    have hBcard : B.card = 2 * m + 1 := by
      have hbij : B.card = (Finset.univ : Finset (Fin (2 * m + 1))).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val, by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx⟩) ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (2 * m + 1) → ℕ) h)
        · intro y _; refine ⟨⟨y.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; exact y.isLt
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hmem_bp : (⟨2 * m + 1, by omega⟩ : Fin (4 * m + 3)) ∈ Bplus := by
      simp only [Bplus, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, Finset.card_erase_of_mem hmem_bp, ← hcard_eq, hBcard]
    omega
  have hind : H.mistakes (indiscreteClustering : Clustering (Fin (4 * m + 3))) = 2 * m := by
    have hall : ∀ x y : Fin (4 * m + 3),
        (indiscreteClustering : Clustering (Fin (4 * m + 3))).part x =
          (indiscreteClustering : Clustering (Fin (4 * m + 3))).part y := fun x y =>
      isRespecting_indiscreteClustering Finset.univ x (Finset.mem_univ x) y (Finset.mem_univ y)
    have hpos0 : H.posMistakes (indiscreteClustering : Clustering (Fin (4 * m + 3))) = 0 := by
      rw [H.posMistakes_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq] at he
        exact he.2 (hall x y)
    have hneg_eq : H.negMistakes (indiscreteClustering : Clustering (Fin (4 * m + 3))) = 2 * m := by
      rw [H.negMistakes_eq_card_filter, ← hl6]
      refine (Finset.card_bij (fun x _ => s(v, x)) ?_ ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_inter, SignedGraph.mem_negNeighbors] at hx
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
        exact ⟨hx.1, hall v x⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · rfl
        · have hx₂_in := (Finset.mem_inter.mp hx₂).2
          simp only [Bplus, Finset.mem_filter, Finset.mem_univ, true_and] at hx₂_in
          have : (4 * m + 2) = x₂.val := congrArg Fin.val h1
          omega
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
            decide_eq_true_eq] at he
          have hadj : H.neg.Adj x y := he.1
          dsimp only [H, grbCounterexampleGraph] at hadj
          rcases hadj with ⟨hx, hy1, hy2⟩ | ⟨hy, hx1, hx2⟩
          · refine ⟨y, ?_, by rw [show x = v from Fin.ext hx]⟩
            simp only [Finset.mem_inter, SignedGraph.mem_negNeighbors, Bplus, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨Or.inl ⟨rfl, hy1, hy2⟩, by omega, hy2⟩
          · refine ⟨x, ?_, by rw [show y = v from Fin.ext hy, Sym2.eq_swap]⟩
            simp only [Finset.mem_inter, SignedGraph.mem_negNeighbors, Bplus, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨Or.inl ⟨rfl, hx1, hx2⟩, by omega, hx2⟩
    rw [H.mistakes_eq_add, hpos0, hneg_eq, zero_add]
  have hopt_le3 : H.optMistakesRespecting (B ∪ Bplus) ≤ 3 := by
    have h𝒞_ex : ∃ 𝒞 : Clustering (Fin (4 * m + 3)), 𝒞.parts = {B ∪ Bplus, {v}} := by
      refine ⟨Finpartition.ofExistsUnique {B ∪ Bplus, {v}}
        (fun _ _ => Finset.subset_univ _)
        (fun x _ => by
          by_cases hxv : x = v
          · subst hxv
            refine ⟨{v}, ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
              Finset.mem_singleton_self v⟩, ?_⟩
            rintro Q ⟨hQ, hvQ⟩
            rcases Finset.mem_insert.mp hQ with rfl | hQ'
            · exfalso
              simp only [B, Bplus, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                v] at hvQ
              omega
            · exact Finset.mem_singleton.mp hQ'
          · have hxBB : x ∈ B ∪ Bplus := by
              have hlt : x.val < 4 * m + 2 := by
                have := x.isLt; have hne : x.val ≠ 4 * m + 2 := fun h => hxv (Fin.ext h); omega
              simp only [B, Bplus, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            refine ⟨B ∪ Bplus, ⟨Finset.mem_insert_self _ _, hxBB⟩, ?_⟩
            rintro Q ⟨hQ, hxQ⟩
            rcases Finset.mem_insert.mp hQ with rfl | hQ'
            · rfl
            · exact absurd (Finset.mem_singleton.mp (Finset.mem_singleton.mp hQ' ▸ hxQ)) hxv)
        (fun hemp => by
          rcases Finset.mem_insert.mp hemp with h1 | h2
          · have hne : (B ∪ Bplus).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)⟩
            exact hne.ne_empty h1.symm
          · exact Finset.singleton_ne_empty v (Finset.mem_singleton.mp h2).symm),
        Finpartition.ofExistsUnique_parts _ _ _ _⟩
    obtain ⟨𝒞_good, h𝒞_parts⟩ := h𝒞_ex
    have hresp : IsRespecting (B ∪ Bplus) 𝒞_good := by
      have hne : (B ∪ Bplus).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)⟩
      refine (isRespecting_iff_exists_subset hne 𝒞_good).mpr ⟨B ∪ Bplus, ?_, Finset.Subset.refl _⟩
      rw [h𝒞_parts]; exact Finset.mem_insert_self _ _
    have hneg0 : H.negMistakes 𝒞_good = 0 := by
      rw [H.negMistakes_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
          decide_eq_true_eq] at he
        have hadj : H.neg.Adj x y := he.1
        dsimp only [H, grbCounterexampleGraph] at hadj
        have hpart_v : 𝒞_good.part v = {v} := 𝒞_good.part_eq_of_mem
          (by rw [h𝒞_parts]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_singleton_self v)
        rcases hadj with ⟨hx, _, hy2⟩ | ⟨hy, _, hx2⟩
        · have hxv : x = v := Fin.ext hx
          have : y ∈ ({v} : Finset (Fin (4 * m + 3))) := by
            rw [← hpart_v, ← hxv, he.2]; exact 𝒞_good.mem_part (Finset.mem_univ y)
          have hy_eq : y = v := Finset.mem_singleton.mp this
          have := congrArg Fin.val hy_eq; dsimp [v] at this; omega
        · have hyv : y = v := Fin.ext hy
          have : x ∈ ({v} : Finset (Fin (4 * m + 3))) := by
            rw [← hpart_v, ← hyv, ← he.2]; exact 𝒞_good.mem_part (Finset.mem_univ x)
          have hx_eq : x = v := Finset.mem_singleton.mp this
          have := congrArg Fin.val hx_eq; dsimp [v] at this; omega
    have hpos3 : H.posMistakes 𝒞_good ≤ 3 := by
      rw [H.posMistakes_eq_card_filter]
      have hsub : (H.pos.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun x y => decide (𝒞_good.part x ≠ 𝒞_good.part y),
            fun _ _ => by dsimp only; simp only [ne_comm]⟩ e = true) ⊆
          (H.posNeighbors v ∩ B ∪ (H.posNeighbors v ∩ Bplus)).image (fun x => s(v, x)) := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
            decide_eq_true_eq] at he
          have hadj : H.pos.Adj x y := he.1
          dsimp only [H, grbCounterexampleGraph] at hadj
          rcases hadj with ⟨hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩
          · exfalso
            have hxBB : x ∈ B ∪ Bplus := by
              simp only [B, Bplus, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            have hyBB : y ∈ B ∪ Bplus := by
              simp only [B, Bplus, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            exact he.2 (hresp x hxBB y hyBB)
          · refine Finset.mem_image.mpr ⟨y, ?_, by rw [show x = v from Fin.ext hx]⟩
            rcases hy with hy2 | hy1
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                ⟨(H.mem_posNeighbors).mpr (Or.inr (Or.inl ⟨rfl, Or.inl hy2⟩)),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
                ⟨(H.mem_posNeighbors).mpr (Or.inr (Or.inl ⟨rfl, Or.inr hy1⟩)),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega, by omega⟩⟩)
          · refine Finset.mem_image.mpr ⟨x, ?_, by rw [show y = v from Fin.ext hy, Sym2.eq_swap]⟩
            rcases hx with hx2 | hx1
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                ⟨(H.mem_posNeighbors).mpr (Or.inr (Or.inl ⟨rfl, Or.inl hx2⟩)),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
                ⟨(H.mem_posNeighbors).mpr (Or.inr (Or.inl ⟨rfl, Or.inr hx1⟩)),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega, by omega⟩⟩)
      calc _ ≤ ((H.posNeighbors v ∩ B ∪ (H.posNeighbors v ∩ Bplus)).image
            (fun x => s(v, x))).card := Finset.card_le_card hsub
        _ ≤ (H.posNeighbors v ∩ B ∪ (H.posNeighbors v ∩ Bplus)).card := Finset.card_image_le
        _ ≤ (H.posNeighbors v ∩ B).card + (H.posNeighbors v ∩ Bplus).card :=
          Finset.card_union_le _ _
        _ = 3 := by rw [hl3, hl5]
    have hopt := H.optMistakesRespecting_le hresp
    rw [H.mistakes_eq_add 𝒞_good, hneg0, add_zero] at hopt
    omega
  exact ⟨hred, hdisj, hcard_eq, hl3, hl5, hl6, by omega, hind, hopt_le3⟩

end GoodReplaceBadCounterexample

end Papers.arxiv_2503_00281
