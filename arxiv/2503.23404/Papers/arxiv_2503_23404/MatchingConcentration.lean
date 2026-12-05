module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23404.LowCycleProbability
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Matching Concentration and Graph Stream Cut Preliminaries

This module provides the graph-stream construction and random-matching concentration bounds used in
Appendix A of *Multi-Pass Streaming Lower Bounds for Approximating Max-Cut* (`arXiv:2503.23404`,
`main.tex:85-91`):

* `matchingStream` and `dihpStream`: construction of the undirected edge stream from a `K`-tuple of
  labeled matchings retaining edges with a specified label (`EdgeLabel.neg` or `EdgeLabel.pos`),
  together with `cutValue` identities and `length_le_two_mul_maxCut`.
* `expect_exp_count_matching_le`: sequential MGF upper bound for the number of crossing edges in a
  uniform random `m`-matching.
* `prob_unbalanced_bipartition_le` and `matching_crossing_mean_var`: balance concentration for a
  uniform bipartition and exact mean/variance bounds for crossing edges of a random matching.
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

/-! ### Undirected Graph Stream Construction and Basic Cut Identities -/

section StreamConstruction

/-- Edge stream produced by a single player from a labeled matching `y`, keeping all edges with
label `lbl`. -/
noncomputable def matchingStream {n m : ℕ} (lbl : EdgeLabel) (y : LabeledMatching (Fin n) m) :
    List (Edge (Fin n)) :=
  (univ.filter fun e : Edge (Fin n) => y.toFun e = lbl).toList

/-- Full undirected edge stream produced by `K` players from a DIHP instance `y`, keeping all edges
with label `lbl` (`main.tex:85-86`). -/
noncomputable def dihpStream {n m K : ℕ} (lbl : EdgeLabel)
    (y : Fin K → LabeledMatching (Fin n) m) : List (Edge (Fin n)) :=
  (List.finRange K).flatMap fun i => matchingStream lbl (y i)

/-- Unfolding lemma for `dihpStream`. -/
theorem dihpStream_eq {n m K : ℕ} (lbl : EdgeLabel) (y : Fin K → LabeledMatching (Fin n) m) :
    dihpStream lbl y = (List.finRange K).flatMap fun i => matchingStream lbl (y i) := by
  rfl

private theorem length_filter_toList {α : Type*} (S : Finset α) (p : α → Bool) :
    (S.toList.filter p).length = (S.filter fun a => p a = true).card := by
  have h1 : (S.toList.filter p).length = (Multiset.filter (fun a => p a = true) S.val).card := by
    have hcoe : (↑S.toList : Multiset α) = S.val := Finset.coe_toList S
    rw [← hcoe, Multiset.filter_coe, Multiset.coe_card]
    congr 2
  exact h1

theorem length_matchingStream_eq {n m : ℕ} (lbl : EdgeLabel) (y : LabeledMatching (Fin n) m) :
    (matchingStream lbl y).length = (univ.filter fun e : Edge (Fin n) => y.toFun e = lbl).card :=
  Finset.length_toList _

theorem length_matchingStream_le {n m : ℕ} {lbl : EdgeLabel} (hlbl : lbl ≠ .zero)
    (y : LabeledMatching (Fin n) m) : (matchingStream lbl y).length ≤ m := by
  rw [length_matchingStream_eq]
  refine (card_le_card fun e he => ?_).trans y.card_supp.le
  rw [mem_supp, (mem_filter.mp he).2]
  exact hlbl

theorem length_dihpStream_eq {n m K : ℕ} (lbl : EdgeLabel)
    (y : Fin K → LabeledMatching (Fin n) m) :
    (dihpStream lbl y).length = ∑ i : Fin K, (matchingStream lbl (y i)).length := by
  rw [dihpStream, List.length_flatMap]
  rw [Finset.sum_eq_multiset_sum]
  have hcoe : (univ : Finset (Fin K)).val = ↑(List.finRange K) := rfl
  rw [hcoe, Multiset.map_coe, Multiset.sum_coe]

theorem length_dihpStream_le {n m K : ℕ} {lbl : EdgeLabel} (hlbl : lbl ≠ .zero)
    (y : Fin K → LabeledMatching (Fin n) m) : (dihpStream lbl y).length ≤ K * m := by
  rw [length_dihpStream_eq]
  calc ∑ i : Fin K, (matchingStream lbl (y i)).length
      ≤ ∑ _i : Fin K, m := sum_le_sum fun i _ => length_matchingStream_le hlbl (y i)
    _ = K * m := by simp

theorem cutValue_append {n : ℕ} (s₁ s₂ : List (Edge (Fin n))) (x : Fin n → Bool) :
    cutValue (s₁ ++ s₂) x = cutValue s₁ x + cutValue s₂ x := by
  simp [cutValue_eq, List.filter_append, List.length_append]

theorem cutValue_matchingStream {n m : ℕ} (lbl : EdgeLabel) (y : LabeledMatching (Fin n) m)
    (x : Fin n → Bool) :
    cutValue (matchingStream lbl y) x =
      (univ.filter fun e : Edge (Fin n) => y.toFun e = lbl ∧ edgeCrosses x e = true).card := by
  rw [cutValue_eq, matchingStream, length_filter_toList]
  congr 1; ext e; simp

theorem cutValue_dihpStream {n m K : ℕ} (lbl : EdgeLabel)
    (y : Fin K → LabeledMatching (Fin n) m) (x : Fin n → Bool) :
    cutValue (dihpStream lbl y) x = ∑ i : Fin K, cutValue (matchingStream lbl (y i)) x := by
  rw [dihpStream]
  have hflat (js : List (Fin K)) :
      cutValue (js.flatMap fun i => matchingStream lbl (y i)) x =
        (js.map fun i => cutValue (matchingStream lbl (y i)) x).sum := by
    induction js with
    | nil => simp [cutValue_eq]
    | cons a t ih => rw [List.flatMap_cons, cutValue_append, ih, List.map_cons, List.sum_cons]
  rw [hflat, Finset.sum_eq_multiset_sum]
  have hcoe : (univ : Finset (Fin K)).val = ↑(List.finRange K) := rfl
  rw [hcoe, Multiset.map_coe, Multiset.sum_coe]

theorem cutValue_le_maxCut {n : ℕ} (s : List (Edge (Fin n))) (x : Fin n → Bool) :
    cutValue s x ≤ maxCut s := by
  rw [maxCut_eq]
  exact Finset.le_sup (f := fun z => cutValue s z) (mem_univ x)

theorem maxCut_le_iff {n : ℕ} (s : List (Edge (Fin n))) (B : ℕ) :
    maxCut s ≤ B ↔ ∀ x : Fin n → Bool, cutValue s x ≤ B := by
  rw [maxCut_eq, Finset.sup_le_iff]
  simp

/-- Standard averaging lower bound: every undirected edge stream `s` admits a cut cutting at least
half of its edges (`s.length ≤ 2 * maxCut s`). -/
theorem length_le_two_mul_maxCut {n : ℕ} (s : List (Edge (Fin n))) :
    s.length ≤ 2 * maxCut s := by
  have hsum_edge (e : Edge (Fin n)) :
      2 * ∑ x : Fin n → Bool, (if edgeCrosses x e = true then (1 : ℕ) else 0) = 2 ^ n := by
    rcases e with ⟨s', hs'⟩
    induction s' using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs'
      let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x u !(x u)
      have hflip_inv (x : Fin n → Bool) : flip (flip x) = x := by
        funext w
        by_cases hw : w = u
        · subst hw; simp [flip]
        · simp [flip, Function.update_of_ne hw]
      have hflip_cross (x : Fin n → Bool) :
          edgeCrosses (flip x) ⟨s(u, v), hs'⟩ = !edgeCrosses x ⟨s(u, v), hs'⟩ := by
        rw [edgeCrosses_mk, edgeCrosses_mk]
        simp only [flip, Function.update_self, Function.update_of_ne huv.symm]
        cases x u <;> cases x v <;> rfl
      have hsum_flip : ∑ x : Fin n →
        Bool, (if edgeCrosses (flip x) ⟨s(u, v), hs'⟩ = true then 1 else 0) =
          ∑ x : Fin n → Bool, (if edgeCrosses x ⟨s(u, v), hs'⟩ = true then 1 else 0) :=
        Fintype.sum_equiv (Equiv.ofBijective flip
          ⟨fun a b h => by have := congrArg flip h; rwa [hflip_inv, hflip_inv] at this,
            fun b => ⟨flip b, hflip_inv b⟩⟩) _ _ fun _ => rfl
      have hadd : ∑ x : Fin n → Bool,
            ((if edgeCrosses x ⟨s(u, v), hs'⟩ = true then (1 : ℕ) else 0) +
              (if edgeCrosses (flip x) ⟨s(u, v), hs'⟩ = true then 1 else 0)) = 2 ^ n := by
        have h1 (x : Fin n → Bool) :
            (if edgeCrosses x ⟨s(u, v), hs'⟩ = true then (1 : ℕ) else 0) +
              (if edgeCrosses (flip x) ⟨s(u, v), hs'⟩ = true then 1 else 0) = 1 := by
          rw [hflip_cross]; cases edgeCrosses x ⟨s(u, v), hs'⟩ <;> simp
        simp_rw [h1, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          smul_eq_mul, mul_one]
      rw [sum_add_distrib, hsum_flip] at hadd
      omega
  have hsum_cut : 2 * ∑ x : Fin n → Bool, cutValue s x = 2 ^ n * s.length := by
    induction s with
    | nil => simp [cutValue_eq]
    | cons e rest ih =>
      have hstep (x : Fin n → Bool) :
          cutValue (e :: rest) x = (if edgeCrosses x e = true then 1 else 0) + cutValue rest x := by
        simp only [cutValue_eq, List.filter_cons]
        cases edgeCrosses x e <;> simp [Nat.add_comm]
      simp_rw [hstep, sum_add_distrib, mul_add, hsum_edge e, ih, List.length_cons]
      ring
  have hle : ∑ x : Fin n → Bool, cutValue s x ≤ 2 ^ n * maxCut s := by
    calc ∑ x : Fin n → Bool, cutValue s x
        ≤ ∑ _x : Fin n → Bool, maxCut s := sum_le_sum fun x _ => cutValue_le_maxCut s x
      _ = 2 ^ n * maxCut s := by
          simp [sum_const, Fintype.card_bool, Fintype.card_fin]
  have h2n : 0 < 2 ^ n := by positivity
  have hmul : 2 ^ n * s.length ≤ 2 ^ n * (2 * maxCut s) := by linarith
  exact Nat.le_of_mul_le_mul_left hmul h2n

end StreamConstruction

/-! ### Sequential Random-Matching MGF Bound -/

section MatchingMGF

/-- Matchings of size `k` on `U` whose edges all lie inside vertex subset `V`. -/
def matchingsIn {U : Type*} [Fintype U] [DecidableEq U] (V : Finset U) (k : ℕ) :
    Finset (Finset (Edge U)) :=
  (matchings U k).filter fun M => ∀ e ∈ M, e ∈ edgesWithin V

theorem mem_matchingsIn {U : Type*} [Fintype U] [DecidableEq U] {V : Finset U} {k : ℕ}
    {M : Finset (Edge U)} :
    M ∈ matchingsIn V k ↔ IsMatching M ∧ M.card = k ∧ ∀ e ∈ M, e ∈ edgesWithin V := by
  simp [matchingsIn, mem_matchings, and_assoc]

theorem matchingsIn_univ {U : Type*} [Fintype U] [DecidableEq U] (k : ℕ) :
    matchingsIn (univ : Finset U) k = matchings U k := by
  ext M; simp [matchingsIn, mem_edgesWithin]

/-- Bijection between `matchingsIn V k` and `matchings V k`, giving cardinality independent of
which subset `V` of a given size is chosen. -/
private theorem card_matchingsIn {U : Type*} [Fintype U] [DecidableEq U] (V : Finset U) (k : ℕ) :
    (matchingsIn V k).card = (matchings (Fin V.card) k).card := by
  have hcard_coe : Fintype.card {u : U // u ∈ V} = V.card := Fintype.card_coe V
  rw [← hcard_coe, ← card_matchings_eq_fin {u : U // u ∈ V} k]
  refine (Finset.card_bij
    (fun M _ => M.map (liftEdgeEmb fun u => u ∈ V)) ?_ ?_ ?_).symm
  · intro M hM
    rcases mem_matchings.mp hM with ⟨hMm, hMc⟩
    rw [mem_matchingsIn]
    refine ⟨?_, by rw [card_map, hMc], ?_⟩
    · intro e₁ h1 e₂ h2 hne u hu1 hu2
      rcases mem_map.mp h1 with ⟨e₁', he₁', rfl⟩
      rcases mem_map.mp h2 with ⟨e₂', he₂', rfl⟩
      rw [liftEdgeEmb_apply] at hu1 hu2
      obtain ⟨huV, hu1'⟩ := (mem_liftEdge_iff e₁' u).mp hu1
      obtain ⟨_, hu2'⟩ := (mem_liftEdge_iff e₂' u).mp hu2
      exact hMm e₁' he₁' e₂' he₂' (fun h => hne (by subst h; rfl)) ⟨u, huV⟩ hu1' hu2'
    · intro e he
      rcases mem_map.mp he with ⟨e', _, rfl⟩
      rw [liftEdgeEmb_apply, mem_edgesWithin]
      intro u hu; exact ((mem_liftEdge_iff e' u).mp hu).1
  · intro M₁ _ M₂ _ hEq
    ext e'
    have hmem : liftEdgeEmb (fun u => u ∈ V) e' ∈ M₁.map (liftEdgeEmb fun u => u ∈ V) ↔
        liftEdgeEmb (fun u => u ∈ V) e' ∈ M₂.map (liftEdgeEmb fun u => u ∈ V) := by rw [hEq]
    simpa only [mem_map_equiv, mem_map, Function.Embedding.apply_eq_iff_eq,
      exists_eq_right] using hmem
  · intro M hM
    rcases mem_matchingsIn.mp hM with ⟨hMm, hMc, hMV⟩
    let M' : Finset (Edge {u : U // u ∈ V}) :=
      univ.filter fun e' => liftEdge e' ∈ M
    have hmap : M'.map (liftEdgeEmb fun u => u ∈ V) = M := by
      ext e
      simp only [mem_map, M', mem_filter, mem_univ, true_and, liftEdgeEmb_apply]
      constructor
      · rintro ⟨e', he', rfl⟩; exact he'
      · intro heM
        have hP : ∀ u ∈ e.1, u ∈ V := fun u hu => (mem_edgesWithin.mp (hMV e heM)) u hu
        exact ⟨unliftEdge e hP, by rwa [liftEdge_unliftEdge], liftEdge_unliftEdge e hP⟩
    refine ⟨M', mem_matchings.mpr ⟨?_, ?_⟩, hmap⟩
    · intro e₁' h1 e₂' h2 hne u hu1 hu2
      have h1' : liftEdge e₁' ∈ M := (mem_filter.mp h1).2
      have h2' : liftEdge e₂' ∈ M := (mem_filter.mp h2).2
      exact hMm (liftEdge e₁') h1' (liftEdge e₂') h2' (fun h => hne (liftEdge_injective h)) u.1
        ((mem_liftEdge_iff e₁' u.1).mpr ⟨u.2, hu1⟩) ((mem_liftEdge_iff e₂' u.1).mpr ⟨u.2, hu2⟩)
    · have hc := congrArg Finset.card hmap
      rwa [card_map, hMc] at hc

/-- Double-counting identity for exponential sums over `matchingsIn V (k + 1)`. -/
private theorem sum_exp_matchingsIn_succ {U : Type*} [Fintype U] [DecidableEq U]
    (P : Edge U → Bool) (lam : ℝ) (V : Finset U) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) *
        ∑ M ∈ matchingsIn V (k + 1), Real.exp (lam * ((M.filter fun e => P e = true).card : ℝ)) =
      ∑ e ∈ edgesWithin V,
        Real.exp (lam * (if P e = true then (1 : ℝ) else 0)) *
          ∑ M' ∈ matchingsIn (V \ e.1.toFinset) k,
            Real.exp (lam * ((M'.filter fun f => P f = true).card : ℝ)) := by
  classical
  -- Rewrite LHS as sum over pairs `(M, e)` with `M ∈ matchingsIn V (k + 1)` and `e ∈ M`
  have hlhs : ((k + 1 : ℕ) : ℝ) *
        ∑ M ∈ matchingsIn V (k + 1), Real.exp (lam * ((M.filter fun e => P e = true).card : ℝ)) =
      ∑ p ∈ (matchingsIn V (k + 1)).sigma (fun M => M),
        Real.exp (lam * ((p.1.filter fun e => P e = true).card : ℝ)) := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine sum_congr rfl fun M hM => ?_
    dsimp only
    rw [sum_const, nsmul_eq_mul, (mem_matchingsIn.mp hM).2.1]
  rw [hlhs]
  -- Rewrite RHS as sum over pairs `(e, M')`
  have hrhs : ∑ e ∈ edgesWithin V,
        Real.exp (lam * (if P e = true then (1 : ℝ) else 0)) *
          ∑ M' ∈ matchingsIn (V \ e.1.toFinset) k,
            Real.exp (lam * ((M'.filter fun f => P f = true).card : ℝ)) =
      ∑ q ∈ (edgesWithin V).sigma (fun e => matchingsIn (V \ e.1.toFinset) k),
        Real.exp (lam * (if P q.1 = true then (1 : ℝ) else 0)) *
          Real.exp (lam * ((q.2.filter fun f => P f = true).card : ℝ)) := by
    rw [Finset.sum_sigma]
    refine sum_congr rfl fun e _ => Finset.mul_sum _ _ _
  rw [hrhs]
  -- Bijection `(M, e) ↦ (e, M.erase e)`
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨M, e⟩ hp
    rcases mem_sigma.mp hp with ⟨hM, heM⟩
    rcases mem_matchingsIn.mp hM with ⟨hMm, hMc, hMV⟩
    refine mem_sigma.mpr ⟨hMV e heM, mem_matchingsIn.mpr ⟨hMm.subset (erase_subset _ _), ?_, ?_⟩⟩
    · rw [card_erase_of_mem heM, hMc]; omega
    · intro f hf
      rcases mem_erase.mp hf with ⟨hfne, hfM⟩
      rw [mem_edgesWithin]
      intro u hu
      exact mem_sdiff.mpr ⟨(mem_edgesWithin.mp (hMV f hfM)) u hu,
        fun hue => hMm e heM f hfM hfne.symm u (Sym2.mem_toFinset.mp hue) hu⟩
  · rintro ⟨M₁, e₁⟩ h1 ⟨M₂, e₂⟩ h2 hEq
    have heq_e : e₁ = e₂ := congrArg Sigma.fst hEq
    subst heq_e
    have heq_M : M₁.erase e₁ = M₂.erase e₁ := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    have he1 : e₁ ∈ M₁ := (mem_sigma.mp h1).2
    have he2 : e₁ ∈ M₂ := (mem_sigma.mp h2).2
    have hM : M₁ = M₂ := by
      rw [← insert_erase he1, ← insert_erase he2, heq_M]
    subst hM; rfl
  · rintro ⟨e, M'⟩ hq
    rcases mem_sigma.mp hq with ⟨heV, hM'⟩
    rcases mem_matchingsIn.mp hM' with ⟨hMm', hMc', hMV'⟩
    have he_not : e ∉ M' := by
      intro heM'
      have h2 := Finset.card_eq_two.mp (Sym2.card_toFinset_of_not_isDiag e.1 e.2)
      obtain ⟨u, _, _, hset⟩ := h2
      have hu : u ∈ e.1 := Sym2.mem_toFinset.mp (by rw [hset]; simp)
      have := (mem_sdiff.mp ((mem_edgesWithin.mp (hMV' e heM')) u hu)).2
      exact this (Sym2.mem_toFinset.mpr hu)
    have hM_in : insert e M' ∈ matchingsIn V (k + 1) := by
      rw [mem_matchingsIn]
      refine ⟨?_, by rw [card_insert_of_notMem he_not, hMc'], ?_⟩
      · intro f₁ h1 f₂ h2 hne u hu1 hu2
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact (mem_sdiff.mp ((mem_edgesWithin.mp (hMV' f₂ h2')) u hu2)).2
            (Sym2.mem_toFinset.mpr hu1)
        · exact (mem_sdiff.mp ((mem_edgesWithin.mp (hMV' f₁ h1')) u hu1)).2
            (Sym2.mem_toFinset.mpr hu2)
        · exact hMm' f₁ h1' f₂ h2' hne u hu1 hu2
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf'
        · exact heV
        · rw [mem_edgesWithin]
          intro u hu; exact (mem_sdiff.mp ((mem_edgesWithin.mp (hMV' f hf')) u hu)).1
    refine ⟨⟨insert e M', e⟩, mem_sigma.mpr ⟨hM_in, mem_insert_self e M'⟩, ?_⟩
    exact Sigma.ext rfl (heq_of_eq (erase_insert he_not))
  · rintro ⟨M, e⟩ hp
    rcases mem_sigma.mp hp with ⟨_, heM⟩
    dsimp only
    rw [← Real.exp_add, ← mul_add]
    congr 2
    have hsp : M.filter (fun f => P f = true) =
        (if P e = true then insert e ((M.erase e).filter fun f => P f = true)
          else (M.erase e).filter fun f => P f = true) := by
      ext f; split_ifs with hPe
      · simp only [mem_filter, mem_insert, mem_erase]
        by_cases hfe : f = e
        · subst hfe; simp [heM, hPe]
        · simp [hfe]
      · simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hfM, hPf⟩; exact ⟨⟨fun h => hPe (h ▸ hPf), hfM⟩, hPf⟩
        · rintro ⟨⟨_, hfM⟩, hPf⟩; exact ⟨hfM, hPf⟩
    rw [hsp]
    split_ifs with hPe
    · rw [card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one, add_comm]
    · simp

/-- Sequential MGF bound for a uniformly random matching of size `k` inside `V`:
if every subset `W ⊆ V` of size `≥ V.card - 2 * (k - 1)` (i.e. `V.card - 2 * k + 2 ≤ W.card`)
has at most a `q`-fraction of its edges satisfying `P`, then for any `lam ≥ 0`,
`((matchingsIn V k).card : ℝ)⁻¹ * ∑ M ∈ matchingsIn V k, exp (lam * #{e ∈ M | P e}) ≤
  (1 + q * (exp lam - 1)) ^ k`. -/
theorem expect_exp_count_matchingsIn_le {U : Type*} [Fintype U] [DecidableEq U]
    (P : Edge U → Bool) {lam q : ℝ} (hlam : 0 ≤ lam) (hq : 0 ≤ q)
    (k : ℕ) :
    ∀ (V : Finset U), 2 * k ≤ V.card →
      (∀ W : Finset U, W ⊆ V → V.card - 2 * k + 2 ≤ W.card →
        (((edgesWithin W).filter fun e => P e = true).card : ℝ) ≤
          q * ((edgesWithin W).card : ℝ)) →
      ((matchingsIn V k).card : ℝ)⁻¹ *
          ∑ M ∈ matchingsIn V k,
            Real.exp (lam * ((M.filter fun e => P e = true).card : ℝ)) ≤
        (1 + q * (Real.exp lam - 1)) ^ k := by
  induction k with
  | zero =>
    intro V _ _
    have h0 : matchingsIn V 0 = {∅} := by
      ext M
      simp only [mem_matchingsIn, mem_singleton]
      constructor
      · rintro ⟨_, hc, _⟩; exact card_eq_zero.mp hc
      · rintro rfl; exact ⟨isMatching_empty, card_empty, fun _ h => absurd h (notMem_empty _)⟩
    simp [h0]
  | succ k ih =>
    intro V hVk hqV
    have h2V : 2 ≤ V.card := by omega
    have hcard_V_pos : 0 < (edgesWithin V).card := by
      rw [card_edgesWithin]; exact Nat.choose_pos h2V
    have hmk1_pos : 0 < (matchingsIn V (k + 1)).card := by
      rw [card_matchingsIn]; exact card_matchings_pos (by omega)
    have hmk_pos : 0 < (matchings (Fin (V.card - 2)) k).card :=
      card_matchings_pos (by omega)
    -- Cardinality recurrence from `sum_exp_matchingsIn_succ` at `lam = 0`
    have hcard_rec : ((k + 1 : ℕ) : ℝ) * ((matchingsIn V (k + 1)).card : ℝ) =
        ((edgesWithin V).card : ℝ) * ((matchings (Fin (V.card - 2)) k).card : ℝ) := by
      have h0 := sum_exp_matchingsIn_succ P 0 V k
      simp only [zero_mul, Real.exp_zero, sum_const, nsmul_eq_mul, mul_one, one_mul] at h0
      rw [h0]
      have hconst (e : Edge U) (he : e ∈ edgesWithin V) :
          ((matchingsIn (V \ e.1.toFinset) k).card : ℝ) =
            ((matchings (Fin (V.card - 2)) k).card : ℝ) := by
        rw [card_matchingsIn]
        have hsub : e.1.toFinset ⊆ V := fun u hu =>
          (mem_edgesWithin.mp he) u (Sym2.mem_toFinset.mp hu)
        have hcard_sdiff : (V \ e.1.toFinset).card = V.card - 2 := by
          rw [card_sdiff_of_subset hsub, Sym2.card_toFinset_of_not_isDiag e.1 e.2]
        rw [hcard_sdiff]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    -- Apply `ih` to each `V \ e.1.toFinset`
    have hinner (e : Edge U) (he : e ∈ edgesWithin V) :
        ∑ M' ∈ matchingsIn (V \ e.1.toFinset) k,
            Real.exp (lam * ((M'.filter fun f => P f = true).card : ℝ)) ≤
          ((matchings (Fin (V.card - 2)) k).card : ℝ) * (1 + q * (Real.exp lam - 1)) ^ k := by
      have hsub : e.1.toFinset ⊆ V := fun u hu =>
        (mem_edgesWithin.mp he) u (Sym2.mem_toFinset.mp hu)
      have hcard_sdiff : (V \ e.1.toFinset).card = V.card - 2 := by
        rw [card_sdiff_of_subset hsub, Sym2.card_toFinset_of_not_isDiag e.1 e.2]
      have hih := ih (V \ e.1.toFinset) (by omega) (fun W hWV hWc =>
        hqV W (hWV.trans sdiff_subset) (by omega))
      have hcm : (matchingsIn (V \ e.1.toFinset) k).card =
        (matchings (Fin (V.card - 2)) k).card := by
        rw [card_matchingsIn, hcard_sdiff]
      rw [hcm] at hih
      have hpos : (0 : ℝ) < ((matchings (Fin (V.card - 2)) k).card : ℝ) :=
        Nat.cast_pos.mpr hmk_pos
      calc ∑ M' ∈ matchingsIn (V \ e.1.toFinset) k,
              Real.exp (lam * ((M'.filter fun f => P f = true).card : ℝ))
          = ((matchings (Fin (V.card - 2)) k).card : ℝ) *
              (((matchings (Fin (V.card - 2)) k).card : ℝ)⁻¹ *
                ∑ M' ∈ matchingsIn (V \ e.1.toFinset) k,
                  Real.exp (lam * ((M'.filter fun f => P f = true).card : ℝ))) := by
            rw [mul_inv_cancel_left₀ hpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hih hpos.le
    -- Outer sum over `e ∈ edgesWithin V`
    have houter : ∑ e ∈ edgesWithin V, Real.exp (lam * (if P e = true then (1 : ℝ) else 0)) ≤
        ((edgesWithin V).card : ℝ) * (1 + q * (Real.exp lam - 1)) := by
      have hexp_ge1 : 1 ≤ Real.exp lam := Real.one_le_exp hlam
      have hterm (e : Edge U) :
          Real.exp (lam * (if P e = true then (1 : ℝ) else 0)) =
            1 + (if P e = true then (1 : ℝ) else 0) * (Real.exp lam - 1) := by
        split_ifs <;> simp
      simp_rw [hterm, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul,
        Finset.sum_boole]
      have hq' := hqV V Subset.rfl (by omega)
      have h1 : (((edgesWithin V).filter fun e => P e = true).card : ℝ) * (Real.exp lam - 1) ≤
          q * ((edgesWithin V).card : ℝ) * (Real.exp lam - 1) :=
        mul_le_mul_of_nonneg_right hq' (sub_nonneg.mpr hexp_ge1)
      linarith
    have hsum_bd := sum_exp_matchingsIn_succ P lam V k
    have hstep_le : ((k + 1 : ℕ) : ℝ) *
          ∑ M ∈ matchingsIn V (k + 1),
            Real.exp (lam * ((M.filter fun e => P e = true).card : ℝ)) ≤
        ((k + 1 : ℕ) : ℝ) * ((matchingsIn V (k + 1)).card : ℝ) *
          (1 + q * (Real.exp lam - 1)) ^ (k + 1) := by
      calc ((k + 1 : ℕ) : ℝ) *
              ∑ M ∈ matchingsIn V (k + 1),
                Real.exp (lam * ((M.filter fun e => P e = true).card : ℝ))
          = ∑ e ∈ edgesWithin V, Real.exp (lam * (if P e = true then (1 : ℝ) else 0)) *
              ∑ M' ∈ matchingsIn (V \ e.1.toFinset) k,
                Real.exp (lam * ((M'.filter fun f => P f = true).card : ℝ)) := hsum_bd
        _ ≤ ∑ e ∈ edgesWithin V, Real.exp (lam * (if P e = true then (1 : ℝ) else 0)) *
              (((matchings (Fin (V.card - 2)) k).card : ℝ) *
                (1 + q * (Real.exp lam - 1)) ^ k) :=
            sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hinner e he) (Real.exp_pos _).le
        _ = (∑ e ∈ edgesWithin V, Real.exp (lam * (if P e = true then (1 : ℝ) else 0))) *
              (((matchings (Fin (V.card - 2)) k).card : ℝ) *
                (1 + q * (Real.exp lam - 1)) ^ k) := (Finset.sum_mul _ _ _).symm
        _ ≤ (((edgesWithin V).card : ℝ) * (1 + q * (Real.exp lam - 1))) *
              (((matchings (Fin (V.card - 2)) k).card : ℝ) *
                (1 + q * (Real.exp lam - 1)) ^ k) := by
            refine mul_le_mul_of_nonneg_right houter ?_
            have : 0 ≤ 1 + q * (Real.exp lam - 1) := by
              have := Real.one_le_exp hlam; nlinarith
            positivity
        _ = (((edgesWithin V).card : ℝ) * ((matchings (Fin (V.card - 2)) k).card : ℝ)) *
              ((1 + q * (Real.exp lam - 1)) ^ k * (1 + q * (Real.exp lam - 1))) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * ((matchingsIn V (k + 1)).card : ℝ) *
              (1 + q * (Real.exp lam - 1)) ^ (k + 1) := by rw [← hcard_rec, pow_succ]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < ((matchingsIn V (k + 1)).card : ℝ) := Nat.cast_pos.mpr hmk1_pos
    have hsum_only : ∑ M ∈ matchingsIn V (k + 1),
          Real.exp (lam * ((M.filter fun e => P e = true).card : ℝ)) ≤
        ((matchingsIn V (k + 1)).card : ℝ) * (1 + q * (Real.exp lam - 1)) ^ (k + 1) := by
      have h1 : ((k + 1 : ℕ) : ℝ) *
            ∑ M ∈ matchingsIn V (k + 1),
              Real.exp (lam * ((M.filter fun e => P e = true).card : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) * (((matchingsIn V (k + 1)).card : ℝ) *
            (1 + q * (Real.exp lam - 1)) ^ (k + 1)) := by linarith
      exact le_of_mul_le_mul_left h1 hk1_pos
    calc ((matchingsIn V (k + 1)).card : ℝ)⁻¹ *
            ∑ M ∈ matchingsIn V (k + 1),
              Real.exp (lam * ((M.filter fun e => P e = true).card : ℝ))
        ≤ ((matchingsIn V (k + 1)).card : ℝ)⁻¹ *
            (((matchingsIn V (k + 1)).card : ℝ) * (1 + q * (Real.exp lam - 1)) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hsum_only (by positivity)
      _ = _ := inv_mul_cancel_left₀ hm_pos.ne' _

/-- Specialization of `expect_exp_count_matchingsIn_le` to `V = univ`. -/
theorem expect_exp_count_matching_le {n m : ℕ} (hmn : 2 * m ≤ n)
    (P : Edge (Fin n) → Bool) {lam q : ℝ} (hlam : 0 ≤ lam) (hq : 0 ≤ q)
    (hqW : ∀ W : Finset (Fin n), n - 2 * m + 2 ≤ W.card →
      (((edgesWithin W).filter fun e => P e = true).card : ℝ) ≤ q * ((edgesWithin W).card : ℝ)) :
    ((matchings (Fin n) m).card : ℝ)⁻¹ *
        ∑ M ∈ matchings (Fin n) m,
          Real.exp (lam * ((M.filter fun e => P e = true).card : ℝ)) ≤
      (1 + q * (Real.exp lam - 1)) ^ m := by
  have h := expect_exp_count_matchingsIn_le P hlam hq m (univ : Finset (Fin n))
    (by simpa using hmn) (fun W _ hWc => hqW W (by simpa using hWc))
  rwa [matchingsIn_univ] at h

/-- Number of crossing edges inside any vertex subset `W` is at most `|W|² / 4`, giving edge
fraction `≤ 1/2 + 1 / (2(|W| - 1))`. -/
theorem card_crossing_edgesWithin_le {n : ℕ} (z : Fin n → Bool) (W : Finset (Fin n))
    (hW2 : 2 ≤ W.card) :
    (((edgesWithin W).filter fun e => edgeCrosses z e = true).card : ℝ) ≤
      (1 / 2 + 1 / (2 * ((W.card : ℝ) - 1))) * ((edgesWithin W).card : ℝ) := by
  let A := W.filter fun u => z u = false
  let B := W.filter fun u => z u = true
  have hAB_card : A.card + B.card = W.card := by
    have hu : A ∪ B = W := by ext u; simp only [A, B, mem_union, mem_filter]; cases z u <;> simp
    have hd : Disjoint A B := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2
      rw [a] at b; cases b
    rw [← card_union_of_disjoint hd, hu]
  have hcount : ((edgesWithin W).filter fun e => edgeCrosses z e = true).card =
    A.card * B.card := by
    rw [← card_product]
    refine (Finset.card_bij (fun p _ =>
      ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr (fun h => by
        have := h ▸ (mem_filter.mp (mem_product.mp ‹_›).1).2
        have hb := (mem_filter.mp (mem_product.mp ‹_›).2).2
        rw [this] at hb; cases hb)⟩) ?_ ?_ ?_).symm
    · intro p hp
      rcases mem_product.mp hp with ⟨hp1, hp2⟩
      rcases mem_filter.mp hp1 with ⟨h1W, h1z⟩
      rcases mem_filter.mp hp2 with ⟨h2W, h2z⟩
      refine mem_filter.mpr ⟨mem_edgesWithin.mpr fun u hu => ?_, ?_⟩
      · rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
      · rw [edgeCrosses_mk, h1z, h2z]; rfl
    · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
      have hs : s(a₁, b₁) = s(a₂, b₂) := congrArg Subtype.val hEq
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exfalso
        have ha := (mem_filter.mp (mem_product.mp h1).1).2
        have hb := (mem_filter.mp (mem_product.mp h2).2).2
        rw [ha] at hb; cases hb
    · intro e he
      rcases mem_filter.mp he with ⟨heW, hcr⟩
      rcases e with ⟨s', hs'⟩
      induction s' using Sym2.ind with
      | _ u v =>
        rw [edgeCrosses_mk] at hcr
        have huW : u ∈ W := (mem_edgesWithin.mp heW) u (Sym2.mem_mk_left u v)
        have hvW : v ∈ W := (mem_edgesWithin.mp heW) v (Sym2.mem_mk_right u v)
        cases hzu : z u <;> cases hzv : z v
        · simp [hzu, hzv] at hcr
        · refine ⟨(u, v), mem_product.mpr ⟨mem_filter.mpr ⟨huW, hzu⟩, mem_filter.mpr ⟨hvW, hzv⟩⟩,
          rfl⟩
        · refine ⟨(v, u), mem_product.mpr ⟨mem_filter.mpr ⟨hvW, hzv⟩, mem_filter.mpr ⟨huW, hzu⟩⟩,
            Subtype.ext Sym2.eq_swap⟩
        · simp [hzu, hzv] at hcr
  have h2ch : 2 * (W.card.choose 2) = W.card * (W.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self W.card).two_dvd
  have hch_eq : ((edgesWithin W).card : ℝ) = (W.card : ℝ) * ((W.card : ℝ) - 1) / 2 := by
    rw [card_edgesWithin]
    have h1 : (2 : ℝ) * ((W.card.choose 2 : ℕ) : ℝ) = (W.card : ℝ) * ((W.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast h2ch
    rw [Nat.cast_sub (by omega : 1 ≤ W.card), Nat.cast_one] at h1
    linarith
  have hW1_pos : (0 : ℝ) < (W.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW2
    linarith
  have ham : ((A.card : ℝ) * (B.card : ℝ)) ≤ (W.card : ℝ) ^ 2 / 4 := by
    have hsum : (A.card : ℝ) + (B.card : ℝ) = (W.card : ℝ) := by exact_mod_cast hAB_card
    nlinarith [sq_nonneg ((A.card : ℝ) - (B.card : ℝ))]
  rw [hcount, Nat.cast_mul, hch_eq]
  have hrhs : (1 / 2 + 1 / (2 * ((W.card : ℝ) - 1))) *
        ((W.card : ℝ) * ((W.card : ℝ) - 1) / 2) = (W.card : ℝ) ^ 2 / 4 := by
    field_simp; ring
  rw [hrhs]; exact ham

/-- Elementary exponential upper bound: for `x ≤ 1/2`, `exp x - 1 ≤ x + 2 x²`. -/
theorem exp_sub_one_le_add_two_sq {x : ℝ} (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ x + 2 * x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ (Real.exp x)⁻¹ * Real.exp x :=
          mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
  nlinarith [sq_nonneg x]

/-- Elementary exponential bound: `(2 / exp 1)^n ≤ 1 / √n` for all `n ≥ 16`. -/
theorem two_div_exp_pow_le_inv_sqrt {n : ℕ} (hn : 16 ≤ n) :
    (2 / Real.exp 1) ^ n ≤ (Real.sqrt (n : ℝ))⁻¹ := by
  have hbase : 2 / Real.exp 1 ≤ 3 / 4 := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h34_pow : ((3 / 4 : ℝ) ^ n) ^ 2 * (n : ℝ) ≤ 1 := by
    have h916 : (9 / 16 : ℝ) ^ n * (n : ℝ) ≤ 1 := by
      have hrec : ∀ k : ℕ, 16 ≤ k → (9 / 16 : ℝ) ^ k * (k : ℝ) ≤ 1 := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ r hr ih =>
          have hstep : (9 / 16 : ℝ) * (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ≤ 1 := by
            have hrR : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            rw [mul_div_assoc', div_le_one (by linarith)]
            push_cast; linarith
          calc (9 / 16 : ℝ) ^ (r + 1) * ((r + 1 : ℕ) : ℝ)
              = ((9 / 16 : ℝ) ^ r * (r : ℝ)) * ((9 / 16 : ℝ) * (((r + 1 : ℕ) : ℝ) / (r : ℝ))) := by
                have hrne : (r : ℝ) ≠ 0 := by positivity
                rw [pow_succ]; field_simp
            _ ≤ 1 * 1 := mul_le_mul ih hstep (by positivity) zero_le_one
            _ = 1 := one_mul 1
      exact hrec n hn
    calc ((3 / 4 : ℝ) ^ n) ^ 2 * (n : ℝ) = (9 / 16 : ℝ) ^ n * (n : ℝ) := by
          rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      _ ≤ 1 := h916
  have hle_sq : ((2 / Real.exp 1) ^ n) ^ 2 ≤ ((Real.sqrt (n : ℝ))⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hn_pos.le, le_inv_comm₀ (by positivity) hn_pos]
    have hpow : ((2 / Real.exp 1) ^ n) ^ 2 ≤ ((3 / 4 : ℝ) ^ n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase n) 2
    have hmul : ((2 / Real.exp 1) ^ n) ^ 2 * (n : ℝ) ≤ 1 := by
      calc ((2 / Real.exp 1) ^ n) ^ 2 * (n : ℝ)
          ≤ ((3 / 4 : ℝ) ^ n) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hpow hn_pos.le
        _ ≤ 1 := h34_pow
    rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hmul
  have h1 := Real.sqrt_le_sqrt hle_sq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1

end MatchingMGF

/-! ### Balanced Bipartitions and YES-Case Chebyshev Bound -/

section YesCaseBounds

/-- For a uniformly random `x : Fin n → Bool`, the imbalance `|#{x = true} - #{x = false}|` exceeds
`2 * n^{3/4}` with probability at most `1 / (4 √n)` (when `n ≥ 1`). -/
theorem prob_unbalanced_bipartition_le {n : ℕ} (hn1 : 1 ≤ n) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
        {x | 2 * (n : ℝ) ^ (3 / 4 : ℝ) <
          |((univ.filter fun u : Fin n => x u = true).card : ℝ) -
            ((univ.filter fun u : Fin n => x u = false).card : ℝ)|}).toReal ≤
      (4 * Real.sqrt (n : ℝ))⁻¹ := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  -- Write `#{x = true} - #{x = false} = ∑ u, s(x u)` where `s true = 1, s false = -1`
  let sgn (b : Bool) : ℝ := if b then 1 else -1
  have hdiff (x : Fin n → Bool) :
      ((univ.filter fun u : Fin n => x u = true).card : ℝ) -
        ((univ.filter fun u : Fin n => x u = false).card : ℝ) = ∑ u : Fin n, sgn (x u) := by
    have hterm (u : Fin n) : sgn (x u) = (if x u = true then (1 : ℝ) else 0) -
        (if x u = false then 1 else 0) := by cases x u <;> simp [sgn]
    simp_rw [hterm, sum_sub_distrib, Finset.sum_boole]
  -- Exact second moment: `∑_{x : Fin n → Bool} (∑ u, sgn (x u))^2 = n * 2^n`
  have h2nd : ∑ x : Fin n → Bool, (∑ u : Fin n, sgn (x u)) ^ 2 = (n : ℝ) * (2 : ℝ) ^ n := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (u : Fin n) :
        ∑ x : Fin n → Bool, ∑ v : Fin n, sgn (x u) * sgn (x v) = (2 : ℝ) ^ n := by
      rw [Finset.sum_comm]
      have hpair (v : Fin n) : ∑ x : Fin n → Bool, sgn (x u) * sgn (x v) =
          if v = u then (2 : ℝ) ^ n else 0 := by
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte]
          have hsq (x : Fin n → Bool) : sgn (x v) * sgn (x v) = 1 := by cases x v <;> simp [sgn]
          simp [hsq, sum_const, Fintype.card_bool, Fintype.card_fin]
        · simp only [hvu, ↓reduceIte]
          let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x v !(x v)
          have hinv (x : Fin n → Bool) : flip (flip x) = x := by
            funext w; by_cases hw : w = v
            · subst hw; simp [flip]
            · simp [flip, Function.update_of_ne hw]
          have hneg (x : Fin n →
            Bool) : sgn (flip x u) * sgn (flip x v) = -(sgn (x u) * sgn (x v)) := by
            simp only [flip, Function.update_self, Function.update_of_ne (Ne.symm hvu)]
            cases x u <;> cases x v <;> simp [sgn]
          have heq : ∑ x : Fin n → Bool, sgn (flip x u) * sgn (flip x v) =
              ∑ x : Fin n → Bool, sgn (x u) * sgn (x v) :=
            Fintype.sum_equiv (Equiv.ofBijective flip
              ⟨fun a b h => by have := congrArg flip h; rwa [hinv, hinv] at this,
                fun b => ⟨flip b, hinv b⟩⟩) _ _ fun _ => rfl
          simp_rw [hneg, Finset.sum_neg_distrib] at heq
          linarith
      simp only [hpair, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Apply Markov on `S^2 > (2 n^{3/4})^2 = 4 n^{3/2}`
  let bad : Finset (Fin n → Bool) := univ.filter fun x =>
    2 * (n : ℝ) ^ (3 / 4 : ℝ) < |∑ u : Fin n, sgn (x u)|
  have hset : {x : Fin n → Bool | 2 * (n : ℝ) ^ (3 / 4 : ℝ) <
      |((univ.filter fun u : Fin n => x u = true).card : ℝ) -
        ((univ.filter fun u : Fin n => x u = false).card : ℝ)|} = (bad : Set (Fin n → Bool)) := by
    ext x; simp [bad, hdiff x]
  rw [hset, PMF.toOuterMeasure_apply_finset]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, sum_const, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]
  have hmarkov : (4 * (n : ℝ) ^ (3 / 2 : ℝ)) * (bad.card : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
    have h4 : (2 * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    calc (4 * (n : ℝ) ^ (3 / 2 : ℝ)) * (bad.card : ℝ)
        = ∑ _x ∈ bad, (2 * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
          rw [sum_const, nsmul_eq_mul, h4, mul_comm]
      _ ≤ ∑ x ∈ bad, (∑ u : Fin n, sgn (x u)) ^ 2 := by
          refine sum_le_sum fun x hx => ?_
          have hlt := (mem_filter.mp hx).2
          have hsq : (2 * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 ≤ |∑ u : Fin n, sgn (x u)| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlt.le 2
          rwa [sq_abs] at hsq
      _ ≤ ∑ x : Fin n → Bool, (∑ u : Fin n, sgn (x u)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ bad) fun _ _ _ => sq_nonneg _
      _ = (n : ℝ) * (2 : ℝ) ^ n := h2nd
  have hpow_rel : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
  rw [hpow_rel] at hmarkov
  have hden_pos : 0 < 4 * Real.sqrt (n : ℝ) * (2 : ℝ) ^ n := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have : (bad.card : ℝ) * (4 * Real.sqrt (n : ℝ)) * (n : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) := by linarith
  exact le_of_mul_le_mul_right this hn_pos

/-- Pure algebraic excess bound for the variance of crossing edges in a random matching. -/
private theorem matching_crossing_excess_le {n m a b : ℕ} (hn8 : 8 ≤ n) (hmn4 : 4 * m ≤ n)
    (hm2' : 2 ≤ m) (hab_sum : a + b = n) :
    ((a * b * ((a - 1) * (b - 1)) : ℕ) : ℝ) * psi n m 2 -
      ((a : ℝ) * (b : ℝ) * psi n m 1) ^ 2 ≤ 1 := by
  by_cases hab0 : a = 0 ∨ b = 0
  · rcases hab0 with ha | hb
    · simp [ha]
    · simp [hb]
  push Not at hab0
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero hab0.1
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hab0.2
  have hpsi1 : psi n m 1 = (m : ℝ) / ((n.choose 2 : ℕ) : ℝ) := by simp [psi_succ, psi_zero]
  have hpsi2 : psi n m 2 = (m : ℝ) * ((m - 1 : ℕ) : ℝ) /
      (((n.choose 2 : ℕ) : ℝ) * (((n - 2).choose 2 : ℕ) : ℝ)) := by
    simp only [psi_succ, psi_zero, mul_one]; ring
  have hc1_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2_pos : (0 : ℝ) < (((n - 2).choose 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h2c1 : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hr : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hr
  have h2c2 : (2 : ℝ) * (((n - 2).choose 2 : ℕ) : ℝ) = ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    have hnat : 2 * (n - 2).choose 2 = (n - 2) * (n - 3) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 2)).two_dvd
    have hr : (2 : ℝ) * (((n - 2).choose 2 : ℕ) : ℝ) =
        ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n)] at hr
  have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
  have hmR : 4 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn4
  have hab_R : (a : ℝ) + (b : ℝ) = (n : ℝ) := by exact_mod_cast hab_sum
  have hab_le : (a : ℝ) * (b : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    nlinarith only [hab_R, sq_nonneg ((a : ℝ) - (b : ℝ))]
  have hnum_cast : ((a * b * ((a - 1) * (b - 1)) : ℕ) : ℝ) =
      (a : ℝ) * (b : ℝ) * (((a : ℝ) - 1) * ((b : ℝ) - 1)) := by
    push_cast [Nat.cast_sub ha1, Nat.cast_sub hb1]; ring
  have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hdiff_c : (((a : ℝ) - 1) * ((b : ℝ) - 1)) * ((n.choose 2 : ℕ) : ℝ) -
      ((a : ℝ) * (b : ℝ)) * (((n - 2).choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    have hprod : ((a : ℝ) - 1) * ((b : ℝ) - 1) = (a : ℝ) * (b : ℝ) - (n : ℝ) + 1 := by
      linarith only [hab_R, show ((a : ℝ) - 1) * ((b : ℝ) - 1) =
        (a : ℝ) * (b : ℝ) - ((a : ℝ) + (b : ℝ)) + 1 by ring]
    nlinarith only [h2c1, h2c2, hab_le, hprod, hnR]
  have hc1_ge : (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := by nlinarith only [h2c1, hnR]
  have hc2_ge : (n : ℝ) ^ 2 / 8 ≤ (((n - 2).choose 2 : ℕ) : ℝ) := by nlinarith only [h2c2, hnR]
  rw [hpsi1, hpsi2, hnum_cast]
  have h1 : (a : ℝ) * (b : ℝ) * (((a : ℝ) - 1) * ((b : ℝ) - 1)) *
        ((m : ℝ) * ((m - 1 : ℕ) : ℝ) / (((n.choose 2 : ℕ) : ℝ) * (((n - 2).choose 2 : ℕ) : ℝ))) ≤
      (a : ℝ) * (b : ℝ) * (((a : ℝ) - 1) * ((b : ℝ) - 1)) *
        ((m : ℝ) ^ 2 / (((n.choose 2 : ℕ) : ℝ) * (((n - 2).choose 2 : ℕ) : ℝ))) := by
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    refine mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (by nlinarith only [hm1_le, hm_nonneg] : (m : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2)
        (by positivity)) ?_
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
  have hcomb : (a : ℝ) * (b : ℝ) * (((a : ℝ) - 1) * ((b : ℝ) - 1)) *
        ((m : ℝ) ^ 2 / (((n.choose 2 : ℕ) : ℝ) * (((n - 2).choose 2 : ℕ) : ℝ))) -
        ((a : ℝ) * (b : ℝ) * ((m : ℝ) / ((n.choose 2 : ℕ) : ℝ))) ^ 2 =
      (m : ℝ) ^ 2 * ((a : ℝ) * (b : ℝ)) *
        ((((a : ℝ) - 1) * ((b : ℝ) - 1)) * ((n.choose 2 : ℕ) : ℝ) -
          ((a : ℝ) * (b : ℝ)) * (((n - 2).choose 2 : ℕ) : ℝ)) /
        (((n.choose 2 : ℕ) : ℝ) ^ 2 * (((n - 2).choose 2 : ℕ) : ℝ)) := by
    field_simp
  have hden_ge : (n : ℝ) ^ 6 / 128 ≤
      ((n.choose 2 : ℕ) : ℝ) ^ 2 * (((n - 2).choose 2 : ℕ) : ℝ) := by
    have hsq : ((n : ℝ) ^ 2 / 4) ^ 2 ≤ ((n.choose 2 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc1_ge 2
    have hmul := mul_le_mul hsq hc2_ge (by positivity) (by positivity)
    linarith only [hmul, show ((n : ℝ) ^ 2 / 4) ^ 2 * ((n : ℝ) ^ 2 / 8) = (n : ℝ) ^ 6 / 128 by ring]
  have hnum_le : (m : ℝ) ^ 2 * ((a : ℝ) * (b : ℝ)) *
        ((((a : ℝ) - 1) * ((b : ℝ) - 1)) * ((n.choose 2 : ℕ) : ℝ) -
          ((a : ℝ) * (b : ℝ)) * (((n - 2).choose 2 : ℕ) : ℝ)) ≤ (n : ℝ) ^ 6 / 256 := by
    have hm2_le : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 16 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hmR, hm0, hnR]
    have hprod1 : (m : ℝ) ^ 2 * ((a : ℝ) * (b : ℝ)) ≤ (n : ℝ) ^ 4 / 64 := by
      have hmul := mul_le_mul hm2_le hab_le (by positivity) (by positivity)
      linarith only [hmul, show ((n : ℝ) ^ 2 / 16) * ((n : ℝ) ^ 2 / 4) = (n : ℝ) ^ 4 / 64 by ring]
    by_cases hneg : (((a : ℝ) - 1) * ((b : ℝ) - 1)) * ((n.choose 2 : ℕ) : ℝ) -
        ((a : ℝ) * (b : ℝ)) * (((n - 2).choose 2 : ℕ) : ℝ) ≤ 0
    · have hle0 : (m : ℝ) ^ 2 * ((a : ℝ) * (b : ℝ)) *
          ((((a : ℝ) - 1) * ((b : ℝ) - 1)) * ((n.choose 2 : ℕ) : ℝ) -
            ((a : ℝ) * (b : ℝ)) * (((n - 2).choose 2 : ℕ) : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 6 / 256 := by positivity
      linarith only [hle0, hnn]
    · push Not at hneg
      have hmul := mul_le_mul hprod1 hdiff_c hneg.le (by positivity)
      linarith only [hmul, show ((n : ℝ) ^ 4 / 64) * ((n : ℝ) ^ 2 / 4) = (n : ℝ) ^ 6 / 256 by ring]
  have hfrac : (m : ℝ) ^ 2 * ((a : ℝ) * (b : ℝ)) *
        ((((a : ℝ) - 1) * ((b : ℝ) - 1)) * ((n.choose 2 : ℕ) : ℝ) -
          ((a : ℝ) * (b : ℝ)) * (((n - 2).choose 2 : ℕ) : ℝ)) /
        (((n.choose 2 : ℕ) : ℝ) ^ 2 * (((n - 2).choose 2 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 6 := by positivity
    linarith only [hnum_le, hden_ge, hnn]
  linarith only [h1, hcomb, hfrac]

/-- Exact first and second moment of the crossing-edge count `c_x(M) = |{e ∈ M | edgeCrosses x e}|`
for a uniformly random matching `M ∈ matchings (Fin n) m`, yielding `Var(c_x(M)) ≤ m + 1`. -/
theorem matching_crossing_mean_var {n m : ℕ} (hn8 : 8 ≤ n) (hmn4 : 4 * m ≤ n)
    (x : Fin n → Bool) :
    let a : ℕ := (univ.filter fun u : Fin n => x u = false).card
    let b : ℕ := (univ.filter fun u : Fin n => x u = true).card
    let c (M : Finset (Edge (Fin n))) : ℝ := ((M.filter fun e => edgeCrosses x e = true).card : ℝ)
    let μ : ℝ := ((matchings (Fin n) m).card : ℝ)⁻¹ * ∑ M ∈ matchings (Fin n) m, c M
    μ = (a : ℝ) * (b : ℝ) * psi n m 1 ∧
      ((matchings (Fin n) m).card : ℝ)⁻¹ * ∑ M ∈ matchings (Fin n) m, (c M - μ) ^ 2 ≤
        (m : ℝ) + 1 := by
  classical
  intro a b c μ
  have hmn : 2 * m ≤ n := by omega
  have hMpos : (0 : ℝ) < ((matchings (Fin n) m).card : ℝ) :=
    Nat.cast_pos.mpr (card_matchings_pos hmn)
  have hOm_card : (Fintype.card (LabeledMatching (Fin n) m) : ℝ) =
      (2 : ℝ) ^ m * ((matchings (Fin n) m).card : ℝ) := by
    rw [card_labeledMatching]; push_cast; rfl
  -- Helper: fraction of matchings containing a fixed matching `S` (`|S| ≤ m`) equals `psi n m |S|`
  have hsupset (S : Finset (Edge (Fin n))) (hS : IsMatching S) (hSm : S.card ≤ m) :
      (((matchings (Fin n) m).filter fun M => S ⊆ M).card : ℝ) / ((matchings (Fin n) m).card : ℝ) =
        psi n m S.card := by
    have hlab := card_filter_supset_labeledMatching_div hS hSm (by simpa using hmn)
    simp only [Fintype.card_fin] at hlab
    -- Count labeled matchings with `S ⊆ supp y` as `2^m * #{M ∈ matchings | S ⊆ M}`
    have hcnt : ((univ.filter fun y : LabeledMatching (Fin n) m => S ⊆ supp y.toFun).card : ℝ) =
        (2 : ℝ) ^ m * (((matchings (Fin n) m).filter fun M => S ⊆ M).card : ℝ) := by
      have hnat : (univ.filter fun y : LabeledMatching (Fin n) m => S ⊆ supp y.toFun).card =
          2 ^ m * ((matchings (Fin n) m).filter fun M => S ⊆ M).card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := fun y : LabeledMatching (Fin n) m => supp y.toFun)
          (s := univ.filter fun y : LabeledMatching (Fin n) m => S ⊆ supp y.toFun)
          (t := (matchings (Fin n) m).filter fun M => S ⊆ M)
          (fun y hy => mem_filter.mpr ⟨mem_matchings.mpr ⟨y.isMatching_supp, y.card_supp⟩,
            (mem_filter.mp hy).2⟩)
        rw [hfib]
        have hfiber (M : Finset (Edge (Fin n)))
          (hM : M ∈ (matchings (Fin n) m).filter fun M => S ⊆ M) :
            ((univ.filter fun y : LabeledMatching (Fin n) m => S ⊆ supp y.toFun).filter
              fun y => supp y.toFun = M).card = 2 ^ m := by
          rcases mem_filter.mp hM with ⟨hMm, hSM⟩
          rcases mem_matchings.mp hMm with ⟨hMmatch, hMcard⟩
          have hflt : (univ.filter fun y : LabeledMatching (Fin n) m => S ⊆ supp y.toFun).filter
              (fun y => supp y.toFun = M) =
              univ.filter fun y : LabeledMatching (Fin n) m => supp y.toFun = M := by
            ext y; simp only [mem_filter, mem_univ, true_and]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨h ▸ hSM, h⟩
          rw [hflt]
          have hbij : (univ.filter fun y : LabeledMatching (Fin n) m => supp y.toFun = M).card =
              Fintype.card (M → Bool) := by
            refine Finset.card_bij (fun y _ e => y.toFun e.1 == .neg)
              (fun _ _ => mem_univ _) ?_ ?_
            · intro y₁ h1 y₂ h2 hEq
              have hs1 := (mem_filter.mp h1).2
              have hs2 := (mem_filter.mp h2).2
              ext e
              by_cases he : e ∈ M
              · have heq := congrFun hEq ⟨e, he⟩
                have hne1 : y₁.toFun e ≠ .zero := mem_supp.mp (hs1.symm ▸ he)
                have hne2 : y₂.toFun e ≠ .zero := mem_supp.mp (hs2.symm ▸ he)
                cases h1' : y₁.toFun e <;> cases h2' : y₂.toFun e <;> simp_all
              · have hz1 : y₁.toFun e = .zero := by
                  by_contra h; exact he (hs1 ▸ mem_supp.mpr h)
                have hz2 : y₂.toFun e = .zero := by
                  by_contra h; exact he (hs2 ▸ mem_supp.mpr h)
                rw [hz1, hz2]
            · intro σ _
              let y : LabeledMatching (Fin n) m :=
                { toFun := fun e => if h : e ∈ M then EdgeLabel.ofBool (σ ⟨e, h⟩) else .zero
                  isMatching_supp := by
                    have hsp : supp (fun e => if h : e ∈ M then EdgeLabel.ofBool (σ ⟨e,
                      h⟩) else .zero) = M := by
                      ext e; simp only [mem_supp]; split_ifs with h <;> simp [h]
                    rwa [hsp]
                  card_supp := by
                    have hsp : supp (fun e => if h : e ∈ M then EdgeLabel.ofBool (σ ⟨e,
                      h⟩) else .zero) = M := by
                      ext e; simp only [mem_supp]; split_ifs with h <;> simp [h]
                    rwa [hsp] }
              refine ⟨y, mem_filter.mpr ⟨mem_univ _, by
                ext e; simp only [mem_supp, y]; split_ifs with h <;> simp [h]⟩, ?_⟩
              funext e
              simp only [y, dite_eq_left e.2]
              cases σ e <;> decide
          rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hMcard]
        rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm]
      exact_mod_cast hnat
    rw [hcnt, hOm_card, mul_div_mul_left _ _ (by positivity)] at hlab
    exact hlab
  -- Set of crossing edges `E_cross` of size `a * b`
  let E_cross : Finset (Edge (Fin n)) := univ.filter fun e => edgeCrosses x e = true
  have hE_card : E_cross.card = a * b := by
    let A := univ.filter fun u : Fin n => x u = false
    let B := univ.filter fun u : Fin n => x u = true
    change E_cross.card = A.card * B.card
    rw [← card_product]
    refine (Finset.card_bij (fun p hp =>
      ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr (fun h => by
        have ha := (mem_filter.mp (mem_product.mp hp).1).2
        have hb := (mem_filter.mp (mem_product.mp hp).2).2
        rw [h] at ha; rw [ha] at hb; cases hb)⟩) ?_ ?_ ?_).symm
    · intro p hp
      rcases mem_product.mp hp with ⟨h1, h2⟩
      rw [mem_filter]
      exact ⟨mem_univ _, by rw [edgeCrosses_mk, (mem_filter.mp h1).2, (mem_filter.mp h2).2]; rfl⟩
    · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 hEq
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exfalso
        have ha := (mem_filter.mp (mem_product.mp h1).1).2
        have hb := (mem_filter.mp (mem_product.mp h2).2).2
        rw [ha] at hb; cases hb
    · intro e he
      rcases e with ⟨s', hs'⟩
      induction s' using Sym2.ind with
      | _ u v =>
        have hcr := (mem_filter.mp he).2
        rw [edgeCrosses_mk] at hcr
        cases hxu : x u <;> cases hxv : x v
        · simp [hxu, hxv] at hcr
        · exact ⟨(u, v), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxu⟩,
            mem_filter.mpr ⟨mem_univ _, hxv⟩⟩, rfl⟩
        · exact ⟨(v, u), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxv⟩,
            mem_filter.mpr ⟨mem_univ _, hxu⟩⟩, Subtype.ext Sym2.eq_swap⟩
        · simp [hxu, hxv] at hcr
  have hc_eq (M : Finset (Edge (Fin n))) :
      c M = ∑ e ∈ E_cross, if e ∈ M then (1 : ℝ) else 0 := by
    simp only [c, E_cross]
    rw [Finset.sum_boole]
    congr 2; ext e; simp [and_comm]
  -- (1) Exact mean `μ = a * b * psi n m 1`
  have hμ_eq : μ = (a : ℝ) * (b : ℝ) * psi n m 1 := by
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : matchings (Fin n) 0 = {∅} := by
        ext M; simp only [mem_matchings, mem_singleton]
        exact ⟨fun ⟨_, hc⟩ => card_eq_zero.mp hc, fun h => h ▸ ⟨isMatching_empty, card_empty⟩⟩
      simp [μ, c, h0, psi_succ, psi_zero]
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    simp only [μ, hc_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm (e : Edge (Fin n)) :
        ((matchings (Fin n) m).card : ℝ)⁻¹ *
            ∑ M ∈ matchings (Fin n) m, (if e ∈ M then (1 : ℝ) else 0) = psi n m 1 := by
      rw [Finset.sum_boole, ← div_eq_inv_mul]
      have hS : IsMatching ({e} : Finset (Edge (Fin n))) := by
        intro e₁ h1 e₂ h2 hne; rcases mem_singleton.mp h1 with rfl
        rcases mem_singleton.mp h2 with rfl; exact absurd rfl hne
      have hflt : (matchings (Fin n) m).filter (fun M => e ∈ M) =
          (matchings (Fin n) m).filter (fun M => ({e} : Finset (Edge (Fin n))) ⊆ M) := by
        ext M; simp
      rw [hflt, hsupset {e} hS (by simpa using hm1), card_singleton]
    simp_rw [hterm, sum_const, nsmul_eq_mul, hE_card, Nat.cast_mul]
  refine ⟨hμ_eq, ?_⟩
  -- (2) Variance identity: `E[(c - μ)^2] = E[c^2] - μ^2 ≤ m + 1`
  have hvar_eq : ((matchings (Fin n) m).card : ℝ)⁻¹ * ∑ M ∈ matchings (Fin n) m, (c M - μ) ^ 2 =
      ((matchings (Fin n) m).card : ℝ)⁻¹ * ∑ M ∈ matchings (Fin n) m, c M ^ 2 - μ ^ 2 := by
    have hexp (M : Finset (Edge (Fin n))) : (c M - μ) ^ 2 = c M ^ 2 - 2 * μ * c M + μ ^ 2 := by ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
    have hsum_c : ∑ M ∈ matchings (Fin n) m, c M = ((matchings (Fin n) m).card : ℝ) * μ := by
      simp only [μ]; rw [mul_inv_cancel_left₀ hMpos.ne']
    rw [hsum_c]
    field_simp; ring
  rw [hvar_eq]
  by_cases hm2 : m < 2
  · -- When `m ≤ 1`, `c M ∈ {0, 1}` so `c M ^ 2 ≤ c M` and `E[c^2] - μ^2 ≤ μ ≤ m ≤ m + 1`
    have hcsq (M : Finset (Edge (Fin n))) (hM : M ∈ matchings (Fin n) m) : c M ^ 2 ≤ c M := by
      have hle1 : (M.filter fun e => edgeCrosses x e = true).card ≤ 1 := by
        have := card_le_card (filter_subset (fun e => edgeCrosses x e = true) M)
        rw [(mem_matchings.mp hM).2] at this; omega
      have h1R : c M ≤ 1 := by simp only [c]; exact_mod_cast hle1
      have h0R : 0 ≤ c M := by positivity
      nlinarith
    have hE2_le : ((matchings (Fin n) m).card : ℝ)⁻¹ * ∑ M ∈ matchings (Fin n) m, c M ^ 2 ≤ μ :=
      mul_le_mul_of_nonneg_left (sum_le_sum hcsq) (by positivity)
    have hμ_le : μ ≤ (m : ℝ) := by
      have h1 (M : Finset (Edge (Fin n))) (hM : M ∈ matchings (Fin n) m) : c M ≤ (m : ℝ) := by
        have := card_le_card (filter_subset (fun e => edgeCrosses x e = true) M)
        rw [(mem_matchings.mp hM).2] at this; simp only [c]; exact_mod_cast this
      calc μ ≤ ((matchings (Fin n) m).card : ℝ)⁻¹ * ∑ _M ∈ matchings (Fin n) m, (m : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_le_sum h1) (by positivity)
        _ = (m : ℝ) := by rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hMpos.ne']
    nlinarith [sq_nonneg μ]
  have hm2' : 2 ≤ m := not_lt.mp hm2
  -- Expand `E[c^2] = μ + ∑_{e₁ ≠ e₂ disjoint in E_cross} psi n m 2`
  have hE2_le : ((matchings (Fin n) m).card : ℝ)⁻¹ * ∑ M ∈ matchings (Fin n) m, c M ^ 2 ≤
      μ + ((a * b * ((a - 1) * (b - 1)) : ℕ) : ℝ) * psi n m 2 := by
    have hpair_sum : ((matchings (Fin n) m).card : ℝ)⁻¹ * ∑ M ∈ matchings (Fin n) m, c M ^ 2 =
        μ + ∑ p ∈ (E_cross ×ˢ E_cross).filter (fun p => p.1 ≠ p.2 ∧
          Disjoint p.1.1.toFinset p.2.1.toFinset),
          psi n m 2 := by
      have hexp2 (M : Finset (Edge (Fin n))) (hM : M ∈ matchings (Fin n) m) :
          c M ^ 2 = c M + ∑ p ∈ (E_cross ×ˢ E_cross).filter
              (fun p => p.1 ≠ p.2 ∧ Disjoint p.1.1.toFinset p.2.1.toFinset),
            if p.1 ∈ M ∧ p.2 ∈ M then (1 : ℝ) else 0 := by
        conv_lhs => rw [sq, hc_eq M]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        have hite (p : Edge (Fin n) × Edge (Fin n)) :
            (if p.1 ∈ M then (1 : ℝ) else 0) * (if p.2 ∈ M then (1 : ℝ) else 0) =
              if p.1 ∈ M ∧ p.2 ∈ M then 1 else 0 := by split_ifs <;> simp_all
        simp_rw [hite]
        -- Split `E_cross ×ˢ E_cross` into diagonal (`p.1 = p.2`), off-diag disjoint, and incident
        have hinc0 (p : Edge (Fin n) × Edge (Fin n)) (hne : p.1 ≠ p.2)
            (hnd : ¬Disjoint p.1.1.toFinset p.2.1.toFinset) :
            (if p.1 ∈ M ∧ p.2 ∈ M then (1 : ℝ) else 0) = 0 := by
          split_ifs with hboth
          · exfalso
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨u, hu1, hu2⟩ := hnd
            exact (mem_matchings.mp hM).1 p.1 hboth.1 p.2 hboth.2 hne u
              (Sym2.mem_toFinset.mp hu1) (Sym2.mem_toFinset.mp hu2)
          · rfl
        rw [← Finset.sum_filter_add_sum_filter_not (E_cross ×ˢ E_cross) (fun p => p.1 = p.2)]
        have hdiag : ∑ p ∈ (E_cross ×ˢ E_cross).filter (fun p => p.1 = p.2),
              (if p.1 ∈ M ∧ p.2 ∈ M then (1 : ℝ) else 0) = c M := by
          rw [hc_eq M]
          refine Finset.sum_bij (fun p _ => p.1)
            (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
            (fun p₁ h1 p₂ h2 heq => Prod.ext heq
              ((mem_filter.mp h1).2.symm.trans (heq.trans (mem_filter.mp h2).2)))
            (fun e he => ⟨(e, e), mem_filter.mpr ⟨mem_product.mpr ⟨he, he⟩, rfl⟩, rfl⟩)
            (fun p hp => by rw [(mem_filter.mp hp).2]; simp)
        rw [hdiag]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not
          ((E_cross ×ˢ E_cross).filter fun p => ¬p.1 = p.2)
          (fun p => Disjoint p.1.1.toFinset p.2.1.toFinset)]
        have hzero : ∑ p ∈ ((E_cross ×ˢ E_cross).filter fun p => ¬p.1 = p.2).filter
              (fun p => ¬Disjoint p.1.1.toFinset p.2.1.toFinset),
            (if p.1 ∈ M ∧ p.2 ∈ M then (1 : ℝ) else 0) = 0 := by
          refine sum_eq_zero fun p hp => ?_
          rcases mem_filter.mp hp with ⟨hp1, hnd⟩
          exact hinc0 p (mem_filter.mp hp1).2 hnd
        rw [hzero, add_zero]
        congr 1; ext p; simp [and_assoc]
      have hsum_all := sum_congr rfl hexp2
      rw [hsum_all, sum_add_distrib, mul_add]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rcases (mem_filter.mp hp).2 with ⟨hne, hdisj⟩
      rw [Finset.sum_boole, ← div_eq_inv_mul]
      have hSm : IsMatching ({p.1, p.2} : Finset (Edge (Fin n))) := by
        intro e₁ h1 e₂ h2 hne' u hu1 hu2
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne'
        · rcases mem_singleton.mp h2' with rfl
          exact Finset.disjoint_left.mp hdisj (Sym2.mem_toFinset.mpr hu1)
            (Sym2.mem_toFinset.mpr hu2)
        · rcases mem_singleton.mp h1' with rfl
          exact Finset.disjoint_right.mp hdisj (Sym2.mem_toFinset.mpr hu1)
            (Sym2.mem_toFinset.mpr hu2)
        · rcases mem_singleton.mp h1' with rfl; rcases mem_singleton.mp h2' with rfl
          exact absurd rfl hne'
      have hSc : ({p.1, p.2} : Finset (Edge (Fin n))).card = 2 := card_pair hne
      have hflt : (matchings (Fin n) m).filter (fun M => p.1 ∈ M ∧ p.2 ∈ M) =
          (matchings (Fin n) m).filter (fun M => ({p.1, p.2} : Finset (Edge (Fin n))) ⊆ M) := by
        ext M; simp [Finset.insert_subset_iff]
      rw [hflt, hsupset {p.1, p.2} hSm (by omega), hSc]
    rw [hpair_sum, sum_const, nsmul_eq_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (psi_pos hm2' hmn).le)
    -- Count ordered disjoint pairs in `E_cross ×ˢ E_cross`: at most `a * b * ((a - 1) * (b - 1))`
    have hcnt_le : ((E_cross ×ˢ E_cross).filter
          (fun p => p.1 ≠ p.2 ∧ Disjoint p.1.1.toFinset p.2.1.toFinset)).card ≤
        a * b * ((a - 1) * (b - 1)) := by
      let A := univ.filter fun u : Fin n => x u = false
      let B := univ.filter fun u : Fin n => x u = true
      change _ ≤ A.card * B.card * ((A.card - 1) * (B.card - 1))
      -- Bound via fiberwise sum over `e₁ ∈ E_cross`: each `e₁` uses 1 vertex from `A` and 1 from
      -- `B`
      have hfib : ((E_cross ×ˢ E_cross).filter
            (fun p => p.1 ≠ p.2 ∧ Disjoint p.1.1.toFinset p.2.1.toFinset)).card ≤
          ∑ e₁ ∈ E_cross, (E_cross.filter fun e₂ => Disjoint e₁.1.toFinset e₂.1.toFinset).card := by
        have hsub : (E_cross ×ˢ E_cross).filter
            (fun p => p.1 ≠ p.2 ∧ Disjoint p.1.1.toFinset p.2.1.toFinset) ⊆
            E_cross.biUnion fun e₁ =>
              (E_cross.filter fun e₂ => Disjoint e₁.1.toFinset e₂.1.toFinset).map
                ⟨fun e₂ => (e₁, e₂), fun _ _ h => (Prod.ext_iff.mp h).2⟩ := by
          intro p hp
          rcases mem_filter.mp hp with ⟨hpE, _, hdisj⟩
          rcases mem_product.mp hpE with ⟨h1, h2⟩
          exact mem_biUnion.mpr ⟨p.1, h1, mem_map.mpr ⟨p.2, mem_filter.mpr ⟨h2, hdisj⟩, rfl⟩⟩
        calc _ ≤ _ := card_le_card hsub
          _ ≤ ∑ e₁ ∈ E_cross, _ := card_biUnion_le
          _ = _ := sum_congr rfl fun _ _ => card_map _
      have hrow (e₁ : Edge (Fin n)) (he₁ : e₁ ∈ E_cross) :
          (E_cross.filter fun e₂ => Disjoint e₁.1.toFinset e₂.1.toFinset).card ≤
            (A.card - 1) * (B.card - 1) := by
        rcases e₁ with ⟨s₁, hs₁⟩
        induction s₁ using Sym2.ind with
        | _ u₁ v₁ =>
          have hcr := (mem_filter.mp he₁).2
          rw [edgeCrosses_mk] at hcr
          -- Identify which endpoint is in `A` and which in `B`
          have hexAB : ∃ uA ∈ A, ∃ vB ∈ B, s(u₁, v₁) = s(uA, vB) := by
            cases hxu : x u₁ <;> cases hxv : x v₁
            · simp [hxu, hxv] at hcr
            · exact ⟨u₁, mem_filter.mpr ⟨mem_univ _, hxu⟩, v₁, mem_filter.mpr ⟨mem_univ _, hxv⟩,
              rfl⟩
            · exact ⟨v₁, mem_filter.mpr ⟨mem_univ _, hxv⟩, u₁, mem_filter.mpr ⟨mem_univ _, hxu⟩,
                Sym2.eq_swap⟩
            · simp [hxu, hxv] at hcr
          obtain ⟨uA, huA, vB, hvB, hsev⟩ := hexAB
          have hcardA : (A.erase uA).card = A.card - 1 := card_erase_of_mem huA
          have hcardB : (B.erase vB).card = B.card - 1 := card_erase_of_mem hvB
          rw [← hcardA, ← hcardB, ← card_product]
          refine Finset.card_le_card_of_injOn
            (fun e₂ =>
              if h : ∃ u ∈ A.erase uA, ∃ v ∈ B.erase vB, e₂.1 = s(u, v) then
                (h.choose, h.choose_spec.2.choose)
              else (uA, vB))
            (fun e₂ he₂ => by
              rcases mem_filter.mp he₂ with ⟨he₂E, hdisj⟩
              have hex : ∃ u ∈ A.erase uA, ∃ v ∈ B.erase vB, e₂.1 = s(u, v) := by
                rcases e₂ with ⟨s₂, hs₂⟩
                induction s₂ using Sym2.ind with
                | _ u₂ v₂ =>
                  have hcr2 := (mem_filter.mp he₂E).2
                  rw [edgeCrosses_mk] at hcr2
                  have hnu : u₂ ≠ uA ∧ u₂ ≠ vB := by
                    have hmem2 : u₂ ∈ s(u₂, v₂).toFinset :=
                      Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)
                    have hnot := Finset.disjoint_right.mp hdisj hmem2
                    dsimp only at hnot
                    rw [hsev, Sym2.mem_toFinset, Sym2.mem_iff] at hnot
                    push Not at hnot; exact hnot
                  have hnv : v₂ ≠ uA ∧ v₂ ≠ vB := by
                    have hmem2 : v₂ ∈ s(u₂, v₂).toFinset :=
                      Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)
                    have hnot := Finset.disjoint_right.mp hdisj hmem2
                    dsimp only at hnot
                    rw [hsev, Sym2.mem_toFinset, Sym2.mem_iff] at hnot
                    push Not at hnot; exact hnot
                  cases hxu : x u₂ <;> cases hxv : x v₂
                  · simp [hxu, hxv] at hcr2
                  · exact ⟨u₂, mem_erase.mpr ⟨hnu.1, mem_filter.mpr ⟨mem_univ _, hxu⟩⟩,
                      v₂, mem_erase.mpr ⟨hnv.2, mem_filter.mpr ⟨mem_univ _, hxv⟩⟩, rfl⟩
                  · exact ⟨v₂, mem_erase.mpr ⟨hnv.1, mem_filter.mpr ⟨mem_univ _, hxv⟩⟩,
                      u₂, mem_erase.mpr ⟨hnu.2, mem_filter.mpr ⟨mem_univ _, hxu⟩⟩, Sym2.eq_swap⟩
                  · simp [hxu, hxv] at hcr2
              simp only [dite_eq_left hex]
              exact mem_product.mpr ⟨hex.choose_spec.1, hex.choose_spec.2.choose_spec.1⟩)
            (fun e₂ h2 e₃ h3 hEq => by
              have hmk (e : Edge (Fin n)) (he : e ∈ E_cross.filter fun e₂ =>
                  Disjoint (⟨s(u₁, v₁), hs₁⟩ : Edge (Fin n)).1.toFinset e₂.1.toFinset) :
                  ∃ u ∈ A.erase uA, ∃ v ∈ B.erase vB, e.1 = s(u, v) := by
                rcases mem_filter.mp he with ⟨heE, hdisj⟩
                rcases e with ⟨s₂, hs₂⟩
                induction s₂ using Sym2.ind with
                | _ u₂ v₂ =>
                  have hcr2 := (mem_filter.mp heE).2
                  rw [edgeCrosses_mk] at hcr2
                  have hnu : u₂ ≠ uA ∧ u₂ ≠ vB := by
                    have hnot := Finset.disjoint_right.mp hdisj
                      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u₂ v₂))
                    dsimp only at hnot
                    rw [hsev, Sym2.mem_toFinset, Sym2.mem_iff] at hnot; push Not at hnot; exact hnot
                  have hnv : v₂ ≠ uA ∧ v₂ ≠ vB := by
                    have hnot := Finset.disjoint_right.mp hdisj
                      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u₂ v₂))
                    dsimp only at hnot
                    rw [hsev, Sym2.mem_toFinset, Sym2.mem_iff] at hnot; push Not at hnot; exact hnot
                  cases hxu : x u₂ <;> cases hxv : x v₂
                  · simp [hxu, hxv] at hcr2
                  · exact ⟨u₂, mem_erase.mpr ⟨hnu.1, mem_filter.mpr ⟨mem_univ _, hxu⟩⟩,
                      v₂, mem_erase.mpr ⟨hnv.2, mem_filter.mpr ⟨mem_univ _, hxv⟩⟩, rfl⟩
                  · exact ⟨v₂, mem_erase.mpr ⟨hnv.1, mem_filter.mpr ⟨mem_univ _, hxv⟩⟩,
                      u₂, mem_erase.mpr ⟨hnu.2, mem_filter.mpr ⟨mem_univ _, hxu⟩⟩, Sym2.eq_swap⟩
                  · simp [hxu, hxv] at hcr2
              have hex2 := hmk e₂ h2
              have hex3 := hmk e₃ h3
              simp only [dite_eq_left hex2, dite_eq_left hex3, Prod.mk.injEq] at hEq
              apply Subtype.ext
              have he2 : e₂.1 = s(hex2.choose, hex2.choose_spec.2.choose) :=
                hex2.choose_spec.2.choose_spec.2
              have he3 : e₃.1 = s(hex3.choose, hex3.choose_spec.2.choose) :=
                hex3.choose_spec.2.choose_spec.2
              exact he2.trans ((congrArg₂ (fun x y => s(x, y)) hEq.1 hEq.2).trans he3.symm))
      calc _ ≤ ∑ e₁ ∈ E_cross,
        (E_cross.filter fun e₂ => Disjoint e₁.1.toFinset e₂.1.toFinset).card := hfib
        _ ≤ ∑ _e₁ ∈ E_cross, (A.card - 1) * (B.card - 1) := sum_le_sum hrow
        _ = E_cross.card * ((A.card - 1) * (B.card - 1)) := by simp [sum_const]
        _ = A.card * B.card * ((A.card - 1) * (B.card - 1)) := by rw [hE_card]
    exact_mod_cast hcnt_le
  -- Bound `μ ≤ m` and `ab(a-1)(b-1) psi(n, m, 2) - μ^2 ≤ 1`
  have hμ_le : μ ≤ (m : ℝ) := by
    have h1 (M : Finset (Edge (Fin n))) (hM : M ∈ matchings (Fin n) m) : c M ≤ (m : ℝ) := by
      have := card_le_card (filter_subset (fun e => edgeCrosses x e = true) M)
      rw [(mem_matchings.mp hM).2] at this; simp only [c]; exact_mod_cast this
    calc μ ≤ ((matchings (Fin n) m).card : ℝ)⁻¹ * ∑ _M ∈ matchings (Fin n) m, (m : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum h1) (by positivity)
      _ = (m : ℝ) := by rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hMpos.ne']
  have hexcess : ((a * b * ((a - 1) * (b - 1)) : ℕ) : ℝ) * psi n m 2 - μ ^ 2 ≤ 1 := by
    have hab_sum : a + b = n := by
      let A := univ.filter fun u : Fin n => x u = false
      let B := univ.filter fun u : Fin n => x u = true
      have hu : A ∪ B = univ := by
        ext u; simp only [A, B, mem_union, mem_filter]; cases x u <;> simp
      have hd : Disjoint A B := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
        rw [h1'] at h2'; cases h2'
      have := card_union_of_disjoint hd
      rw [hu, card_univ, Fintype.card_fin] at this
      exact this.symm
    rw [hμ_eq]
    exact matching_crossing_excess_le hn8 hmn4 hm2' hab_sum
  linarith only [hE2_le, hμ_le, hexcess]

end YesCaseBounds

end Papers.arxiv_2503_23404
