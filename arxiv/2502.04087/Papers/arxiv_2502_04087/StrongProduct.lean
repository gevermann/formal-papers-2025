module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharadwaj, A. Senthil Thilak, "Efficient
   $k$-limited Dominating Broadcasts in Product Graphs", arXiv:2502.04087,
   https://arxiv.org/abs/2502.04087. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.04087/README.md.
-/

public import Papers.arxiv_2502_04087.StandardGraphs
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Efficient $k$-Limited Dominating Broadcasts in Strong Product Graphs

Formalization of Section 2.2.2 of Bharadwaj and A. Senthil Thilak, "Efficient $k$-limited
Dominating Broadcasts in Product Graphs", `arXiv:2502.04087`, using standard Lean axioms only.

## Main declarations

- **Domination equivalence, factor lower bounds, and $1$-ELDBs**:
  `dominatesVertex_strongProd_iff_of_edist_le`, `isKEfficientlyDominatable_left_of_strongProd`,
  `isKEfficientlyDominatable_right_of_strongProd`, `gammaEB_le_gammaEB_strongProd_left`,
  `gammaEB_le_gammaEB_strongProd_right`, `max_mcr_le_mcr_strongProd`,
  `isKEfficientlyDominatable_strongProd_one`, `mcr_strongProd_eq_one_of_eq_one`.
- **Cycles times paths ($C_m \boxtimes P_n$)**:
  `mcr_cycleGraph_strongProd_pathGraph`, `gammaEB_cycleGraph_strongProd_pathGraph_of_mod_three`,
  `gammaEB_cycleGraph_four_strongProd_pathGraph`, `gammaEB_cycleGraph_seven_strongProd_pathGraph`,
  `gammaEB_cycleGraph_strongProd_pathGraph_of_le_three`,
  `gammaEB_cycleGraph_strongProd_pathGraph_le_of_mod_two`,
  `gammaEB_cycleGraph_strongProd_pathGraph_le_of_mod_one`.
- **Counterexamples to Corollary 2.5**:
  `not_coro25_cycleGraph_20_strongProd_pathGraph_4`,
  `exists_cost_15_broadcast_cycleGraph_20_strongProd_pathGraph_8`.
- **Counterexample and repair for Corollary 2.6**:
  `not_coro26_cycleGraph_7_strongProd_cycleGraph_15`,
  `mcr_cycleGraph_strongProd_repaired`.
- **Graphs of radius $1$, stars, and complete graphs**:
  `mcr_strongProd_of_radius_eq_one`, `gammaEB_strongProd_of_radius_eq_one`,
  `mcr_starGraph_strongProd`, `gammaEB_starGraph_strongProd`,
  `mcr_completeGraph_strongProd`, `gammaEB_completeGraph_strongProd`.

## Source correspondence

Corresponds to `m.tex` Section 2.2.2 (`L407-479`):
- `Corollary 2.4` (`m.tex:420-422`):
  `dominatesVertex_strongProd_iff_of_edist_le`.
- `Theorem 2.12` (`m.tex:424-429`): `isKEfficientlyDominatable_left_of_strongProd`,
  `isKEfficientlyDominatable_right_of_strongProd`, `gammaEB_le_gammaEB_strongProd_left`,
  `gammaEB_le_gammaEB_strongProd_right`, `max_mcr_le_mcr_strongProd`.
- `Theorem 2.13` (`m.tex:431-433`, Abay et al. 2009):
  `isKEfficientlyDominatable_strongProd_one`.
- `Theorem 2.14` (`m.tex:436-457`): `mcr_cycleGraph_strongProd_pathGraph`.
- `Corollary 2.5` (`m.tex:459-461`): `gammaEB_cycleGraph_strongProd_pathGraph_of_mod_three`,
  `gammaEB_cycleGraph_four_strongProd_pathGraph`, `gammaEB_cycleGraph_seven_strongProd_pathGraph`,
  `gammaEB_cycleGraph_strongProd_pathGraph_of_le_three`,
  `not_coro25_cycleGraph_20_strongProd_pathGraph_4`,
  `exists_cost_15_broadcast_cycleGraph_20_strongProd_pathGraph_8`.
- `Corollary 2.6` (`m.tex:464-466`): `not_coro26_cycleGraph_7_strongProd_cycleGraph_15`,
  `mcr_cycleGraph_strongProd_repaired`.
- `Theorem 2.15` (`m.tex:468-476`) & `Corollary 2.7` (`m.tex:477-479`):
  `mcr_strongProd_of_radius_eq_one`, `gammaEB_strongProd_of_radius_eq_one`,
  `mcr_starGraph_strongProd`, `gammaEB_starGraph_strongProd`,
  `mcr_completeGraph_strongProd`, `gammaEB_completeGraph_strongProd`.

## Formalization notes

- **Corollary 2.5** (`m.tex:459-461`): The broadcast constructed in Case (iv) of the proof of
  Theorem `cmpnbroad` is not always a $\gamma_{ebk}$-broadcast of $C_m \boxtimes P_n$. On
  $C_{20} \boxtimes P_4$ ($k = \mathrm{mcr}(C_{20}) = 2$), the Case (iv) broadcast has cost $12$,
  whereas $\{0, 5, 10, 15\} \times \{2\}$ gives a $2$-ELDB of cost $8$
  (`not_coro25_cycleGraph_20_strongProd_pathGraph_4`). On $C_{20} \boxtimes P_8$, an explicit
  non-row-uniform $2$-ELDB achieves cost $15$, beating the row-constant minimum $16$
  (`exists_cost_15_broadcast_cycleGraph_20_strongProd_pathGraph_8`). Optimality does hold in
  Cases (i)–(iii) and for $1 \le n \le 3$.
- **Corollary 2.6** (`m.tex:464-466`): Having both a perfect $1$-code and a perfect $2$-code in
  $H$ does not imply $\mathrm{mcr}(C_7 \boxtimes H) = \mathrm{mcr}(C_7) = 3$. Indeed, $C_{15}$
  admits both a perfect $1$-code and a perfect $2$-code, yet $C_7 \boxtimes C_{15}$ admits no
  $3$-ELDB and satisfies $\mathrm{mcr}(C_7 \boxtimes C_{15}) = 7 \ne 3$
  (`not_coro26_cycleGraph_7_strongProd_cycleGraph_15`). Adding the hypothesis $m \ne 7$ or that
  $H$ also admits a perfect $3$-code repairs the corollary (`mcr_cycleGraph_strongProd_repaired`).
-/

public section

namespace Papers.arxiv_2502_04087

open SimpleGraph
open scoped SimpleGraph

/-! ### 0. File-Local Broadcast Accounting Helpers -/

section LocalHelpers

private lemma strongProd_adj_iff_local {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {u v : V × W} :
    (G ⊠ H).Adj u v ↔
      u ≠ v ∧ (u.1 = v.1 ∨ G.Adj u.1 v.1) ∧ (u.2 = v.2 ∨ H.Adj u.2 v.2) := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  have hmem : (v₁, v₂) ∈ (G ⊠ H).closedNeighborSet (u₁, u₂) ↔
      (u₁ = v₁ ∨ G.Adj u₁ v₁) ∧ (u₂ = v₂ ∨ H.Adj u₂ v₂) := by
    simp only [closedNeighborSet_strongProd, Set.mem_prod, G.mem_closedNeighborSet,
      H.mem_closedNeighborSet, eq_comm]
  rw [SimpleGraph.mem_closedNeighborSet] at hmem
  constructor
  · intro h
    exact ⟨h.ne, hmem.mp (Or.inr h)⟩
  · rintro ⟨hne, h⟩
    exact (hmem.mpr h).resolve_left hne.symm

private def strongProdWalk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {u₁ v₁ : V} {u₂ v₂ : W}, G.Walk u₁ v₁ → H.Walk u₂ v₂ → (G ⊠ H).Walk (u₁, u₂) (v₁, v₂)
  | _, _, _, _, .nil, .nil => .nil
  | u₁, _, u₂, _, .nil, .cons hq q =>
    have hadj : (G ⊠ H).Adj (u₁, u₂) (u₁, _) :=
      strongProd_adj_iff_local.mpr ⟨fun h ↦ hq.ne (congrArg Prod.snd h), Or.inl rfl, Or.inr hq⟩
    .cons hadj (strongProdWalk .nil q)
  | u₁, _, u₂, _, .cons hp p, .nil =>
    have hadj : (G ⊠ H).Adj (u₁, u₂) (_, u₂) :=
      strongProd_adj_iff_local.mpr ⟨fun h ↦ hp.ne (congrArg Prod.fst h), Or.inr hp, Or.inl rfl⟩
    .cons hadj (strongProdWalk p .nil)
  | u₁, _, u₂, _, .cons hp p, .cons hq q =>
    have hadj : (G ⊠ H).Adj (u₁, u₂) (_, _) :=
      strongProd_adj_iff_local.mpr ⟨fun h ↦ hp.ne (congrArg Prod.fst h), Or.inr hp, Or.inr hq⟩
    .cons hadj (strongProdWalk p q)

private lemma length_strongProdWalk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {u₁ v₁ : V} {u₂ v₂ : W} (p : G.Walk u₁ v₁) (q : H.Walk u₂ v₂),
      (strongProdWalk p q).length = max p.length q.length
  | _, _, _, _, .nil, .nil => by simp [strongProdWalk]
  | _, _, _, _, .nil, .cons _ q => by simp [strongProdWalk, length_strongProdWalk .nil q]
  | _, _, _, _, .cons _ p, .nil => by simp [strongProdWalk, length_strongProdWalk p .nil]
  | _, _, _, _, .cons _ p, .cons _ q => by
    simp [strongProdWalk, length_strongProdWalk p q]

private lemma edist_strongProd_local {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (x y : V × W) :
    (G ⊠ H).edist x y = max (G.edist x.1 y.1) (H.edist x.2 y.2) := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (max (G.edist x.1 y.1) (H.edist x.2 y.2)) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · have h1 : G.edist x.1 y.1 ≠ ⊤ := fun h ↦ hne (by simp [h])
      have h2 : H.edist x.2 y.2 ≠ ⊤ := fun h ↦ hne (by simp [h])
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top h1
      obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top h2
      rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
      refine (edist_le (strongProdWalk p q)).trans ?_
      rw [length_strongProdWalk p q]
      dsimp only
      rcases le_total p.length q.length with hle | hle
      · rw [max_eq_right hle, ← hq]
        exact le_max_right _ _
      · rw [max_eq_left hle, ← hp]
        exact le_max_left _ _
  · have hwalk : ∀ {a b : V × W} (w : (G ⊠ H).Walk a b),
        G.edist a.1 b.1 ≤ w.length ∧ H.edist a.2 b.2 ≤ w.length := by
      intro a b w
      induction w with
      | nil => simp
      | @cons u v w hadj _ ih =>
        obtain ⟨_, h1, h2⟩ := strongProd_adj_iff_local.mp hadj
        have hg : G.edist u.1 v.1 ≤ 1 := by
          rcases h1 with heq | hadj1
          · simp [heq]
          · rw [edist_eq_one_iff_adj.mpr hadj1]
        have hh : H.edist u.2 v.2 ≤ 1 := by
          rcases h2 with heq | hadj2
          · simp [heq]
          · rw [edist_eq_one_iff_adj.mpr hadj2]
        simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
        exact ⟨SimpleGraph.edist_triangle.trans ((add_le_add hg ih.1).trans_eq (add_comm 1 _)),
          SimpleGraph.edist_triangle.trans ((add_le_add hh ih.2).trans_eq (add_comm 1 _))⟩
    refine max_le (le_iInf fun w ↦ (hwalk w).1) (le_iInf fun w ↦ (hwalk w).2)

private lemma isEfficientKLimitedBroadcast_of_forall_existsUnique
    {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hb : ∀ v : V, f v ≤ k)
    (hu : ∀ u : V, ∃! v : V, 1 ≤ f v ∧ G.edist u v ≤ f v) :
    IsEfficientKLimitedBroadcast G k f := by
  rw [isEfficientKLimitedBroadcast_iff]
  refine ⟨hb, fun u ↦ ?_⟩
  simpa only [dominatesVertex_iff] using hu u

private lemma le_gammaEB_of_forall_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k c : ℕ}
    (hk : IsKEfficientlyDominatable G k)
    (hle : ∀ f : V → ℕ, IsEfficientKLimitedBroadcast G k f → c ≤ broadcastCost f) :
    c ≤ gammaEB G k := by
  rw [isKEfficientlyDominatable_iff] at hk
  obtain ⟨f₀, hf₀⟩ := hk
  rw [gammaEB_def]
  refine le_csInf ⟨broadcastCost f₀, f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact hle f hf

private lemma broadcastCost_ite_mem_eq {V : Type*} [Fintype V] (S : Set V)
    [DecidablePred (· ∈ S)] (r : ℕ) :
    broadcastCost (fun v : V ↦ if v ∈ S then r else 0) = r * Nat.card S := by
  classical
  rw [broadcastCost_def]
  have hsum :
      (∑ v : V, if v ∈ S then r else 0) =
        ∑ _v ∈ Finset.univ.filter (fun v : V ↦ v ∈ S), r := by
    rw [Finset.sum_filter]
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]
  congr 1
  rw [← Set.toFinset_card]
  congr 1
  ext v
  simp

private lemma card_closedBallFinset_eq_ncard_metricBall {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (r : ℕ) :
    (G.closedBallFinset v r).card = (G.metricBall v r).ncard := by
  have hcoe : (G.closedBallFinset v r : Set V) = G.metricBall v r := by
    ext u
    simp [G.mem_closedBallFinset, G.mem_metricBall_iff]
  rw [← hcoe, Set.ncard_coe_finset]

private lemma card_eq_sum_closedBallFinset_of_isEfficientKLimitedBroadcast
    {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsEfficientKLimitedBroadcast G k f) :
    Fintype.card V =
      ∑ v ∈ Finset.univ.filter (fun v ↦ decide (1 ≤ f v)),
        (G.closedBallFinset v (f v)).card := by
  classical
  rw [isEfficientKLimitedBroadcast_iff] at hf
  let S : Finset V := Finset.univ.filter (fun v ↦ decide (1 ≤ f v))
  have huniv : Finset.univ = S.biUnion (fun v ↦ G.closedBallFinset v (f v)) := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_biUnion, G.mem_closedBallFinset, true_iff]
    obtain ⟨v, hv, _⟩ := hf.2 u
    rw [dominatesVertex_iff] at hv
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, decide_eq_true hv.1⟩, ?_⟩
    rw [SimpleGraph.edist_comm]
    exact hv.2
  have hdisj : (S : Set V).PairwiseDisjoint (fun v ↦ G.closedBallFinset v (f v)) := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Finset.coe_filter, Set.mem_ofPred_eq, decide_eq_true_eq] at hv₁ hv₂
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    rw [G.mem_closedBallFinset, SimpleGraph.edist_comm] at hu₁ hu₂
    exact (hf.2 u).unique (dominatesVertex_iff.mpr ⟨hv₁.2, hu₁⟩)
      (dominatesVertex_iff.mpr ⟨hv₂.2, hu₂⟩)
  calc Fintype.card V
      = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = (S.biUnion (fun v ↦ G.closedBallFinset v (f v))).card := congrArg Finset.card huniv
    _ = ∑ v ∈ S, (G.closedBallFinset v (f v)).card := Finset.card_biUnion hdisj

end LocalHelpers

/-! ### 1. Domination Equivalence, Factor Lower Bounds, and Lifting Constructions -/

section GeneralStrongProd

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- **Corollary (`dom_str`)**: if `f (u₁, v₁) = d` and `H.edist v₂ v₁ ≤ d`, then `(u₁, v₁)`
$f$-dominates `(u₂, v₁)` in `G ⊠ H` if and only if it $f$-dominates `(u₂, v₂)` in `G ⊠ H`. -/
theorem dominatesVertex_strongProd_iff_of_edist_le {f : V × W → ℕ}
    {u₁ u₂ : V} {v₁ v₂ : W} {d : ℕ}
    (hf : f (u₁, v₁) = d) (hd : H.edist v₂ v₁ ≤ d) :
    DominatesVertex (G ⊠ H) f (u₁, v₁) (u₂, v₁) ↔
      DominatesVertex (G ⊠ H) f (u₁, v₁) (u₂, v₂) := by
  simp only [dominatesVertex_iff, edist_strongProd_local, hf, SimpleGraph.edist_self, max_le_iff,
    zero_le, and_true, hd]

private lemma strongProd_layer_projection_witness {f : V × W → ℕ} {p : ℕ}
    (hf : IsEfficientKLimitedBroadcast (G ⊠ H) p f) (v₀ : W) :
    ∃ g : V → ℕ, IsEfficientKLimitedBroadcast G p g ∧
      ∀ u : V, (g u = 0 ∨ ∃ v : W, H.edist v₀ v ≤ p ∧ g u = f (u, v)) := by
  classical
  rw [isEfficientKLimitedBroadcast_iff] at hf
  let g : V → ℕ := fun u ↦
    if h : ∃ v : W, DominatesVertex (G ⊠ H) f (u, v) (u, v₀) then f (u, h.choose) else 0
  have huniq_col : ∀ (u : V) (v : W),
      DominatesVertex (G ⊠ H) f (u, v) (u, v₀) →
      (∃ v' : W, DominatesVertex (G ⊠ H) f (u, v') (u, v₀)) ∧
        ∀ h : ∃ v' : W, DominatesVertex (G ⊠ H) f (u, v') (u, v₀), h.choose = v := by
    intro u v hv
    refine ⟨⟨v, hv⟩, fun h ↦ ?_⟩
    have heq := (hf.2 (u, v₀)).unique h.choose_spec hv
    exact congrArg Prod.snd heq
  have hg_bound : ∀ u : V, g u ≤ p := by
    intro u
    dsimp only [g]
    split_ifs with h
    · exact hf.1 (u, h.choose)
    · exact Nat.zero_le p
  have hg_cov : ∀ u : V, ∃! u' : V, DominatesVertex G g u' u := by
    intro u
    obtain ⟨⟨u', v'⟩, hd', huniq'⟩ := hf.2 (u, v₀)
    have hdd := dominatesVertex_iff.mp hd'
    rw [edist_strongProd_local, max_le_iff] at hdd
    have hcol : DominatesVertex (G ⊠ H) f (u', v') (u', v₀) := by
      rw [dominatesVertex_iff, edist_strongProd_local, SimpleGraph.edist_self, max_le_iff]
      exact ⟨hdd.1, zero_le, hdd.2.2⟩
    obtain ⟨hex, hch⟩ := huniq_col u' v' hcol
    have hg_eq : g u' = f (u', v') := by
      dsimp only [g]
      split_ifs
      rw [hch ‹_›]
    refine ⟨u', dominatesVertex_iff.mpr ⟨by omega, by simpa [hg_eq] using hdd.2.1⟩, ?_⟩
    intro u'' hd''
    rw [dominatesVertex_iff] at hd''
    dsimp only [g] at hd''
    split_ifs at hd'' with hex''
    · have hspec := dominatesVertex_iff.mp hex''.choose_spec
      rw [edist_strongProd_local, SimpleGraph.edist_self, max_le_iff] at hspec
      have hd_prod : DominatesVertex (G ⊠ H) f (u'', hex''.choose) (u, v₀) := by
        rw [dominatesVertex_iff, edist_strongProd_local, max_le_iff]
        exact ⟨hd''.1, hd''.2, hspec.2.2⟩
      exact congrArg Prod.fst (huniq' (u'', hex''.choose) hd_prod)
    · omega
  refine ⟨g, isEfficientKLimitedBroadcast_iff.mpr ⟨hg_bound, hg_cov⟩, fun u ↦ ?_⟩
  dsimp only [g]
  split_ifs with hex
  · right
    refine ⟨hex.choose, ?_, rfl⟩
    have hspec := dominatesVertex_iff.mp hex.choose_spec
    rw [edist_strongProd_local, SimpleGraph.edist_self, max_le_iff] at hspec
    exact hspec.2.2.trans (Nat.cast_le.mpr (hf.1 (u, hex.choose)))
  · left; rfl

/-- If `W` is nonempty and `G ⊠ H` admits a `p`-ELDB, then `G` admits a `p`-ELDB. -/
theorem isKEfficientlyDominatable_left_of_strongProd [Nonempty W] {p : ℕ}
    (h : IsKEfficientlyDominatable (G ⊠ H) p) : IsKEfficientlyDominatable G p := by
  obtain ⟨v₀⟩ := ‹Nonempty W›
  obtain ⟨f, hf⟩ := isKEfficientlyDominatable_iff.mp h
  obtain ⟨g, hg, _⟩ := strongProd_layer_projection_witness hf v₀
  exact isKEfficientlyDominatable_iff.mpr ⟨g, hg⟩

/-- If `V` is nonempty and `G ⊠ H` admits a `p`-ELDB, then `H` admits a `p`-ELDB. -/
theorem isKEfficientlyDominatable_right_of_strongProd [Nonempty V] {p : ℕ}
    (h : IsKEfficientlyDominatable (G ⊠ H) p) : IsKEfficientlyDominatable H p := by
  have hcomm : IsKEfficientlyDominatable (H ⊠ G) p :=
    (isKEfficientlyDominatable_iso_iff Iso.strongProdComm p).mp h
  exact isKEfficientlyDominatable_left_of_strongProd hcomm

/-- For finite `G` and nonempty finite `H`, any `p`-ELDB on `G ⊠ H` satisfies
$\gamma_{eb p}(G) \le \gamma_{eb p}(G \boxtimes H)$. -/
theorem gammaEB_le_gammaEB_strongProd_left [Fintype V] [Fintype W] [Nonempty W] {p : ℕ}
    (h : IsKEfficientlyDominatable (G ⊠ H) p) :
    gammaEB G p ≤ gammaEB (G ⊠ H) p := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty W›
  obtain ⟨f, hf, hcost⟩ := exists_isEfficientKLimitedBroadcast_cost_eq_gammaEB h
  obtain ⟨g, hg_eldb, hg_prop⟩ := strongProd_layer_projection_witness hf v₀
  have hrow : ∀ u : V, g u ≤ ∑ v : W, f (u, v) := fun u ↦ by
    rcases hg_prop u with h0 | ⟨v, _, hv⟩
    · rw [h0]; exact Nat.zero_le _
    · rw [hv]
      exact Finset.single_le_sum (f := fun v ↦ f (u, v))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  have hle : broadcastCost g ≤ broadcastCost f := by
    rw [broadcastCost_def, broadcastCost_def, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun u _ ↦ hrow u
  exact (gammaEB_le_broadcastCost hg_eldb).trans (hle.trans_eq hcost)

/-- Symmetric right-factor $\gamma_{eb p}$ lower bound: for nonempty finite `G` and finite `H`,
any `p`-ELDB on `G ⊠ H` satisfies $\gamma_{eb p}(H) \le \gamma_{eb p}(G \boxtimes H)$. -/
theorem gammaEB_le_gammaEB_strongProd_right [Fintype V] [Fintype W] [Nonempty V] {p : ℕ}
    (h : IsKEfficientlyDominatable (G ⊠ H) p) :
    gammaEB H p ≤ gammaEB (G ⊠ H) p := by
  have hcomm : IsKEfficientlyDominatable (H ⊠ G) p :=
    (isKEfficientlyDominatable_iso_iff Iso.strongProdComm p).mp h
  rw [gammaEB_eq_of_iso (Iso.strongProdComm (G := G) (H := H)) p]
  exact gammaEB_le_gammaEB_strongProd_left hcomm

/-- **Theorem (`mcr_str`)**: for nonempty graphs `G` and `H` whose strong product `G ⊠ H` is
$k$-efficiently dominatable for some `k`, $\max\{\mathrm{mcr}(G), \mathrm{mcr}(H)\} \le
\mathrm{mcr}(G \boxtimes H)$. -/
theorem max_mcr_le_mcr_strongProd [Nonempty V] [Nonempty W]
    (hex : ∃ k : ℕ, IsKEfficientlyDominatable (G ⊠ H) k) :
    max (mcr G) (mcr H) ≤ mcr (G ⊠ H) := by
  have hm := isKEfficientlyDominatable_mcr hex
  exact max_le
    (mcr_le_of_isKEfficientlyDominatable (isKEfficientlyDominatable_left_of_strongProd hm))
    (mcr_le_of_isKEfficientlyDominatable (isKEfficientlyDominatable_right_of_strongProd hm))

/-- **Theorem (`ed_str`, Abay et al. 2009)**: if `G` and `H` are $1$-efficiently dominatable, then
`G ⊠ H` is $1$-efficiently dominatable. -/
theorem isKEfficientlyDominatable_strongProd_one
    (hG : IsKEfficientlyDominatable G 1) (hH : IsKEfficientlyDominatable H 1) :
    IsKEfficientlyDominatable (G ⊠ H) 1 := by
  rw [isKEfficientlyDominatable_one_iff_exists_isPerfectCode] at hG hH ⊢
  obtain ⟨S₁, hS₁⟩ := hG
  obtain ⟨S₂, hS₂⟩ := hH
  refine ⟨S₁ ×ˢ S₂, isPerfectCode_iff_existsUnique_closedNeighborSet.mpr fun ⟨x, y⟩ ↦ ?_⟩
  obtain ⟨u, ⟨huS, hux⟩, hu_uniq⟩ := hS₁.existsUnique_closedNeighborSet x
  obtain ⟨v, ⟨hvS, hvy⟩, hv_uniq⟩ := hS₂.existsUnique_closedNeighborSet y
  refine ⟨(u, v), ⟨⟨huS, hvS⟩, ?_⟩, fun ⟨u', v'⟩ ⟨⟨hu', hv'⟩, huv'⟩ ↦ ?_⟩
  · rw [closedNeighborSet_strongProd]; exact ⟨hux, hvy⟩
  · rw [closedNeighborSet_strongProd] at huv'
    exact Prod.ext (hu_uniq u' ⟨hu', huv'.1⟩) (hv_uniq v' ⟨hv', huv'.2⟩)

/-- Equality case of Theorem `mcr_str`: if `G` and `H` are nonempty and satisfy
$\mathrm{mcr}(G) = \mathrm{mcr}(H) = 1$, then $\mathrm{mcr}(G \boxtimes H) = 1$. -/
theorem mcr_strongProd_eq_one_of_eq_one [Nonempty V] [Nonempty W]
    (hG : mcr G = 1) (hH : mcr H = 1) : mcr (G ⊠ H) = 1 := by
  rw [mcr_eq_one_iff_exists_isPerfectCode] at hG hH ⊢
  rw [← isKEfficientlyDominatable_one_iff_exists_isPerfectCode] at hG hH ⊢
  exact isKEfficientlyDominatable_strongProd_one hG hH

/-- Multi-strip lower bound: if `S : Finset W` has pairwise disjoint closed `p`-balls in `H`
and `G ⊠ H` admits a `p`-ELDB, then `S.card * gammaEB G p ≤ gammaEB (G ⊠ H) p`. -/
theorem card_mul_gammaEB_le_gammaEB_strongProd [Fintype V] [Fintype W] {p : ℕ}
    (hdom : IsKEfficientlyDominatable (G ⊠ H) p) (S : Finset W)
    (hdisj : (S : Set W).PairwiseDisjoint (fun w ↦ H.closedBallFinset w p)) :
    S.card * gammaEB G p ≤ gammaEB (G ⊠ H) p := by
  classical
  obtain ⟨f, hf, hcost⟩ := exists_isEfficientKLimitedBroadcast_cost_eq_gammaEB hdom
  let strip (w : W) : ℕ := ∑ u : V, ∑ v ∈ H.closedBallFinset w p, f (u, v)
  have hstrip : ∀ w ∈ S, gammaEB G p ≤ strip w := fun w _ ↦ by
    obtain ⟨g, hg_eldb, hg_prop⟩ := strongProd_layer_projection_witness hf w
    have hrow : ∀ u : V, g u ≤ ∑ v ∈ H.closedBallFinset w p, f (u, v) := fun u ↦ by
      rcases hg_prop u with h0 | ⟨v, hv_dist, hv_eq⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [hv_eq]
        exact Finset.single_le_sum (f := fun v ↦ f (u, v)) (fun _ _ ↦ Nat.zero_le _)
          (H.mem_closedBallFinset.mpr hv_dist)
    refine (gammaEB_le_broadcastCost hg_eldb).trans ?_
    rw [broadcastCost_def]
    exact Finset.sum_le_sum fun u _ ↦ hrow u
  have hsum_strips : (∑ w ∈ S, strip w) ≤ broadcastCost f := by
    have hswap : (∑ w ∈ S, strip w) =
        ∑ u : V, ∑ w ∈ S, ∑ v ∈ H.closedBallFinset w p, f (u, v) := by
      dsimp only [strip]
      exact Finset.sum_comm
    rw [hswap, broadcastCost_def, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc S.card * gammaEB G p
      = ∑ _w ∈ S, gammaEB G p := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ w ∈ S, strip w := Finset.sum_le_sum hstrip
    _ ≤ broadcastCost f := hsum_strips
    _ = gammaEB (G ⊠ H) p := hcost

/-- Perfect `r`-codes `S₁` in `G` and `S₂` in `H` combine into a perfect `r`-code `S₁ ×ˢ S₂`
in `G ⊠ H`. -/
theorem isPerfectRCode_strongProd {r : ℕ} {S₁ : Set V} {S₂ : Set W}
    (h₁ : IsPerfectRCode G r S₁) (h₂ : IsPerfectRCode H r S₂) :
    IsPerfectRCode (G ⊠ H) r (S₁ ×ˢ S₂) := by
  rw [isPerfectRCode_iff] at h₁ h₂ ⊢
  rintro ⟨x, y⟩
  obtain ⟨u, ⟨huS, hux⟩, hu_uniq⟩ := h₁ x
  obtain ⟨v, ⟨hvS, hvy⟩, hv_uniq⟩ := h₂ y
  refine ⟨(u, v), ⟨⟨huS, hvS⟩, ?_⟩, fun ⟨u', v'⟩ ⟨⟨hu', hv'⟩, huv'⟩ ↦ ?_⟩
  · rw [edist_strongProd_local]; exact max_le hux hvy
  · rw [edist_strongProd_local, max_le_iff] at huv'
    exact Prod.ext (hu_uniq u' ⟨hu', huv'.1⟩) (hv_uniq v' ⟨hv', huv'.2⟩)

private lemma strongProd_broadcast_of_isPerfectRCode {f₀ : V → ℕ} {k : ℕ}
    (hf₀ : IsEfficientKLimitedBroadcast G k f₀) (S : ℕ → Set W) [∀ d, DecidablePred (· ∈ S d)]
    (hS : ∀ d : ℕ, 1 ≤ d → d ≤ k → IsPerfectRCode H d (S d)) :
    IsEfficientKLimitedBroadcast (G ⊠ H) k
      (fun p : V × W ↦ if p.2 ∈ S (f₀ p.1) then f₀ p.1 else 0) := by
  rw [isEfficientKLimitedBroadcast_iff] at hf₀
  refine isEfficientKLimitedBroadcast_of_forall_existsUnique
    (fun ⟨u, v⟩ ↦ by dsimp only; split_ifs <;> [exact hf₀.1 u; exact Nat.zero_le k]) ?_
  rintro ⟨x, y⟩
  obtain ⟨u, hdu, hu_uniq⟩ := hf₀.2 x
  rw [dominatesVertex_iff] at hdu
  have hSu := hS (f₀ u) hdu.1 (hf₀.1 u)
  rw [isPerfectRCode_iff] at hSu
  obtain ⟨v, ⟨hvS, hvy⟩, hv_uniq⟩ := hSu y
  refine ⟨(u, v), ⟨by simp [hvS, hdu.1], ?_⟩, fun ⟨u', v'⟩ ⟨hF', hed'⟩ ↦ ?_⟩
  · simp only [hvS, ↓reduceIte, edist_strongProd_local]
    exact max_le hdu.2 hvy
  · dsimp only at hF' hed'
    split_ifs at hF' hed' with hv'S
    · rw [edist_strongProd_local, max_le_iff] at hed'
      have hu' : u' = u := hu_uniq u' (dominatesVertex_iff.mpr ⟨hF', hed'.1⟩)
      subst hu'
      exact Prod.ext rfl (hv_uniq v' ⟨hv'S, hed'.2⟩)
    · omega

private lemma broadcastCost_strongProd_of_isPerfectRCode [Fintype V] [Fintype W]
    (f₀ : V → ℕ) (S : ℕ → Set W) [∀ d, DecidablePred (· ∈ S d)] :
    broadcastCost (fun p : V × W ↦ if p.2 ∈ S (f₀ p.1) then f₀ p.1 else 0) =
      ∑ u : V, f₀ u * Nat.card (S (f₀ u)) := by
  rw [broadcastCost_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have heq : (∑ v : W, if v ∈ S (f₀ u) then f₀ u else 0) =
      broadcastCost (fun v : W ↦ if v ∈ S (f₀ u) then f₀ u else 0) := by
    rw [broadcastCost_def]
  rw [heq, broadcastCost_ite_mem_eq]

private lemma strongProd_broadcast_of_right_eccent_le_one {f₀ : V → ℕ} {k : ℕ}
    (hf₀ : IsEfficientKLimitedBroadcast G k f₀) {v₀ : W} [DecidableEq W]
    (hv₀ : H.eccent v₀ ≤ 1) :
    IsEfficientKLimitedBroadcast (G ⊠ H) k
      (fun p : V × W ↦ if p.2 = v₀ then f₀ p.1 else 0) := by
  rw [isEfficientKLimitedBroadcast_iff] at hf₀
  refine isEfficientKLimitedBroadcast_of_forall_existsUnique
    (fun ⟨u, v⟩ ↦ by dsimp only; split_ifs <;> [exact hf₀.1 u; exact Nat.zero_le k]) ?_
  rintro ⟨x, y⟩
  obtain ⟨u, hdu, hu_uniq⟩ := hf₀.2 x
  rw [dominatesVertex_iff] at hdu
  refine ⟨(u, v₀), ⟨by simp [hdu.1], ?_⟩, fun ⟨u', v'⟩ ⟨hF', hed'⟩ ↦ ?_⟩
  · simp only [↓reduceIte, edist_strongProd_local]
    refine max_le hdu.2 ?_
    calc H.edist y v₀ = H.edist v₀ y := H.edist_comm
      _ ≤ H.eccent v₀ := H.edist_le_eccent
      _ ≤ 1 := hv₀
      _ ≤ ((f₀ u : ℕ) : ℕ∞) := Nat.cast_le.mpr hdu.1
  · dsimp only at hF' hed'
    split_ifs at hF' hed' with hv'
    · subst hv'
      rw [edist_strongProd_local, max_le_iff] at hed'
      exact Prod.ext (hu_uniq u' (dominatesVertex_iff.mpr ⟨hF', hed'.1⟩)) rfl
    · omega

private lemma broadcastCost_strongProd_right_layer [Fintype V] [Fintype W]
    (f₀ : V → ℕ) (v₀ : W) [DecidableEq W] :
    broadcastCost (fun p : V × W ↦ if p.2 = v₀ then f₀ p.1 else 0) = broadcastCost f₀ := by
  rw [broadcastCost_def, broadcastCost_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp

end GeneralStrongProd

/-! ### 2. Strong Products of Cycles and Paths (`C_m ⊠ P_n`) -/

section CyclesStrongProdPath

private lemma connected_cycleGraph {m : ℕ} (hm : 1 ≤ m) : (cycleGraph m).Connected :=
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  ⟨fun u v ↦ edist_ne_top_iff_reachable.mp
    (by rw [edist_cycleGraph]; exact ENat.natCast_ne_top _)⟩

private lemma isPerfectRCode_cycleGraph_four_two :
    IsPerfectRCode (cycleGraph 4) 2 ({0} : Set (Fin 4)) := by
  rw [isPerfectRCode_iff]
  intro u
  refine ⟨0, ⟨rfl, ?_⟩, fun c ⟨hc, _⟩ ↦ hc⟩
  rw [edist_cycleGraph, Nat.cast_le]
  fin_cases u <;> decide

private lemma isPerfectRCode_cycleGraph_seven_three :
    IsPerfectRCode (cycleGraph 7) 3 ({0} : Set (Fin 7)) := by
  rw [isPerfectRCode_iff]
  intro u
  refine ⟨0, ⟨rfl, ?_⟩, fun c ⟨hc, _⟩ ↦ hc⟩
  rw [edist_cycleGraph, Nat.cast_le]
  fin_cases u <;> decide

private lemma ncard_isPerfectRCode_cycleGraph_one {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : IsPerfectRCode (cycleGraph m) 1 S) : Nat.card S = m / 3 := by
  have hpc : (cycleGraph m).IsPerfectCode S := isPerfectRCode_one_iff_isPerfectCode.mp hS
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hreg : (cycleGraph (k + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have hmul := hpc.natCard_mul_succ_eq_card_of_isRegularOfDegree hreg
  rw [Fintype.card_fin] at hmul
  omega

private lemma isPerfectRCode_strongProd_broadcast_and_cost {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    {S₁ : Set V} {S₂ : Set W} (h₁ : IsPerfectRCode G r S₁) (h₂ : IsPerfectRCode H r S₂) :
    ∃ f : V × W → ℕ, IsEfficientKLimitedBroadcast (G ⊠ H) r f ∧
      broadcastCost f = r * (Nat.card S₁ * Nat.card S₂) := by
  let _ := Classical.propDecidable
  refine ⟨fun p ↦ if p ∈ S₁ ×ˢ S₂ then r else 0,
    (isPerfectRCode_strongProd h₁ h₂).isEfficientKLimitedBroadcast hr, ?_⟩
  rw [broadcastCost_ite_mem_eq, Nat.card_congr (Equiv.Set.prod S₁ S₂), Nat.card_prod]

private lemma exists_pairwiseDisjoint_closedBallFinset_pathGraph (n p : ℕ) :
    ∃ S : Finset (Fin n), S.card = (n + 2 * p) / (2 * p + 1) ∧
      (S : Set (Fin n)).PairwiseDisjoint (fun w ↦ (pathGraph n).closedBallFinset w p) := by
  classical
  let q := (n + 2 * p) / (2 * p + 1)
  have hp_pos : 0 < 2 * p + 1 := by omega
  have hq_mul : q * (2 * p + 1) ≤ n + 2 * p := Nat.div_mul_le_self (n + 2 * p) (2 * p + 1)
  let φ : Fin q → Fin n := fun j ↦ ⟨j.1 * (2 * p + 1), by
    have hj : (j.1 + 1) * (2 * p + 1) ≤ q * (2 * p + 1) := Nat.mul_le_mul_right _ j.isLt
    have hsucc : (j.1 + 1) * (2 * p + 1) = j.1 * (2 * p + 1) + (2 * p + 1) := Nat.succ_mul _ _
    omega⟩
  have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦ by
    have hval := congrArg Fin.val h
    dsimp [φ] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp_pos hval)
  refine ⟨Finset.univ.image φ, ?_, ?_⟩
  · rw [Finset.card_image_of_injective Finset.univ hφ_inj, Finset.card_fin]
  · intro w₁ hw₁ w₂ hw₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hw₁) with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hw₂) with ⟨j₂, _, rfl⟩
    have hj_ne : j₁.1 ≠ j₂.1 := fun h ↦ hne (congrArg φ (Fin.ext h))
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rw [(pathGraph n).mem_closedBallFinset, edist_pathGraph, Nat.cast_le] at hv₁ hv₂
    have h1 : (φ j₁).1 = j₁.1 * (2 * p + 1) := rfl
    have h2 : (φ j₂).1 = j₂.1 * (2 * p + 1) := rfl
    rw [h1] at hv₁
    rw [h2] at hv₂
    rcases lt_or_gt_of_ne hj_ne with hlt | hlt
    · have hmul : (j₁.1 + 1) * (2 * p + 1) ≤ j₂.1 * (2 * p + 1) := Nat.mul_le_mul_right _ hlt
      have hsucc : (j₁.1 + 1) * (2 * p + 1) = j₁.1 * (2 * p + 1) + (2 * p + 1) := Nat.succ_mul _ _
      omega
    · have hmul : (j₂.1 + 1) * (2 * p + 1) ≤ j₁.1 * (2 * p + 1) := Nat.mul_le_mul_right _ hlt
      have hsucc : (j₂.1 + 1) * (2 * p + 1) = j₂.1 * (2 * p + 1) + (2 * p + 1) := Nat.succ_mul _ _
      omega

private lemma mul_gammaEB_le_gammaEB_strongProd_pathGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n p : ℕ}
    (hdom : IsKEfficientlyDominatable (G ⊠ pathGraph n) p) :
    ((n + 2 * p) / (2 * p + 1)) * gammaEB G p ≤ gammaEB (G ⊠ pathGraph n) p := by
  obtain ⟨S, hcard, hdisj⟩ := exists_pairwiseDisjoint_closedBallFinset_pathGraph n p
  rw [← hcard]
  exact card_mul_gammaEB_le_gammaEB_strongProd hdom S hdisj

/-- **Theorem (`cmpnbroad`)**: for all `3 ≤ m` and `1 ≤ n`,
$\mathrm{mcr}(C_m \boxtimes P_n) = \mathrm{mcr}(C_m)$. -/
theorem mcr_cycleGraph_strongProd_pathGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    mcr ((cycleGraph m) ⊠ (pathGraph n)) = mcr (cycleGraph m) := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hexG : ∃ k : ℕ, IsKEfficientlyDominatable (cycleGraph m) k :=
    ⟨_, isKEfficientlyDominatable_radius (connected_cycleGraph (by omega))⟩
  obtain ⟨f₀, hf₀⟩ := isKEfficientlyDominatable_iff.mp (isKEfficientlyDominatable_mcr hexG)
  have hdom : IsKEfficientlyDominatable ((cycleGraph m) ⊠ (pathGraph n)) (mcr (cycleGraph m)) :=
    isKEfficientlyDominatable_iff.mpr
      ⟨_, strongProd_broadcast_of_isPerfectRCode hf₀ (fun d ↦ pathPerfectCode n d)
        (fun d hd _ ↦ isPerfectRCode_pathPerfectCode hn hd)⟩
  exact le_antisymm (mcr_le_of_isKEfficientlyDominatable hdom)
    ((le_max_left _ _).trans (max_mcr_le_mcr_strongProd ⟨_, hdom⟩))

/-- **Corollary 2.5 (Case (i), exact $\gamma_{eb1}$)**: when `3 ≤ m`, `m % 3 = 0`, and `1 ≤ n`,
$\gamma_{eb1}(C_m \boxtimes P_n) = \frac{m}{3} \cdot \lceil \frac{n}{3} \rceil$. -/
theorem gammaEB_cycleGraph_strongProd_pathGraph_of_mod_three {m n : ℕ}
    (hm : 3 ≤ m) (hmod : m % 3 = 0) (hn : 1 ≤ n) :
    gammaEB ((cycleGraph m) ⊠ (pathGraph n)) 1 = (m / 3) * ((n + 2) / 3) := by
  obtain ⟨S₁, hS₁⟩ := (isPerfectRCode_cycleGraph_one_iff hm).mpr hmod
  obtain ⟨f, hbw, hcost⟩ := isPerfectRCode_strongProd_broadcast_and_cost le_rfl hS₁
    (isPerfectRCode_pathPerfectCode hn le_rfl)
  rw [one_mul, ncard_isPerfectRCode_cycleGraph_one hm hS₁,
    ncard_pathPerfectCode hn le_rfl] at hcost
  have hdom : IsKEfficientlyDominatable ((cycleGraph m) ⊠ (pathGraph n)) 1 :=
    isKEfficientlyDominatable_iff.mpr ⟨f, hbw⟩
  have hlb := mul_gammaEB_le_gammaEB_strongProd_pathGraph hdom
  have hgm : gammaEB (cycleGraph m) 1 = m / 3 := by
    have hmcr : mcr (cycleGraph m) = 1 := by rw [mcr_cycleGraph hm]; simp [hmod]
    have hge := gammaEB_cycleGraph hm
    rw [hmcr] at hge
    omega
  rw [hgm, mul_comm] at hlb
  exact le_antisymm ((gammaEB_le_broadcastCost hbw).trans_eq hcost) hlb

/-- **Corollary 2.5 (Case (ii), exact $\gamma_{eb2}$)**: for all `1 ≤ n`,
$\gamma_{eb2}(C_4 \boxtimes P_n) = 2 \lceil \frac{n}{5} \rceil$. -/
theorem gammaEB_cycleGraph_four_strongProd_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    gammaEB ((cycleGraph 4) ⊠ (pathGraph n)) 2 = 2 * ((n + 4) / 5) := by
  obtain ⟨f, hbw, hcost⟩ := isPerfectRCode_strongProd_broadcast_and_cost (by decide : 1 ≤ 2)
    isPerfectRCode_cycleGraph_four_two (isPerfectRCode_pathPerfectCode hn (by decide : 1 ≤ 2))
  rw [Nat.card_coe_set_eq, Set.ncard_singleton, one_mul,
    ncard_pathPerfectCode hn (by decide : 1 ≤ 2)] at hcost
  have hdom : IsKEfficientlyDominatable ((cycleGraph 4) ⊠ (pathGraph n)) 2 :=
    isKEfficientlyDominatable_iff.mpr ⟨f, hbw⟩
  have hlb := mul_gammaEB_le_gammaEB_strongProd_pathGraph hdom
  have hgm : gammaEB (cycleGraph 4) 2 = 2 := by
    have hmcr : mcr (cycleGraph 4) = 2 := by rw [mcr_cycleGraph (by decide)]; decide
    have hge := gammaEB_cycleGraph (by decide : 3 ≤ 4)
    rw [hmcr] at hge
    exact hge
  rw [hgm, mul_comm] at hlb
  exact le_antisymm ((gammaEB_le_broadcastCost hbw).trans_eq hcost) hlb

/-- **Corollary 2.5 (Case (iii), exact $\gamma_{eb3}$)**: for all `1 ≤ n`,
$\gamma_{eb3}(C_7 \boxtimes P_n) = 3 \lceil \frac{n}{7} \rceil$. -/
theorem gammaEB_cycleGraph_seven_strongProd_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    gammaEB ((cycleGraph 7) ⊠ (pathGraph n)) 3 = 3 * ((n + 6) / 7) := by
  obtain ⟨f, hbw, hcost⟩ := isPerfectRCode_strongProd_broadcast_and_cost (by decide : 1 ≤ 3)
    isPerfectRCode_cycleGraph_seven_three (isPerfectRCode_pathPerfectCode hn (by decide : 1 ≤ 3))
  rw [Nat.card_coe_set_eq, Set.ncard_singleton, one_mul,
    ncard_pathPerfectCode hn (by decide : 1 ≤ 3)] at hcost
  have hdom : IsKEfficientlyDominatable ((cycleGraph 7) ⊠ (pathGraph n)) 3 :=
    isKEfficientlyDominatable_iff.mpr ⟨f, hbw⟩
  have hlb := mul_gammaEB_le_gammaEB_strongProd_pathGraph hdom
  have hgm : gammaEB (cycleGraph 7) 3 = 3 := by
    have hmcr : mcr (cycleGraph 7) = 3 := by rw [mcr_cycleGraph (by decide)]; decide
    have hge := gammaEB_cycleGraph (by decide : 3 ≤ 7)
    rw [hmcr] at hge
    exact hge
  rw [hgm, mul_comm] at hlb
  exact le_antisymm ((gammaEB_le_broadcastCost hbw).trans_eq hcost) hlb

/-- **Corollary 2.5 (small path factor)**: for `3 ≤ m` and `1 ≤ n ≤ 3`,
$\gamma_{ebk}(C_m \boxtimes P_n) = \lceil m / 3 \rceil$ for $k = \mathrm{mcr}(C_m)$. -/
theorem gammaEB_cycleGraph_strongProd_pathGraph_of_le_three {m n : ℕ}
    (hm : 3 ≤ m) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    gammaEB ((cycleGraph m) ⊠ (pathGraph n)) (mcr (cycleGraph m)) = (m + 2) / 3 := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn1
  have hexG : ∃ k : ℕ, IsKEfficientlyDominatable (cycleGraph m) k :=
    ⟨_, isKEfficientlyDominatable_radius (connected_cycleGraph (by omega))⟩
  obtain ⟨f₀, hf₀, hcost₀⟩ :=
    exists_isEfficientKLimitedBroadcast_cost_eq_gammaEB (isKEfficientlyDominatable_mcr hexG)
  let v₀ : Fin n := ⟨n / 2, by omega⟩
  have hv₀ : (pathGraph n).eccent v₀ ≤ 1 := by
    rw [eccent_le_iff]
    intro v
    rw [edist_pathGraph]
    have hvlt := v.isLt
    dsimp [v₀]
    interval_cases n <;> exact Nat.cast_le.mpr (by omega)
  have hbw := strongProd_broadcast_of_right_eccent_le_one hf₀ hv₀
  have hdom : IsKEfficientlyDominatable ((cycleGraph m) ⊠ (pathGraph n)) (mcr (cycleGraph m)) :=
    isKEfficientlyDominatable_iff.mpr ⟨_, hbw⟩
  have hub : gammaEB ((cycleGraph m) ⊠ (pathGraph n)) (mcr (cycleGraph m)) ≤ (m + 2) / 3 := by
    calc gammaEB ((cycleGraph m) ⊠ (pathGraph n)) (mcr (cycleGraph m))
        ≤ broadcastCost (fun p : Fin m × Fin n ↦ if p.2 = v₀ then f₀ p.1 else 0) :=
          gammaEB_le_broadcastCost hbw
      _ = broadcastCost f₀ := broadcastCost_strongProd_right_layer f₀ v₀
      _ = gammaEB (cycleGraph m) (mcr (cycleGraph m)) := hcost₀
      _ = (m + 2) / 3 := gammaEB_cycleGraph hm
  have hlb : (m + 2) / 3 ≤ gammaEB ((cycleGraph m) ⊠ (pathGraph n)) (mcr (cycleGraph m)) := by
    rw [← gammaEB_cycleGraph hm]
    exact gammaEB_le_gammaEB_strongProd_left hdom
  exact le_antisymm hub hlb

private lemma edist_cycleGraph_le_iff_sp {n : ℕ} (_hn : 0 < n) {u v : Fin n} {r : ℕ} :
    (cycleGraph n).edist u v ≤ r ↔
      (u.1 ≤ v.1 + r ∧ v.1 ≤ u.1 + r) ∨ u.1 + n ≤ v.1 + r ∨ v.1 + n ≤ u.1 + r := by
  rw [edist_cycleGraph, Nat.cast_le, min_le_iff]
  have hu : u.1 < n := u.isLt
  have hv : v.1 < n := v.isLt
  rcases le_or_gt v u with hvu | huv
  · rcases eq_or_lt_of_le hvu with rfl | hlt
    · simp only [Fin.sub_val_of_le le_rfl, Nat.sub_self, Nat.zero_le, or_self, true_iff]
      exact Or.inl ⟨by omega, by omega⟩
    · have hlt' : v.1 < u.1 := hlt
      have h1 : (v - u).val = n + v.1 - u.1 := by have := Fin.coe_sub_iff_lt.mpr hlt; omega
      rw [Fin.sub_val_of_le hvu, h1]
      omega
  · have hlt' : u.1 < v.1 := huv
    have h1 : (u - v).val = n + u.1 - v.1 := by have := Fin.coe_sub_iff_lt.mpr huv; omega
    rw [h1, Fin.sub_val_of_le huv.le]
    omega

private lemma card_filter_mod_three_shift_sp {n b : ℕ} (hb : b ≤ n) (hdiv : (n - b) % 3 = 0) :
    (Finset.univ.filter (fun v : Fin n ↦ b ≤ v.1 ∧ (v.1 - b) % 3 = 1)).card = (n - b) / 3 := by
  let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ b ≤ v.1 ∧ (v.1 - b) % 3 = 1)
  change S.card = (n - b) / 3
  have hbij : S.card = (Finset.univ : Finset (Fin ((n - b) / 3))).card := by
    refine Finset.card_bij
      (fun v hv ↦ ⟨(v.1 - b) / 3, by
        have hv' := (Finset.mem_filter.mp hv).2; have hlt : v.1 < n := v.isLt; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
        have heq := Fin.ext_iff.mp h; dsimp at heq; exact Fin.ext (by omega))
      (fun j _ ↦ by
        have hj : b + 3 * j.1 + 1 < n := by omega
        refine ⟨⟨b + 3 * j.1 + 1, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
        · dsimp; omega
        · dsimp; omega)
  simpa using hbij

private lemma sum_ite_val_eq_sp {n : ℕ} (k c : ℕ) (hk : k < n) :
    (∑ v : Fin n, if v.1 = k then c else 0) = c := by
  have heq : (∑ v : Fin n, if v.1 = k then c else 0) =
      ∑ v : Fin n, if v = (⟨k, hk⟩ : Fin n) then c else 0 :=
    Finset.sum_congr rfl fun v _ ↦ by simp [Fin.ext_iff]
  rw [heq]; simp

private lemma sum_ite_mod_three_shift_sp {n b c : ℕ} (hb : b ≤ n) (hdiv : (n - b) % 3 = 0) :
    (∑ v : Fin n, if b ≤ v.1 ∧ (v.1 - b) % 3 = 1 then c else 0) = ((n - b) / 3) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    card_filter_mod_three_shift_sp hb hdiv]

private lemma cycleGraph_mod_two_row_witness {m : ℕ} (hm : 5 ≤ m) (hmod : m % 3 = 2) :
    let f₀ : Fin m → ℕ :=
      fun v ↦ if v.1 = 2 then 2 else if 5 ≤ v.1 ∧ (v.1 - 5) % 3 = 1 then 1 else 0
    IsEfficientKLimitedBroadcast (cycleGraph m) 2 f₀ := by
  intro f₀
  have hm_pos : 0 < m := by omega
  refine isEfficientKLimitedBroadcast_of_forall_existsUnique
    (fun v ↦ by dsimp only [f₀]; split_ifs <;> omega) fun u ↦ ?_
  have hu_lt : u.1 < m := u.isLt
  have huniq : ∀ v : Fin m, 1 ≤ f₀ v ∧ (cycleGraph m).edist u v ≤ f₀ v →
      (u.1 ≤ 4 ∧ v.1 = 2) ∨ (5 ≤ u.1 ∧ v.1 = 5 + 3 * ((u.1 - 5) / 3) + 1) := by
    intro v ⟨hfv, hed⟩
    have hv_lt : v.1 < m := v.isLt
    dsimp only [f₀] at hfv hed
    split_ifs at hfv hed with h2 h5
    · rw [edist_cycleGraph_le_iff_sp hm_pos] at hed; left; exact ⟨by omega, h2⟩
    · have hne : v.1 ≠ m - 1 := by
        intro hlast
        have hrem : (v.1 - 5) % 3 = (m - 6) % 3 := by rw [hlast, Nat.sub_sub]
        omega
      rw [edist_cycleGraph_le_iff_sp hm_pos] at hed; right; exact ⟨by omega, by omega⟩
    · omega
  by_cases hu4 : u.1 ≤ 4
  · have hf2 : f₀ ⟨2, by omega⟩ = 2 := by dsimp only [f₀]; simp
    refine ⟨⟨2, by omega⟩, ⟨by omega, ?_⟩, fun v hv ↦ Fin.ext ?_⟩
    · rw [hf2, edist_cycleGraph_le_iff_sp hm_pos]; exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩
    · rcases huniq v hv with ⟨_, h⟩ | ⟨_, _⟩ <;> omega
  · let c : Fin m := ⟨5 + 3 * ((u.1 - 5) / 3) + 1, by omega⟩
    have hc5 : 5 ≤ c.1 ∧ (c.1 - 5) % 3 = 1 := by dsimp [c]; omega
    have hc_not : c.1 ≠ 2 := by dsimp [c]; omega
    have hfc : f₀ c = 1 := by dsimp only [f₀]; simp [hc_not, hc5]
    refine ⟨c, ⟨by omega, ?_⟩, fun v hv ↦ Fin.ext ?_⟩
    · rw [hfc, edist_cycleGraph_le_iff_sp hm_pos]; dsimp [c]; exact Or.inl ⟨by omega, by omega⟩
    · rcases huniq v hv with ⟨_, _⟩ | ⟨_, h⟩ <;> [omega; exact h]

private lemma cycleGraph_mod_one_row_witness {m : ℕ} (hm : 10 ≤ m) (hmod : m % 3 = 1) :
    let f₀ : Fin m → ℕ := fun v ↦
      if v.1 = 2 ∨ v.1 = 7 then 2 else if 10 ≤ v.1 ∧ (v.1 - 10) % 3 = 1 then 1 else 0
    IsEfficientKLimitedBroadcast (cycleGraph m) 2 f₀ := by
  intro f₀
  have hm_pos : 0 < m := by omega
  refine isEfficientKLimitedBroadcast_of_forall_existsUnique
    (fun v ↦ by dsimp only [f₀]; split_ifs <;> omega) fun u ↦ ?_
  have hu_lt : u.1 < m := u.isLt
  have huniq : ∀ v : Fin m, 1 ≤ f₀ v ∧ (cycleGraph m).edist u v ≤ f₀ v →
      (u.1 ≤ 4 ∧ v.1 = 2) ∨ (5 ≤ u.1 ∧ u.1 ≤ 9 ∧ v.1 = 7) ∨
      (10 ≤ u.1 ∧ v.1 = 10 + 3 * ((u.1 - 10) / 3) + 1) := by
    intro v ⟨hfv, hed⟩
    have hv_lt : v.1 < m := v.isLt
    dsimp only [f₀] at hfv hed
    split_ifs at hfv hed with h27 h10
    · rcases h27 with hv2 | hv7
      · rw [edist_cycleGraph_le_iff_sp hm_pos] at hed; left; exact ⟨by omega, hv2⟩
      · rw [edist_cycleGraph_le_iff_sp hm_pos] at hed; right; left; exact ⟨by omega, by omega, hv7⟩
    · have hne : v.1 ≠ m - 1 := by
        intro hlast
        have hrem : (v.1 - 10) % 3 = (m - 11) % 3 := by rw [hlast, Nat.sub_sub]
        omega
      rw [edist_cycleGraph_le_iff_sp hm_pos] at hed; right; right; exact ⟨by omega, by omega⟩
    · omega
  by_cases hu4 : u.1 ≤ 4
  · have hf2 : f₀ ⟨2, by omega⟩ = 2 := by dsimp only [f₀]; simp
    refine ⟨⟨2, by omega⟩, ⟨by omega, ?_⟩, fun v hv ↦ Fin.ext ?_⟩
    · rw [hf2, edist_cycleGraph_le_iff_sp hm_pos]; exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩
    · rcases huniq v hv with ⟨_, h⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
  · by_cases hu9 : u.1 ≤ 9
    · have hf7 : f₀ ⟨7, by omega⟩ = 2 := by dsimp only [f₀]; simp
      refine ⟨⟨7, by omega⟩, ⟨by omega, ?_⟩, fun v hv ↦ Fin.ext ?_⟩
      · rw [hf7, edist_cycleGraph_le_iff_sp hm_pos]; exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩
      · rcases huniq v hv with ⟨_, _⟩ | ⟨_, _, h⟩ | ⟨_, _⟩ <;> omega
    · let c : Fin m := ⟨10 + 3 * ((u.1 - 10) / 3) + 1, by omega⟩
      have hc10 : 10 ≤ c.1 ∧ (c.1 - 10) % 3 = 1 := by dsimp [c]; omega
      have hc_not : ¬ (c.1 = 2 ∨ c.1 = 7) := by dsimp [c]; omega
      have hfc : f₀ c = 1 := by dsimp only [f₀]; simp [hc_not, hc10]
      refine ⟨c, ⟨by omega, ?_⟩, fun v hv ↦ Fin.ext ?_⟩
      · rw [hfc, edist_cycleGraph_le_iff_sp hm_pos]; dsimp [c]; exact Or.inl ⟨by omega, by omega⟩
      · rcases huniq v hv with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, h⟩ <;> [omega; omega; exact h]

private lemma cmpnbroad_mod_two_witness {m n : ℕ} (hm : 5 ≤ m) (hmod : m % 3 = 2) (hn : 1 ≤ n) :
    ∃ F : Fin m × Fin n → ℕ,
      IsEfficientKLimitedBroadcast ((cycleGraph m) ⊠ (pathGraph n)) 2 F ∧
      broadcastCost F = 2 * ((n + 4) / 5) + ((m - 5) / 3) * ((n + 2) / 3) := by
  classical
  let f₀ : Fin m → ℕ :=
    fun v ↦ if v.1 = 2 then 2 else if 5 ≤ v.1 ∧ (v.1 - 5) % 3 = 1 then 1 else 0
  have hf₀ := cycleGraph_mod_two_row_witness hm hmod
  have hF := strongProd_broadcast_of_isPerfectRCode hf₀ (fun d ↦ pathPerfectCode n d)
    (fun d hd _ ↦ isPerfectRCode_pathPerfectCode hn hd)
  refine ⟨_, hF, ?_⟩
  change broadcastCost (fun p : Fin m × Fin n ↦
    if p.2 ∈ pathPerfectCode n (f₀ p.1) then f₀ p.1 else 0) = _
  rw [broadcastCost_strongProd_of_isPerfectRCode]
  have hpoint : ∀ u : Fin m, f₀ u * Nat.card (pathPerfectCode n (f₀ u)) =
      (if u.1 = 2 then 2 * ((n + 4) / 5) else 0) +
        (if 5 ≤ u.1 ∧ (u.1 - 5) % 3 = 1 then (n + 2) / 3 else 0) := fun u ↦ by
    by_cases h2 : u.1 = 2
    · have hf : f₀ u = 2 := by simp [f₀, h2]
      rw [hf, ncard_pathPerfectCode hn (by decide : 1 ≤ 2)]; simp [h2]
    · by_cases h5 : 5 ≤ u.1 ∧ (u.1 - 5) % 3 = 1
      · have hf : f₀ u = 1 := by simp [f₀, h2, h5]
        rw [hf, one_mul, ncard_pathPerfectCode hn le_rfl]; simp [h2, h5]
      · have hf : f₀ u = 0 := by simp [f₀, h2, h5]
        rw [hf, zero_mul]; simp [h2, h5]
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [sum_ite_val_eq_sp 2 (2 * ((n + 4) / 5)) (by omega),
    sum_ite_mod_three_shift_sp (by omega) (by omega)]

private lemma cmpnbroad_mod_one_witness {m n : ℕ} (hm : 10 ≤ m) (hmod : m % 3 = 1) (hn : 1 ≤ n) :
    ∃ F : Fin m × Fin n → ℕ,
      IsEfficientKLimitedBroadcast ((cycleGraph m) ⊠ (pathGraph n)) 2 F ∧
      broadcastCost F = 4 * ((n + 4) / 5) + ((m - 10) / 3) * ((n + 2) / 3) := by
  classical
  let f₀ : Fin m → ℕ := fun v ↦
    if v.1 = 2 ∨ v.1 = 7 then 2 else if 10 ≤ v.1 ∧ (v.1 - 10) % 3 = 1 then 1 else 0
  have hf₀ := cycleGraph_mod_one_row_witness hm hmod
  have hF := strongProd_broadcast_of_isPerfectRCode hf₀ (fun d ↦ pathPerfectCode n d)
    (fun d hd _ ↦ isPerfectRCode_pathPerfectCode hn hd)
  refine ⟨_, hF, ?_⟩
  change broadcastCost (fun p : Fin m × Fin n ↦
    if p.2 ∈ pathPerfectCode n (f₀ p.1) then f₀ p.1 else 0) = _
  rw [broadcastCost_strongProd_of_isPerfectRCode]
  have hpoint : ∀ u : Fin m, f₀ u * Nat.card (pathPerfectCode n (f₀ u)) =
      (if u.1 = 2 then 2 * ((n + 4) / 5) else 0) +
        (if u.1 = 7 then 2 * ((n + 4) / 5) else 0) +
        (if 10 ≤ u.1 ∧ (u.1 - 10) % 3 = 1 then (n + 2) / 3 else 0) := fun u ↦ by
    by_cases h2 : u.1 = 2
    · have hf : f₀ u = 2 := by simp [f₀, h2]
      rw [hf, ncard_pathPerfectCode hn (by decide : 1 ≤ 2)]; simp [h2]
    · by_cases h7 : u.1 = 7
      · have hf : f₀ u = 2 := by simp [f₀, h7]
        rw [hf, ncard_pathPerfectCode hn (by decide : 1 ≤ 2)]; simp [h7]
      · by_cases h10 : 10 ≤ u.1 ∧ (u.1 - 10) % 3 = 1
        · have hf : f₀ u = 1 := by simp [f₀, h2, h7, h10]
          rw [hf, one_mul, ncard_pathPerfectCode hn le_rfl]; simp [h2, h7, h10]
        · have hf : f₀ u = 0 := by simp [f₀, h2, h7, h10]
          rw [hf, zero_mul]; simp [h2, h7, h10]
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [sum_ite_val_eq_sp 2 (2 * ((n + 4) / 5)) (by omega),
    sum_ite_val_eq_sp 7 (2 * ((n + 4) / 5)) (by omega),
    sum_ite_mod_three_shift_sp (by omega) (by omega)]
  ring

/-- Upper bound achieved by the Case (iv) construction of `cmpnbroad` when `m % 3 = 2` and
`5 ≤ m`: $\gamma_{eb2}(C_m \boxtimes P_n) \le 2\lceil \frac{n}{5}\rceil +
\frac{m-5}{3}\lceil \frac{n}{3}\rceil$. -/
theorem gammaEB_cycleGraph_strongProd_pathGraph_le_of_mod_two {m n : ℕ}
    (hm : 5 ≤ m) (hmod : m % 3 = 2) (hn : 1 ≤ n) :
    gammaEB ((cycleGraph m) ⊠ (pathGraph n)) 2 ≤
      2 * ((n + 4) / 5) + ((m - 5) / 3) * ((n + 2) / 3) := by
  obtain ⟨F, hF, hcost⟩ := cmpnbroad_mod_two_witness hm hmod hn
  exact (gammaEB_le_broadcastCost hF).trans_eq hcost

/-- Upper bound achieved by the Case (iv) construction of `cmpnbroad` when `m % 3 = 1` and
`10 ≤ m`: $\gamma_{eb2}(C_m \boxtimes P_n) \le 4\lceil \frac{n}{5}\rceil +
\frac{m-10}{3}\lceil \frac{n}{3}\rceil$. -/
theorem gammaEB_cycleGraph_strongProd_pathGraph_le_of_mod_one {m n : ℕ}
    (hm : 10 ≤ m) (hmod : m % 3 = 1) (hn : 1 ≤ n) :
    gammaEB ((cycleGraph m) ⊠ (pathGraph n)) 2 ≤
      4 * ((n + 4) / 5) + ((m - 10) / 3) * ((n + 2) / 3) := by
  obtain ⟨F, hF, hcost⟩ := cmpnbroad_mod_one_witness hm hmod hn
  exact (gammaEB_le_broadcastCost hF).trans_eq hcost

/-- **Counterexample to Corollary 2.5 (`C_20 ⊠ P_4`)**: $\mathrm{mcr}(C_{20} \boxtimes P_4) = 2$,
the Case (iv) row-constant broadcast from `cmpnbroad`'s proof has cost `12`, whereas taking
weight-`2` centers `{0, 5, 10, 15} × {2}` yields a `2`-ELDB of cost `8`, and indeed
$\gamma_{eb2}(C_{20} \boxtimes P_4) = 8 < 12$. -/
theorem not_coro25_cycleGraph_20_strongProd_pathGraph_4 :
    mcr ((cycleGraph 20) ⊠ (pathGraph 4)) = 2 ∧
    (∃ f_cmpn : Fin 20 × Fin 4 → ℕ,
      IsEfficientKLimitedBroadcast ((cycleGraph 20) ⊠ (pathGraph 4)) 2 f_cmpn ∧
      broadcastCost f_cmpn = 12) ∧
    (∃ f_alt : Fin 20 × Fin 4 → ℕ,
      IsEfficientKLimitedBroadcast ((cycleGraph 20) ⊠ (pathGraph 4)) 2 f_alt ∧
      broadcastCost f_alt = 8) ∧
    gammaEB ((cycleGraph 20) ⊠ (pathGraph 4)) 2 = 8 := by
  have hmcr : mcr ((cycleGraph 20) ⊠ (pathGraph 4)) = 2 := by
    rw [mcr_cycleGraph_strongProd_pathGraph (by decide) (by decide), mcr_cycleGraph (by decide)]
    decide
  obtain ⟨f_cmpn, hf_cmpn, hcost_cmpn⟩ :=
    cmpnbroad_mod_two_witness (m := 20) (n := 4) (by decide) rfl (by decide)
  have hcost_12 : broadcastCost f_cmpn = 12 := by simpa using hcost_cmpn
  have hS20 : IsPerfectRCode (cycleGraph 20) 2 {c : Fin 20 | c.1 % 5 = 0} := by
    rw [isPerfectRCode_iff]
    intro u
    let c : Fin 20 := ⟨5 * ((u.1 + 2) % 20 / 5), by omega⟩
    have hc_mod : c.1 % 5 = 0 := by dsimp [c]; omega
    have hcd : (cycleGraph 20).edist u c ≤ ((2 : ℕ) : ℕ∞) := by
      rw [edist_cycleGraph_le_iff_sp (by decide : 0 < 20)]
      dsimp [c]
      have hu := u.isLt
      omega
    refine ⟨c, ⟨hc_mod, hcd⟩, fun c' ⟨hc'm, hc'd⟩ ↦ Fin.ext ?_⟩
    change (cycleGraph 20).edist u c' ≤ ((2 : ℕ) : ℕ∞) at hc'd
    rw [edist_cycleGraph_le_iff_sp (by decide : 0 < 20)] at hcd hc'd
    have hu := u.isLt
    have hc' := c'.isLt
    have hc'_mod : c'.1 % 5 = 0 := hc'm
    dsimp [c] at hcd hc'd ⊢
    omega
  obtain ⟨f_alt, hf_alt, hcost_alt0⟩ := isPerfectRCode_strongProd_broadcast_and_cost
    (by decide : 1 ≤ 2) hS20 (isPerfectRCode_pathPerfectCode (n := 4)
      (by decide) (by decide : 1 ≤ 2))
  have hncard20 : Nat.card ({c : Fin 20 | c.1 % 5 = 0} : Set (Fin 20)) = 4 := by
    have hbij : ({c : Fin 20 | c.1 % 5 = 0} : Set (Fin 20)) ≃ Fin 4 :=
      { toFun := fun c ↦ ⟨c.1.1 / 5, by have := c.1.isLt; omega⟩
        invFun := fun k ↦ ⟨⟨5 * k.1, by omega⟩, by dsimp; omega⟩
        left_inv := fun c ↦ Subtype.ext (Fin.ext (by
          have hc2 : c.1.1 % 5 = 0 := c.2
          dsimp; omega))
        right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
    rw [Nat.card_congr hbij, Nat.card_fin]
  have hcost_alt : broadcastCost f_alt = 8 := by
    rw [hcost_alt0, hncard20, ncard_pathPerfectCode (n := 4) (by decide) (by decide : 1 ≤ 2)]
  have hlb : 8 ≤ gammaEB ((cycleGraph 20) ⊠ (pathGraph 4)) 2 := by
    refine le_gammaEB_of_forall_le (isKEfficientlyDominatable_iff.mpr ⟨f_alt, hf_alt⟩) fun f hf ↦ ?_
    have hcard := card_eq_sum_closedBallFinset_of_isEfficientKLimitedBroadcast hf
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
    have hbd := (isEfficientKLimitedBroadcast_iff.mp hf).1
    have hle : 80 ≤ 10 * broadcastCost f := by
      conv_lhs => rw [show (80 : ℕ) = 20 * 4 by decide, hcard]
      rw [broadcastCost_eq_sum_broadcastingVertices, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp1 : 1 ≤ f p := by simpa using (Finset.mem_filter.mp hp).2
      have hp2 : f p ≤ 2 := hbd p
      rw [card_closedBallFinset_eq_ncard_metricBall]
      have hsub : ((cycleGraph 20) ⊠ (pathGraph 4)).metricBall p (f p) =
          (cycleGraph 20).metricBall p.1 (f p) ×ˢ (pathGraph 4).metricBall p.2 (f p) := by
        ext q
        simp [mem_metricBall_iff]
      rw [hsub, Set.ncard_prod]
      have h1 := (ncard_metricBall_cycleGraph_le p.1 (f p)).trans (min_le_right _ _)
      have h2 : ((pathGraph 4).metricBall p.2 (f p)).ncard ≤ 4 := by
        calc ((pathGraph 4).metricBall p.2 (f p)).ncard
            ≤ (Set.univ : Set (Fin 4)).ncard :=
              Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
          _ = 4 := by simp
      have h3 := ncard_metricBall_pathGraph_le p.2 (f p)
      rcases (by omega : f p = 1 ∨ f p = 2) with hfp | hfp
      · rw [hfp] at h1 h3 ⊢; nlinarith
      · rw [hfp] at h1 h2 ⊢; nlinarith
    omega
  exact ⟨hmcr, ⟨f_cmpn, hf_cmpn, hcost_12⟩, ⟨f_alt, hf_alt, hcost_alt⟩,
    le_antisymm ((gammaEB_le_broadcastCost hf_alt).trans_eq hcost_alt) hlb⟩

private def c20P8Witness (p : Fin 20 × Fin 8) : ℕ :=
  (if p = (0, 0) then 2 else 0) + (if p = (0, 5) then 2 else 0) +
  (if p = (5, 2) then 2 else 0) + (if p = (10, 2) then 2 else 0) +
  (if p = (15, 2) then 2 else 0) + (if p = (4, 6) then 1 else 0) +
  (if p = (7, 6) then 1 else 0) + (if p = (10, 6) then 1 else 0) +
  (if p = (13, 6) then 1 else 0) + (if p = (16, 6) then 1 else 0)

private def c20P8Center (u : Fin 20) (v : Fin 8) : Fin 20 × Fin 8 :=
  if u.1 ≤ 2 ∨ 18 ≤ u.1 then (if v.1 ≤ 2 then (0, 0) else (0, 5))
  else if v.1 ≤ 4 then
    (if u.1 ≤ 7 then (5, 2) else if u.1 ≤ 12 then (10, 2) else (15, 2))
  else if u.1 ≤ 5 then (4, 6)
  else if u.1 ≤ 8 then (7, 6)
  else if u.1 ≤ 11 then (10, 6)
  else if u.1 ≤ 14 then (13, 6)
  else (16, 6)

/-- **Tighter non-row-uniform witness on `C_20 ⊠ P_8` (`Coro 2.5` erratum)**: the explicit
10-center broadcast assigning weight `2` to `(0, 0), (5, 2), (0, 5), (10, 2), (15, 2)` and
weight `1` to `(4, 6), (7, 6), (10, 6), (13, 6), (16, 6)` is a `2`-ELDB of
`C_20 ⊠ P_8` with cost `15` (strictly less than every row-constant broadcast `16`). -/
theorem exists_cost_15_broadcast_cycleGraph_20_strongProd_pathGraph_8 :
    ∃ f : Fin 20 × Fin 8 → ℕ,
      IsEfficientKLimitedBroadcast ((cycleGraph 20) ⊠ (pathGraph 8)) 2 f ∧
      broadcastCost f = 15 ∧
      gammaEB ((cycleGraph 20) ⊠ (pathGraph 8)) 2 ≤ 15 := by
  have hed_iff : ∀ (u : Fin 20) (v : Fin 8) (c : Fin 20 × Fin 8) (r : ℕ),
      ((cycleGraph 20) ⊠ (pathGraph 8)).edist (u, v) c ≤ r ↔
        ((u.1 ≤ c.1.1 + r ∧ c.1.1 ≤ u.1 + r) ∨ u.1 + 20 ≤ c.1.1 + r ∨
          c.1.1 + 20 ≤ u.1 + r) ∧ (v.1 ≤ c.2.1 + r ∧ c.2.1 ≤ v.1 + r) := by
    intro u v c r
    rw [edist_strongProd_local, max_le_iff, edist_cycleGraph_le_iff_sp (by decide),
      edist_pathGraph, Nat.cast_le]
    dsimp
    omega
  have hmem : ∀ p : Fin 20 × Fin 8, 1 ≤ c20P8Witness p →
      p = (0, 0) ∨ p = (0, 5) ∨ p = (5, 2) ∨ p = (10, 2) ∨ p = (15, 2) ∨
      p = (4, 6) ∨ p = (7, 6) ∨ p = (10, 6) ∨ p = (13, 6) ∨ p = (16, 6) := by
    intro p hp
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    simp [c20P8Witness, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hp
  have hb : ∀ p : Fin 20 × Fin 8, c20P8Witness p ≤ 2 := fun p ↦ by
    by_cases h1 : 1 ≤ c20P8Witness p
    · rcases hmem p h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · omega
  have hel : IsEfficientKLimitedBroadcast ((cycleGraph 20) ⊠ (pathGraph 8)) 2 c20P8Witness := by
    refine isEfficientKLimitedBroadcast_of_forall_existsUnique hb fun ⟨u, v⟩ ↦ ?_
    have hu : u.1 < 20 := u.isLt
    have hv : v.1 < 8 := v.isLt
    refine ⟨c20P8Center u v, ?_, fun c' ⟨hc'1, hed'⟩ ↦ ?_⟩
    · dsimp only [c20P8Center]
      split_ifs
      · rw [show c20P8Witness (0, 0) = 2 by decide, hed_iff]; exact ⟨by omega, by dsimp; omega⟩
      · rw [show c20P8Witness (0, 5) = 2 by decide, hed_iff]; exact ⟨by omega, by dsimp; omega⟩
      · rw [show c20P8Witness (5, 2) = 2 by decide, hed_iff]; exact ⟨by omega, by dsimp; omega⟩
      · rw [show c20P8Witness (10, 2) = 2 by decide, hed_iff]; exact ⟨by omega, by dsimp; omega⟩
      · rw [show c20P8Witness (15, 2) = 2 by decide, hed_iff]; exact ⟨by omega, by dsimp; omega⟩
      · rw [show c20P8Witness (4, 6) = 1 by decide, hed_iff]; exact ⟨by omega, by dsimp; omega⟩
      · rw [show c20P8Witness (7, 6) = 1 by decide, hed_iff]; exact ⟨by omega, by dsimp; omega⟩
      · rw [show c20P8Witness (10, 6) = 1 by decide, hed_iff]; exact ⟨by omega, by dsimp; omega⟩
      · rw [show c20P8Witness (13, 6) = 1 by decide, hed_iff]; exact ⟨by omega, by dsimp; omega⟩
      · rw [show c20P8Witness (16, 6) = 1 by decide, hed_iff]; exact ⟨by omega, by dsimp; omega⟩
    · rcases hmem c' hc'1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show c20P8Witness (0, 0) = 2 by decide, hed_iff] at hed'; dsimp at hed'
        simp [c20P8Center, show u.1 ≤ 2 ∨ 18 ≤ u.1 by omega, show v.1 ≤ 2 by omega]
      · rw [show c20P8Witness (0, 5) = 2 by decide, hed_iff] at hed'; dsimp at hed'
        simp [c20P8Center, show u.1 ≤ 2 ∨ 18 ≤ u.1 by omega, show ¬ v.1 ≤ 2 by omega]
      · rw [show c20P8Witness (5, 2) = 2 by decide, hed_iff] at hed'; dsimp at hed'
        simp [c20P8Center, show ¬ (u.1 ≤ 2 ∨ 18 ≤ u.1) by omega,
          show v.1 ≤ 4 by omega, show u.1 ≤ 7 by omega]
      · rw [show c20P8Witness (10, 2) = 2 by decide, hed_iff] at hed'; dsimp at hed'
        simp [c20P8Center, show ¬ (u.1 ≤ 2 ∨ 18 ≤ u.1) by omega,
          show v.1 ≤ 4 by omega, show ¬ u.1 ≤ 7 by omega, show u.1 ≤ 12 by omega]
      · rw [show c20P8Witness (15, 2) = 2 by decide, hed_iff] at hed'; dsimp at hed'
        simp [c20P8Center, show ¬ (u.1 ≤ 2 ∨ 18 ≤ u.1) by omega,
          show v.1 ≤ 4 by omega, show ¬ u.1 ≤ 7 by omega, show ¬ u.1 ≤ 12 by omega]
      · rw [show c20P8Witness (4, 6) = 1 by decide, hed_iff] at hed'; dsimp at hed'
        simp [c20P8Center, show ¬ (u.1 ≤ 2 ∨ 18 ≤ u.1) by omega,
          show ¬ v.1 ≤ 4 by omega, show u.1 ≤ 5 by omega]
      · rw [show c20P8Witness (7, 6) = 1 by decide, hed_iff] at hed'; dsimp at hed'
        simp [c20P8Center, show ¬ (u.1 ≤ 2 ∨ 18 ≤ u.1) by omega,
          show ¬ v.1 ≤ 4 by omega, show ¬ u.1 ≤ 5 by omega, show u.1 ≤ 8 by omega]
      · rw [show c20P8Witness (10, 6) = 1 by decide, hed_iff] at hed'; dsimp at hed'
        simp [c20P8Center, show ¬ (u.1 ≤ 2 ∨ 18 ≤ u.1) by omega, show ¬ v.1 ≤ 4 by omega,
          show ¬ u.1 ≤ 5 by omega, show ¬ u.1 ≤ 8 by omega, show u.1 ≤ 11 by omega]
      · rw [show c20P8Witness (13, 6) = 1 by decide, hed_iff] at hed'; dsimp at hed'
        simp [c20P8Center, show ¬ (u.1 ≤ 2 ∨ 18 ≤ u.1) by omega, show ¬ v.1 ≤ 4 by omega,
          show ¬ u.1 ≤ 5 by omega, show ¬ u.1 ≤ 8 by omega,
          show ¬ u.1 ≤ 11 by omega, show u.1 ≤ 14 by omega]
      · rw [show c20P8Witness (16, 6) = 1 by decide, hed_iff] at hed'; dsimp at hed'
        simp [c20P8Center, show ¬ (u.1 ≤ 2 ∨ 18 ≤ u.1) by omega, show ¬ v.1 ≤ 4 by omega,
          show ¬ u.1 ≤ 5 by omega, show ¬ u.1 ≤ 8 by omega,
          show ¬ u.1 ≤ 11 by omega, show ¬ u.1 ≤ 14 by omega]
  have hcost : broadcastCost c20P8Witness = 15 := by
    rw [broadcastCost_def]
    simp_rw [c20P8Witness, Finset.sum_add_distrib]
    simp
  exact ⟨c20P8Witness, hel, hcost, (gammaEB_le_broadcastCost hel).trans_eq hcost⟩

end CyclesStrongProdPath

/-! ### 3. Counterexample and Repair for Corollary 2.6 (`C_m ⊠ H`) -/

section CyclesStrongProdGeneral

private lemma sum_eq_9_25_49 {α : Type*} (T : Finset α) (g : α → ℕ)
    (hg : ∀ x ∈ T, g x = 9 ∨ g x = 25 ∨ g x = 49) :
    ∃ a b c : ℕ, ∑ x ∈ T, g x = 9 * a + 25 * b + 49 * c := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨0, 0, 0, by simp⟩
  | @insert x T hx ih =>
    obtain ⟨a, b, c, hsum⟩ := ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy)
    rw [Finset.sum_insert hx, hsum]
    rcases hg x (Finset.mem_insert_self x T) with h | h | h
    · exact ⟨a + 1, b, c, by rw [h]; ring⟩
    · exact ⟨a, b + 1, c, by rw [h]; ring⟩
    · exact ⟨a, b, c + 1, by rw [h]; ring⟩

private lemma sum_c7_c15_ne_105 {α : Type*} (S : Finset α) (g : α → ℕ)
    (hg : ∀ x ∈ S, g x = 9 ∨ g x = 25 ∨ g x = 49 ∨ g x = 63 ∨ g x = 77 ∨ g x = 91) :
    ∑ x ∈ S, g x ≠ 105 := by
  classical
  intro hsum
  by_cases hbig : ∃ x₀ ∈ S, g x₀ = 63 ∨ g x₀ = 77 ∨ g x₀ = 91
  · obtain ⟨x₀, hx₀, hx₀_val⟩ := hbig
    let T := S.erase x₀
    have hsumT : g x₀ + ∑ x ∈ T, g x = 105 := by
      rw [Finset.add_sum_erase S g hx₀]
      exact hsum
    have hT_le : ∑ x ∈ T, g x ≤ 42 := by rcases hx₀_val with h | h | h <;> omega
    have hT_small : ∀ x ∈ T, g x = 9 ∨ g x = 25 ∨ g x = 49 := fun x hx ↦ by
      have hxle : g x ≤ ∑ y ∈ T, g y := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
      rcases hg x (Finset.mem_of_mem_erase hx) with h | h | h | h | h | h <;> omega
    obtain ⟨a, b, c, habc⟩ := sum_eq_9_25_49 T g hT_small
    have hc : c = 0 := by nlinarith
    have hb : b ≤ 1 := by nlinarith
    interval_cases b <;> rcases hx₀_val with h | h | h <;> omega
  · push Not at hbig
    have hsmall : ∀ x ∈ S, g x = 9 ∨ g x = 25 ∨ g x = 49 := fun x hx ↦ by
      rcases hbig x hx with ⟨h63, h77, h91⟩
      rcases hg x hx with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd h h63
      · exact absurd h h77
      · exact absurd h h91
    obtain ⟨a, b, c, habc⟩ := sum_eq_9_25_49 S g hsmall
    rw [habc] at hsum
    have hc : c ≤ 2 := by nlinarith
    interval_cases c
    · have hb : b ≤ 4 := by nlinarith
      interval_cases b <;> omega
    · have hb : b ≤ 2 := by nlinarith
      interval_cases b <;> omega
    · have hb : b = 0 := by nlinarith
      omega

/-- **Counterexample to Corollary 2.6 (`C_7 ⊠ C_15`)**: `cycleGraph 15` admits both a perfect
`1`-code and a perfect `2`-code, and $\mathrm{mcr}(C_7) = 3$, yet `C_7 ⊠ C_15` admits no
$3$-ELDB (in fact no $k$-ELDB for any `k ≤ 6`) and satisfies $\mathrm{mcr}(C_7 \boxtimes C_{15})
= 7 \ne 3$. -/
theorem not_coro26_cycleGraph_7_strongProd_cycleGraph_15 :
    (∃ S₁ : Set (Fin 15), IsPerfectRCode (cycleGraph 15) 1 S₁) ∧
    (∃ S₂ : Set (Fin 15), IsPerfectRCode (cycleGraph 15) 2 S₂) ∧
    mcr (cycleGraph 7) = 3 ∧
    ¬ IsKEfficientlyDominatable ((cycleGraph 7) ⊠ (cycleGraph 15)) 3 ∧
    mcr ((cycleGraph 7) ⊠ (cycleGraph 15)) = 7 := by
  have hS1 : ∃ S₁ : Set (Fin 15), IsPerfectRCode (cycleGraph 15) 1 S₁ :=
    (isPerfectRCode_cycleGraph_one_iff (by decide : 3 ≤ 15)).mpr rfl
  have hS2 : ∃ S₂ : Set (Fin 15), IsPerfectRCode (cycleGraph 15) 2 S₂ :=
    (isPerfectRCode_cycleGraph_two_iff (by decide : 5 ≤ 15)).mpr rfl
  have hmcr7 : mcr (cycleGraph 7) = 3 := by rw [mcr_cycleGraph (by decide)]; decide
  have hc7_ed : ∀ x y : Fin 7, (cycleGraph 7).edist x y ≤ ((3 : ℕ) : ℕ∞) := fun x y ↦ by
    rw [edist_cycleGraph_le_iff_sp (by decide : 0 < 7)]
    have hx := x.isLt
    have hy := y.isLt
    omega
  have hc7_ball : ∀ (x : Fin 7) (r : ℕ), 3 ≤ r → ((cycleGraph 7).metricBall x r).ncard = 7 := by
    intro x r hr
    have huniv : (cycleGraph 7).metricBall x r = Set.univ := by
      ext y
      simp only [mem_metricBall_iff, Set.mem_univ, iff_true]
      exact (hc7_ed x y).trans (Nat.cast_le.mpr hr)
    rw [huniv]
    simp
  have hnot_le6 : ∀ k : ℕ, k ≤ 6 →
      ¬ IsKEfficientlyDominatable ((cycleGraph 7) ⊠ (cycleGraph 15)) k := by
    intro k hk hdom
    obtain ⟨f, hf⟩ := isKEfficientlyDominatable_iff.mp hdom
    have hcard := card_eq_sum_closedBallFinset_of_isEfficientKLimitedBroadcast hf
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
    have hbd := (isEfficientKLimitedBroadcast_iff.mp hf).1
    have hterms : ∀ p ∈ Finset.univ.filter (fun p ↦ decide (1 ≤ f p)),
        (((cycleGraph 7) ⊠ (cycleGraph 15)).closedBallFinset p (f p)).card = 9 ∨
        (((cycleGraph 7) ⊠ (cycleGraph 15)).closedBallFinset p (f p)).card = 25 ∨
        (((cycleGraph 7) ⊠ (cycleGraph 15)).closedBallFinset p (f p)).card = 49 ∨
        (((cycleGraph 7) ⊠ (cycleGraph 15)).closedBallFinset p (f p)).card = 63 ∨
        (((cycleGraph 7) ⊠ (cycleGraph 15)).closedBallFinset p (f p)).card = 77 ∨
        (((cycleGraph 7) ⊠ (cycleGraph 15)).closedBallFinset p (f p)).card = 91 := by
      intro p hp
      have hp1 : 1 ≤ f p := by simpa using (Finset.mem_filter.mp hp).2
      have hp6 : f p ≤ 6 := (hbd p).trans hk
      rw [card_closedBallFinset_eq_ncard_metricBall]
      have hsub : ((cycleGraph 7) ⊠ (cycleGraph 15)).metricBall p (f p) =
          (cycleGraph 7).metricBall p.1 (f p) ×ˢ (cycleGraph 15).metricBall p.2 (f p) := by
        ext q
        simp [mem_metricBall_iff]
      rw [hsub, Set.ncard_prod, ncard_metricBall_cycleGraph_of_lt p.2 (by omega)]
      interval_cases hfp : f p
      · left; rw [ncard_metricBall_cycleGraph_one (by decide) p.1]
      · right; left; rw [ncard_metricBall_cycleGraph_two (by decide) p.1]
      · right; right; left; rw [hc7_ball p.1 3 (by decide)]
      · right; right; right; left; rw [hc7_ball p.1 4 (by decide)]
      · right; right; right; right; left; rw [hc7_ball p.1 5 (by decide)]
      · right; right; right; right; right; rw [hc7_ball p.1 6 (by decide)]
    exact sum_c7_c15_ne_105 _ _ hterms hcard.symm
  have hecc : ((cycleGraph 7) ⊠ (cycleGraph 15)).eccent (0, 0) ≤ 7 := by
    rw [eccent_le_iff]
    rintro ⟨x, y⟩
    rw [edist_strongProd_local, max_le_iff]
    refine ⟨(hc7_ed 0 x).trans (by decide), ?_⟩
    dsimp
    change (cycleGraph 15).edist 0 y ≤ ((7 : ℕ) : ℕ∞)
    rw [edist_cycleGraph_le_iff_sp (by decide : 0 < 15)]
    have hy := y.isLt
    omega
  have h7 : IsKEfficientlyDominatable ((cycleGraph 7) ⊠ (cycleGraph 15)) 7 :=
    isKEfficientlyDominatable_iff.mpr ⟨_, exists_isEfficientKLimitedBroadcast_of_eccent_le hecc⟩
  have hmcr_prod : mcr ((cycleGraph 7) ⊠ (cycleGraph 15)) = 7 := by
    refine le_antisymm (mcr_le_of_isKEfficientlyDominatable h7) ?_
    by_contra hlt
    exact hnot_le6 _ (by omega) (isKEfficientlyDominatable_mcr ⟨7, h7⟩)
  exact ⟨hS1, hS2, hmcr7, hnot_le6 3 (by decide), hmcr_prod⟩

/-- **Repaired Corollary 2.6**: if `H` is nonempty and admits both a perfect `1`-code and a
perfect `2`-code, and either `m ≠ 7` or `H` also admits a perfect `3`-code, then for all `3 ≤ m`,
$\mathrm{mcr}(C_m \boxtimes H) = \mathrm{mcr}(C_m)$. -/
theorem mcr_cycleGraph_strongProd_repaired {W : Type*} [Nonempty W] {H : SimpleGraph W}
    {m : ℕ} (hm : 3 ≤ m)
    (h1 : ∃ S₁ : Set W, IsPerfectRCode H 1 S₁)
    (h2 : ∃ S₂ : Set W, IsPerfectRCode H 2 S₂)
    (h3 : m ≠ 7 ∨ ∃ S₃ : Set W, IsPerfectRCode H 3 S₃) :
    mcr ((cycleGraph m) ⊠ H) = mcr (cycleGraph m) := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  have hexG : ∃ k : ℕ, IsKEfficientlyDominatable (cycleGraph m) k :=
    ⟨_, isKEfficientlyDominatable_radius (connected_cycleGraph (by omega))⟩
  obtain ⟨S₁, hS₁⟩ := h1
  obtain ⟨S₂, hS₂⟩ := h2
  have hdom : IsKEfficientlyDominatable ((cycleGraph m) ⊠ H) (mcr (cycleGraph m)) := by
    by_cases hm7 : m = 7
    · subst hm7
      obtain ⟨S₃, hS₃⟩ := h3.resolve_left (by decide)
      have hmcr7 : mcr (cycleGraph 7) = 3 := by rw [mcr_cycleGraph (by decide)]; decide
      rw [hmcr7]
      let _ := Classical.propDecidable
      exact isKEfficientlyDominatable_iff.mpr
        ⟨_, (isPerfectRCode_strongProd isPerfectRCode_cycleGraph_seven_three
          hS₃).isEfficientKLimitedBroadcast (Nat.succ_pos 2)⟩
    · have hmcr_le2 : mcr (cycleGraph m) ≤ 2 := by
        rw [mcr_cycleGraph hm]; split_ifs <;> omega
      obtain ⟨f₀, hf₀⟩ := isKEfficientlyDominatable_iff.mp (isKEfficientlyDominatable_mcr hexG)
      refine isKEfficientlyDominatable_iff.mpr
        ⟨_, strongProd_broadcast_of_isPerfectRCode hf₀
          (fun d ↦ if d = 1 then S₁ else S₂) fun d hd1 hdm ↦ ?_⟩
      rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
      · simpa using hS₁
      · simpa using hS₂
  exact le_antisymm (mcr_le_of_isKEfficientlyDominatable hdom)
    ((le_max_left _ _).trans (max_mcr_le_mcr_strongProd ⟨_, hdom⟩))

end CyclesStrongProdGeneral

/-! ### 4. Graphs of Radius $1$, Stars, and Complete Graphs -/

section RadiusOneStrongProd

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- If `G` has a vertex `u₀` of eccentricity at most `1` (covering both `radius G = 1` and the
single-vertex graph `radius G = 0`), `W` is nonempty, and `H` is `k`-efficiently dominatable for
some `k`, then $\mathrm{mcr}(G \boxtimes H) = \mathrm{mcr}(H)$. -/
theorem mcr_strongProd_of_eccent_le_one [Nonempty W] {u₀ : V} (hu₀ : G.eccent u₀ ≤ 1)
    (hex : ∃ k : ℕ, IsKEfficientlyDominatable H k) :
    mcr (G ⊠ H) = mcr H := by
  classical
  have : Nonempty V := ⟨u₀⟩
  obtain ⟨f₀, hf₀⟩ := isKEfficientlyDominatable_iff.mp (isKEfficientlyDominatable_mcr hex)
  have hdom : IsKEfficientlyDominatable (G ⊠ H) (mcr H) :=
    (isKEfficientlyDominatable_iso_iff Iso.strongProdComm (mcr H)).mpr
      (isKEfficientlyDominatable_iff.mpr ⟨_, strongProd_broadcast_of_right_eccent_le_one hf₀ hu₀⟩)
  exact le_antisymm (mcr_le_of_isKEfficientlyDominatable hdom)
    ((le_max_right _ _).trans (max_mcr_le_mcr_strongProd ⟨_, hdom⟩))

/-- For finite graphs `G` and `H` with `G.eccent u₀ ≤ 1` and `H` `k`-efficiently dominatable,
$\gamma_{ebk}(G \boxtimes H) = \gamma_{ebk}(H)$. -/
theorem gammaEB_strongProd_of_eccent_le_one [Fintype V] [Fintype W]
    {u₀ : V} (hu₀ : G.eccent u₀ ≤ 1) {k : ℕ} (hk : IsKEfficientlyDominatable H k) :
    gammaEB (G ⊠ H) k = gammaEB H k := by
  classical
  obtain ⟨f₀, hf₀, hcost₀⟩ := exists_isEfficientKLimitedBroadcast_cost_eq_gammaEB hk
  have hbw := strongProd_broadcast_of_right_eccent_le_one hf₀ hu₀
  have hdom : IsKEfficientlyDominatable (G ⊠ H) k :=
    (isKEfficientlyDominatable_iso_iff Iso.strongProdComm k).mpr
      (isKEfficientlyDominatable_iff.mpr ⟨_, hbw⟩)
  have hub : gammaEB (G ⊠ H) k ≤ gammaEB H k := by
    rw [gammaEB_eq_of_iso (Iso.strongProdComm (G := G) (H := H)) k]
    calc gammaEB (H ⊠ G) k
        ≤ broadcastCost (fun p : W × V ↦ if p.2 = u₀ then f₀ p.1 else 0) :=
          gammaEB_le_broadcastCost hbw
      _ = broadcastCost f₀ := broadcastCost_strongProd_right_layer f₀ u₀
      _ = gammaEB H k := hcost₀
  have : Nonempty V := ⟨u₀⟩
  exact le_antisymm hub (gammaEB_le_gammaEB_strongProd_right hdom)

/-- **Theorem (`rad(G) = 1`)**: if `G.radius = 1` (`[Nonempty V] [Nonempty W]`) and `H` is
`k`-efficiently dominatable for some `k` (e.g. finite connected), then
$\mathrm{mcr}(G \boxtimes H) = \mathrm{mcr}(H)$. -/
theorem mcr_strongProd_of_radius_eq_one [Nonempty V] [Nonempty W]
    (hrad : G.radius = 1) (hex : ∃ k : ℕ, IsKEfficientlyDominatable H k) :
    mcr (G ⊠ H) = mcr H := by
  obtain ⟨u₀, hu₀⟩ := G.exists_eccent_eq_radius
  exact mcr_strongProd_of_eccent_le_one (hu₀.trans hrad |>.le) hex

/-- **Theorem (`rad(G) = 1`, broadcast cost)**: for finite nonempty `G` and finite `H` with
`G.radius = 1` and `∃ k, IsKEfficientlyDominatable H k`,
$\gamma_{ebk}(G \boxtimes H) = \gamma_{ebk}(H)$ at $k = \mathrm{mcr}(H)$. -/
theorem gammaEB_strongProd_of_radius_eq_one [Fintype V] [Nonempty V] [Fintype W]
    (hrad : G.radius = 1) (hex : ∃ k : ℕ, IsKEfficientlyDominatable H k) :
    gammaEB (G ⊠ H) (mcr H) = gammaEB H (mcr H) := by
  obtain ⟨u₀, hu₀⟩ := G.exists_eccent_eq_radius
  exact gammaEB_strongProd_of_eccent_le_one
    (hu₀.trans hrad |>.le) (isKEfficientlyDominatable_mcr hex)

private lemma eccent_starGraph_center_le_one (n : ℕ) :
    (starGraph (none : Option (Fin n))).eccent none ≤ 1 := by
  rw [eccent_le_one_iff]
  intro v hne
  exact starGraph_center_adj hne

private lemma eccent_completeGraph_zero_le_one {m : ℕ} (hm : 1 ≤ m) :
    (completeGraph (Fin m)).eccent ⟨0, hm⟩ ≤ 1 := by
  rw [eccent_le_one_iff]
  intro v hne
  exact hne

/-- **Corollary (`K_{1, n} ⊠ H`, $\mathrm{mcr}$)**: for all `n : ℕ` (both `n ≥ 1`, where
$\mathrm{rad}(K_{1, n}) = 1$, and `n = 0`),
$\mathrm{mcr}(K_{1, n} \boxtimes H) = \mathrm{mcr}(H)$. -/
theorem mcr_starGraph_strongProd [Nonempty W] (n : ℕ)
    (hex : ∃ k : ℕ, IsKEfficientlyDominatable H k) :
    mcr ((starGraph (none : Option (Fin n))) ⊠ H) = mcr H :=
  mcr_strongProd_of_eccent_le_one (eccent_starGraph_center_le_one n) hex

/-- **Corollary (`K_{1, n} ⊠ H`, $\gamma_{ebk}$)**: for all `n : ℕ`, at $k = \mathrm{mcr}(H)$,
$\gamma_{ebk}(K_{1, n} \boxtimes H) = \gamma_{ebk}(H)$. -/
theorem gammaEB_starGraph_strongProd [Fintype W] (n : ℕ)
    (hex : ∃ k : ℕ, IsKEfficientlyDominatable H k) :
    gammaEB ((starGraph (none : Option (Fin n))) ⊠ H) (mcr H) = gammaEB H (mcr H) :=
  gammaEB_strongProd_of_eccent_le_one (eccent_starGraph_center_le_one n)
    (isKEfficientlyDominatable_mcr hex)

/-- **Corollary (`K_m ⊠ H`, $\mathrm{mcr}$)**: for all `1 ≤ m` (both `m ≥ 2`, where
$\mathrm{rad}(K_m) = 1$, and `m = 1`), $\mathrm{mcr}(K_m \boxtimes H) = \mathrm{mcr}(H)$. -/
theorem mcr_completeGraph_strongProd [Nonempty W] {m : ℕ} (hm : 1 ≤ m)
    (hex : ∃ k : ℕ, IsKEfficientlyDominatable H k) :
    mcr ((completeGraph (Fin m)) ⊠ H) = mcr H :=
  mcr_strongProd_of_eccent_le_one (eccent_completeGraph_zero_le_one hm) hex

/-- **Corollary (`K_m ⊠ H`, $\gamma_{ebk}$)**: for all `1 ≤ m`, at $k = \mathrm{mcr}(H)$,
$\gamma_{ebk}(K_m \boxtimes H) = \gamma_{ebk}(H)$. -/
theorem gammaEB_completeGraph_strongProd [Fintype W] {m : ℕ} (hm : 1 ≤ m)
    (hex : ∃ k : ℕ, IsKEfficientlyDominatable H k) :
    gammaEB ((completeGraph (Fin m)) ⊠ H) (mcr H) = gammaEB H (mcr H) :=
  gammaEB_strongProd_of_eccent_le_one (eccent_completeGraph_zero_le_one hm)
    (isKEfficientlyDominatable_mcr hex)

end RadiusOneStrongProd

end Papers.arxiv_2502_04087
