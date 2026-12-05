module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dinits–Karzanov–Lomonosov Cactus Multigraphs and Leaf Attachment

This module defines genuine graph-theoretic Dinits–Karzanov–Lomonosov (DKL) cactus multigraphs
and cactus representations of all minimum cuts of a finite multigraph (`IsDKLCactus`,
`IsCactusRepresentation`), together with their core cut-theoretic API:

* `IsDKLCactus.cutWeight_ge_two` and `IsDKLCactus.minCut_eq_two`: every proper cut of a DKL cactus
  has weight at least `2`, and on `≥ 2` nodes `minCut R = 2`.
* `isMinCut_zero_iff`: minimum cuts of an edgeless cactus (`R = 0`, `|K| ≥ 2`) are all proper cuts.
* `attachLeaves`, `attachLeaves_isDKLCactus`, `cutWeight_attachLeaves`, and
  `isMinCut_attachLeaves_iff`: simultaneous weight-`2` bridge leaf attachment preserves
  `IsDKLCactus` and yields an exact cut-weight and minimum-cut characterization (used both for the
  Kawarabayashi–Thorup cactus lifting in `Cactus.lean` and for the DKL existence construction in
  `DKLCactus.lean`).
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.Multigraph Cslib.WeightedCut

/-! ### Dinits–Karzanov–Lomonosov cactus multigraphs and representations -/

section CactusDefs

/-- Underlying simple graph of a symmetric loopless multigraph weight matrix `R`. -/
def underlyingGraph {K : Type*} (R : K → K → ℕ) (hR : IsMultigraph R) : SimpleGraph K where
  Adj u v := 0 < R u v
  symm := ⟨fun u v h => by rw [hR.1 v u]; exact h⟩
  loopless := ⟨fun u h => by rw [hR.2 u] at h; omega⟩

/-- Adjacency characterization of `underlyingGraph`. -/
theorem underlyingGraph_adj_iff {K : Type*} {R : K → K → ℕ} (hR : IsMultigraph R) (u v : K) :
    (underlyingGraph R hR).Adj u v ↔ 0 < R u v := by
  unfold underlyingGraph; rfl

/-- A **Dinits–Karzanov–Lomonosov (DKL) cactus multigraph** `R : K → K → ℕ` (Nagamochi–Ibaraki
2008, Chapter 5): a connected multigraph with edge weights in `{0, 1, 2}` where every weight-`2`
edge (equivalently, a 2-cycle of two parallel unit edges) is a bridge and every weight-`1` edge
lies in a unique simple cycle (by edge set). -/
structure IsDKLCactus {K : Type*} (R : K → K → ℕ) : Prop where
  /-- `R` is symmetric and loopless. -/
  isMultigraph : IsMultigraph R
  /-- Every edge multiplicity is at most `2` (`1` = cycle edge, `2` = tree/2-cycle edge). -/
  le_two : ∀ u v, R u v ≤ 2
  /-- The underlying simple graph is connected. -/
  connected : (underlyingGraph R isMultigraph).Connected
  /-- Every weight-`2` edge is a bridge of the underlying simple graph. -/
  weight_two_isBridge : ∀ u v, R u v = 2 → (underlyingGraph R isMultigraph).IsBridge s(u, v)
  /-- Every weight-`1` edge lies in a unique simple cycle (determined by its edge set). -/
  weight_one_unique_cycle : ∀ u v, R u v = 1 →
    ∃! E : Set (Sym2 K),
      ∃ (w : K) (p : (underlyingGraph R isMultigraph).Walk w w),
        p.IsCycle ∧ s(u, v) ∈ p.edges ∧ E = {e | e ∈ p.edges}

/-- A **cactus representation** `(R, φ)` of all minimum cuts of a finite multigraph `(V, W)`:
when `minCut W > 0`, `R` is a connected DKL cactus (whose minimum cuts all have weight `2`);
when `minCut W = 0`, `R` is the edgeless graph on `≥ 2` nodes (one per connected component);
every minimum cut of `R` pulls back along `φ` to a minimum cut of `W`, and every minimum cut of
`W` is the pullback along `φ` of some minimum cut of `R`. -/
structure IsCactusRepresentation {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] (W : V → V → ℕ) (R : K → K → ℕ) (φ : V → K) : Prop where
  /-- `R` is a DKL cactus when `minCut W > 0`, or edgeless on `≥ 2` nodes when `minCut W = 0`. -/
  isCactus : (0 < minCut W ∧ IsDKLCactus R) ∨ (minCut W = 0 ∧ R = 0 ∧ 2 ≤ Fintype.card K)
  /-- Every minimum cut of `R` pulls back to a minimum cut of `W`. -/
  pullback_isMinCut : ∀ T : Finset K, IsMinCut R T → IsMinCut W (pullbackCut φ T)
  /-- Every minimum cut of `W` is realized as the pullback of a minimum cut of `R`. -/
  surj_minCut : ∀ S : Finset V, IsMinCut W S →
    ∃ T : Finset K, IsMinCut R T ∧ pullbackCut φ T = S

/-- Walk crossing helper: any walk from `x ∈ T` to `y ∉ T` contains an edge crossing `(T, Tᶜ)`. -/
private theorem walk_exists_crossing {K : Type*} {G : SimpleGraph K} (T : Finset K) :
    ∀ {x y : K} (_ : G.Walk x y), x ∈ T → y ∉ T → ∃ u ∈ T, ∃ v ∉ T, G.Adj u v
  | _, _, .nil, hx, hy => absurd hx hy
  | x, _, .cons (v := z) hxz p, hx, hy => by
    by_cases hz : z ∈ T
    · exact walk_exists_crossing T p hz hy
    · exact ⟨x, hx, z, hz, hxz⟩

/-- Every proper cut of a DKL cactus has cut weight at least `2`. -/
theorem IsDKLCactus.cutWeight_ge_two {K : Type*} [Fintype K] [DecidableEq K]
    {R : K → K → ℕ} (hR : IsDKLCactus R) {T : Finset K} (hT : IsNonTrivialCut T) :
    2 ≤ cutWeight R T := by
  let G := underlyingGraph R hR.isMultigraph
  obtain ⟨x, hx⟩ := hT.1
  have hcompl : (Finset.univ \ T).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hT.2 (Finset.eq_univ_of_forall fun z => hsub (Finset.mem_univ z))
  obtain ⟨y, hy⟩ := hcompl
  have hy' : y ∉ T := (Finset.mem_sdiff.mp hy).2
  obtain ⟨p⟩ := hR.connected x y
  obtain ⟨u, huT, v, hvT, huv⟩ := walk_exists_crossing T p hx hy'
  have huv_pos : 0 < R u v := (underlyingGraph_adj_iff hR.isMultigraph u v).mp huv
  have huv_le : R u v ≤ 2 := hR.le_two u v
  have hsingle : ∀ a ∈ T, ∀ b ∉ T, R a b ≤ cutWeight R T := by
    intro a ha b hb
    rw [cutWeight]
    calc R a b ≤ ∑ c ∈ Finset.univ \ T, R a c :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)
      _ ≤ ∑ d ∈ T, ∑ c ∈ Finset.univ \ T, R d c :=
          Finset.single_le_sum (f := fun d => ∑ c ∈ Finset.univ \ T, R d c)
            (fun _ _ => Nat.zero_le _) ha
  by_cases h2 : R u v = 2
  · rw [← h2]; exact hsingle u huT v hvT
  · have h1 : R u v = 1 := by omega
    obtain ⟨_, ⟨w, cyc, hcyc, hmem, _⟩, _⟩ := hR.weight_one_unique_cycle u v h1
    have hreach : (G.deleteEdges {s(u, v)}).Reachable u v :=
      (SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mpr ⟨w, cyc, hcyc, hmem⟩).2
    obtain ⟨p'⟩ := hreach
    obtain ⟨u', hu'T, v', hv'T, hdel⟩ := walk_exists_crossing T p' huT hvT
    rw [SimpleGraph.deleteEdges_adj] at hdel
    have hu'v'_pos : 0 < R u' v' := (underlyingGraph_adj_iff hR.isMultigraph u' v').mp hdel.1
    have hpair_ne : (u', v') ≠ (u, v) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hdel.2 rfl
    have hmem1 : (u, v) ∈ T ×ˢ (Finset.univ \ T) :=
      Finset.mem_product.mpr ⟨huT, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvT⟩⟩
    have hmem2 : (u', v') ∈ T ×ˢ (Finset.univ \ T) :=
      Finset.mem_product.mpr ⟨hu'T, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v', hv'T⟩⟩
    have hsum : R u v + R u' v' ≤ cutWeight R T := by
      rw [cutWeight, ← Finset.sum_product']
      have hsub : ({(u, v), (u', v')} : Finset (K × K)) ⊆ T ×ˢ (Finset.univ \ T) := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hmem1
        · rw [Finset.mem_singleton.mp hq']; exact hmem2
      calc R u v + R u' v'
          = ∑ q ∈ ({(u, v), (u', v')} : Finset (K × K)), R q.1 q.2 := by
              rw [Finset.sum_pair hpair_ne.symm]
        _ ≤ ∑ q ∈ T ×ˢ (Finset.univ \ T), R q.1 q.2 :=
              Finset.sum_le_sum_of_subset hsub
    omega

/-- Prefix of a walk up to the first vertex belonging to a predicate `P`. -/
private def walkPrefixTo {K : Type*} {G : SimpleGraph K} (P : K → Prop) [DecidablePred P] :
    ∀ {x y : K} (p : G.Walk x y), (∃ z ∈ p.support, P z) →
      Σ z : K, { q : G.Walk x z // P z ∧ (∀ w ∈ q.support, w ≠ z → ¬P w) ∧
        (∀ w ∈ q.support, w ∈ p.support) ∧ (∀ e ∈ q.edges, e ∈ p.edges) ∧
        (p.IsPath → q.IsPath) }
  | x, _, .nil, hex => by
    have hx : P x := by
      obtain ⟨z, hz, hpz⟩ := hex
      simpa using (show z = x from by simpa using hz) ▸ hpz
    exact ⟨x, .nil, hx, fun _ hw hne => absurd (by simpa using hw) hne,
      fun _ hw => hw, fun _ he => he, fun h => h⟩
  | x, y, .cons (v := v) hxv p, hex => by
    by_cases hx : P x
    · exact ⟨x, .nil, hx, fun _ hw hne => absurd (by simpa using hw) hne,
        fun _ hw => by simp [show _ = x from by simpa using hw], fun _ he => by simp at he,
        fun _ => SimpleGraph.Walk.IsPath.nil⟩
    · have hex' : ∃ z ∈ p.support, P z := by
        obtain ⟨z, hz, hpz⟩ := hex
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact absurd hpz hx
        · exact ⟨z, hz', hpz⟩
      obtain ⟨z, q, hpz, hnone, hsup, hedg, hpath⟩ := walkPrefixTo P p hex'
      refine ⟨z, .cons hxv q, hpz, ?_, ?_, ?_, ?_⟩
      · intro w hw hne
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hx
        · exact hnone w hw' hne
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hsup w hw')
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hedg e he')
      · intro hp
        rw [SimpleGraph.Walk.cons_isPath_iff] at hp ⊢
        exact ⟨hpath hp.1, fun hxmem => hp.2 (hsup x hxmem)⟩

/-- Helper: constructing an `IsCycle` from a nontrivial path `q : Walk b z`, a path `r : Walk z a`
disjoint from `q.support` except at `z` and avoiding `b`, and a closing edge `a ~ b` (with total
length `≥ 3`). -/
private theorem isCycle_of_paths_closing {K : Type*} {G : SimpleGraph K} {b z a : K}
    (q : G.Walk b z) (r : G.Walk z a) (hab : G.Adj a b)
    (hq_path : q.IsPath) (hr_path : r.IsPath)
    (hdisj : ∀ w ∈ q.support, w ∈ r.support → w = z)
    (hb_not_r : b ∉ r.support)
    (hlen : 3 ≤ q.length + r.length + 1) :
    (q.append (r.append (.cons hab .nil))).IsCycle := by
  let w := q.append (r.append (.cons hab .nil))
  have hsup_eq : w.support.tail = q.support.tail ++ r.support.tail ++ [b] := by
    have h1 : (q.append (r.append (.cons hab .nil))).support =
        q.support ++ (r.append (.cons hab .nil)).support.tail :=
      SimpleGraph.Walk.support_append q (r.append (.cons hab .nil))
    have h2 : (r.append (.cons hab .nil)).support = r.support ++ [b] := by
      rw [SimpleGraph.Walk.support_append]
      rfl
    have h3 : (r.append (.cons hab .nil)).support.tail = r.support.tail ++ [b] := by
      rw [h2, List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil r)]
    rw [show w = q.append (r.append (.cons hab .nil)) from rfl, h1, h3,
      List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil q), List.append_assoc]
  have hnodup_qr : (q.support.tail ++ r.support.tail).Nodup := by
    rw [List.nodup_append]
    refine ⟨hq_path.support_nodup.tail, hr_path.support_nodup.tail, fun x hx y hy heq => ?_⟩
    subst heq
    have hxq : x ∈ q.support := List.mem_of_mem_tail hx
    have hxr : x ∈ r.support := List.mem_of_mem_tail hy
    have hxz : x = z := hdisj x hxq hxr
    subst hxz
    have hhead : r.support = x :: r.support.tail := by cases r <;> rfl
    have hnd := hr_path.support_nodup
    rw [hhead, List.nodup_cons] at hnd
    exact hnd.1 hy
  have hnodup_tail : w.support.tail.Nodup := by
    rw [hsup_eq, List.nodup_append]
    refine ⟨hnodup_qr, List.nodup_singleton b, fun x hx y hy heq => ?_⟩
    rw [List.mem_singleton.mp hy] at heq
    subst heq
    rcases List.mem_append.mp hx with hxq | hxr
    · have hhead : q.support = x :: q.support.tail := by cases q <;> rfl
      have hnd := hq_path.support_nodup
      rw [hhead, List.nodup_cons] at hnd
      exact hnd.1 hxq
    · exact hb_not_r (List.mem_of_mem_tail hxr)
  have hne_nil : w ≠ .nil := by
    intro hnil
    have hlen_w : w.length = q.length + r.length + 1 := by
      simp [w, SimpleGraph.Walk.length_append, add_assoc]
    rw [hnil] at hlen_w
    simp at hlen_w
  have htrail : w.IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def]
    have hedges_w : w.edges = q.edges ++ (r.edges ++ [s(a, b)]) := by
      simp [w, SimpleGraph.Walk.edges_append]
    rw [hedges_w, List.nodup_append]
    refine ⟨hq_path.isTrail.edges_nodup, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hr_path.isTrail.edges_nodup, List.nodup_singleton _, fun e he _ hsing heq => ?_⟩
      rw [List.mem_singleton.mp hsing] at heq
      subst heq
      exact hb_not_r (SimpleGraph.Walk.snd_mem_support_of_mem_edges r he)
    · intro e₁ he₁ e₂ he₂ heq
      subst heq
      rcases List.mem_append.mp he₂ with he₂r | he₂ab
      · induction e₁ using Sym2.ind with
        | _ u v =>
          have huq := SimpleGraph.Walk.fst_mem_support_of_mem_edges q he₁
          have hvq := SimpleGraph.Walk.snd_mem_support_of_mem_edges q he₁
          have hur := SimpleGraph.Walk.fst_mem_support_of_mem_edges r he₂r
          have hvr := SimpleGraph.Walk.snd_mem_support_of_mem_edges r he₂r
          have huz := hdisj u huq hur
          have hvz := hdisj v hvq hvr
          have hadj := SimpleGraph.Walk.adj_of_mem_edges q he₁
          rw [huz, hvz] at hadj
          exact G.loopless.irrefl z hadj
      · rw [List.mem_singleton.mp he₂ab] at he₁
        have haq := SimpleGraph.Walk.fst_mem_support_of_mem_edges q he₁
        have har : a ∈ r.support := SimpleGraph.Walk.end_mem_support r
        have haz : a = z := hdisj a haq har
        subst haz
        have hr0 : r.length = 0 := by
          cases r with
          | nil => rfl
          | cons _ r' =>
            exfalso
            have hnd := hr_path.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (SimpleGraph.Walk.end_mem_support r')
        have hqlen : 2 ≤ q.length := by omega
        cases q with
        | nil => simp at hqlen
        | cons hbv q' =>
          rcases List.mem_cons.mp he₁ with hfirst | hrest
          · rcases Sym2.eq_iff.mp hfirst with ⟨hba, _⟩ | ⟨hav, _⟩
            · exact G.loopless.irrefl a (hba ▸ hab)
            · have hav' : a = _ := hav
              subst hav'
              have hnd := hq_path.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              have hq'0 : q'.length = 0 := by
                cases q' with
                | nil => rfl
                | cons _ q'' =>
                  exfalso
                  have hnd' := hnd.2
                  rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd'
                  exact hnd'.1 (SimpleGraph.Walk.end_mem_support q'')
              simp at hqlen; omega
          · have hb_in_q' := SimpleGraph.Walk.snd_mem_support_of_mem_edges q' hrest
            have hnd := hq_path.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 hb_in_q'
  exact ⟨⟨htrail, hne_nil⟩, hnodup_tail⟩

/-- Every DKL cactus on `≥ 2` vertices has exact minimum cut `minCut R = 2`. -/
theorem IsDKLCactus.minCut_eq_two {K : Type*} [Fintype K] [DecidableEq K]
    {R : K → K → ℕ} (hR : IsDKLCactus R) (hK : 2 ≤ Fintype.card K) :
    minCut R = 2 := by
  classical
  have hge : 2 ≤ minCut R := (le_minCut_iff hK R 2).mpr fun T hT => hR.cutWeight_ge_two hT
  have hle : minCut R ≤ 2 := by
    let G := underlyingGraph R hR.isMultigraph
    by_cases h2 : ∃ u v : K, R u v = 2
    · obtain ⟨u, v, huv2⟩ := h2
      have hbr : G.IsBridge s(u, v) := hR.weight_two_isBridge u v huv2
      have hnotreach : ¬(G.deleteEdges {s(u, v)}).Reachable u v :=
        SimpleGraph.isBridge_iff.mp hbr
      let T : Finset K := Finset.univ.filter fun y => (G.deleteEdges {s(u, v)}).Reachable u y
      have huT : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
      have hvT : v ∉ T := fun hm => hnotreach (Finset.mem_filter.mp hm).2
      have hTnt : IsNonTrivialCut T := ⟨⟨u, huT⟩, fun huniv => hvT (huniv ▸ Finset.mem_univ v)⟩
      have hcut_le : cutWeight R T ≤ 2 := by
        rw [cutWeight, ← Finset.sum_product']
        have hsub : ∀ p ∈ T ×ˢ (Finset.univ \ T), p ≠ (u, v) → R p.1 p.2 = 0 := by
          intro p hp hne
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          have hp2' : p.2 ∉ T := (Finset.mem_sdiff.mp hp2).2
          by_contra hnz
          have hadj : G.Adj p.1 p.2 := (underlyingGraph_adj_iff hR.isMultigraph p.1 p.2).mpr
            (Nat.pos_of_ne_zero hnz)
          have hne_edge : s(p.1, p.2) ≠ s(u, v) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hne (Prod.ext h1 h2)
            · exact hvT (h1 ▸ hp1)
          have hstep : (G.deleteEdges {s(u, v)}).Adj p.1 p.2 :=
            SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne_edge⟩
          exact hp2' (Finset.mem_filter.mpr ⟨Finset.mem_univ p.2,
            (Finset.mem_filter.mp hp1).2.trans hstep.reachable⟩)
        have hmem_uv : (u, v) ∈ T ×ˢ (Finset.univ \ T) :=
          Finset.mem_product.mpr ⟨huT, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvT⟩⟩
        rw [Finset.sum_eq_single (u, v) (fun p hp hne => hsub p hp hne)
          (fun h => absurd hmem_uv h)]
        dsimp only
        omega
      exact (minCut_le_cutWeight R hTnt).trans hcut_le
    · push Not at h2
      obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card K)
      obtain ⟨p0⟩ := hR.connected x y
      obtain ⟨u0, _, v0, _, hadj0⟩ := walk_exists_crossing {x} p0 (Finset.mem_singleton_self x)
        (by simp [Ne.symm hxy])
      have hpos0 : 0 < R u0 v0 := (underlyingGraph_adj_iff hR.isMultigraph u0 v0).mp hadj0
      have h1_0 : R u0 v0 = 1 := by have := hR.le_two u0 v0; have := h2 u0 v0; omega
      obtain ⟨_, ⟨w0, cyc0, hcyc0, _, _⟩, _⟩ := hR.weight_one_unique_cycle u0 v0 h1_0
      have hlen3 : 3 ≤ cyc0.length := hcyc0.three_le_length
      cases cyc0 with
      | nil => simp at hlen3
      | @cons _ b0 _ h1 p1 =>
        cases p1 with
        | nil => simp at hlen3
        | @cons _ c0 _ h2_adj p_tail =>
          let cyc := SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2_adj p_tail)
          have hcyc : cyc.IsCycle := hcyc0
          have htail_nd : cyc.support.tail.Nodup := hcyc.support_nodup
          have hsup_tail : cyc.support.tail = b0 :: p_tail.support := by
            simp [cyc, SimpleGraph.Walk.support_cons]
          rw [hsup_tail, List.nodup_cons] at htail_nd
          have hb0_not_ptail : b0 ∉ p_tail.support := htail_nd.1
          have hptail_path : p_tail.IsPath := SimpleGraph.Walk.IsPath.mk' htail_nd.2
          have hw0_in_ptail : w0 ∈ p_tail.support := SimpleGraph.Walk.end_mem_support p_tail
          let e₁ : Sym2 K := s(w0, b0)
          let e₂ : Sym2 K := s(b0, c0)
          let G' := G.deleteEdges {e₁, e₂}
          have hnotreach : ¬G'.Reachable b0 w0 := by
            intro ⟨q0⟩
            let qpath := q0.toPath
            have hex : ∃ z ∈ qpath.1.support, z ∈ p_tail.support :=
              ⟨w0, SimpleGraph.Walk.end_mem_support qpath.1, hw0_in_ptail⟩
            obtain ⟨z, q_pre, hz_ptail, hnone, _, _, hq_isPath⟩ :=
              walkPrefixTo (fun z => z ∈ p_tail.support) qpath.1 hex
            have hq_path : q_pre.IsPath := hq_isPath qpath.2
            let q_G := q_pre.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
            have hq_G_path : q_G.IsPath := hq_path.map (fun _ _ h => h)
            have hq_G_sup : q_G.support = q_pre.support := by
              simp [q_G, SimpleGraph.Walk.support_map]
            let r := p_tail.dropUntil z hz_ptail
            have hr_path : r.IsPath := hptail_path.dropUntil hz_ptail
            have hr_sup_sub : ∀ w ∈ r.support, w ∈ p_tail.support :=
              fun w hw => SimpleGraph.Walk.support_dropUntil_subset_support p_tail hz_ptail hw
            have hdisj : ∀ w ∈ q_G.support, w ∈ r.support → w = z := by
              intro w hwq hwr
              by_contra hne
              exact hnone w (hq_G_sup ▸ hwq) hne (hr_sup_sub w hwr)
            have hb0_not_r : b0 ∉ r.support := fun hm => hb0_not_ptail (hr_sup_sub b0 hm)
            have hq_ge1 : 1 ≤ q_pre.length := by
              cases q_pre with
              | nil => exact absurd hz_ptail hb0_not_ptail
              | cons _ _ => simp
            have hlen_sum : 3 ≤ q_G.length + r.length + 1 := by
              rw [SimpleGraph.Walk.length_map]
              by_cases hzw : z = w0
              · subst hzw
                have hq_ge2 : 2 ≤ q_pre.length := by
                  cases q_pre with
                  | nil => simp at hq_ge1
                  | cons hadj_del q'' =>
                    cases q'' with
                    | nil =>
                      exfalso
                      rw [SimpleGraph.deleteEdges_adj] at hadj_del
                      exact hadj_del.2 (by simp [e₁, Sym2.eq_swap])
                    | cons _ _ => simp
                omega
              · have hr_ge1 : 1 ≤ r.length := by
                  cases hr : r with
                  | nil => exact absurd rfl hzw
                  | cons _ _ => simp
                omega
            have hnew_cyc : (q_G.append (r.append (.cons h1 .nil))).IsCycle :=
              isCycle_of_paths_closing q_G r h1 hq_G_path hr_path hdisj hb0_not_r hlen_sum
            have he₁_in_new : e₁ ∈ (q_G.append (r.append (.cons h1 .nil))).edges := by
              simp [SimpleGraph.Walk.edges_append, e₁]
            have hR_w0b0 : R w0 b0 = 1 := by
              have hpos := (underlyingGraph_adj_iff hR.isMultigraph w0 b0).mp h1
              have hle2 := hR.le_two w0 b0
              have hne2 := h2 w0 b0
              omega
            obtain ⟨E1, _, huniq1⟩ := hR.weight_one_unique_cycle w0 b0 hR_w0b0
            have hE_old : {e | e ∈ cyc.edges} = E1 :=
              huniq1 _ ⟨w0, cyc, hcyc, by simp [cyc], rfl⟩
            have hE_new : {e | e ∈ (q_G.append (r.append (.cons h1 .nil))).edges} = E1 :=
              huniq1 _ ⟨b0, _, hnew_cyc, he₁_in_new, rfl⟩
            cases q_pre with
            | nil => simp at hq_ge1
            | @cons _ d0 _ hadj_del q'' =>
              have he0_in_new : s(b0, d0) ∈
                  (q_G.append (r.append (.cons h1 .nil))).edges := by
                simp [q_G, SimpleGraph.Walk.edges_append]
              have he0_in_cyc : s(b0, d0) ∈ cyc.edges := by
                have hmemE : s(b0, d0) ∈ E1 := hE_new ▸ he0_in_new
                rw [← hE_old] at hmemE
                exact hmemE
              rw [SimpleGraph.deleteEdges_adj] at hadj_del
              simp only [cyc, SimpleGraph.Walk.edges_cons, List.mem_cons] at he0_in_cyc
              rcases he0_in_cyc with h_e1 | h_e2 | h_ptail
              · exact hadj_del.2 (by simp [e₁, h_e1])
              · exact hadj_del.2 (by simp [e₂, h_e2])
              · exact hb0_not_ptail
                  (SimpleGraph.Walk.fst_mem_support_of_mem_edges p_tail h_ptail)
          let T : Finset K := Finset.univ.filter fun y => G'.Reachable b0 y
          have hb0T : b0 ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b0, SimpleGraph.Reachable.refl b0⟩
          have hw0T : w0 ∉ T := fun hm => hnotreach (Finset.mem_filter.mp hm).2
          have hTnt : IsNonTrivialCut T :=
            ⟨⟨b0, hb0T⟩, fun huniv => hw0T (huniv ▸ Finset.mem_univ w0)⟩
          have hcut_le : cutWeight R T ≤ 2 := by
            rw [cutWeight, ← Finset.sum_product']
            have hzero : ∀ p ∈ T ×ˢ (Finset.univ \ T),
                p ≠ (b0, w0) → p ≠ (b0, c0) → R p.1 p.2 = 0 := by
              intro p hp hne1 hne2
              obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
              have hp2' : p.2 ∉ T := (Finset.mem_sdiff.mp hp2).2
              by_contra hnz
              have hadj : G.Adj p.1 p.2 := (underlyingGraph_adj_iff hR.isMultigraph p.1 p.2).mpr
                (Nat.pos_of_ne_zero hnz)
              have hnot_in : s(p.1, p.2) ∉ ({e₁, e₂} : Set (Sym2 K)) := by
                rintro (h1' | h2')
                · rcases Sym2.eq_iff.mp h1' with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
                  · exact hw0T (h1a ▸ hp1)
                  · exact hne1 (Prod.ext h1a h1b)
                · rcases Sym2.eq_iff.mp h2' with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
                  · exact hne2 (Prod.ext h2a h2b)
                  · exact hp2' (h2b ▸ hb0T)
              have hstep : G'.Adj p.1 p.2 := SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnot_in⟩
              exact hp2' (Finset.mem_filter.mpr ⟨Finset.mem_univ p.2,
                (Finset.mem_filter.mp hp1).2.trans hstep.reachable⟩)
            have hle_sum :
                ∑ p ∈ T ×ˢ (Finset.univ \ T), R p.1 p.2 ≤
                  ∑ p ∈ ({(b0, w0), (b0, c0)} : Finset (K × K)), R p.1 p.2 := by
              refine Finset.sum_le_sum_of_ne_zero fun p hp hnz => ?_
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_contra hneither
              push Not at hneither
              exact hnz (hzero p hp hneither.1 hneither.2)
            have hpair_le :
                ∑ p ∈ ({(b0, w0), (b0, c0)} : Finset (K × K)), R p.1 p.2 ≤ 2 := by
              have hR1 : R b0 w0 ≤ 1 := by
                have := hR.le_two b0 w0; have := h2 b0 w0; omega
              have hR2 : R b0 c0 ≤ 1 := by
                have := hR.le_two b0 c0; have := h2 b0 c0; omega
              by_cases hwc : (b0, w0) = (b0, c0)
              · rw [hwc]; simp; omega
              · rw [Finset.sum_pair hwc]; dsimp only; omega
            exact hle_sum.trans hpair_le
          exact (minCut_le_cutWeight R hTnt).trans hcut_le
  omega

/-- For an edgeless cactus (`R = 0`, `|K| ≥ 2`), `minCut R = 0` and every proper cut is a
minimum cut. -/
theorem isMinCut_zero_iff {K : Type*} [Fintype K] [DecidableEq K]
    (hK : 2 ≤ Fintype.card K) (T : Finset K) :
    IsMinCut (0 : K → K → ℕ) T ↔ IsNonTrivialCut T := by
  have hcw : ∀ S : Finset K, cutWeight (0 : K → K → ℕ) S = 0 := fun S => by
    simp [cutWeight]
  have hmc : minCut (0 : K → K → ℕ) = 0 := by
    obtain ⟨S₀, hS₀⟩ := exists_isNonTrivialCut hK
    have hle := minCut_le_cutWeight (0 : K → K → ℕ) hS₀
    rw [hcw] at hle
    omega
  rw [isMinCut_iff, hcw, hmc]
  simp

/-- Base single-node trivial DKL cactus (`K = Unit`, zero weight matrix). -/
theorem isDKLCactus_unit : IsDKLCactus (fun _ _ : Unit => (0 : ℕ)) := by
  refine ⟨⟨fun _ _ => rfl, fun _ => rfl⟩, fun _ _ => Nat.zero_le _, ?_, ?_, ?_⟩
  · refine SimpleGraph.Connected.mk fun a b => ?_
    cases a; cases b; exact SimpleGraph.Reachable.refl ()
  · intro _ _ h; omega
  · intro _ _ h; omega

end CactusDefs

/-! ### Simultaneous weight-`2` leaf attachment (`main.tex:585`) -/

section AttachLeaves

/-- Attach a finite family `L` of new leaf nodes to a multigraph `R : K → K → ℕ`, connecting each
leaf `ℓ : L` to `attach ℓ : K` by a weight-`2` bridge (2-cycle of two parallel unit edges). -/
def attachLeaves {K L : Type*} [DecidableEq K] (R : K → K → ℕ) (attach : L → K) :
    (K ⊕ L) → (K ⊕ L) → ℕ
  | .inl x, .inl y => R x y
  | .inr ℓ, .inl x => if x = attach ℓ then 2 else 0
  | .inl x, .inr ℓ => if x = attach ℓ then 2 else 0
  | .inr _, .inr _ => 0

/-- `attachLeaves R attach` preserves `IsMultigraph`. -/
theorem attachLeaves_isMultigraph {K L : Type*} [DecidableEq K] {R : K → K → ℕ}
    (hR : IsMultigraph R) (attach : L → K) :
    IsMultigraph (attachLeaves R attach) := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · cases u <;> cases v <;> simp [attachLeaves, hR.1]
  · cases u <;> simp [attachLeaves, hR.2]

private def projLeaves {K L : Type*} (attach : L → K) : K ⊕ L → K
  | .inl x => x
  | .inr ℓ => attach ℓ

private theorem walk_proj_deleteEdge {K L : Type*} [DecidableEq K] {R : K → K → ℕ}
    (hR : IsMultigraph R) (attach : L → K) {u v : K} :
    ∀ {a b : K ⊕ L},
      ((underlyingGraph (attachLeaves R attach) (attachLeaves_isMultigraph hR attach)).deleteEdges
        {s(Sum.inl u, Sum.inl v)}).Walk a b →
      ((underlyingGraph R hR).deleteEdges {s(u, v)}).Reachable
        (projLeaves attach a) (projLeaves attach b)
  | _, _, .nil => SimpleGraph.Reachable.refl _
  | a, _, .cons (v := c) hstep p => by
    have ih := walk_proj_deleteEdge hR attach p
    rw [SimpleGraph.deleteEdges_adj] at hstep
    have hpos : 0 < attachLeaves R attach a c :=
      (underlyingGraph_adj_iff (attachLeaves_isMultigraph hR attach) a c).mp hstep.1
    cases a with
    | inl x =>
      cases c with
      | inl y =>
        have hxy_pos : 0 < R x y := by simpa [attachLeaves] using hpos
        have hne : s(x, y) ≠ s(u, v) := by
          intro heq
          apply hstep.2
          simp only [Set.mem_singleton_iff]
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        have hadj : ((underlyingGraph R hR).deleteEdges {s(u, v)}).Adj x y :=
          SimpleGraph.deleteEdges_adj.mpr
            ⟨(underlyingGraph_adj_iff hR x y).mpr hxy_pos, hne⟩
        exact hadj.reachable.trans ih
      | inr ℓ =>
        have hx : x = attach ℓ := by
          simp only [attachLeaves] at hpos
          split_ifs at hpos with h
          · exact h
          · omega
        simpa [projLeaves, hx] using ih
    | inr ℓ =>
      cases c with
      | inl y =>
        have hy : y = attach ℓ := by
          simp only [attachLeaves] at hpos
          split_ifs at hpos with h
          · exact h
          · omega
        simpa [projLeaves, hy] using ih
      | inr _ =>
        simp [attachLeaves] at hpos

private theorem cycle_avoids_leaves {K L : Type*} [DecidableEq K] {R : K → K → ℕ}
    (hR : IsMultigraph R) (attach : L → K) {w : K ⊕ L}
    (p : (underlyingGraph (attachLeaves R attach) (attachLeaves_isMultigraph hR attach)).Walk w w)
    (hp : p.IsCycle) (ℓ : L) : Sum.inr ℓ ∉ p.support := by
  classical
  intro hmem
  let p' := p.rotate (Sum.inr ℓ) hmem
  have hp' : p'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hmem).mpr hp
  have hlen3 : 3 ≤ p'.length := hp'.three_le_length
  cases hp'_eq : p' with
  | nil => rw [hp'_eq] at hlen3; simp at hlen3
  | @cons _ y₁ _ h1 q =>
    rw [hp'_eq] at hlen3 hp'
    have hy₁ : y₁ = Sum.inl (attach ℓ) := by
      have hpos : 0 < attachLeaves R attach (Sum.inr ℓ) y₁ :=
        (underlyingGraph_adj_iff (attachLeaves_isMultigraph hR attach) _ _).mp h1
      cases y₁ with
      | inl x =>
        simp only [attachLeaves] at hpos
        split_ifs at hpos with h
        · exact congrArg Sum.inl h
        · omega
      | inr _ => simp [attachLeaves] at hpos
    cases q with
    | nil => simp at hlen3
    | cons h2 q' =>
      have hgen : ∀ {u v : K ⊕ L}
          (r : (underlyingGraph (attachLeaves R attach)
            (attachLeaves_isMultigraph hR attach)).Walk u v),
          1 ≤ r.length →
          ∃ z, z ∈ r.support ∧
            (underlyingGraph (attachLeaves R attach) (attachLeaves_isMultigraph hR attach)).Adj
              z v ∧ s(z, v) ∈ r.edges := by
        intro u v r hr
        induction r with
        | nil => simp at hr
        | cons ha t ih =>
          cases t with
          | nil => exact ⟨_, SimpleGraph.Walk.start_mem_support _, ha, List.mem_cons_self⟩
          | cons hb t' =>
            obtain ⟨z, hz, hadj, hedge⟩ := ih (by simp)
            exact ⟨z, List.mem_cons_of_mem _ hz, hadj, List.mem_cons_of_mem _ hedge⟩
      obtain ⟨z, _, hz_adj, hz_edge⟩ := hgen (.cons h2 q') (by simp)
      have hz_eq : z = Sum.inl (attach ℓ) := by
        have hpos : 0 < attachLeaves R attach z (Sum.inr ℓ) :=
          (underlyingGraph_adj_iff (attachLeaves_isMultigraph hR attach) _ _).mp hz_adj
        cases z with
        | inl x =>
          simp only [attachLeaves] at hpos
          split_ifs at hpos with h
          · exact congrArg Sum.inl h
          · omega
        | inr _ => simp [attachLeaves] at hpos
      have hnd := hp'.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      have hsame : s(Sum.inr ℓ, y₁) = s(z, Sum.inr ℓ) := by
        rw [hy₁, hz_eq, Sym2.eq_swap]
      exact hnd.1 (hsame ▸ hz_edge)

private theorem exists_liftWalkToBase {K L : Type*} [DecidableEq K] {R : K → K → ℕ}
    (hR : IsMultigraph R) (attach : L → K) {u v : K ⊕ L}
    (p : (underlyingGraph (attachLeaves R attach) (attachLeaves_isMultigraph hR attach)).Walk u v) :
    ∀ {a b : K}, u = Sum.inl a → v = Sum.inl b →
      (∀ ℓ : L, Sum.inr ℓ ∉ p.support) →
      ∃ q : (underlyingGraph R hR).Walk a b,
        p.edges = q.edges.map (Sym2.map Sum.inl) ∧
        p.support = q.support.map Sum.inl := by
  induction p with
  | nil =>
    intro a b ha hb _
    subst ha
    cases Sum.inl.inj hb
    exact ⟨.nil, rfl, rfl⟩
  | @cons u' c v' hstep p ih =>
    intro a b ha hb havoid
    subst ha
    cases c with
    | inr ℓ =>
      exfalso
      exact havoid ℓ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p))
    | inl x =>
      have havoid' : ∀ ℓ, Sum.inr ℓ ∉ p.support :=
        fun ℓ hm => havoid ℓ (List.mem_cons_of_mem _ hm)
      obtain ⟨q, hedg, hsup⟩ := ih rfl hb havoid'
      have hadj : (underlyingGraph R hR).Adj a x := by
        have hpos := (underlyingGraph_adj_iff (attachLeaves_isMultigraph hR attach) _ _).mp hstep
        exact (underlyingGraph_adj_iff hR a x).mpr (by simpa [attachLeaves] using hpos)
      refine ⟨.cons hadj q, ?_, ?_⟩
      · simp [SimpleGraph.Walk.edges_cons, hedg]
      · simp [SimpleGraph.Walk.support_cons, hsup]

/-- Attaching any family of weight-`2` leaves preserves `IsDKLCactus`. -/
theorem attachLeaves_isDKLCactus {K L : Type*} [DecidableEq K] {R : K → K → ℕ}
    (hR : IsDKLCactus R) (attach : L → K) :
    IsDKLCactus (attachLeaves R attach) := by
  have hm := attachLeaves_isMultigraph hR.isMultigraph attach
  let G := underlyingGraph R hR.isMultigraph
  let G' := underlyingGraph (attachLeaves R attach) hm
  let hG_to_G' : G.Hom G' := ⟨Sum.inl, fun {u v} h => by
    have hpos := (underlyingGraph_adj_iff hR.isMultigraph u v).mp h
    exact (underlyingGraph_adj_iff hm (Sum.inl u) (Sum.inl v)).mpr
      (by simpa [attachLeaves] using hpos)⟩
  have hleaf_adj : ∀ ℓ : L, G'.Adj (Sum.inr ℓ) (Sum.inl (attach ℓ)) := fun ℓ =>
    (underlyingGraph_adj_iff hm _ _).mpr (by simp [attachLeaves])
  have hconn : G'.Connected := by
    have : Nonempty K := hR.connected.nonempty
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hto_base : ∀ z : K ⊕ L, G'.Reachable z (Sum.inl (projLeaves attach z)) := by
      intro z
      cases z with
      | inl x => exact SimpleGraph.Reachable.refl _
      | inr ℓ => exact (hleaf_adj ℓ).reachable
    obtain ⟨p⟩ := hR.connected (projLeaves attach a) (projLeaves attach b)
    exact (hto_base a).trans ((p.map hG_to_G').reachable.trans (hto_base b).symm)
  have hleaf_bridge : ∀ ℓ : L, G'.IsBridge s(Sum.inr ℓ, Sum.inl (attach ℓ)) := by
    intro ℓ
    rw [SimpleGraph.isBridge_iff]
    intro ⟨p⟩
    cases p with
    | @cons _ c _ hstep _ =>
      rw [SimpleGraph.deleteEdges_adj] at hstep
      cases c with
      | inl x =>
        have hpos := (underlyingGraph_adj_iff hm _ _).mp hstep.1
        simp only [attachLeaves] at hpos
        split_ifs at hpos with hx
        · subst hx; exact hstep.2 (by simp)
        · omega
      | inr _ =>
        have hpos := (underlyingGraph_adj_iff hm _ _).mp hstep.1
        simp [attachLeaves] at hpos
  refine ⟨hm, ?_, hconn, ?_, ?_⟩
  · intro u v
    cases u <;> cases v
    · exact hR.le_two _ _
    · simp only [attachLeaves]; split_ifs <;> omega
    · simp only [attachLeaves]; split_ifs <;> omega
    · simp [attachLeaves]
  · intro a b hab2
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        have hxy2 : R x y = 2 := by simpa [attachLeaves] using hab2
        have hbr := hR.weight_two_isBridge x y hxy2
        rw [SimpleGraph.isBridge_iff] at hbr ⊢
        intro ⟨p⟩
        exact hbr (walk_proj_deleteEdge hR.isMultigraph attach p)
      | inr ℓ =>
        have hx : x = attach ℓ := by
          by_cases h : x = attach ℓ
          · exact h
          · simp [attachLeaves, h] at hab2
        subst hx
        rw [Sym2.eq_swap]
        exact hleaf_bridge ℓ
    | inr ℓ =>
      cases b with
      | inl y =>
        have hy : y = attach ℓ := by
          by_cases h : y = attach ℓ
          · exact h
          · simp [attachLeaves, h] at hab2
        subst hy
        exact hleaf_bridge ℓ
      | inr _ => simp [attachLeaves] at hab2
  · intro a b hab1
    cases a with
    | inr ℓ =>
      cases b with
      | inl _ => simp only [attachLeaves] at hab1; split_ifs at hab1; omega
      | inr _ => simp [attachLeaves] at hab1
    | inl x =>
      cases b with
      | inr _ => simp only [attachLeaves] at hab1; split_ifs at hab1; omega
      | inl y =>
        have hxy1 : R x y = 1 := by simpa [attachLeaves] using hab1
        obtain ⟨E₀, ⟨w₀, p₀, hp₀, hmem₀, hE₀⟩, huniq⟩ := hR.weight_one_unique_cycle x y hxy1
        refine ⟨(Sym2.map Sum.inl) '' E₀, ⟨Sum.inl w₀, p₀.map hG_to_G', ?_, ?_, ?_⟩, ?_⟩
        · have hinj : Function.Injective hG_to_G' := Sum.inl_injective
          exact hp₀.map hinj
        · rw [SimpleGraph.Walk.edges_map]
          exact List.mem_map_of_mem hmem₀
        · ext e
          simp only [Set.mem_image, hE₀, Set.mem_ofPred_eq, SimpleGraph.Walk.edges_map,
            List.mem_map]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
        · rintro E' ⟨w', p', hp', hmem', rfl⟩
          have havoid : ∀ ℓ, Sum.inr ℓ ∉ p'.support :=
            cycle_avoids_leaves hR.isMultigraph attach p' hp'
          cases w' with
          | inr ℓ => exact absurd (SimpleGraph.Walk.start_mem_support p') (havoid ℓ)
          | inl w0 =>
            obtain ⟨q, hedg, hsup⟩ :=
              exists_liftWalkToBase hR.isMultigraph attach p' rfl rfl havoid
            have hq_cyc : q.IsCycle := by
              have hq_trail : q.IsTrail := by
                rw [SimpleGraph.Walk.isTrail_def]
                have hnd := hp'.edges_nodup
                rw [hedg] at hnd
                exact List.Nodup.of_map _ hnd
              have hq_ne : q ≠ .nil := by
                intro hnil
                have h1 : p'.edges = [] := by rw [hedg, hnil]; rfl
                rw [h1] at hmem'
                cases hmem'
              have hq_sup_nd : q.support.tail.Nodup := by
                have hnd := hp'.support_nodup
                have ht : p'.support.tail = q.support.tail.map Sum.inl := by
                  rw [hsup, List.map_tail]
                rw [ht] at hnd
                exact List.Nodup.of_map _ hnd
              exact ⟨⟨hq_trail, hq_ne⟩, hq_sup_nd⟩
            have hxy_in_q : s(x, y) ∈ q.edges := by
              rw [hedg, List.mem_map] at hmem'
              obtain ⟨e, he, hmap⟩ := hmem'
              have hinj : Function.Injective (Sym2.map (Sum.inl : K → K ⊕ L)) :=
                Sym2.map.injective Sum.inl_injective
              have hss : Sym2.map (Sum.inl : K → K ⊕ L) s(x, y) = s(Sum.inl x, Sum.inl y) := rfl
              exact (hinj (hmap.trans hss.symm)) ▸ he
            have hEq : {e | e ∈ q.edges} = E₀ := huniq _ ⟨w0, q, hq_cyc, hxy_in_q, rfl⟩
            ext e
            simp only [Set.mem_ofPred_eq, hedg, List.mem_map, Set.mem_image, ← hEq]

/-- Exact cut-weight decomposition of `attachLeaves R attach`:
`cutWeight (attachLeaves R attach) T' = cutWeight R T + 2 * (mismatch T').card`. -/
theorem cutWeight_attachLeaves {K L : Type*} [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] {R : K → K → ℕ} (_hR : IsMultigraph R) (attach : L → K)
    (T' : Finset (K ⊕ L)) :
    let T : Finset K := Finset.univ.filter fun x => Sum.inl x ∈ T'
    let mismatch : Finset L := Finset.univ.filter fun ℓ =>
      (Sum.inr ℓ ∈ T' ∧ Sum.inl (attach ℓ) ∉ T') ∨ (Sum.inr ℓ ∉ T' ∧ Sum.inl (attach ℓ) ∈ T')
    cutWeight (attachLeaves R attach) T' = cutWeight R T + 2 * mismatch.card := by
  intro T mismatch
  let T_L : Finset L := Finset.univ.filter fun ℓ => Sum.inr ℓ ∈ T'
  let Tc_K : Finset K := Finset.univ \ T
  let Tc_L : Finset L := Finset.univ \ T_L
  have hT'_eq : T' =
      T.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ T_L.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; cases z <;> simp [T, T_L]
  have hTc'_eq : Finset.univ \ T' =
      Tc_K.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Tc_L.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; cases z <;> simp [T, T_L, Tc_K, Tc_L]
  have hdisj1 : Disjoint (T.map ⟨Sum.inl, Sum.inl_injective⟩)
      (T_L.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
    cases h
  have hdisj2 : Disjoint (Tc_K.map ⟨Sum.inl, Sum.inl_injective⟩)
      (Tc_L.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
    cases h
  rw [cutWeight, hTc'_eq, hT'_eq, Finset.sum_union hdisj1]
  simp_rw [Finset.sum_union hdisj2, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, attachLeaves, Finset.sum_const_zero, add_zero]
  have hKK : ∑ x ∈ T, ∑ y ∈ Tc_K, R x y = cutWeight R T := rfl
  have hKL : ∑ x ∈ T, ∑ ℓ ∈ Tc_L, (if x = attach ℓ then 2 else 0) =
      2 * (Finset.univ.filter fun ℓ : L => Sum.inr ℓ ∉ T' ∧ Sum.inl (attach ℓ) ∈ T').card := by
    rw [Finset.sum_comm]
    have hinner : ∀ ℓ ∈ Tc_L,
        ∑ x ∈ T, (if x = attach ℓ then 2 else 0) =
          if Sum.inl (attach ℓ) ∈ T' then 2 else 0 := by
      intro ℓ _
      by_cases hmem : attach ℓ ∈ T
      · rw [Finset.sum_eq_single (attach ℓ) (fun x _ hne => by simp only [hne, ↓reduceIte])
          (fun h => absurd hmem h)]
        have hmem' : Sum.inl (attach ℓ) ∈ T' := (Finset.mem_filter.mp hmem).2
        simp only [↓reduceIte, hmem']
      · have hmem' : Sum.inl (attach ℓ) ∉ T' := fun hm =>
          hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        simp only [hmem', ↓reduceIte]
        exact Finset.sum_eq_zero fun x hx => by
          have hne : x ≠ attach ℓ := fun h => hmem (h ▸ hx)
          simp only [hne, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_comm]
    congr 2
    ext ℓ
    simp [Tc_L, T_L]
  have hLK : ∑ ℓ ∈ T_L, ∑ y ∈ Tc_K, (if y = attach ℓ then 2 else 0) =
      2 * (Finset.univ.filter fun ℓ : L => Sum.inr ℓ ∈ T' ∧ Sum.inl (attach ℓ) ∉ T').card := by
    have hinner : ∀ ℓ ∈ T_L,
        ∑ y ∈ Tc_K, (if y = attach ℓ then 2 else 0) =
          if Sum.inl (attach ℓ) ∉ T' then 2 else 0 := by
      intro ℓ _
      by_cases hmem : attach ℓ ∈ Tc_K
      · rw [Finset.sum_eq_single (attach ℓ) (fun y _ hne => by simp only [hne, ↓reduceIte])
          (fun h => absurd hmem h)]
        have hmem' : Sum.inl (attach ℓ) ∉ T' := fun hm =>
          (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        simp only [↓reduceIte, hmem', not_false_eq_true]
      · have hmem' : Sum.inl (attach ℓ) ∈ T' := by
          by_contra hnot
          exact hmem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
            hnot (Finset.mem_filter.mp hm).2⟩)
        simp only [hmem', not_true_eq_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun y hy => by
          have hne : y ≠ attach ℓ := fun h => hmem (h ▸ hy)
          simp only [hne, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_comm]
    congr 2
    ext ℓ
    simp [T_L]
  have hdisj_m : Disjoint
      (Finset.univ.filter fun ℓ : L => Sum.inr ℓ ∈ T' ∧ Sum.inl (attach ℓ) ∉ T')
      (Finset.univ.filter fun ℓ : L => Sum.inr ℓ ∉ T' ∧ Sum.inl (attach ℓ) ∈ T') := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hunion_m :
      (Finset.univ.filter fun ℓ : L => Sum.inr ℓ ∈ T' ∧ Sum.inl (attach ℓ) ∉ T') ∪
      (Finset.univ.filter fun ℓ : L => Sum.inr ℓ ∉ T' ∧ Sum.inl (attach ℓ) ∈ T') = mismatch := by
    ext ℓ; simp [mismatch]
  rw [Finset.sum_add_distrib, hKK, hKL, hLK, ← hunion_m, Finset.card_union_of_disjoint hdisj_m]
  ring

/-- Complete characterization of minimum cuts of `attachLeaves R attach` when `R` is a DKL cactus
and `|K ⊕ L| ≥ 2`. -/
theorem isMinCut_attachLeaves_iff {K L : Type*} [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] {R : K → K → ℕ} (hR : IsDKLCactus R) (attach : L → K)
    (hKL : 2 ≤ Fintype.card (K ⊕ L)) (T' : Finset (K ⊕ L)) :
    let T : Finset K := Finset.univ.filter fun x => Sum.inl x ∈ T'
    IsMinCut (attachLeaves R attach) T' ↔
      (∃ ℓ : L, T' = {Sum.inr ℓ} ∨ T' = Finset.univ \ {Sum.inr ℓ}) ∨
      (IsMinCut R T ∧ ∀ ℓ : L, Sum.inr ℓ ∈ T' ↔ Sum.inl (attach ℓ) ∈ T') := by
  intro T
  have hR' : IsDKLCactus (attachLeaves R attach) := attachLeaves_isDKLCactus hR attach
  have hmc' : minCut (attachLeaves R attach) = 2 := hR'.minCut_eq_two hKL
  have hcw := cutWeight_attachLeaves hR.isMultigraph attach T'
  set mismatch : Finset L := Finset.univ.filter fun ℓ =>
    (Sum.inr ℓ ∈ T' ∧ Sum.inl (attach ℓ) ∉ T') ∨ (Sum.inr ℓ ∉ T' ∧ Sum.inl (attach ℓ) ∈ T')
  constructor
  · intro hmin
    obtain ⟨_, hcw2⟩ := isMinCut_iff.mp hmin
    rw [hmc'] at hcw2
    have hsum2 : cutWeight R T + 2 * mismatch.card = 2 := hcw.symm.trans hcw2
    by_cases hTnt : IsNonTrivialCut T
    · have hTge2 : 2 ≤ cutWeight R T := hR.cutWeight_ge_two hTnt
      have hK2 : 2 ≤ Fintype.card K := by
        have hcard := (isNonTrivialCut_iff_card T).mp hTnt
        omega
      have hm0 : mismatch.card = 0 := by omega
      have hT2 : cutWeight R T = 2 := by omega
      refine Or.inr ⟨isMinCut_iff.mpr ⟨hTnt, hT2.trans (hR.minCut_eq_two hK2).symm⟩, fun ℓ => ?_⟩
      have hnot : ℓ ∉ mismatch := by
        rw [Finset.card_eq_zero.mp hm0]; exact Finset.notMem_empty ℓ
      simp only [mismatch, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and_or,
        not_not] at hnot
      tauto
    · have hT0 : T = ∅ ∨ T = Finset.univ := by
        by_contra hneither
        push Not at hneither
        exact hTnt ⟨hneither.1, hneither.2⟩
      have hcwT0 : cutWeight R T = 0 := by
        rcases hT0 with hE | hU
        · simp [cutWeight, hE]
        · simp [cutWeight, hU]
      have hm1 : mismatch.card = 1 := by omega
      obtain ⟨ℓ, hℓeq⟩ := Finset.card_eq_one.mp hm1
      refine Or.inl ⟨ℓ, ?_⟩
      rcases hT0 with hE | hU
      · refine Or.inl ?_
        ext z
        cases z with
        | inl x =>
          have hnx : Sum.inl x ∉ T' := fun hm => by
            have : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm⟩
            rw [hE] at this; exact Finset.notMem_empty x this
          simp [hnx]
        | inr ℓ' =>
          have hna : Sum.inl (attach ℓ') ∉ T' := fun hm => by
            have : attach ℓ' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
            rw [hE] at this; exact Finset.notMem_empty _ this
          have hiff : ℓ' ∈ mismatch ↔ Sum.inr ℓ' ∈ T' := by simp [mismatch, hna]
          rw [← hiff, hℓeq, Finset.mem_singleton, Finset.mem_singleton]
          exact ⟨fun h => h ▸ rfl, fun h => Sum.inr.inj h⟩
      · refine Or.inr ?_
        ext z
        cases z with
        | inl x =>
          have hxT : x ∈ T := hU.symm ▸ Finset.mem_univ x
          have hx : Sum.inl x ∈ T' := (Finset.mem_filter.mp hxT).2
          simp [hx]
        | inr ℓ' =>
          have haT : attach ℓ' ∈ T := hU.symm ▸ Finset.mem_univ (attach ℓ')
          have ha : Sum.inl (attach ℓ') ∈ T' := (Finset.mem_filter.mp haT).2
          have hiff : ℓ' ∈ mismatch ↔ Sum.inr ℓ' ∉ T' := by simp [mismatch, ha]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hm heq
            have h1 : ℓ' = ℓ := Sum.inr.inj heq
            exact (hiff.mp (hℓeq.symm ▸ Finset.mem_singleton.mpr h1)) hm
          · intro hne
            by_contra hnot
            have h1 : ℓ' ∈ mismatch := hiff.mpr hnot
            rw [hℓeq, Finset.mem_singleton] at h1
            exact hne (congrArg Sum.inr h1)
  · rintro (⟨ℓ, rfl | rfl⟩ | ⟨hTmin, hmatch⟩)
    · refine isMinCut_iff.mpr ⟨isNonTrivialCut_singleton hKL (Sum.inr ℓ), ?_⟩
      rw [hmc', cutWeight_singleton (attachLeaves_isMultigraph hR.isMultigraph attach), rowDeg]
      rw [Fintype.sum_sum_type]
      simp only [attachLeaves, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single (attach ℓ) (fun x _ hne => by simp only [hne, ↓reduceIte])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
    · have hsing : IsMinCut (attachLeaves R attach) {Sum.inr ℓ} := by
        refine isMinCut_iff.mpr ⟨isNonTrivialCut_singleton hKL (Sum.inr ℓ), ?_⟩
        rw [hmc', cutWeight_singleton (attachLeaves_isMultigraph hR.isMultigraph attach), rowDeg,
          Fintype.sum_sum_type]
        simp only [attachLeaves, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single (attach ℓ) (fun x _ hne => by simp only [hne, ↓reduceIte])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte]
      have hsing' := isMinCut_iff.mp hsing
      exact isMinCut_iff.mpr ⟨isNonTrivialCut_compl hsing'.1,
        (cutWeight_compl (attachLeaves_isMultigraph hR.isMultigraph attach) _).trans hsing'.2⟩
    · obtain ⟨hTmin_nt, hTmin_cw⟩ := isMinCut_iff.mp hTmin
      have hK2 : 2 ≤ Fintype.card K := by
        have := (isNonTrivialCut_iff_card T).mp hTmin_nt; omega
      have hT2 : cutWeight R T = 2 := hTmin_cw.trans (hR.minCut_eq_two hK2)
      have hm0 : mismatch = ∅ := by
        ext ℓ
        simp only [mismatch, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        have := hmatch ℓ; tauto
      have hnt' : IsNonTrivialCut T' := by
        obtain ⟨x, hx⟩ := hTmin_nt.1
        have hx' : Sum.inl x ∈ T' := (Finset.mem_filter.mp hx).2
        have hny : ∃ y : K, y ∉ T := by
          by_contra hall; push Not at hall
          exact hTmin_nt.2 (Finset.eq_univ_of_forall hall)
        obtain ⟨y, hy⟩ := hny
        have hy' : Sum.inl y ∉ T' := fun hm =>
          hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hm⟩)
        exact ⟨⟨Sum.inl x, hx'⟩, fun huniv => hy' (huniv ▸ Finset.mem_univ _)⟩
      refine isMinCut_iff.mpr ⟨hnt', ?_⟩
      rw [hmc', hcw, hT2, hm0]
      simp

end AttachLeaves

end Papers.arxiv_2509_05157
