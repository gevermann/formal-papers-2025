module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich, Songyu
   Liu, "Bandwidth vs BFS Width in Matrix Reordering, Graph Reconstruction, and Graph Drawing",
   arXiv:2505.10789, https://arxiv.org/abs/2505.10789. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_10789.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Fin

/-!
# Section 4: Polylogarithmic Upper Bound on BFS Width in Terms of Bandwidth

This module formalizes all results of Section 4 of `arXiv:2505.10789` (`main.tex:695-815`):

* `bfsWidth_le_two_of_bandwidth_le_one`: base case showing that every finite graph with
  $\mathbf{bw}(G) \le 1$ satisfies $\mathbf{bfsw}(G) \le 2$.
* `exists_truncated_bfs_tree`: extracts a rooted BFS spanning tree `T` on the closed ball
  `{u | G.edist r u ≤ H}` preserving all distances from `r`, preserving the `H`-th BFS layer size,
  and having $\mathbf{bw}(T) \le \mathbf{bw}(G)$.
* `bandwidth_induce_le_sub_one_of_disjoint_spine` (spine-removal bandwidth lemma,
  `main.tex:799-807`): removing the union of the left and right spines of a tree `T` reduces the
  bandwidth of every remaining induced subgraph by at least `1`.
* `ncard_activePortals_le` (`lemma:number`, `main.tex:774-793`): at most
  `2 * (5 * k + 1) * (Nat.log 2 |V| + 1)` off-spine subtrees of a bandwidth-`k` tree reach the
  widest layer `H`.
* `bfsWidth_le_polylog_nat` and `bfsWidth_le_polylog_real` (`theorem:upper`, `main.tex:811-815`):
  for every $k \ge 1$ and every $n$-vertex graph $G$ with $\mathbf{bw}(G) \le k$ (in particular
  $\mathbf{bw}(G) = k$), $\mathbf{bfsw}(G) = O(\log^{k - 1} n)$.
-/

public section

namespace Papers.arxiv_2505_10789

open SimpleGraph

section BaseCaseAndWalkLayout

variable {V : Type*}

/-- Along any walk in `G`, the linear-layout displacement of the endpoints is at most
`layoutBandwidth G π * p.length`. -/
theorem natAbs_layout_sub_le_mul_length [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (π : V ≃ Fin n) {a b : V} (p : G.Walk a b) :
    Int.natAbs (((π a).val : ℤ) - ((π b).val : ℤ)) ≤ layoutBandwidth G π * p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    have hstep : Int.natAbs (((π u).val : ℤ) - ((π v).val : ℤ)) ≤ layoutBandwidth G π :=
      natAbs_sub_le_layoutBandwidth π hadj
    rw [Walk.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- In a graph with layout bandwidth at most `1`, every simple path is strictly monotone in the
layout and moves by exactly `±1` at each step. -/
private lemma path_monotone_of_layoutBandwidth_le_one [Fintype V] {G : SimpleGraph V} {n : ℕ}
    {π : V ≃ Fin n} (hπ : layoutBandwidth G π ≤ 1) {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    ((π b).val = (π a).val + p.length ∧ ∀ z ∈ p.support, (π a).val ≤ (π z).val) ∨
      ((π b).val + p.length = (π a).val ∧ ∀ z ∈ p.support, (π z).val ≤ (π a).val) := by
  induction p with
  | nil =>
    left
    refine ⟨by simp, fun z hz ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact le_rfl
  | @cons u v w hadj q ih =>
    have hstep_le : Int.natAbs (((π u).val : ℤ) - ((π v).val : ℤ)) ≤ 1 :=
      (natAbs_sub_le_layoutBandwidth π hadj).trans hπ
    have hne : (π u).val ≠ (π v).val := fun h ↦ hadj.ne (π.injective (Fin.ext h))
    have hu_not : u ∉ q.support := (Walk.cons_isPath_iff hadj q).mp hp |>.2
    have hq_path : q.IsPath := (Walk.cons_isPath_iff hadj q).mp hp |>.1
    rcases ih hq_path with ⟨hq_eq, hq_ge⟩ | ⟨hq_eq, hq_le⟩
    · by_cases hdir : (π v).val = (π u).val + 1
      · left
        refine ⟨by rw [Walk.length_cons, hq_eq, hdir]; omega, fun z hz ↦ ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzq
        · exact le_rfl
        · have := hq_ge z hzq; omega
      · have hdir' : (π u).val = (π v).val + 1 := by omega
        cases q with
        | nil =>
          right
          refine ⟨by simp [hdir'], fun z hz ↦ ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl <;> omega
        | @cons _ x _ hvx r =>
          exfalso
          have hstep2 : Int.natAbs (((π v).val : ℤ) - ((π x).val : ℤ)) ≤ 1 :=
            (natAbs_sub_le_layoutBandwidth π hvx).trans hπ
          have hne2 : (π v).val ≠ (π x).val := fun h ↦ hvx.ne (π.injective (Fin.ext h))
          have hx_mem : x ∈ (Walk.cons hvx r).support := by
            rw [Walk.support_cons, List.mem_cons]; exact Or.inr (Walk.start_mem_support r)
          have hx_ge : (π v).val ≤ (π x).val := hq_ge x hx_mem
          have hux : (π x).val = (π u).val := by omega
          have heq : x = u := π.injective (Fin.ext hux)
          subst heq
          exact hu_not hx_mem
    · by_cases hdir : (π u).val = (π v).val + 1
      · right
        refine ⟨by rw [Walk.length_cons]; omega, fun z hz ↦ ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzq
        · exact le_rfl
        · have := hq_le z hzq; omega
      · have hdir' : (π v).val = (π u).val + 1 := by omega
        cases q with
        | nil =>
          left
          refine ⟨by simp [hdir'], fun z hz ↦ ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl <;> omega
        | @cons _ x _ hvx r =>
          exfalso
          have hstep2 : Int.natAbs (((π v).val : ℤ) - ((π x).val : ℤ)) ≤ 1 :=
            (natAbs_sub_le_layoutBandwidth π hvx).trans hπ
          have hne2 : (π v).val ≠ (π x).val := fun h ↦ hvx.ne (π.injective (Fin.ext h))
          have hx_mem : x ∈ (Walk.cons hvx r).support := by
            rw [Walk.support_cons, List.mem_cons]; exact Or.inr (Walk.start_mem_support r)
          have hx_le : (π x).val ≤ (π v).val := hq_le x hx_mem
          have hux : (π x).val = (π u).val := by omega
          have heq : x = u := π.injective (Fin.ext hux)
          subst heq
          exact hu_not hx_mem

/-- Base case (`k = 1`) of Section 4: every finite graph of bandwidth at most `1` has BFS width
at most `2`. -/
theorem bfsWidth_le_two_of_bandwidth_le_one [Fintype V] {G : SimpleGraph V}
    (hbw : bandwidth G ≤ 1) : bfsWidth G ≤ 2 := by
  classical
  obtain ⟨π, hπ⟩ := hasBandwidthLe_iff_exists_layoutBandwidth_le.mp (bandwidth_le_iff.mp hbw)
  rw [bfsWidth_le_iff]
  intro v d
  let pair : Finset ℕ := {(π v).val + d, (π v).val - d}
  have hmaps : Set.MapsTo (fun u : V ↦ (π u).val) (bfsLayer G v d) (pair : Set ℕ) := by
    intro u hu
    rw [mem_bfsLayer_iff] at hu
    obtain ⟨p, hp_len⟩ := G.exists_walk_of_edist_eq_coe hu
    let q := p.bypass
    have hq_le : q.length ≤ d := hp_len ▸ p.length_bypass_le_length
    have hq_ge : (d : ℕ∞) ≤ (q.length : ℕ∞) := hu ▸ G.edist_le q
    have hq_len : q.length = d := le_antisymm hq_le (Nat.cast_le.mp hq_ge)
    have hmono := path_monotone_of_layoutBandwidth_le_one hπ q p.bypass_isPath
    simp only [Finset.mem_coe, pair, Finset.mem_insert, Finset.mem_singleton]
    rcases hmono with ⟨heq, _⟩ | ⟨heq, _⟩
    · left; omega
    · right; omega
  have hinj : Set.InjOn (fun u : V ↦ (π u).val) (bfsLayer G v d) :=
    (Fin.val_injective.comp π.injective).injOn
  calc (bfsLayer G v d).ncard
      ≤ (pair : Set ℕ).ncard := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.toFinite _)
    _ = pair.card := Set.ncard_coe_finset pair
    _ ≤ 2 := Finset.card_le_two

end BaseCaseAndWalkLayout

section TruncatedBfsTree

variable {V : Type*}

/-- Given a finite graph `G`, root `r`, and height `H`, there exists a rooted spanning tree `T`
on `U = {u | G.edist r u ≤ H}` such that `T ≤ G.induce U`, `T` preserves all distances from `r`
(hence the size of BFS layer `H`), and `HasBandwidthLe T (bandwidth G)`. -/
theorem exists_truncated_bfs_tree [Finite V] (G : SimpleGraph V) (r : V) (H : ℕ) :
    let U : Set V := {u : V | G.edist r u ≤ (H : ℕ∞)}
    ∃ (T : SimpleGraph U) (hr : r ∈ U),
      T.IsTree ∧
      T ≤ G.induce U ∧
      (∀ u : U, T.edist ⟨r, hr⟩ u = G.edist r u.val) ∧
      (bfsLayer T ⟨r, hr⟩ H).ncard = (bfsLayer G r H).ncard ∧
      HasBandwidthLe T (bandwidth G) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro U
  have : Fintype U := Fintype.ofFinite U
  have hr : r ∈ U := by
    change G.edist r r ≤ (H : ℕ∞)
    rw [G.edist_self]
    exact bot_le
  have hneU : Nonempty U := ⟨⟨r, hr⟩⟩
  have hcard_pos : 0 < Fintype.card U := Fintype.card_pos
  set m := Fintype.card U - 1
  have hm : m + 1 = Fintype.card U := Nat.sub_add_cancel hcard_pos
  let e0 : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let key : U → ℕ := fun u ↦ G.dist r u.val * Fintype.card U + (e0 u).val
  have hkey_inj : Function.Injective key := by
    intro a b hab
    have hlt_a : (e0 a).val < Fintype.card U := (e0 a).isLt
    have hlt_b : (e0 b).val < Fintype.card U := (e0 b).isLt
    have hdiv : G.dist r a.val = G.dist r b.val := by
      have h1 := congrArg (· / Fintype.card U) hab
      dsimp only [key] at h1
      rw [Nat.mul_comm _ (Fintype.card U), Nat.mul_add_div hcard_pos, Nat.div_eq_of_lt hlt_a,
        Nat.mul_comm _ (Fintype.card U), Nat.mul_add_div hcard_pos, Nat.div_eq_of_lt hlt_b] at h1
      omega
    have heq0 : (e0 a).val = (e0 b).val := by dsimp only [key] at hab; rw [hdiv] at hab; omega
    exact e0.injective (Fin.ext heq0)
  have hkey_mono_dist : ∀ a b : U, G.dist r a.val < G.dist r b.val → key a < key b := by
    intro a b hlt
    have hlt_a : (e0 a).val < Fintype.card U := (e0 a).isLt
    have hmul : (G.dist r a.val + 1) * Fintype.card U ≤ G.dist r b.val * Fintype.card U :=
      Nat.mul_le_mul_right _ hlt
    have hexp : (G.dist r a.val + 1) * Fintype.card U =
        G.dist r a.val * Fintype.card U + Fintype.card U := by ring
    dsimp only [key]
    omega
  have hed_coe : ∀ u : U, G.edist r u.val = (G.dist r u.val : ℕ∞) := by
    intro u
    have hne_top : G.edist r u.val ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top H) u.property
    exact (ENat.natCast_toNat hne_top).symm
  have hdist_pos : ∀ u : U, u ≠ ⟨r, hr⟩ → 0 < G.dist r u.val := by
    intro u hu
    by_contra h0
    have hd0 : G.dist r u.val = 0 := by omega
    have hed0 : G.edist r u.val = 0 := by rw [hed_coe u, hd0]; rfl
    exact hu (Subtype.ext (edist_eq_zero_iff.mp hed0).symm)
  let S : Finset ℕ := Finset.univ.image key
  have hS_card : S.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, hm]
  let e1 : U ≃ S :=
    { toFun := fun u ↦ ⟨key u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
      invFun := fun y ↦
        have hy : ∃ u : U, key u = y.val := by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp y.property; exact ⟨u, hu⟩
        hy.choose
      left_inv := fun u ↦ by
        have hy : ∃ u' : U, key u' = key u := ⟨u, rfl⟩
        exact hkey_inj hy.choose_spec
      right_inv := fun y ↦ by
        have hy : ∃ u : U, key u = y.val := by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp y.property; exact ⟨u, hu⟩
        exact Subtype.ext hy.choose_spec }
  let ord : U ≃ Fin (m + 1) := e1.trans (S.orderIsoOfFin hS_card).symm.toEquiv
  have hord_lt : ∀ a b : U, key a < key b → ord a < ord b := by
    intro a b hab
    have hlt_sub : e1 a < e1 b := hab
    exact (S.orderIsoOfFin hS_card).symm.strictMono hlt_sub
  have hord_root : ord ⟨r, hr⟩ = 0 := by
    by_contra hne
    have hlt0 : (0 : Fin (m + 1)) < ord ⟨r, hr⟩ := Fin.pos_iff_ne_zero.mpr hne
    let u0 := ord.symm 0
    have hu0_ne : u0 ≠ ⟨r, hr⟩ := fun heq ↦ by
      have : (0 : Fin (m + 1)) = ord ⟨r, hr⟩ := by simpa [u0] using congrArg ord heq
      exact hne this.symm
    have hlt_key : key ⟨r, hr⟩ < key u0 :=
      hkey_mono_dist ⟨r, hr⟩ u0 (by rw [G.dist_self]; exact hdist_pos u0 hu0_ne)
    have hlt_ord : ord ⟨r, hr⟩ < ord u0 := hord_lt _ _ hlt_key
    simp only [u0, Equiv.apply_symm_apply] at hlt_ord
    exact lt_asymm hlt0 hlt_ord
  have hparent_ex : ∀ u : U, u ≠ ⟨r, hr⟩ →
      ∃ w : U, G.Adj w.val u.val ∧ G.dist r w.val + 1 = G.dist r u.val := by
    intro u hu
    have hpos := hdist_pos u hu
    obtain ⟨k, hk⟩ : ∃ k, G.dist r u.val = k + 1 := ⟨G.dist r u.val - 1, by omega⟩
    have hed : G.edist r u.val = (k : ℕ∞) + 1 := by rw [hed_coe u, hk]; norm_cast
    obtain ⟨w, hadj, hw_ed⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hed
    have hw_mem : w ∈ U := by
      change G.edist r w ≤ (H : ℕ∞)
      have h1 : G.edist r w ≤ G.edist r u.val := by rw [hw_ed, hed]; exact le_self_add
      exact h1.trans u.property
    have hw_dist : G.dist r w = k := by
      have h2 := hed_coe ⟨w, hw_mem⟩
      rw [hw_ed] at h2
      exact (Nat.cast_injective h2).symm
    exact ⟨⟨w, hw_mem⟩, hadj, by dsimp only; omega⟩
  let parU : U → U := fun u ↦
    if hu : u = ⟨r, hr⟩ then ⟨r, hr⟩ else (hparent_ex u hu).choose
  have hparU_adj : ∀ u : U, u ≠ ⟨r, hr⟩ → G.Adj (parU u).val u.val := fun u hu ↦ by
    simp only [parU, hu, ↓reduceDIte]
    exact (hparent_ex u hu).choose_spec.1
  have hparU_dist : ∀ u : U, u ≠ ⟨r, hr⟩ → G.dist r (parU u).val + 1 = G.dist r u.val :=
    fun u hu ↦ by
      simp only [parU, hu, ↓reduceDIte]
      exact (hparent_ex u hu).choose_spec.2
  let p : Fin (m + 1) → Fin (m + 1) := fun i ↦ ord (parU (ord.symm i))
  have hp_lt : ∀ i : Fin (m + 1), i ≠ 0 → p i < i := by
    intro i hi
    have hne_r : ord.symm i ≠ ⟨r, hr⟩ := fun heq ↦ by
      apply hi
      have := congrArg ord heq
      rw [Equiv.apply_symm_apply, hord_root] at this
      exact this
    have hdist_lt : G.dist r (parU (ord.symm i)).val < G.dist r (ord.symm i).val := by
      have := hparU_dist _ hne_r; omega
    have hlt := hord_lt _ _ (hkey_mono_dist _ _ hdist_lt)
    simpa [p] using hlt
  let T0 : SimpleGraph (Fin (m + 1)) := SimpleGraph.parentTree p
  let T : SimpleGraph U := T0.comap ord
  let hiso : T ≃g T0 :=
    { toEquiv := ord
      map_rel_iff' := by intro a b; rfl }
  have hT_tree : T.IsTree := by
    have hT0 := SimpleGraph.parentTree_isTree hp_lt
    exact ⟨hiso.connected_iff.mpr hT0.1,
      fun v c hc ↦ hT0.isAcyclic _ (hc.map (f := hiso.toHom) hiso.injective)⟩
  have hT_le : T ≤ G.induce U := by
    intro a b hab
    change (parentTree p).Adj (ord a) (ord b) at hab
    rw [SimpleGraph.parentTree_adj hp_lt] at hab
    rcases hab with ⟨ha0, hpa⟩ | ⟨hb0, hpb⟩
    · have ha_ne : a ≠ ⟨r, hr⟩ := fun h ↦ ha0 (h ▸ hord_root)
      have hpar_eq : parU a = b := ord.injective (by simpa [p] using hpa)
      exact (hpar_eq ▸ hparU_adj a ha_ne).symm
    · have hb_ne : b ≠ ⟨r, hr⟩ := fun h ↦ hb0 (h ▸ hord_root)
      have hpar_eq : parU b = a := ord.injective (by simpa [p] using hpb)
      exact hpar_eq ▸ hparU_adj b hb_ne
  have hT_edist : ∀ u : U, T.edist ⟨r, hr⟩ u = G.edist r u.val := by
    intro u
    apply le_antisymm
    · suffices ∀ d (u : U), G.dist r u.val = d → T.edist ⟨r, hr⟩ u ≤ (d : ℕ∞) by
        rw [hed_coe u]; exact this (G.dist r u.val) u rfl
      intro d
      induction d with
      | zero =>
        intro u hu
        have hu_eq : u = ⟨r, hr⟩ := by
          by_contra hne; have := hdist_pos u hne; omega
        subst hu_eq
        rw [T.edist_self]
        exact bot_le
      | succ d ih =>
        intro u hu
        have hu_ne : u ≠ ⟨r, hr⟩ := fun h ↦ by subst h; rw [G.dist_self] at hu; omega
        have hpar_d : G.dist r (parU u).val = d := by have := hparU_dist u hu_ne; omega
        have hadj_T : T.Adj u (parU u) := by
          change (parentTree p).Adj (ord u) (ord (parU u))
          have hord_ne : ord u ≠ 0 := fun h ↦ hu_ne (ord.injective (h.trans hord_root.symm))
          have hstep := SimpleGraph.parentTree_adj_self hp_lt hord_ne
          simpa [p] using hstep
        have htri : T.edist ⟨r, hr⟩ u ≤ T.edist ⟨r, hr⟩ (parU u) + 1 := by
          have hc1 : T.edist ⟨r, hr⟩ u = T.edist u ⟨r, hr⟩ := T.edist_comm
          have hc2 : T.edist ⟨r, hr⟩ (parU u) = T.edist (parU u) ⟨r, hr⟩ := T.edist_comm
          rw [hc1, hc2]
          exact hadj_T.edist_le_edist_add_one ⟨r, hr⟩
        have hih := ih (parU u) hpar_d
        calc T.edist ⟨r, hr⟩ u ≤ T.edist ⟨r, hr⟩ (parU u) + 1 := htri
          _ ≤ (d : ℕ∞) + 1 := add_le_add hih le_rfl
          _ = ((d + 1 : ℕ) : ℕ∞) := by norm_cast
    · let hom : T →g G :=
        { toFun := Subtype.val
          map_rel' := fun h ↦ hT_le h }
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
        (edist_ne_top_iff_reachable.mpr (hT_tree.1 ⟨r, hr⟩ u))
      obtain ⟨q, hq_len⟩ := T.exists_walk_of_edist_eq_coe hk.symm
      rw [← hk]
      have hle := G.edist_le (q.map hom)
      change G.edist (hom ⟨r, hr⟩) (hom u) ≤ (k : ℕ∞)
      exact hle.trans_eq (by rw [Walk.length_map, hq_len])
  have hlayer_card : (bfsLayer T ⟨r, hr⟩ H).ncard = (bfsLayer G r H).ncard := by
    have himg : Subtype.val '' bfsLayer T ⟨r, hr⟩ H = bfsLayer G r H := by
      ext x
      simp only [Set.mem_image, mem_bfsLayer_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rwa [← hT_edist u]
      · intro hx
        have hxU : x ∈ U := by change G.edist r x ≤ (H : ℕ∞); rw [hx]
        exact ⟨⟨x, hxU⟩, by rw [hT_edist]; exact hx, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hbw : HasBandwidthLe T (bandwidth G) :=
    bandwidth_le_iff.mp ((bandwidth_mono hT_le).trans (bandwidth_induce_le G U))
  exact ⟨T, hr, hT_tree, hT_le, hT_edist, hlayer_card, hbw⟩

end TruncatedBfsTree

section SpineDecompositionAndLemmas

variable {V : Type*}

/-- Every walk from `a` to `b` crossing threshold `m` (without landing on `m`) contains an edge
straddling `m`. -/
private lemma exists_edge_crossing_of_walk {G : SimpleGraph V} {n : ℕ} (π : V ≃ Fin n)
    {a b : V} (w : G.Walk a b) (m : ℕ)
    (ha : (π a).val < m) (hb : m < (π b).val)
    (havoid : ∀ z ∈ w.support, (π z).val ≠ m) :
    ∃ u v : V, u ∈ w.support ∧ v ∈ w.support ∧ G.Adj u v ∧ (π u).val < m ∧ m < (π v).val := by
  induction w with
  | nil => omega
  | @cons x y z hadj q ih =>
    have hy_mem : y ∈ (Walk.cons hadj q).support := by
      rw [Walk.support_cons, List.mem_cons]; exact Or.inr (Walk.start_mem_support q)
    have hy_ne : (π y).val ≠ m := havoid y hy_mem
    by_cases hym : m < (π y).val
    · exact ⟨x, y, Walk.start_mem_support (Walk.cons hadj q), hy_mem, hadj, ha, hym⟩
    · have hy_lt : (π y).val < m := by omega
      have havoid' : ∀ t ∈ q.support, (π t).val ≠ m := fun t ht ↦
        havoid t (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr ht)
      obtain ⟨u, v, hu, hv, huv, hlt, hgt⟩ := ih hy_lt hb havoid'
      exact ⟨u, v,
        by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hu,
        by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hv,
        huv, hlt, hgt⟩

/-- **Spine-removal bandwidth lemma (`main.tex:799-807`)**: In a tree `T` with linear layout `π`
of bandwidth at most `k`, let `spine` be the union of the paths from `r` to the leftmost vertex
`π.symm 0` and rightmost vertex `π.symm (n - 1)`. Then every induced subgraph `T.induce C` on a
subset `C` disjoint from `spine` has bandwidth at most `k - 1`. -/
theorem bandwidth_induce_le_sub_one_of_disjoint_spine [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {n k : ℕ} (hn : 2 ≤ n)
    (π : V ≃ Fin n) (hπ : layoutBandwidth T π ≤ k) {C : Set V}
    (hdisj : Disjoint C
      ({x : V | x ∈ (hT.pathTo r (π.symm ⟨0, by omega⟩)).support} ∪
       {x : V | x ∈ (hT.pathTo r (π.symm ⟨n - 1, by omega⟩)).support})) :
    bandwidth (T.induce C) ≤ k - 1 := by
  classical
  have : Fintype C := Fintype.ofFinite C
  let vL : V := π.symm ⟨0, by omega⟩
  let vR : V := π.symm ⟨n - 1, by omega⟩
  let spine : Set V :=
    {x : V | x ∈ (hT.pathTo r vL).support} ∪ {x : V | x ∈ (hT.pathTo r vR).support}
  let q : T.Walk vL vR := (hT.pathTo r vL).append (hT.pathTo r vR).reverse
  have hq_sub : ∀ z ∈ q.support, z ∈ spine := by
    intro z hz
    rw [Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact Or.inl h1
    · have hrev : z ∈ (hT.pathTo r vR).reverse.support := List.mem_of_mem_tail h2
      rw [Walk.support_reverse, List.mem_reverse] at hrev
      exact Or.inr hrev
  let S : Finset (Fin n) := Finset.univ.image (fun x : C ↦ π x.val)
  let e1 : C ≃ S :=
    { toFun := fun x ↦ ⟨π x.val, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
      invFun := fun y ↦
        have hy : ∃ x : C, π x.val = y.val := by
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.property; exact ⟨x, hx⟩
        hy.choose
      left_inv := fun x ↦ by
        have hy : ∃ x' : C, π x'.val = π x.val := ⟨x, rfl⟩
        exact Subtype.ext (π.injective hy.choose_spec)
      right_inv := fun y ↦ by
        have hy : ∃ x : C, π x.val = y.val := by
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.property; exact ⟨x, hx⟩
        exact Subtype.ext hy.choose_spec }
  let πC : C ≃ Fin S.card := e1.trans (S.orderIsoOfFin rfl).symm.toEquiv
  have hπC_val : ∀ x : C, (S.orderIsoOfFin rfl (πC x)).val = π x.val := fun x ↦ by
    simp [πC, e1]
  have hdir : ∀ {x y : C}, (T.induce C).Adj x y → (π x.val).val < (π y.val).val →
      (πC y).val - (πC x).val ≤ k - 1 := by
    intro x y hadj hlt
    have hadjT : T.Adj x.val y.val := hadj
    have hxy_le : (π y.val).val - (π x.val).val ≤ k := by
      have h := (natAbs_sub_le_layoutBandwidth π hadjT).trans hπ
      omega
    have hx_not : x.val ∉ spine := Set.disjoint_left.mp hdisj x.property
    have hy_not : y.val ∉ spine := Set.disjoint_left.mp hdisj y.property
    have h0_lt : (π vL).val < (π x.val).val := by
      have hvL_eq : (π vL).val = 0 := by simp [vL]
      have hne : (π x.val).val ≠ 0 := fun h0 ↦ hx_not (by
        have : x.val = vL := π.injective (Fin.ext (h0.trans hvL_eq.symm))
        rw [this]
        exact Or.inl (Walk.start_mem_support (hT.pathTo r vL)))
      omega
    have hlt_n : (π y.val).val < (π vR).val := by
      have hvR_eq : (π vR).val = n - 1 := by simp [vR]
      have hne : (π y.val).val ≠ n - 1 := fun hn1 ↦ hy_not (by
        have : y.val = vR := π.injective (Fin.ext (hn1.trans hvR_eq.symm))
        rw [this]
        exact Or.inr (Walk.start_mem_support (hT.pathTo r vR)))
      have hy_lt : (π y.val).val < n := (π y.val).isLt
      omega
    have havoid : ∀ z ∈ q.support, (π z).val ≠ (π x.val).val := fun z hz heq ↦
      hx_not (π.injective (Fin.ext heq) ▸ hq_sub z hz)
    obtain ⟨u, v, _, hv_q, huv, hu_lt, hv_gt⟩ :=
      exists_edge_crossing_of_walk π q (π x.val).val h0_lt (lt_trans hlt hlt_n) havoid
    have hv_spine : v ∈ spine := hq_sub v hv_q
    have hv_ne_y : (π v).val ≠ (π y.val).val := fun heq ↦
      hy_not (π.injective (Fin.ext heq) ▸ hv_spine)
    by_cases hv_lt_y : (π v).val < (π y.val).val
    · have hv_notS : π v ∉ S := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
        have heq : z.val = v := π.injective hz
        exact Set.disjoint_left.mp hdisj z.property (heq ▸ hv_spine)
      have hlo : (S.orderIsoOfFin rfl (πC x)).val < π v := by
        rw [hπC_val x]; exact hv_gt
      have hhi : π v < (S.orderIsoOfFin rfl (πC y)).val := by
        rw [hπC_val y]; exact hv_lt_y
      have hcomp := orderIsoOfFin_sub_add_one_le_of_notMem_between S hv_notS hlo hhi
      rw [hπC_val x, hπC_val y] at hcomp
      omega
    · have huv_le : (π v).val - (π u).val ≤ k := by
        have h := (natAbs_sub_le_layoutBandwidth π huv).trans hπ
        omega
      have hcomp := orderIsoOfFin_sub_le S (πC x) (πC y)
      rw [hπC_val x, hπC_val y] at hcomp
      have hord_lt : πC x < πC y := by
        have : (S.orderIsoOfFin rfl (πC x)).val < (S.orderIsoOfFin rfl (πC y)).val := by
          rw [hπC_val x, hπC_val y]; exact hlt
        exact (S.orderIsoOfFin rfl).strictMono.lt_iff_lt.mp this
      have hval_lt : (πC x).val < (πC y).val := hord_lt
      omega
  refine (bandwidth_le_layoutBandwidth (T.induce C) πC).trans ?_
  rw [layoutBandwidth_le_iff]
  intro x y hadj
  have hne : (π x.val).val ≠ (π y.val).val := fun h ↦
    hadj.ne (Subtype.ext (π.injective (Fin.ext h)))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep := hdir hadj hlt
    have hord_lt : (πC x).val < (πC y).val := by
      have : (S.orderIsoOfFin rfl (πC x)).val < (S.orderIsoOfFin rfl (πC y)).val := by
        rw [hπC_val x, hπC_val y]; exact hlt
      exact (S.orderIsoOfFin rfl).strictMono.lt_iff_lt.mp this
    omega
  · have hstep := hdir hadj.symm hgt
    have hord_lt : (πC y).val < (πC x).val := by
      have : (S.orderIsoOfFin rfl (πC y)).val < (S.orderIsoOfFin rfl (πC x)).val := by
        rw [hπC_val y, hπC_val x]; exact hgt
      exact (S.orderIsoOfFin rfl).strictMono.lt_iff_lt.mp this
    omega

/-- In a tree `T` rooted at `r`, if `x` lies on `hT.pathTo r v`, then `hT.pathTo r x` is a suffix
of `hT.pathTo r v`, so `(hT.pathTo r x).support ⊆ (hT.pathTo r v).support`. -/
private lemma pathTo_support_subset_of_mem {T : SimpleGraph V} (hT : T.IsTree) (r v x : V)
    (hx : x ∈ (hT.pathTo r v).support) :
    (hT.pathTo r x).support ⊆ (hT.pathTo r v).support := by
  classical
  have hdrop_path : ((hT.pathTo r v).dropUntil x hx).IsPath :=
    (hT.isPath_pathTo r v).dropUntil hx
  have heq : (hT.pathTo r v).dropUntil x hx = hT.pathTo r x := hT.eq_pathTo r hdrop_path
  rw [← heq]
  exact Walk.support_dropUntil_subset_support (hT.pathTo r v) hx

/-- In a tree `T` rooted at `r`, if `x` lies on `hT.pathTo r v`, then
`T.dist r v = T.dist v x + T.dist r x`. -/
private lemma dist_add_of_mem_pathTo {T : SimpleGraph V} (hT : T.IsTree) (r v x : V)
    (hx : x ∈ (hT.pathTo r v).support) :
    T.dist r v = T.dist v x + T.dist r x := by
  classical
  have htake_path : ((hT.pathTo r v).takeUntil x hx).IsPath :=
    (hT.isPath_pathTo r v).takeUntil hx
  have hdrop_path : ((hT.pathTo r v).dropUntil x hx).IsPath :=
    (hT.isPath_pathTo r v).dropUntil hx
  have hspec := Walk.take_spec (hT.pathTo r v) hx
  have hlen : ((hT.pathTo r v).takeUntil x hx).length +
      ((hT.pathTo r v).dropUntil x hx).length = (hT.pathTo r v).length := by
    rw [← Walk.length_append, hspec]
  have hed1 : T.edist r v = ((hT.pathTo r v).length : ℕ∞) := by
    rw [T.edist_comm]; exact edist_eq_length_of_isPath_of_isTree hT (hT.isPath_pathTo r v)
  have hed2 : T.edist v x = (((hT.pathTo r v).takeUntil x hx).length : ℕ∞) :=
    edist_eq_length_of_isPath_of_isTree hT htake_path
  have hed3 : T.edist r x = (((hT.pathTo r v).dropUntil x hx).length : ℕ∞) := by
    rw [T.edist_comm]; exact edist_eq_length_of_isPath_of_isTree hT hdrop_path
  have hd1 : T.dist r v = (hT.pathTo r v).length := by
    rw [SimpleGraph.dist, hed1, ENat.toNat_natCast]
  have hd2 : T.dist v x = ((hT.pathTo r v).takeUntil x hx).length := by
    rw [SimpleGraph.dist, hed2, ENat.toNat_natCast]
  have hd3 : T.dist r x = ((hT.pathTo r v).dropUntil x hx).length := by
    rw [SimpleGraph.dist, hed3, ENat.toNat_natCast]
  omega

/-- Any two vertices on the same root-to-leaf path `hT.pathTo r v` are comparable in ancestor
order: one lies on the `pathTo r` of the other. -/
private lemma mem_pathTo_or_mem_pathTo_of_mem_pathTo {T : SimpleGraph V} (hT : T.IsTree)
    (r v x y : V) (hx : x ∈ (hT.pathTo r v).support) (hy : y ∈ (hT.pathTo r v).support) :
    x ∈ (hT.pathTo r y).support ∨ y ∈ (hT.pathTo r x).support := by
  suffices ∀ {a b : V} (p : T.Walk a b), b = r → p.IsPath → x ∈ p.support → y ∈ p.support →
      x ∈ (hT.pathTo r y).support ∨ y ∈ (hT.pathTo r x).support from
    this (hT.pathTo r v) rfl (hT.isPath_pathTo r v) hx hy
  intro a b p hr hp hxp hyp
  induction p with
  | nil =>
    subst hr
    simp only [Walk.support_nil, List.mem_singleton] at hxp hyp
    subst hxp; subst hyp
    exact Or.inl (Walk.start_mem_support (hT.pathTo _ _))
  | @cons u w b' hadj q ih =>
    subst hr
    have hq_path : q.IsPath := (Walk.cons_isPath_iff hadj q).mp hp |>.1
    rw [Walk.support_cons, List.mem_cons] at hxp hyp
    rcases hxp with rfl | hxq
    · right
      have heq : Walk.cons hadj q = hT.pathTo b' x := hT.eq_pathTo b' hp
      rw [← heq, Walk.support_cons, List.mem_cons]
      exact hyp
    · rcases hyp with rfl | hyq
      · left
        have heq : Walk.cons hadj q = hT.pathTo b' y := hT.eq_pathTo b' hp
        rw [← heq, Walk.support_cons, List.mem_cons]
        exact Or.inr hxq
      · exact ih rfl hq_path hxq hyq

/-- For any `x ≠ r` in a tree `T`, `hT.pathTo r x` starts with the step to `hT.parent r x`. -/
private lemma pathTo_eq_cons_parent {T : SimpleGraph V} (hT : T.IsTree) (r : V) {x : V}
    (hx : x ≠ r) :
    hT.pathTo r x = Walk.cons (hT.adj_parent r hx) (hT.pathTo r (hT.parent r x)) := by
  have hnot : x ∉ (hT.pathTo r (hT.parent r x)).support := by
    intro hmem
    have hsub := dist_add_of_mem_pathTo hT r (hT.parent r x) x hmem
    have hlen_p := hT.length_pathTo_parent r hx
    have hd1 : T.dist r x = (hT.pathTo r x).length := by
      have hed : T.edist r x = ((hT.pathTo r x).length : ℕ∞) := by
        rw [T.edist_comm]; exact edist_eq_length_of_isPath_of_isTree hT (hT.isPath_pathTo r x)
      rw [SimpleGraph.dist, hed, ENat.toNat_natCast]
    have hd2 : T.dist r (hT.parent r x) = (hT.pathTo r (hT.parent r x)).length := by
      have hed : T.edist r (hT.parent r x) = ((hT.pathTo r (hT.parent r x)).length : ℕ∞) := by
        rw [T.edist_comm]
        exact edist_eq_length_of_isPath_of_isTree hT (hT.isPath_pathTo r (hT.parent r x))
      rw [SimpleGraph.dist, hed, ENat.toNat_natCast]
    omega
  exact (hT.eq_pathTo r ((hT.isPath_pathTo r (hT.parent r x)).cons hnot)).symm

/-- Distance along a single root-to-vertex path equals the absolute difference of depths. -/
private lemma dist_eq_natAbs_sub_of_mem_pathTo {T : SimpleGraph V} (hT : T.IsTree) (r v x y : V)
    (hx : x ∈ (hT.pathTo r v).support) (hy : y ∈ (hT.pathTo r v).support) :
    T.dist x y = Int.natAbs ((T.dist r x : ℤ) - (T.dist r y : ℤ)) := by
  rcases mem_pathTo_or_mem_pathTo_of_mem_pathTo hT r v x y hx hy with hxy | hyx
  · have h := dist_add_of_mem_pathTo hT r y x hxy
    have hcomm : T.dist y x = T.dist x y := T.dist_comm
    omega
  · have h := dist_add_of_mem_pathTo hT r x y hyx
    omega

/-- At most one vertex on `hT.pathTo r v` lies in any fixed BFS layer `bfsLayer T r H`. -/
private lemma ncard_pathTo_inter_bfsLayer_le_one [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) (H : ℕ) :
    ({x : V | x ∈ (hT.pathTo r v).support} ∩ bfsLayer T r H).ncard ≤ 1 := by
  rw [Set.ncard_le_one_iff]
  intro x y ⟨hx_p, hx_l⟩ ⟨hy_p, hy_l⟩
  rw [mem_bfsLayer_iff] at hx_l hy_l
  have hdx : T.dist r x = H := by rw [SimpleGraph.dist, hx_l, ENat.toNat_natCast]
  have hdy : T.dist r y = H := by rw [SimpleGraph.dist, hy_l, ENat.toNat_natCast]
  have hd0 : T.dist x y = 0 := by
    rw [dist_eq_natAbs_sub_of_mem_pathTo hT r v x y hx_p hy_p, hdx, hdy]
    simp
  have hed_ne : T.edist x y ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hT.1 x y)
  have hed0 : T.edist x y = 0 := by
    rw [← ENat.natCast_toNat hed_ne]; change (T.dist x y : ℕ∞) = 0; rw [hd0]; rfl
  exact edist_eq_zero_iff.mp hed0

/-- **Lemma `lemma:number` (`main.tex:774-793`)**: In a tree `T` of height at most `H` and layout
bandwidth at most `k`, let `spine` be the union of the left and right spines from root `r`, and
let `ActivePortal` be the set of off-spine subtree roots `c ∉ spine` (with `parent r c ∈ spine`)
whose subtree `subtree c = {u | c ∈ (pathTo r u).support}` reaches layer `H`. Then
`ActivePortal.ncard ≤ 2 * (5 * k + 1) * (Nat.log 2 (Fintype.card V) + 1)`. -/
theorem ncard_activePortals_le [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {n k H : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card V = n)
    (π : V ≃ Fin n) (hπ : layoutBandwidth T π ≤ k) (hH : ∀ u : V, T.edist r u ≤ (H : ℕ∞)) :
    let vL : V := π.symm ⟨0, by omega⟩
    let vR : V := π.symm ⟨n - 1, by omega⟩
    let spine : Set V :=
      {x : V | x ∈ (hT.pathTo r vL).support} ∪ {x : V | x ∈ (hT.pathTo r vR).support}
    let subtree (c : V) : Set V := {u : V | c ∈ (hT.pathTo r u).support}
    let ActivePortal : Set V :=
      {c : V | c ∉ spine ∧ hT.parent r c ∈ spine ∧ (subtree c ∩ bfsLayer T r H).Nonempty}
    ActivePortal.ncard ≤ 2 * (5 * k + 1) * (Nat.log 2 n + 1) := by
  classical
  intro vL vR spine subtree ActivePortal
  have hspine_closed : ∀ {x : V}, x ∈ spine → ∀ z ∈ (hT.pathTo r x).support, z ∈ spine := by
    intro x hx z hz
    rcases hx with hL | hR
    · exact Or.inl (pathTo_support_subset_of_mem hT r vL x hL hz)
    · exact Or.inr (pathTo_support_subset_of_mem hT r vR x hR hz)
  have hsub_disj_pair : Pairwise fun c₁ c₂ : ActivePortal ↦
      Disjoint (subtree c₁.val) (subtree c₂.val) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro u hu1 hu2
    rcases mem_pathTo_or_mem_pathTo_of_mem_pathTo hT r u c₁.val c₂.val hu1 hu2 with h12 | h21
    · have hne' : c₁.val ≠ c₂.val := fun h ↦ hne (Subtype.ext h)
      have hc2_ne : c₂.val ≠ r := fun hr ↦
        c₂.property.1 (hr ▸ Or.inl (Walk.end_mem_support (hT.pathTo r vL)))
      rw [pathTo_eq_cons_parent hT r hc2_ne, Walk.support_cons, List.mem_cons] at h12
      rcases h12 with heq | hmem
      · exact hne' heq
      · exact c₁.property.1 (hspine_closed c₂.property.2.1 c₁.val hmem)
    · have hne' : c₂.val ≠ c₁.val := fun h ↦ hne (Subtype.ext h.symm)
      have hc1_ne : c₁.val ≠ r := fun hr ↦
        c₁.property.1 (hr ▸ Or.inl (Walk.end_mem_support (hT.pathTo r vL)))
      rw [pathTo_eq_cons_parent hT r hc1_ne, Walk.support_cons, List.mem_cons] at h21
      rcases h21 with heq | hmem
      · exact hne' heq
      · exact c₂.property.1 (hspine_closed c₁.property.2.1 c₂.val hmem)
  have hdist_le_H : ∀ u : V, T.dist r u ≤ H := by
    intro u
    have hne : T.edist r u ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hT.1 r u)
    have h1 := hH u
    rw [← ENat.natCast_toNat hne] at h1
    exact Nat.cast_le.mp h1
  have hportal_props : ∀ c ∈ ActivePortal,
      let rc := hT.parent r c
      let hc := H - T.dist r rc
      1 ≤ hc ∧ hc ≤ n ∧ hc ≤ (subtree c).ncard ∧ ∀ w ∈ subtree c, T.dist w rc ≤ hc := by
    intro c hc_mem
    dsimp only
    have hc_ne : c ≠ r := fun hr ↦
      hc_mem.1 (hr ▸ Or.inl (Walk.end_mem_support (hT.pathTo r vL)))
    have hrc_dist : T.dist r (hT.parent r c) + 1 = T.dist r c := by
      have hlen := hT.length_pathTo_parent r hc_ne
      have hd1 : T.dist r c = (hT.pathTo r c).length := by
        have hed : T.edist r c = ((hT.pathTo r c).length : ℕ∞) := by
          rw [T.edist_comm]; exact edist_eq_length_of_isPath_of_isTree hT (hT.isPath_pathTo r c)
        rw [SimpleGraph.dist, hed, ENat.toNat_natCast]
      have hd2 : T.dist r (hT.parent r c) = (hT.pathTo r (hT.parent r c)).length := by
        have hed : T.edist r (hT.parent r c) = ((hT.pathTo r (hT.parent r c)).length : ℕ∞) := by
          rw [T.edist_comm]
          exact edist_eq_length_of_isPath_of_isTree hT (hT.isPath_pathTo r (hT.parent r c))
        rw [SimpleGraph.dist, hed, ENat.toNat_natCast]
      omega
    obtain ⟨uH, huH_sub, huH_layer⟩ := hc_mem.2.2
    rw [mem_bfsLayer_iff] at huH_layer
    have huH_dist : T.dist r uH = H := by rw [SimpleGraph.dist, huH_layer, ENat.toNat_natCast]
    have hadd_uH := dist_add_of_mem_pathTo hT r uH c huH_sub
    have htake_path : ((hT.pathTo r uH).takeUntil c huH_sub).IsPath :=
      (hT.isPath_pathTo r uH).takeUntil huH_sub
    have htake_len : ((hT.pathTo r uH).takeUntil c huH_sub).length = T.dist uH c := by
      have hed := edist_eq_length_of_isPath_of_isTree hT htake_path
      rw [SimpleGraph.dist, hed, ENat.toNat_natCast]
    have htake_sub : ∀ z ∈ ((hT.pathTo r uH).takeUntil c huH_sub).support, z ∈ subtree c := by
      intro z hz
      have hz_p : z ∈ (hT.pathTo r uH).support :=
        Walk.support_takeUntil_subset_support _ huH_sub hz
      rcases mem_pathTo_or_mem_pathTo_of_mem_pathTo hT r uH c z huH_sub hz_p with hcz | hzc
      · exact hcz
      · by_cases hzc_eq : z = c
        · subst hzc_eq; exact Walk.start_mem_support (hT.pathTo r z)
        · exfalso
          have hdz_le : T.dist r z < T.dist r c := by
            have h1 := dist_add_of_mem_pathTo hT r c z hzc
            have hne0 : T.dist c z ≠ 0 := fun h0 ↦ by
              have hne_top : T.edist c z ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hT.1 c z)
              have hed0 : T.edist c z = 0 := by
                rw [← ENat.natCast_toNat hne_top]; change (T.dist c z : ℕ∞) = 0; rw [h0]; rfl
              exact hzc_eq (edist_eq_zero_iff.mp hed0).symm
            omega
          have htake2 := Walk.take_spec ((hT.pathTo r uH).takeUntil c huH_sub) hz
          have hlen_le : (((hT.pathTo r uH).takeUntil c huH_sub).takeUntil z hz).length ≤
              ((hT.pathTo r uH).takeUntil c huH_sub).length := by
            have h := congrArg Walk.length htake2
            rw [Walk.length_append] at h
            omega
          have hduz_le : T.dist uH z ≤ T.dist uH c := by
            have h1 : T.edist uH z ≤
                ((((hT.pathTo r uH).takeUntil c huH_sub).takeUntil z hz).length : ℕ∞) :=
              T.edist_le _
            have hne_top : T.edist uH z ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hT.1 uH z)
            rw [← ENat.natCast_toNat hne_top] at h1
            have h2 : T.dist uH z ≤
                (((hT.pathTo r uH).takeUntil c huH_sub).takeUntil z hz).length := Nat.cast_le.mp h1
            omega
          have hadd_z := dist_add_of_mem_pathTo hT r uH z hz_p
          omega
    have hcard_take : ((hT.pathTo r uH).takeUntil c huH_sub).length + 1 ≤ (subtree c).ncard := by
      let L := ((hT.pathTo r uH).takeUntil c huH_sub).support
      have hnodup : L.Nodup := htake_path.support_nodup
      have hsub_fin : L.toFinset ⊆ (Set.toFinite (subtree c)).toFinset := by
        intro z hz
        rw [Set.Finite.mem_toFinset]
        exact htake_sub z (List.mem_toFinset.mp hz)
      have hlen_L : L.length = ((hT.pathTo r uH).takeUntil c huH_sub).length + 1 :=
        Walk.length_support _
      calc ((hT.pathTo r uH).takeUntil c huH_sub).length + 1
          = L.length := hlen_L.symm
        _ = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
        _ ≤ (Set.toFinite (subtree c)).toFinset.card := Finset.card_le_card hsub_fin
        _ = (subtree c).ncard := (Set.ncard_eq_toFinset_card (subtree c) (Set.toFinite _)).symm
    have hsub_le_n : (subtree c).ncard ≤ n := by
      calc (subtree c).ncard ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        _ = n := hcard
    refine ⟨by omega, by omega, by omega, fun w hw ↦ ?_⟩
    have hrc_in_c : hT.parent r c ∈ (hT.pathTo r c).support := by
      rw [pathTo_eq_cons_parent hT r hc_ne, Walk.support_cons, List.mem_cons]
      exact Or.inr (Walk.start_mem_support (hT.pathTo r (hT.parent r c)))
    have hrc_in_w : hT.parent r c ∈ (hT.pathTo r w).support :=
      pathTo_support_subset_of_mem hT r w c hw hrc_in_c
    have hadd_w := dist_add_of_mem_pathTo hT r w (hT.parent r c) hrc_in_w
    have hw_H := hdist_le_H w
    omega
  have hone_spine : ∀ vEnd : V,
      let P : Set V := {x : V | x ∈ (hT.pathTo r vEnd).support}
      ({c ∈ ActivePortal | hT.parent r c ∈ P}).ncard ≤ (5 * k + 1) * (Nat.log 2 n + 1) := by
    intro vEnd P
    let AP : Set V := {c ∈ ActivePortal | hT.parent r c ∈ P}
    let Bucket (a : ℕ) : Set V :=
      {c ∈ AP | Nat.log 2 (H - T.dist r (hT.parent r c)) = a}
    have hBucket_card : ∀ a : ℕ, (Bucket a).ncard ≤ 5 * k + 1 := by
      intro a
      by_cases hne : (Bucket a).Nonempty
      · let Wa : Set V := ⋃ c ∈ Bucket a, subtree c
        let WaF : Finset V := (Set.toFinite Wa).toFinset
        have hWa_ne : WaF.Nonempty := by
          obtain ⟨c, hc⟩ := hne
          refine ⟨c, (Set.Finite.mem_toFinset _).mpr
            (Set.mem_iUnion₂.mpr ⟨c, hc, Walk.start_mem_support (hT.pathTo r c)⟩)⟩
        obtain ⟨vMax, hvMax_mem, hvMax_ge⟩ :=
          Finset.exists_max_image WaF (fun w ↦ (π w).val) hWa_ne
        obtain ⟨vMin, hvMin_mem, hvMin_le⟩ :=
          Finset.exists_min_image WaF (fun w ↦ (π w).val) hWa_ne
        obtain ⟨c1, hc1_B, hvMax_sub⟩ :=
          Set.mem_iUnion₂.mp ((Set.Finite.mem_toFinset _).mp hvMax_mem)
        obtain ⟨c2, hc2_B, hvMin_sub⟩ :=
          Set.mem_iUnion₂.mp ((Set.Finite.mem_toFinset _).mp hvMin_mem)
        let r1 := hT.parent r c1
        let r2 := hT.parent r c2
        let h1 := H - T.dist r r1
        let h2 := H - T.dist r r2
        have hp1 := hportal_props c1 hc1_B.1.1
        have hp2 := hportal_props c2 hc2_B.1.1
        have h1_lo : 2 ^ a ≤ h1 := by
          rw [← hc1_B.2]; exact Nat.pow_log_le_self 2 (by omega)
        have h1_hi : h1 < 2 ^ (a + 1) := by
          rw [← hc1_B.2]; exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) h1
        have h2_lo : 2 ^ a ≤ h2 := by
          rw [← hc2_B.2]; exact Nat.pow_log_le_self 2 (by omega)
        have h2_hi : h2 < 2 ^ (a + 1) := by
          rw [← hc2_B.2]; exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) h2
        have hpow2 : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
        have hd_r12 : T.dist r1 r2 ≤ 2 ^ a := by
          have hr1_P : r1 ∈ (hT.pathTo r vEnd).support := hc1_B.1.2
          have hr2_P : r2 ∈ (hT.pathTo r vEnd).support := hc2_B.1.2
          rw [dist_eq_natAbs_sub_of_mem_pathTo hT r vEnd r1 r2 hr1_P hr2_P]
          have hd1_le : T.dist r r1 ≤ H := hdist_le_H r1
          have hd2_le : T.dist r r2 ≤ H := hdist_le_H r2
          omega
        have hd_v1 : T.dist vMax r1 ≤ h1 := hp1.2.2.2 vMax hvMax_sub
        have hd_v2 : T.dist vMin r2 ≤ h2 := hp2.2.2.2 vMin hvMin_sub
        have hd_max_min : T.dist vMax vMin ≤ 5 * 2 ^ a := by
          have htri1 : T.edist vMax vMin ≤ T.edist vMax r1 + T.edist r1 r2 + T.edist r2 vMin := by
            calc T.edist vMax vMin ≤ T.edist vMax r2 + T.edist r2 vMin := T.edist_triangle
              _ ≤ (T.edist vMax r1 + T.edist r1 r2) + T.edist r2 vMin :=
                  add_le_add T.edist_triangle le_rfl
          have hne_mm : T.edist vMax vMin ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hT.1 vMax vMin)
          have hne_1 : T.edist vMax r1 ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hT.1 vMax r1)
          have hne_12 : T.edist r1 r2 ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hT.1 r1 r2)
          have hne_2 : T.edist r2 vMin ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hT.1 r2 vMin)
          rw [← ENat.natCast_toNat hne_mm, ← ENat.natCast_toNat hne_1,
            ← ENat.natCast_toNat hne_12, ← ENat.natCast_toNat hne_2] at htri1
          have htri_nat : T.dist vMax vMin ≤ T.dist vMax r1 + T.dist r1 r2 + T.dist r2 vMin := by
            have : ((T.dist vMax vMin : ℕ) : ℕ∞) ≤
                ((T.dist vMax r1 + T.dist r1 r2 + T.dist r2 vMin : ℕ) : ℕ∞) := by
              simpa [SimpleGraph.dist] using htri1
            exact Nat.cast_le.mp this
          have hcomm2 : T.dist r2 vMin = T.dist vMin r2 := T.dist_comm
          omega
        have hlay_span : (π vMax).val - (π vMin).val ≤ k * (5 * 2 ^ a) := by
          have hne_mm : T.edist vMax vMin ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hT.1 vMax vMin)
          have hed : T.edist vMax vMin = (T.dist vMax vMin : ℕ∞) :=
            (ENat.natCast_toNat hne_mm).symm
          obtain ⟨q, hq_len⟩ := T.exists_walk_of_edist_eq_coe hed
          have hdisp := natAbs_layout_sub_le_mul_length π q
          have hle_mul : layoutBandwidth T π * q.length ≤ k * (5 * 2 ^ a) :=
            Nat.mul_le_mul hπ (hq_len ▸ hd_max_min)
          have hmin_le_max : (π vMin).val ≤ (π vMax).val := hvMin_le vMax hvMax_mem
          omega
        have hWa_upper : Wa.ncard ≤ 5 * k * 2 ^ a + 1 := by
          have hmaps : Set.MapsTo (fun w : V ↦ (π w).val) Wa
              (Finset.Icc (π vMin).val (π vMax).val : Set ℕ) := by
            intro w hw
            have hw' : w ∈ WaF := (Set.Finite.mem_toFinset _).mpr hw
            simp only [Finset.mem_coe, Finset.mem_Icc]
            exact ⟨hvMin_le w hw', hvMax_ge w hw'⟩
          have hinj : Set.InjOn (fun w : V ↦ (π w).val) Wa :=
            (Fin.val_injective.comp π.injective).injOn
          have hle := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.toFinite _)
          rw [Set.ncard_coe_finset, Nat.card_Icc] at hle
          have hmin_le_max : (π vMin).val ≤ (π vMax).val := hvMin_le vMax hvMax_mem
          have hcomm : k * (5 * 2 ^ a) = 5 * k * 2 ^ a := by ring
          omega
        have hWa_lower : (Bucket a).ncard * 2 ^ a ≤ Wa.ncard := by
          let BaF : Finset V := (Set.toFinite (Bucket a)).toFinset
          have hfin_Wa : WaF = BaF.biUnion (fun c ↦ (Set.toFinite (subtree c)).toFinset) := by
            ext w
            simp only [WaF, BaF, Set.Finite.mem_toFinset, Finset.mem_biUnion, Wa, Set.mem_iUnion,
              exists_prop]
          have hWa_sum : Wa.ncard = ∑ c ∈ BaF, (subtree c).ncard := by
            rw [Set.ncard_eq_toFinset_card Wa (Set.toFinite Wa)]
            change WaF.card = _
            rw [hfin_Wa, Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun c _ ↦
                (Set.ncard_eq_toFinset_card (subtree c) (Set.toFinite _)).symm
            · intro c1 hc1 c2 hc2 hne_c
              change Disjoint (Set.toFinite (subtree c1)).toFinset
                (Set.toFinite (subtree c2)).toFinset
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              have hdisj_c := hsub_disj_pair
                (i := ⟨c1, ((Set.Finite.mem_toFinset _).mp hc1).1.1⟩)
                (j := ⟨c2, ((Set.Finite.mem_toFinset _).mp hc2).1.1⟩)
                (fun h ↦ hne_c (congrArg Subtype.val h))
              exact Set.disjoint_left.mp hdisj_c ((Set.Finite.mem_toFinset _).mp hw1)
                ((Set.Finite.mem_toFinset _).mp hw2)
          rw [hWa_sum, Set.ncard_eq_toFinset_card (Bucket a) (Set.toFinite _)]
          change BaF.card * 2 ^ a ≤ _
          calc BaF.card * 2 ^ a
              = ∑ _c ∈ BaF, 2 ^ a := by simp
            _ ≤ ∑ c ∈ BaF, (subtree c).ncard := by
                refine Finset.sum_le_sum fun c hc ↦ ?_
                have hcB := (Set.Finite.mem_toFinset _).mp hc
                have hpc := hportal_props c hcB.1.1
                have hlo : 2 ^ a ≤ H - T.dist r (hT.parent r c) := by
                  rw [← hcB.2]; exact Nat.pow_log_le_self 2 (by omega)
                exact hlo.trans hpc.2.2.1
        have hpow_pos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        have hmul_le : (Bucket a).ncard * 2 ^ a ≤ (5 * k + 1) * 2 ^ a := by
          have hexp : (5 * k + 1) * 2 ^ a = 5 * k * 2 ^ a + 2 ^ a := by ring
          omega
        exact Nat.le_of_mul_le_mul_right hmul_le (by omega)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
        exact Nat.zero_le _
    let APF : Finset V := (Set.toFinite AP).toFinset
    have hfin_sub : APF ⊆
        (Finset.range (Nat.log 2 n + 1)).biUnion (fun a ↦ (Set.toFinite (Bucket a)).toFinset) := by
      intro c hc
      have hc' : c ∈ AP := (Set.Finite.mem_toFinset _).mp hc
      have hpc := hportal_props c hc'.1
      have hlog_le : Nat.log 2 (H - T.dist r (hT.parent r c)) ≤ Nat.log 2 n :=
        Nat.log_mono_right hpc.2.1
      exact Finset.mem_biUnion.mpr ⟨Nat.log 2 (H - T.dist r (hT.parent r c)),
        Finset.mem_range.mpr (by omega), (Set.Finite.mem_toFinset _).mpr ⟨hc', rfl⟩⟩
    calc AP.ncard
        = APF.card := Set.ncard_eq_toFinset_card AP (Set.toFinite AP)
      _ ≤ ((Finset.range (Nat.log 2 n + 1)).biUnion
            (fun a ↦ (Set.toFinite (Bucket a)).toFinset)).card := Finset.card_le_card hfin_sub
      _ ≤ ∑ a ∈ Finset.range (Nat.log 2 n + 1), (Set.toFinite (Bucket a)).toFinset.card :=
          Finset.card_biUnion_le
      _ = ∑ a ∈ Finset.range (Nat.log 2 n + 1), (Bucket a).ncard := by
          refine Finset.sum_congr rfl fun a _ ↦
            (Set.ncard_eq_toFinset_card (Bucket a) (Set.toFinite _)).symm
      _ ≤ ∑ _a ∈ Finset.range (Nat.log 2 n + 1), (5 * k + 1) :=
          Finset.sum_le_sum fun a _ ↦ hBucket_card a
      _ = (5 * k + 1) * (Nat.log 2 n + 1) := by simp [Nat.mul_comm]
  have hsplit : ActivePortal ⊆
      {c ∈ ActivePortal | hT.parent r c ∈ {x : V | x ∈ (hT.pathTo r vL).support}} ∪
      {c ∈ ActivePortal | hT.parent r c ∈ {x : V | x ∈ (hT.pathTo r vR).support}} := by
    intro c hc
    rcases hc.2.1 with hL | hR
    · exact Or.inl ⟨hc, hL⟩
    · exact Or.inr ⟨hc, hR⟩
  calc ActivePortal.ncard
      ≤ ({c ∈ ActivePortal | hT.parent r c ∈ {x : V | x ∈ (hT.pathTo r vL).support}} ∪
          {c ∈ ActivePortal | hT.parent r c ∈ {x : V | x ∈ (hT.pathTo r vR).support}}).ncard :=
          Set.ncard_le_ncard hsplit
    _ ≤ ({c ∈ ActivePortal | hT.parent r c ∈ {x : V | x ∈ (hT.pathTo r vL).support}}).ncard +
        ({c ∈ ActivePortal | hT.parent r c ∈ {x : V | x ∈ (hT.pathTo r vR).support}}).ncard :=
          Set.ncard_union_le _ _
    _ ≤ (5 * k + 1) * (Nat.log 2 n + 1) + (5 * k + 1) * (Nat.log 2 n + 1) :=
          Nat.add_le_add (hone_spine vL) (hone_spine vR)
    _ = 2 * (5 * k + 1) * (Nat.log 2 n + 1) := by ring

end SpineDecompositionAndLemmas

section UpperBoundTheorem

variable {V : Type*}

/-- Explicit recursive constant for the Section 4 polylogarithmic upper bound:
`bfsWidth G ≤ upperBoundConst k * (Nat.log 2 |V| + 1) ^ (k - 1)` for `1 ≤ k`. -/
def upperBoundConst : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | k + 2 => 2 + 2 * (5 * (k + 2) + 1) * upperBoundConst (k + 1)

private lemma two_le_upperBoundConst (k : ℕ) : 2 ≤ upperBoundConst k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      dsimp only [upperBoundConst]
      omega

/-- Every vertex `u ∉ spine` belongs to `subtree c` for some `c ∉ spine` with
`parent r c ∈ spine`. -/
private lemma exists_portal_of_notMem_spine {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {spine : Set V} (hr_spine : r ∈ spine) {u : V} (hu : u ∉ spine) :
    ∃ c : V, c ∉ spine ∧ hT.parent r c ∈ spine ∧ c ∈ (hT.pathTo r u).support := by
  induction hd : (hT.pathTo r u).length using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    have hu_ne : u ≠ r := fun h ↦ hu (h ▸ hr_spine)
    by_cases hp : hT.parent r u ∈ spine
    · exact ⟨u, hu, hp, Walk.start_mem_support (hT.pathTo r u)⟩
    · have hlen : (hT.pathTo r (hT.parent r u)).length < d := by
        have := hT.length_pathTo_parent r hu_ne; omega
      obtain ⟨c, hc_not, hc_par, hc_mem⟩ := ih _ hlen hp rfl
      refine ⟨c, hc_not, hc_par, ?_⟩
      rw [pathTo_eq_cons_parent hT r hu_ne, Walk.support_cons, List.mem_cons]
      exact Or.inr hc_mem

/-- For a portal vertex `c`, every vertex `u ∈ subtree c ∩ bfsLayer T r H` lies in the
`(H - T.dist r c)`-th BFS layer of the induced subtree `T.induce (subtree c)` rooted at `c`. -/
private lemma ncard_subtree_inter_bfsLayer_le_bfsWidth [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (r c : V) (H : ℕ)
    [Fintype {u : V | c ∈ (hT.pathTo r u).support}] :
    ({u : V | c ∈ (hT.pathTo r u).support} ∩ bfsLayer T r H).ncard ≤
      bfsWidth (T.induce {u : V | c ∈ (hT.pathTo r u).support}) := by
  classical
  let sub : Set V := {u : V | c ∈ (hT.pathTo r u).support}
  have hc_sub : c ∈ sub := Walk.start_mem_support (hT.pathTo r c)
  let d0 := H - T.dist r c
  let S : Set sub := {u : sub | u.val ∈ bfsLayer T r H}
  have hmaps : S ⊆ bfsLayer (T.induce sub) ⟨c, hc_sub⟩ d0 := by
    intro u hu
    rw [mem_bfsLayer_iff]
    change u.val ∈ bfsLayer T r H at hu
    rw [mem_bfsLayer_iff] at hu
    have hu_dist : T.dist r u.val = H := by rw [SimpleGraph.dist, hu, ENat.toNat_natCast]
    have hadd := dist_add_of_mem_pathTo hT r u.val c u.property
    have htake_path : ((hT.pathTo r u.val).takeUntil c u.property).IsPath :=
      (hT.isPath_pathTo r u.val).takeUntil u.property
    have htake_len : ((hT.pathTo r u.val).takeUntil c u.property).length = d0 := by
      have hed := edist_eq_length_of_isPath_of_isTree hT htake_path
      have hd_uc : T.dist u.val c = ((hT.pathTo r u.val).takeUntil c u.property).length := by
        rw [SimpleGraph.dist, hed, ENat.toNat_natCast]
      omega
    have htake_in_sub : ∀ z ∈ ((hT.pathTo r u.val).takeUntil c u.property).support, z ∈ sub := by
      intro z hz
      have hz_p : z ∈ (hT.pathTo r u.val).support :=
        Walk.support_takeUntil_subset_support _ u.property hz
      rcases mem_pathTo_or_mem_pathTo_of_mem_pathTo hT r u.val c z u.property hz_p with hcz | hzc
      · exact hcz
      · by_cases hzc_eq : z = c
        · subst hzc_eq; exact Walk.start_mem_support (hT.pathTo r z)
        · exfalso
          have hdz_lt : T.dist r z < T.dist r c := by
            have h1 := dist_add_of_mem_pathTo hT r c z hzc
            have hne0 : T.dist c z ≠ 0 := fun h0 ↦ by
              have hne_top : T.edist c z ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hT.1 c z)
              have hed0 : T.edist c z = 0 := by
                rw [← ENat.natCast_toNat hne_top]; change (T.dist c z : ℕ∞) = 0; rw [h0]; rfl
              exact hzc_eq (edist_eq_zero_iff.mp hed0).symm
            omega
          have htake2 := Walk.take_spec ((hT.pathTo r u.val).takeUntil c u.property) hz
          have hlen_le : (((hT.pathTo r u.val).takeUntil c u.property).takeUntil z hz).length ≤
              ((hT.pathTo r u.val).takeUntil c u.property).length := by
            have h := congrArg Walk.length htake2
            rw [Walk.length_append] at h
            omega
          have hduz_le : T.dist u.val z ≤ T.dist u.val c := by
            have h1 : T.edist u.val z ≤
                ((((hT.pathTo r u.val).takeUntil c u.property).takeUntil z hz).length : ℕ∞) :=
              T.edist_le _
            have hne_top : T.edist u.val z ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hT.1 u.val z)
            rw [← ENat.natCast_toNat hne_top] at h1
            have h2 : T.dist u.val z ≤
                (((hT.pathTo r u.val).takeUntil c u.property).takeUntil z hz).length :=
              Nat.cast_le.mp h1
            have hed_uc := edist_eq_length_of_isPath_of_isTree hT htake_path
            have hd_uc : T.dist u.val c = ((hT.pathTo r u.val).takeUntil c u.property).length := by
              rw [SimpleGraph.dist, hed_uc, ENat.toNat_natCast]
            omega
          have hadd_z := dist_add_of_mem_pathTo hT r u.val z hz_p
          omega
    let qInd : (T.induce sub).Walk u ⟨c, hc_sub⟩ :=
      ((hT.pathTo r u.val).takeUntil c u.property).induce sub htake_in_sub
    have hle : (T.induce sub).edist ⟨c, hc_sub⟩ u ≤ (d0 : ℕ∞) := by
      rw [SimpleGraph.edist_comm]
      calc (T.induce sub).edist u ⟨c, hc_sub⟩ ≤ (qInd.length : ℕ∞) := (T.induce sub).edist_le qInd
        _ = (d0 : ℕ∞) := by simp [qInd, htake_len]
    have hge : (d0 : ℕ∞) ≤ (T.induce sub).edist ⟨c, hc_sub⟩ u := by
      have hne_top : (T.induce sub).edist ⟨c, hc_sub⟩ u ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top d0) hle
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
      obtain ⟨q', hq'_len⟩ := (T.induce sub).exists_walk_of_edist_eq_coe hm.symm
      let emb : T.induce sub →g T :=
        { toFun := Subtype.val
          map_rel' := fun h ↦ h }
      have h1 : T.edist c u.val ≤ (m : ℕ∞) := by
        have hle' := T.edist_le (q'.map emb)
        change T.edist (emb ⟨c, hc_sub⟩) (emb u) ≤ (m : ℕ∞)
        exact hle'.trans_eq (by rw [Walk.length_map, hq'_len])
      have hed_cu : T.edist c u.val = (d0 : ℕ∞) := by
        rw [T.edist_comm, edist_eq_length_of_isPath_of_isTree hT htake_path, htake_len]
      rw [← hm, ← hed_cu]
      exact h1
    exact le_antisymm hle hge
  have himg : Subtype.val '' S = sub ∩ bfsLayer T r H := by
    ext x
    simp only [Set.mem_image, S, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨y, hy⟩, hyl, rfl⟩; exact ⟨hy, hyl⟩
    · rintro ⟨hx1, hx2⟩; exact ⟨⟨x, hx1⟩, hx2, rfl⟩
  calc (sub ∩ bfsLayer T r H).ncard
      = S.ncard := by rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    _ ≤ (bfsLayer (T.induce sub) ⟨c, hc_sub⟩ d0).ncard := Set.ncard_le_ncard hmaps
    _ ≤ bfsWidth (T.induce sub) := ncard_bfsLayer_le_bfsWidth _ _ _

/-- **Non-asymptotic Section 4 upper bound**: For every `k ≥ 1` and every finite graph `G` with
`bandwidth G ≤ k`, `bfsWidth G ≤ upperBoundConst k * (Nat.log 2 (Fintype.card W) + 1) ^ (k - 1)`. -/
theorem bfsWidth_le_polylog_nat (k : ℕ) (hk : 1 ≤ k) :
    ∀ {W : Type*} [Fintype W] (G : SimpleGraph W),
      bandwidth G ≤ k →
      bfsWidth G ≤ upperBoundConst k * (Nat.log 2 (Fintype.card W) + 1) ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro W _ G hbw
      simpa [upperBoundConst] using bfsWidth_le_two_of_bandwidth_le_one hbw
    | succ k =>
      intro W _ G hbw
      classical
      set L := Nat.log 2 (Fintype.card W) + 1
      have hL_pos : 1 ≤ L := by omega
      have hpow_pos : 1 ≤ L ^ (k + 1) := Nat.one_le_pow _ _ hL_pos
      by_cases hcard : Fintype.card W ≤ 1
      · have hle1 : bfsWidth G ≤ 1 := by
          rw [bfsWidth_le_iff]
          intro v i
          exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
            (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]) |>.trans hcard
        have hC : 2 ≤ upperBoundConst (k + 2) := two_le_upperBoundConst (k + 2)
        have hmul : 2 ≤ upperBoundConst (k + 2) * L ^ (k + 1) := by
          calc 2 ≤ upperBoundConst (k + 2) * 1 := by omega
            _ ≤ upperBoundConst (k + 2) * L ^ (k + 1) := Nat.mul_le_mul_left _ hpow_pos
        exact hle1.trans (Nat.le_of_succ_le hmul)
      · have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨r, hr_eq⟩ := exists_bfsWidthFrom_eq_bfsWidth G
        obtain ⟨H, _, hH_eq⟩ := exists_ncard_bfsLayer_eq_bfsWidthFrom G r
        rw [← hr_eq, ← hH_eq]
        let U : Set W := {u : W | G.edist r u ≤ (H : ℕ∞)}
        obtain ⟨T, hrU, hT_tree, _, hT_edist, hlayer_eq, hT_bw⟩ :=
          exists_truncated_bfs_tree G r H
        have : Fintype U := Fintype.ofFinite U
        have hcardU_le : Fintype.card U ≤ Fintype.card W := by
          have : Fintype.card U = U.ncard := by
            rw [Set.ncard_eq_toFinset_card U (Set.toFinite U), Set.Finite.card_toFinset]
          rw [this]
          exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
            (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
        rw [← hlayer_eq]
        by_cases hcardU : Fintype.card U ≤ 1
        · have hle1 : (bfsLayer T ⟨r, hrU⟩ H).ncard ≤ 1 :=
            (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
              (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]) |>.trans hcardU
          have hC : 2 ≤ upperBoundConst (k + 2) := two_le_upperBoundConst (k + 2)
          have hmul : 2 ≤ upperBoundConst (k + 2) * L ^ (k + 1) := by
            calc 2 ≤ upperBoundConst (k + 2) * 1 := by omega
              _ ≤ upperBoundConst (k + 2) * L ^ (k + 1) := Nat.mul_le_mul_left _ hpow_pos
          exact hle1.trans (Nat.le_of_succ_le hmul)
        · have hnU : 2 ≤ Fintype.card U := by omega
          obtain ⟨π, hπ⟩ := (hasBandwidthLe_iff_exists_layoutBandwidth_le (V := U)).mp
            (hT_bw.mono hbw)
          let vL : U := π.symm ⟨0, by omega⟩
          let vR : U := π.symm ⟨Fintype.card U - 1, by omega⟩
          let leftSp : Set U := {x : U | x ∈ (hT_tree.pathTo ⟨r, hrU⟩ vL).support}
          let rightSp : Set U := {x : U | x ∈ (hT_tree.pathTo ⟨r, hrU⟩ vR).support}
          let spine : Set U := leftSp ∪ rightSp
          let subtree (c : U) : Set U := {u : U | c ∈ (hT_tree.pathTo ⟨r, hrU⟩ u).support}
          let ActivePortal : Set U :=
            {c : U | c ∉ spine ∧ hT_tree.parent ⟨r, hrU⟩ c ∈ spine ∧
              (subtree c ∩ bfsLayer T ⟨r, hrU⟩ H).Nonempty}
          have hT_H : ∀ u : U, T.edist ⟨r, hrU⟩ u ≤ (H : ℕ∞) := fun u ↦ by
            rw [hT_edist u]; exact u.property
          have hAP_card : ActivePortal.ncard ≤ 2 * (5 * (k + 2) + 1) * L := by
            have h1 := ncard_activePortals_le hT_tree ⟨r, hrU⟩ hnU rfl π hπ hT_H
            have hlog_le : Nat.log 2 (Fintype.card U) ≤ Nat.log 2 (Fintype.card W) :=
              Nat.log_mono_right hcardU_le
            exact h1.trans (Nat.mul_le_mul_left _ (by omega))
          have hspine_layer : (spine ∩ bfsLayer T ⟨r, hrU⟩ H).ncard ≤ 2 := by
            have hsub : spine ∩ bfsLayer T ⟨r, hrU⟩ H ⊆
                (leftSp ∩ bfsLayer T ⟨r, hrU⟩ H) ∪ (rightSp ∩ bfsLayer T ⟨r, hrU⟩ H) := by
              rintro x ⟨hL | hR, hx⟩
              · exact Or.inl ⟨hL, hx⟩
              · exact Or.inr ⟨hR, hx⟩
            calc (spine ∩ bfsLayer T ⟨r, hrU⟩ H).ncard
                ≤ ((leftSp ∩ bfsLayer T ⟨r, hrU⟩ H) ∪
                    (rightSp ∩ bfsLayer T ⟨r, hrU⟩ H)).ncard := Set.ncard_le_ncard hsub
              _ ≤ (leftSp ∩ bfsLayer T ⟨r, hrU⟩ H).ncard +
                  (rightSp ∩ bfsLayer T ⟨r, hrU⟩ H).ncard := Set.ncard_union_le _ _
              _ ≤ 1 + 1 := Nat.add_le_add
                  (ncard_pathTo_inter_bfsLayer_le_one hT_tree ⟨r, hrU⟩ vL H)
                  (ncard_pathTo_inter_bfsLayer_le_one hT_tree ⟨r, hrU⟩ vR H)
          have hsub_layer : ∀ c ∈ ActivePortal,
              (subtree c ∩ bfsLayer T ⟨r, hrU⟩ H).ncard ≤ upperBoundConst (k + 1) * L ^ k := by
            intro c hc
            have : Fintype (subtree c) := Fintype.ofFinite (subtree c)
            have hdisj_c : Disjoint (subtree c) spine := by
              rw [Set.disjoint_left]
              intro u hu hu_sp
              have hsp_closed : ∀ z ∈ (hT_tree.pathTo ⟨r, hrU⟩ u).support, z ∈ spine := by
                intro z hz
                rcases hu_sp with hL | hR
                · exact Or.inl (pathTo_support_subset_of_mem hT_tree ⟨r, hrU⟩ vL u hL hz)
                · exact Or.inr (pathTo_support_subset_of_mem hT_tree ⟨r, hrU⟩ vR u hR hz)
              exact hc.1 (hsp_closed c hu)
            have hbw_c : bandwidth (T.induce (subtree c)) ≤ k + 1 :=
              bandwidth_induce_le_sub_one_of_disjoint_spine hT_tree ⟨r, hrU⟩ hnU π hπ hdisj_c
            have hcard_c : Fintype.card (subtree c) ≤ Fintype.card W := by
              have hleU : Fintype.card (subtree c) ≤ Fintype.card U := by
                rw [← Set.Finite.card_toFinset (Set.toFinite (subtree c)),
                  ← Set.ncard_eq_toFinset_card (subtree c) (Set.toFinite _)]
                exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
                  (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
              exact hleU.trans hcardU_le
            have hlog_c : Nat.log 2 (Fintype.card (subtree c)) + 1 ≤ L := by
              have := Nat.log_mono_right (b := 2) hcard_c; omega
            calc (subtree c ∩ bfsLayer T ⟨r, hrU⟩ H).ncard
                ≤ bfsWidth (T.induce (subtree c)) :=
                    ncard_subtree_inter_bfsLayer_le_bfsWidth hT_tree ⟨r, hrU⟩ c H
              _ ≤ upperBoundConst (k + 1) *
                    (Nat.log 2 (Fintype.card (subtree c)) + 1) ^ ((k + 1) - 1) :=
                    ih (by omega : 1 ≤ k + 1) (T.induce (subtree c)) hbw_c
              _ ≤ upperBoundConst (k + 1) * L ^ k :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog_c k)
          have hcov : bfsLayer T ⟨r, hrU⟩ H ⊆
              (spine ∩ bfsLayer T ⟨r, hrU⟩ H) ∪
              ⋃ c ∈ ActivePortal, (subtree c ∩ bfsLayer T ⟨r, hrU⟩ H) := by
            intro u hu
            by_cases husp : u ∈ spine
            · exact Or.inl ⟨husp, hu⟩
            · right
              have hr_sp : ⟨r, hrU⟩ ∈ spine :=
                Or.inl (Walk.end_mem_support (hT_tree.pathTo ⟨r, hrU⟩ vL))
              obtain ⟨c, hc_not, hc_par, hc_mem⟩ :=
                exists_portal_of_notMem_spine hT_tree ⟨r, hrU⟩ hr_sp husp
              exact Set.mem_iUnion₂.mpr ⟨c, ⟨hc_not, hc_par, ⟨u, hc_mem, hu⟩⟩, hc_mem, hu⟩
          have hunion_le : (⋃ c ∈ ActivePortal, (subtree c ∩ bfsLayer T ⟨r, hrU⟩ H)).ncard ≤
              ActivePortal.ncard * (upperBoundConst (k + 1) * L ^ k) := by
            let Uset : Set U := ⋃ c ∈ ActivePortal, (subtree c ∩ bfsLayer T ⟨r, hrU⟩ H)
            let APF : Finset U := (Set.toFinite ActivePortal).toFinset
            have hfin : (Set.toFinite Uset).toFinset =
                APF.biUnion
                  (fun c ↦ (Set.toFinite (subtree c ∩ bfsLayer T ⟨r, hrU⟩ H)).toFinset) := by
              ext u
              simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Uset, APF, Set.mem_iUnion,
                exists_prop]
            rw [Set.ncard_eq_toFinset_card Uset (Set.toFinite Uset), hfin]
            calc (APF.biUnion
                    (fun c ↦ (Set.toFinite (subtree c ∩ bfsLayer T ⟨r, hrU⟩ H)).toFinset)).card
                ≤ ∑ c ∈ APF,
                    (Set.toFinite (subtree c ∩ bfsLayer T ⟨r, hrU⟩ H)).toFinset.card :=
                    Finset.card_biUnion_le
              _ = ∑ c ∈ APF, (subtree c ∩ bfsLayer T ⟨r, hrU⟩ H).ncard := by
                    refine Finset.sum_congr rfl fun c _ ↦
                      (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
              _ ≤ ∑ _c ∈ APF, (upperBoundConst (k + 1) * L ^ k) :=
                    Finset.sum_le_sum fun c hc ↦ hsub_layer c ((Set.Finite.mem_toFinset _).mp hc)
              _ = ActivePortal.ncard * (upperBoundConst (k + 1) * L ^ k) := by
                    rw [Finset.sum_const, smul_eq_mul,
                      Set.ncard_eq_toFinset_card ActivePortal (Set.toFinite _)]
          have hmain : (bfsLayer T ⟨r, hrU⟩ H).ncard ≤
              2 + 2 * (5 * (k + 2) + 1) * upperBoundConst (k + 1) * L ^ (k + 1) := by
            calc (bfsLayer T ⟨r, hrU⟩ H).ncard
                ≤ ((spine ∩ bfsLayer T ⟨r, hrU⟩ H) ∪
                    ⋃ c ∈ ActivePortal, (subtree c ∩ bfsLayer T ⟨r, hrU⟩ H)).ncard :=
                    Set.ncard_le_ncard hcov
              _ ≤ (spine ∩ bfsLayer T ⟨r, hrU⟩ H).ncard +
                    (⋃ c ∈ ActivePortal, (subtree c ∩ bfsLayer T ⟨r, hrU⟩ H)).ncard :=
                    Set.ncard_union_le _ _
              _ ≤ 2 + ActivePortal.ncard * (upperBoundConst (k + 1) * L ^ k) :=
                    Nat.add_le_add hspine_layer hunion_le
              _ ≤ 2 + (2 * (5 * (k + 2) + 1) * L) * (upperBoundConst (k + 1) * L ^ k) :=
                    Nat.add_le_add_left (Nat.mul_le_mul_right _ hAP_card) 2
              _ = 2 + 2 * (5 * (k + 2) + 1) * upperBoundConst (k + 1) * L ^ (k + 1) := by
                    rw [pow_succ]; ring
          have hfin_bound :
              2 + 2 * (5 * (k + 2) + 1) * upperBoundConst (k + 1) * L ^ (k + 1) ≤
                upperBoundConst (k + 2) * L ^ (k + 1) := by
            change 2 + 2 * (5 * (k + 2) + 1) * upperBoundConst (k + 1) * L ^ (k + 1) ≤
              (2 + 2 * (5 * (k + 2) + 1) * upperBoundConst (k + 1)) * L ^ (k + 1)
            rw [Nat.add_mul]
            exact Nat.add_le_add_right (by omega : 2 ≤ 2 * L ^ (k + 1)) _
          exact hmain.trans hfin_bound

/-- **Theorem `theorem:upper` (Upper bound on BFS width, `main.tex:811-815`)**: For every
constant `k ≥ 1`, there exists `C > 0` such that for every finite graph `G` on `n ≥ 2` vertices
with `bandwidth G ≤ k` (in particular, `bandwidth G = k`),
`(bfsWidth G : ℝ) ≤ C * (Real.log n) ^ (k - 1)`. -/
theorem bfsWidth_le_polylog_real (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {W : Type*} [Fintype W] (G : SimpleGraph W),
        2 ≤ Fintype.card W → bandwidth G ≤ k →
        (bfsWidth G : ℝ) ≤ C * (Real.log (Fintype.card W : ℝ)) ^ (k - 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < (upperBoundConst k : ℝ) * (2 / Real.log 2) ^ (k - 1) := by
    have h2 : (2 : ℝ) ≤ (upperBoundConst k : ℝ) := by exact_mod_cast two_le_upperBoundConst k
    positivity
  refine ⟨(upperBoundConst k : ℝ) * (2 / Real.log 2) ^ (k - 1), hC_pos,
    fun {W} _ G hcard hbw ↦ ?_⟩
  have hnat := bfsWidth_le_polylog_nat k hk G hbw
  have hnat_r : (bfsWidth G : ℝ) ≤
      (upperBoundConst k : ℝ) * ((Nat.log 2 (Fintype.card W) + 1 : ℕ) : ℝ) ^ (k - 1) := by
    exact_mod_cast hnat
  have hlog_bound : ((Nat.log 2 (Fintype.card W) + 1 : ℕ) : ℝ) ≤
      (2 / Real.log 2) * Real.log (Fintype.card W : ℝ) := by
    have hpow : 2 ^ Nat.log 2 (Fintype.card W) ≤ Fintype.card W :=
      Nat.pow_log_le_self 2 (by omega)
    have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ Nat.log 2 (Fintype.card W)) := by positivity
    have hpow_r : (2 : ℝ) ^ Nat.log 2 (Fintype.card W) ≤ (Fintype.card W : ℝ) := by
      exact_mod_cast hpow
    have h1 : (Nat.log 2 (Fintype.card W) : ℝ) * Real.log 2 ≤ Real.log (Fintype.card W : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hpow_pos hpow_r
    have h2 : Real.log 2 ≤ Real.log (Fintype.card W : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hcard)
    have hsum : ((Nat.log 2 (Fintype.card W) : ℝ) + 1) * Real.log 2 ≤
        2 * Real.log (Fintype.card W : ℝ) := by linarith
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    linarith
  have hpow_le : ((Nat.log 2 (Fintype.card W) + 1 : ℕ) : ℝ) ^ (k - 1) ≤
      ((2 / Real.log 2) * Real.log (Fintype.card W : ℝ)) ^ (k - 1) :=
    pow_le_pow_left₀ (by positivity) hlog_bound (k - 1)
  calc (bfsWidth G : ℝ)
      ≤ (upperBoundConst k : ℝ) * ((Nat.log 2 (Fintype.card W) + 1 : ℕ) : ℝ) ^ (k - 1) := hnat_r
    _ ≤ (upperBoundConst k : ℝ) *
          ((2 / Real.log 2) * Real.log (Fintype.card W : ℝ)) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = ((upperBoundConst k : ℝ) * (2 / Real.log 2) ^ (k - 1)) *
          (Real.log (Fintype.card W : ℝ)) ^ (k - 1) := by
          rw [mul_pow, mul_assoc]

end UpperBoundTheorem

end Papers.arxiv_2505_10789
