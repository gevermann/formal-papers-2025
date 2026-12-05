module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kacper Kluk, Jesper Nederlof, "Lower bounds
   on pure dynamic programming for connectivity problems on graphs of bounded path-width",
   arXiv:2512.23121, https://arxiv.org/abs/2512.23121. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Arborescence.ChuLiuEdmonds
public import Papers.arxiv_2512_23121.DTSPGraph

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Spanning Tree Lower Bound (Section 6 of `arXiv:2512.23121`)

This module formalizes Section 6 (`st.tex`) of Kluk and Nederlof (`arXiv:2512.23121`):

* Spanning out-arborescences (`IsOutArborescenceParent`, reusing
  `Cslib.Algorithms.Lean.Arborescence.IsInArborescenceParent` on the reversed arc relation) and
  the multilinear homogeneous tropical polynomial `dstPoly G` ($DST_G$).
* The layered directed graph `dstGraph n k` ($H_{n, k}$) on `Fin n × Fin (2 * k)` and its
  pathwidth bound `dstGraph_pathwidth_le` ($\mathrm{pw}(H_{n, k}) \le 4k$).
* Nice directed Hamiltonian cycles, nice Hamiltonian paths, and their exact enumeration
  `card_niceCycles` ($2 \cdot ((2k)!)^{n - 1} \cdot (2k - 1)!$) via `Prelims.lean`.
* Strengthened Claim 6.3 (`clm:dst_rect_colorful`, `dst_rect_colorful_strong`): any
  non-monochromatic layer $E_i$ of a rectangle $g \cdot h \subseteq DST_{H_{n, k}}$ has a vertex
  $w^* \in V_i \cup V_{i+1}$ incident to at least $k$ forbidden directed arcs, yielding a
  $(3/4)$-survival bound per non-adjacent layer pair (repairing the $\frac{1}{k}$ vs
  $\frac{1}{2k}$ factor in `st.tex:131` while preserving the exact threshold
  $n > 12 k^2 \ln k + 3$).
* Claim 6.2 (`clm:dst_rect_bound`, `dst_rect_bound`) via undirected edge types (repairing the
  orientation blowup in `st.tex:151–195`) and Lemma 6.1 (`lem:tc_dst`, `lem_tc_dst` /
  `lem_tc_dst_min`): for every $k \ge 2$ and $n > 12 k^2 \ln k + 3$, any tropical circuit
  calculating $DST_{H_{n, k}}$ satisfies `C_k ≤ Γ.size * (2 * k ^ 2 * Real.log k)`.

## Main definitions

* `Papers.arxiv_2512_23121.IsOutArborescenceParent`, `Papers.arxiv_2512_23121.dstPoly`:
  spanning out-trees and the polynomial $DST_G$.
* `Papers.arxiv_2512_23121.DSTVertex`, `Papers.arxiv_2512_23121.dstGraph`: the layered
  digraph $H_{n, k}$.
* `Papers.arxiv_2512_23121.NiceCycleData`: explicit parameterization of nice directed
  Hamiltonian cycles of $H_{n, k}$.

## Main results

* `Papers.arxiv_2512_23121.dstGraph_pathwidth_le`: $\mathrm{pw}(H_{n, k}) \le 4k$.
* `Papers.arxiv_2512_23121.dst_rect_colorful_strong`: strengthened Claim 6.3.
* `Papers.arxiv_2512_23121.dst_rect_bound`: Claim 6.2 (`clm:dst_rect_bound`).
* `Papers.arxiv_2512_23121.lem_tc_dst`, `Papers.arxiv_2512_23121.lem_tc_dst_min`:
  Lemma 6.1 (`lem:tc_dst`) for `(max, +)` and `(min, +)` tropical circuits.
-/

public section

namespace Papers.arxiv_2512_23121

open Equiv Equiv.Perm Finset Nat Cslib.Algorithms.Lean.Arborescence

/-! ### Directed Spanning Out-Trees and $DST_G$ -/

/-- A parent function `p : V → V` with root `r : V` forms a spanning out-tree (out-arborescence)
of `G` iff `p` is an in-arborescence parent for the reversed arc relation `(u, w) ↦ G.Adj w u`
(`intro.tex:57`). -/
abbrev IsOutArborescenceParent {V : Type*} (G : Digraph V) (r : V) (p : V → V) : Prop :=
  IsInArborescenceParent (fun u w => G.Adj w u) r p

/-- Directed edge set `{(p v, v) | v ≠ r}` of an out-tree rooted at `r`. -/
noncomputable def outTreeEdgeSet {V : Type*} [Fintype V] (r : V) (p : V → V) :
    Finset (V × V) := by
  classical
  exact (Finset.univ.erase r).image fun v => (p v, v)

lemma mem_outTreeEdgeSet {V : Type*} [Fintype V] {r : V} {p : V → V} {e : V × V} :
    e ∈ outTreeEdgeSet r p ↔ e.2 ≠ r ∧ p e.2 = e.1 := by
  classical
  simp only [outTreeEdgeSet, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨v, hv, heq⟩
    cases heq; exact ⟨hv, rfl⟩
  · rintro ⟨hv, hp⟩
    exact ⟨e.2, hv, Prod.ext hp rfl⟩

lemma card_outTreeEdgeSet {V : Type*} [Fintype V] (r : V) (p : V → V) :
    (outTreeEdgeSet r p).card = Fintype.card V - 1 := by
  classical
  rw [outTreeEdgeSet, Finset.card_image_of_injective _ (fun u v h => (Prod.mk.inj h).2),
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

lemma outTreeEdgeSet_inDeg_le_one {V : Type*} [Fintype V] {r : V} {p : V → V}
    {u w v : V} (h1 : (u, v) ∈ outTreeEdgeSet r p) (h2 : (w, v) ∈ outTreeEdgeSet r p) :
    u = w := by
  have hp1 := (mem_outTreeEdgeSet.mp h1).2
  have hp2 := (mem_outTreeEdgeSet.mp h2).2
  exact hp1.symm.trans hp2

lemma outTreeEdgeSet_no_twoCycle {V : Type*} [Fintype V] {G : Digraph V} {r : V} {p : V → V}
    (hp : IsOutArborescenceParent G r p) {u v : V}
    (h1 : (u, v) ∈ outTreeEdgeSet r p) (h2 : (v, u) ∈ outTreeEdgeSet r p) : False := by
  obtain ⟨hvr, hpv⟩ := mem_outTreeEdgeSet.mp h1
  obtain ⟨hur, hpu⟩ := mem_outTreeEdgeSet.mp h2
  obtain ⟨m, hm⟩ := hp.reach v
  have horb : ∀ t : ℕ, p^[t] v = v ∨ p^[t] v = u := by
    intro t
    induction t with
    | zero => left; rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · right; rw [h, hpv]
      · left; rw [h, hpu]
  rcases horb m with h | h
  · exact hvr (h.symm.trans hm)
  · exact hur (h.symm.trans hm)

/-- The Directed Spanning Tree tropical polynomial $DST_G$ over directed edge variables `V × V`. -/
noncomputable def dstPoly {V : Type*} [Fintype V] (G : Digraph V) : TropicalPoly (V × V) := by
  classical
  exact (Finset.univ.filter fun rp : V × (V → V) =>
    IsOutArborescenceParent G rp.1 rp.2).image fun rp =>
      finsetMonomial (outTreeEdgeSet rp.1 rp.2)

lemma mem_dstPoly {V : Type*} [Fintype V] {G : Digraph V} {m : Monomial (V × V)} :
    m ∈ dstPoly G ↔
      ∃ (r : V) (p : V → V), IsOutArborescenceParent G r p ∧
        m = finsetMonomial (outTreeEdgeSet r p) := by
  classical
  simp only [dstPoly, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, eq_comm]

lemma dstPoly_isMultilinear {V : Type*} [Fintype V] (G : Digraph V) :
    (dstPoly G).IsMultilinear := by
  rw [TropicalPoly.isMultilinear_iff]
  intro m hm
  obtain ⟨r, p, _, rfl⟩ := mem_dstPoly.mp hm
  exact isMultilinear_finsetMonomial _

lemma dstPoly_isHomogeneous {V : Type*} [Fintype V] (G : Digraph V) :
    (dstPoly G).IsHomogeneous (Fintype.card V - 1) := by
  rw [TropicalPoly.isHomogeneous_iff]
  intro m hm
  obtain ⟨r, p, _, rfl⟩ := mem_dstPoly.mp hm
  rw [monomialDeg_finsetMonomial, card_outTreeEdgeSet]

/-- Deleting one arc `(u, π u)` from a directed Hamiltonian cycle `π` of `G` yields a spanning
out-tree rooted at `π u`. -/
lemma hamCycle_erase_isOutArborescence {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    {π : Perm V} (hπ : IsDirHamCycle G π) (u : V) :
    let r := π u
    let p : V → V := fun v => if v = r then r else π⁻¹ v
    IsOutArborescenceParent G r p ∧
      outTreeEdgeSet r p = (permEdgeSet π).erase (u, π u) := by
  classical
  intro r p
  refine ⟨⟨by simp [p], ?_, ?_⟩, ?_⟩
  · intro v hv
    dsimp only [p]; simp only [hv, ↓reduceIte]
    simpa [perm_apply_inv] using hπ.2 (π⁻¹ v)
  · intro v
    set N := Fintype.card V
    have hV : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨r⟩
    obtain ⟨f, _, hstep⟩ := (isDirHamCycle_iff_exists_seq hV G π).mp hπ
    have hinv : ∀ i : Fin N,
        π⁻¹ (f i) = f ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ := by
      intro i
      apply π.injective
      rw [perm_apply_inv, hstep ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩]
      congr 1; ext; dsimp
      have hi := i.isLt
      by_cases hi0 : i.val = 0
      · rw [hi0, zero_add]
        have hlt : N - 1 < N := by omega
        rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hV, Nat.mod_self]
      · have hlt : i.val - 1 < N := by omega
        rw [show i.val + N - 1 = (i.val - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
    -- Walk backwards from `v` to `r`: distance `d := (f.symm v - f.symm r) mod N`.
    let iv := f.symm v
    let ir := f.symm r
    let d := (iv.val + N - ir.val) % N
    have hwalk : ∀ t : ℕ, t ≤ d →
        p^[t] v = f ⟨(iv.val + t * (N - 1)) % N, Nat.mod_lt _ (by omega)⟩ := by
      intro t
      induction t with
      | zero =>
        intro _
        have hfin : (⟨(iv.val + 0 * (N - 1)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = iv :=
          Fin.ext (by dsimp; rw [zero_mul, add_zero, Nat.mod_eq_of_lt iv.isLt])
        rw [Function.iterate_zero, id_eq, hfin]
        exact (f.apply_symm_apply v).symm
      | succ t ih =>
        intro ht
        rw [Function.iterate_succ_apply', ih (by omega)]
        set idx : Fin N := ⟨(iv.val + t * (N - 1)) % N, Nat.mod_lt _ (by omega)⟩
        have hne : f idx ≠ r := by
          intro heq
          have hid : idx = ir := f.injective (heq.trans (f.apply_symm_apply r).symm)
          have hval : (iv.val + t * (N - 1)) % N = ir.val := congrArg Fin.val hid
          -- Show `(iv + t * (N - 1)) % N = ir` contradicts `t < d`!
          have hd_lt : d < N := Nat.mod_lt _ (by omega)
          have hmod_eq : (iv.val + N - ir.val) % N = t := by
            have h1 : (iv.val + t * (N - 1) + t) % N = (ir.val + t) % N := by
              conv_lhs => rw [Nat.add_mod, hval, ← Nat.mod_eq_of_lt ir.isLt, ← Nat.add_mod]
            have h2 : iv.val + t * (N - 1) + t = iv.val + t * N := by
              have hN : N = (N - 1) + 1 := (Nat.sub_add_cancel hV).symm
              conv_rhs => rw [hN]
              ring
            rw [h2, Nat.add_mul_mod_self_right] at h1
            have h3 : (iv.val + N - ir.val + ir.val) % N = (ir.val + t) % N := by
              have : iv.val + N - ir.val + ir.val = iv.val + N := by
                have := ir.isLt; omega
              rw [this, Nat.add_mod_right]; exact h1
            have h4 : ((iv.val + N - ir.val) % N + ir.val) % N = (t + ir.val) % N := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h3, add_comm]
            have htN : t < N := by omega
            have hdN : (iv.val + N - ir.val) % N < N := Nat.mod_lt _ (by omega)
            have hirN : ir.val < N := ir.isLt
            by_cases h1c : d + ir.val < N <;> by_cases h2c : t + ir.val < N
            · rw [Nat.mod_eq_of_lt h1c, Nat.mod_eq_of_lt h2c] at h4; omega
            · rw [Nat.mod_eq_of_lt h1c, show t + ir.val = (t + ir.val - N) + N by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h4; omega
            · rw [Nat.mod_eq_of_lt h2c, show d + ir.val = (d + ir.val - N) + N by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h4; omega
            · rw [show d + ir.val = (d + ir.val - N) + N by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), show t + ir.val = (t + ir.val - N) + N by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h4; omega
          omega
        dsimp only [p]; simp only [hne, ↓reduceIte, hinv]
        refine congrArg f (Fin.ext ?_)
        dsimp [idx]
        have hrem : (iv.val + t * (N - 1)) % N + N - 1 =
            (iv.val + t * (N - 1)) % N + (N - 1) := by omega
        rw [hrem, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; ring
    refine ⟨d, ?_⟩
    rw [hwalk d le_rfl]
    have hfin : (⟨(iv.val + d * (N - 1)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ir := by
      apply Fin.ext; dsimp
      have hd_lt : d < N := Nat.mod_lt _ (by omega)
      have h1 : (iv.val + d * (N - 1) + d) % N = iv.val % N := by
        have hsum : iv.val + d * (N - 1) + d = iv.val + d * N := by
          have hN : N = (N - 1) + 1 := (Nat.sub_add_cancel hV).symm
          conv_rhs => rw [hN]
          ring
        rw [hsum, Nat.add_mul_mod_self_right]
      have h2 : (ir.val + d) % N = iv.val % N := by
        dsimp only [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : ir.val + (iv.val + N - ir.val) = iv.val + N := by have := ir.isLt; omega
        rw [this, Nat.add_mod_right]
      set x := (iv.val + d * (N - 1)) % N
      have hx : x < N := Nat.mod_lt _ (by omega)
      have hir : ir.val < N := ir.isLt
      have h3 : (x + d) % N = (ir.val + d) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, h2]
      by_cases hc1 : x + d < N <;> by_cases hc2 : ir.val + d < N
      · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h3; omega
      · rw [Nat.mod_eq_of_lt hc1, show ir.val + d = (ir.val + d - N) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3; omega
      · rw [Nat.mod_eq_of_lt hc2, show x + d = (x + d - N) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3; omega
      · rw [show x + d = (x + d - N) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show ir.val + d = (ir.val + d - N) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3; omega
    rw [hfin]
    exact f.apply_symm_apply r
  · ext ⟨a, b⟩
    simp only [mem_outTreeEdgeSet, Finset.mem_erase, mem_permEdgeSet, p, r]
    constructor
    · rintro ⟨hbr, hp⟩
      simp only [hbr, ↓reduceIte] at hp
      refine ⟨fun heq => hbr (Prod.mk.inj heq).2, ?_⟩
      rw [← hp, perm_apply_inv]
    · rintro ⟨hne, hab⟩
      have hbr : b ≠ π u := fun h => hne (Prod.ext (π.injective (hab.trans h)) h)
      refine ⟨hbr, ?_⟩
      split_ifs with h
      · exact absurd h hbr
      · rw [← hab, perm_inv_apply]

/-! ### Layered Digraph $H_{n, k}$ and Pathwidth Bound -/

/-- Vertex type of $H_{n, k}$: `Fin n × Fin (2 * k)`, where `(c, r)` represents
$v_{c + 1, r + 1}$. -/
abbrev DSTVertex (n k : ℕ) := Fin n × Fin (2 * k)

/-- The layered directed graph $H_{n, k}$ of Section 6 (`st.tex:4–10`). -/
@[expose] def dstGraph (n k : ℕ) : Digraph (DSTVertex n k) where
  Adj u v :=
    (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∨
    ((u.1.val = 0 ∨ u.1.val + 1 = n) ∧ u.1 = v.1 ∧ u.2 ≠ v.2)

/-- The pathwidth of $H_{n, k}$ is at most $4k$ (`st.tex:19`). -/
theorem dstGraph_pathwidth_le (n k : ℕ) : digraphPathwidth (dstGraph n k) ≤ 4 * k := by
  classical
  rw [digraphPathwidth_le_iff, digraphHasPathwidthLe_iff]
  by_cases hn2 : 2 ≤ n
  · let X : Fin (n - 1) → Set (DSTVertex n k) := fun t =>
      {v | v.1.val = t.val ∨ v.1.val = t.val + 1}
    refine ⟨n - 1, X, ⟨by omega, ?_, ?_, ?_⟩, fun t => ?_⟩
    · ext ⟨c, r⟩
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Set.mem_ofPred_eq]
      by_cases hc : c.val < n - 1
      · exact ⟨⟨c.val, hc⟩, Or.inl rfl⟩
      · exact ⟨⟨n - 2, by omega⟩, Or.inr (by dsimp; omega)⟩
    · intro u v hadj
      rw [digraphUnderlying_adj] at hadj
      have hrel : (dstGraph n k).Adj u v ∨ (dstGraph n k).Adj v u := hadj.2
      have hdir : ∀ a b : DSTVertex n k, (dstGraph n k).Adj a b →
          ∃ t : Fin (n - 1), a ∈ X t ∧ b ∈ X t := by
        intro a b hab
        rcases hab with (h1 | h2) | ⟨hc, heq, _⟩
        · exact ⟨⟨a.1.val, by have := b.1.isLt; omega⟩, Or.inl rfl, Or.inr h1.symm⟩
        · exact ⟨⟨b.1.val, by have := a.1.isLt; omega⟩, Or.inr h2.symm, Or.inl rfl⟩
        · rcases hc with hc0 | hclast
          · exact ⟨⟨0, by omega⟩, Or.inl hc0, Or.inl (heq ▸ hc0)⟩
          · exact ⟨⟨n - 2, by omega⟩, Or.inr (by dsimp; omega),
              Or.inr (by rw [← heq]; dsimp; omega)⟩
      rcases hrel with h | h
      · exact hdir u v h
      · obtain ⟨t, hv, hu⟩ := hdir v u h; exact ⟨t, hu, hv⟩
    · intro t₁ t₂ t₃ h12 h23 v ⟨hv1, hv3⟩
      simp only [X, Set.mem_ofPred_eq] at hv1 hv3 ⊢
      have h1 := Fin.le_def.mp h12; have h2 := Fin.le_def.mp h23
      omega
    · refine ⟨Set.toFinite (X t), ?_⟩
      rw [Set.ncard_eq_toFinset_card' (X t)]
      let cols : Finset (Fin n) := {⟨t.val, by omega⟩, ⟨t.val + 1, by omega⟩}
      have hsub : (X t).toFinset ⊆ cols ×ˢ (Finset.univ : Finset (Fin (2 * k))) := by
        intro v hv
        simp only [Set.mem_toFinset, X, Set.mem_ofPred_eq] at hv
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        simp only [cols, Finset.mem_insert, Finset.mem_singleton]
        rcases hv with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      calc (X t).toFinset.card ≤ (cols ×ˢ (Finset.univ : Finset (Fin (2 * k)))).card :=
            Finset.card_le_card hsub
        _ = cols.card * (2 * k) := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ ≤ 2 * (2 * k) := Nat.mul_le_mul_right _ Finset.card_le_two
        _ ≤ 4 * k + 1 := by omega
  · refine ⟨1, fun _ => Set.univ, ⟨le_rfl, by ext v; simp, fun _ _ _ => ⟨0, trivial, trivial⟩,
      fun _ _ _ _ _ _ _ => trivial⟩, fun _ => ⟨Set.toFinite _, ?_⟩⟩
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    have : n ≤ 1 := by omega
    nlinarith

/-! ### Layer Edges, Nice Directed Hamiltonian Cycles, and Enumeration -/

/-- Edges in internal layer `i : Fin (n - 1)` of $H_{n, k}$ (both directions between `V_i` and
`V_{i+1}`). -/
@[expose] def dstLayerEdges (n k : ℕ) (i : Fin (n - 1)) : Finset (DSTVertex n k × DSTVertex n k) :=
  let c₁ : Fin n := ⟨i.val, by omega⟩
  let c₂ : Fin n := ⟨i.val + 1, by omega⟩
  ((Finset.univ : Finset (Fin (2 * k) × Fin (2 * k))).image fun p => ((c₁, p.1), (c₂, p.2))) ∪
  ((Finset.univ : Finset (Fin (2 * k) × Fin (2 * k))).image fun p => ((c₂, p.2), (c₁, p.1)))

lemma mem_dstLayerEdges_iff {n k : ℕ} (i : Fin (n - 1))
    (e : DSTVertex n k × DSTVertex n k) :
    e ∈ dstLayerEdges n k i ↔
      (e.1.1.val = i.val ∧ e.2.1.val = i.val + 1) ∨
      (e.1.1.val = i.val + 1 ∧ e.2.1.val = i.val) := by
  simp only [dstLayerEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨r₁, r₂⟩, rfl⟩ | ⟨⟨r₁, r₂⟩, rfl⟩)
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨(e.1.2, e.2.2), Prod.ext (Prod.ext (Fin.ext h1.symm) rfl)
        (Prod.ext (Fin.ext h2.symm) rfl)⟩
    · right; exact ⟨(e.2.2, e.1.2), Prod.ext (Prod.ext (Fin.ext h1.symm) rfl)
        (Prod.ext (Fin.ext h2.symm) rfl)⟩

lemma disjoint_dstLayerEdges {n k : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) :
    Disjoint (dstLayerEdges n k i) (dstLayerEdges n k j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  rw [mem_dstLayerEdges_iff] at hi hj
  exact hij (Fin.ext (by omega))

/-- A subset `H₀ : Finset (Fin (2 * k))` is a valid orientation transversal for a matching
`ρL ∈ matchingPerms k` iff for every `r`, exactly one of `r` and `ρL r` lies in `H₀`. -/
@[expose] def IsMatchingTransversal {k : ℕ} (ρL : Perm (Fin (2 * k)))
    (H₀ : Finset (Fin (2 * k))) : Prop :=
  ∀ r : Fin (2 * k), r ∈ H₀ ↔ ρL r ∉ H₀

instance instDecidableIsMatchingTransversal {k : ℕ} (ρL : Perm (Fin (2 * k)))
    (H₀ : Finset (Fin (2 * k))) : Decidable (IsMatchingTransversal ρL H₀) :=
  inferInstanceAs (Decidable (∀ r : Fin (2 * k), r ∈ H₀ ↔ ρL r ∉ H₀))

lemma card_transversal_eq {k : ℕ} {ρL : Perm (Fin (2 * k))}
    {H₀ : Finset (Fin (2 * k))} (hH : IsMatchingTransversal ρL H₀) : H₀.card = k := by
  have himg : H₀.image ρL = H₀ᶜ := by
    ext r
    simp only [Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hH x).mp hx
    · intro hr
      refine ⟨ρL⁻¹ r, ?_, perm_apply_inv ρL r⟩
      have := hH (ρL⁻¹ r)
      rw [perm_apply_inv] at this
      exact this.mpr hr
  have hcard_img : H₀.card = H₀ᶜ.card := by
    rw [← himg, Finset.card_image_of_injective _ ρL.injective]
  have hsum := Finset.card_add_card_compl H₀
  rw [Fintype.card_fin] at hsum
  omega

/-- Parameterization of a nice directed Hamiltonian cycle of $H_{n, k}$ by:
`ρL ∈ matchingPerms k`, an orientation transversal `H₀` of `ρL` (the `k` vertices in `V_0`
whose cycle edge enters `E_1`), `ρ : Fin (n - 1) → Perm (Fin (2 * k))`, and `ρR ∈ matchingPerms k`
whose pullback `σR := (layerProd ρ)⁻¹ * ρR * (layerProd ρ)` matches `H₀` to `H₀ᶜ` and induces a
single `k`-cycle `(ρL * σR)|_{H₀}` on `H₀`. -/
structure NiceCycleData (n k : ℕ) where
  /-- Left boundary perfect matching on `Fin (2 * k)` (`ρL ∈ matchingPerms k`). -/
  ρL : Perm (Fin (2 * k))
  /-- Orientation transversal of `ρL` (`k` vertices in `V_0` whose cycle edge enters `E_1`). -/
  H₀ : Finset (Fin (2 * k))
  /-- Family of `n - 1` layer bijections between consecutive columns of `H_{n, k}`. -/
  ρ : Fin (n - 1) → Perm (Fin (2 * k))
  /-- Right boundary perfect matching on `Fin (2 * k)` (`ρR ∈ matchingPerms k`). -/
  ρR : Perm (Fin (2 * k))
  /-- Proof that `ρL` is a fixed-point-free involution. -/
  hρL : ρL ∈ matchingPerms k
  /-- Proof that `H₀` meets every 2-cycle of `ρL` in exactly one element. -/
  hH₀ : IsMatchingTransversal ρL H₀
  /-- Proof that `ρR` is a fixed-point-free involution. -/
  hρR : ρR ∈ matchingPerms k
  /-- Proof that `H₀` is also a transversal of the pulled-back right matching. -/
  hR_trans : IsMatchingTransversal ((layerProd ρ)⁻¹ * ρR * (layerProd ρ)) H₀
  /-- Proof that the induced product `(ρL * σR)|_{H₀}` forms a single `k`-cycle on `H₀`. -/
  hcyc : ∀ r₁ ∈ H₀, ∀ r₂ ∈ H₀,
    (ρL * ((layerProd ρ)⁻¹ * ρR * (layerProd ρ))).SameCycle r₁ r₂

noncomputable instance instFintypeNiceCycleData (n k : ℕ) : Fintype (NiceCycleData n k) := by
  classical
  let Base := Perm (Fin (2 * k)) × Finset (Fin (2 * k)) ×
    (Fin (n - 1) → Perm (Fin (2 * k))) × Perm (Fin (2 * k))
  let P (x : Base) : Prop :=
    x.1 ∈ matchingPerms k ∧ IsMatchingTransversal x.1 x.2.1 ∧
    x.2.2.2 ∈ matchingPerms k ∧
    IsMatchingTransversal ((layerProd x.2.2.1)⁻¹ * x.2.2.2 * layerProd x.2.2.1) x.2.1 ∧
    ∀ r₁ ∈ x.2.1, ∀ r₂ ∈ x.2.1,
      (x.1 * ((layerProd x.2.2.1)⁻¹ * x.2.2.2 * layerProd x.2.2.1)).SameCycle r₁ r₂
  let e : {x : Base // P x} ≃ NiceCycleData n k :=
    { toFun := fun ⟨⟨ρL, H₀, ρ, ρR⟩, h1, h2, h3, h4, h5⟩ => ⟨ρL, H₀, ρ, ρR, h1, h2, h3, h4, h5⟩
      invFun := fun d => ⟨⟨d.ρL, d.H₀, d.ρ, d.ρR⟩, d.hρL, d.hH₀, d.hρR, d.hR_trans, d.hcyc⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl }
  exact Fintype.ofEquiv {x : Base // P x} e

/-- Directed Hamiltonian cycle permutation on $H_{n, k}$ associated to `d : NiceCycleData n k`. -/
@[expose] noncomputable def niceCyclePerm {n k : ℕ} (hn : 2 ≤ n) (d : NiceCycleData n k) :
    Perm (DSTVertex n k) := by
  classical
  let H (c : Fin n) : Finset (Fin (2 * k)) :=
    d.H₀.image (prefixProd d.ρ c.val (by have := c.isLt; omega))
  have hinv_L : d.ρL * d.ρL = 1 := matchingPerms_sq_eq_one d.hρL
  have hinv_R : d.ρR * d.ρR = 1 := matchingPerms_sq_eq_one d.hρR
  have hH_mem : ∀ (c : Fin n) (r : Fin (2 * k)),
      r ∈ H c ↔ (prefixProd d.ρ c.val (by have := c.isLt; omega))⁻¹ r ∈ d.H₀ := by
    intro c r
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro h; exact ⟨_, h, perm_apply_inv _ r⟩
  have hH_step : ∀ (i : Fin (n - 1)) (r : Fin (2 * k)),
      d.ρ i r ∈ H ⟨i.val + 1, by omega⟩ ↔ r ∈ H ⟨i.val, by omega⟩ := by
    intro i r
    rw [hH_mem, hH_mem]
    simp only [prefixProd_succ, Fin.eta, mul_inv_rev, Equiv.Perm.mul_apply, perm_inv_apply]
  have hH_0 : ∀ r, r ∈ H ⟨0, by omega⟩ ↔ r ∈ d.H₀ := by
    intro r; simp [H, prefixProd_zero]
  have hH_last' : ∀ r, r ∈ H ⟨n - 1, by omega⟩ ↔ d.ρR r ∉ H ⟨n - 1, by omega⟩ := by
    intro r
    rw [hH_mem, hH_mem]
    have hP : prefixProd d.ρ (n - 1) le_rfl = layerProd d.ρ := rfl
    rw [hP]
    set x := (layerProd d.ρ)⁻¹ r
    have hx : r = layerProd d.ρ x := (perm_apply_inv _ r).symm
    have heq : (layerProd d.ρ)⁻¹ (d.ρR r) = ((layerProd d.ρ)⁻¹ * d.ρR * layerProd d.ρ) x := by
      rw [hx]; simp [Equiv.Perm.mul_apply]
    rw [heq]
    exact d.hR_trans x
  let f : DSTVertex n k → DSTVertex n k := fun ⟨c, r⟩ =>
    if r ∈ H c then
      if hc : c.val + 1 < n then (⟨c.val + 1, hc⟩, d.ρ ⟨c.val, by omega⟩ r)
      else (c, d.ρR r)
    else
      if hc : 0 < c.val then (⟨c.val - 1, by omega⟩, (d.ρ ⟨c.val - 1, by omega⟩)⁻¹ r)
      else (c, d.ρL r)
  let g : DSTVertex n k → DSTVertex n k := fun ⟨c, r⟩ =>
    if r ∈ H c then
      if hc : 0 < c.val then (⟨c.val - 1, by omega⟩, (d.ρ ⟨c.val - 1, by omega⟩)⁻¹ r)
      else (c, d.ρL r)
    else
      if hc : c.val + 1 < n then (⟨c.val + 1, hc⟩, d.ρ ⟨c.val, by omega⟩ r)
      else (c, d.ρR r)
  exact
    { toFun := f
      invFun := g
      left_inv := fun ⟨c, r⟩ => by
        dsimp only [f, g]
        by_cases hr : r ∈ H c
        · simp only [hr, ↓reduceIte]
          by_cases hc : c.val + 1 < n
          · simp only [hc, ↓reduceDIte]
            have hr' : d.ρ ⟨c.val, by omega⟩ r ∈ H ⟨c.val + 1, hc⟩ :=
              (hH_step ⟨c.val, by omega⟩ r).mpr (by simpa [Fin.eta] using hr)
            have hpos : 0 < c.val + 1 := by omega
            simp only [hr', ↓reduceIte, hpos, ↓reduceDIte]
            refine Prod.ext (Fin.ext (Nat.add_sub_cancel c.val 1)) ?_
            have hfin : (⟨c.val + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨c.val, by omega⟩ :=
              Fin.ext (Nat.add_sub_cancel c.val 1)
            rw [hfin, perm_inv_apply]
          · simp only [hc, ↓reduceDIte]
            have hclast : c = ⟨n - 1, by omega⟩ := Fin.ext (by have := c.isLt; dsimp; omega)
            have hr' : d.ρR r ∉ H c := by
              rw [hclast] at hr ⊢; exact (hH_last' r).mp hr
            simp only [hr', ↓reduceIte]
            refine Prod.ext rfl ?_
            change (d.ρR * d.ρR) r = r; rw [hinv_R]; rfl
        · simp only [hr, ↓reduceIte]
          by_cases hc : 0 < c.val
          · simp only [hc, ↓reduceDIte]
            have hr' : (d.ρ ⟨c.val - 1, by omega⟩)⁻¹ r ∉ H ⟨c.val - 1, by omega⟩ := by
              intro hmem
              have h1 := (hH_step ⟨c.val - 1, by omega⟩ ((d.ρ ⟨c.val - 1, by omega⟩)⁻¹ r)).mpr hmem
              rw [perm_apply_inv] at h1
              have hfin : (⟨c.val - 1 + 1, by have := c.isLt; omega⟩ : Fin n) = c :=
                Fin.ext (by dsimp; omega)
              rw [hfin] at h1; exact hr h1
            have hlt : c.val - 1 + 1 < n := by have := c.isLt; omega
            simp only [hr', ↓reduceIte, hlt, ↓reduceDIte]
            refine Prod.ext (Fin.ext (by dsimp; omega)) ?_
            exact perm_apply_inv _ r
          · simp only [hc, ↓reduceDIte]
            have hc0 : c = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            have hr' : d.ρL r ∈ H c := by
              rw [hc0, hH_0] at hr ⊢
              by_contra hnr; exact hr ((d.hH₀ r).mpr hnr)
            simp only [hr', ↓reduceIte]
            refine Prod.ext rfl ?_
            change (d.ρL * d.ρL) r = r; rw [hinv_L]; rfl
      right_inv := fun ⟨c, r⟩ => by
        dsimp only [f, g]
        by_cases hr : r ∈ H c
        · simp only [hr, ↓reduceIte]
          by_cases hc : 0 < c.val
          · simp only [hc, ↓reduceDIte]
            have hr' : (d.ρ ⟨c.val - 1, by omega⟩)⁻¹ r ∈ H ⟨c.val - 1, by omega⟩ := by
              have hfin : (⟨c.val - 1 + 1, by have := c.isLt; omega⟩ : Fin n) = c :=
                Fin.ext (by dsimp; omega)
              have := (hH_step ⟨c.val - 1, by omega⟩ ((d.ρ ⟨c.val - 1, by omega⟩)⁻¹ r)).mp
              rw [perm_apply_inv, hfin] at this
              exact this hr
            have hlt : c.val - 1 + 1 < n := by have := c.isLt; omega
            simp only [hr', ↓reduceIte, hlt, ↓reduceDIte]
            exact Prod.ext (Fin.ext (by dsimp; omega)) (perm_apply_inv _ r)
          · simp only [hc, ↓reduceDIte]
            have hc0 : c = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            have hr' : d.ρL r ∉ H c := by
              rw [hc0, hH_0] at hr ⊢; exact (d.hH₀ r).mp hr
            simp only [hr', ↓reduceIte]
            refine Prod.ext rfl ?_
            change (d.ρL * d.ρL) r = r; rw [hinv_L]; rfl
        · simp only [hr, ↓reduceIte]
          by_cases hc : c.val + 1 < n
          · simp only [hc, ↓reduceDIte]
            have hr' : d.ρ ⟨c.val, by omega⟩ r ∉ H ⟨c.val + 1, hc⟩ := by
              intro hmem
              exact hr (by simpa [Fin.eta] using (hH_step ⟨c.val, by omega⟩ r).mp hmem)
            have hpos : 0 < c.val + 1 := by omega
            simp only [hr', ↓reduceIte, hpos, ↓reduceDIte]
            refine Prod.ext (Fin.ext (Nat.add_sub_cancel c.val 1)) ?_
            have hfin : (⟨c.val + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨c.val, by omega⟩ :=
              Fin.ext (Nat.add_sub_cancel c.val 1)
            rw [hfin, perm_inv_apply]
          · simp only [hc, ↓reduceDIte]
            have hclast : c = ⟨n - 1, by omega⟩ := Fin.ext (by have := c.isLt; dsimp; omega)
            have hr' : d.ρR r ∈ H c := by
              rw [hclast] at hr ⊢
              by_contra hnr; exact hr ((hH_last' r).mpr hnr)
            simp only [hr', ↓reduceIte]
            refine Prod.ext rfl ?_
            change (d.ρR * d.ρR) r = r; rw [hinv_R]; rfl }

lemma niceCyclePerm_apply {n k : ℕ} (hn : 2 ≤ n) (d : NiceCycleData n k)
    (v : DSTVertex n k) :
    niceCyclePerm hn d v =
      if v.2 ∈ d.H₀.image (prefixProd d.ρ v.1.val (by have := v.1.isLt; omega)) then
        if hc : v.1.val + 1 < n then (⟨v.1.val + 1, hc⟩, d.ρ ⟨v.1.val, by omega⟩ v.2)
        else (v.1, d.ρR v.2)
      else
        if hc : 0 < v.1.val then
          (⟨v.1.val - 1, by have := v.1.isLt; omega⟩,
            (d.ρ ⟨v.1.val - 1, by have := v.1.isLt; omega⟩)⁻¹ v.2)
        else (v.1, d.ρL v.2) := by
  rcases v with ⟨c, r⟩
  simp only [niceCyclePerm, Equiv.coe_fn_mk]

/-- `niceCyclePerm hn d` is indeed a directed Hamiltonian cycle of $H_{n, k}$. -/
lemma niceCyclePerm_isDirHamCycle {n k : ℕ} (hn : 2 ≤ n) (d : NiceCycleData n k) :
    IsDirHamCycle (dstGraph n k) (niceCyclePerm hn d) := by
  classical
  set π := niceCyclePerm hn d
  let H (c : Fin n) : Finset (Fin (2 * k)) :=
    d.H₀.image (prefixProd d.ρ c.val (by have := c.isLt; omega))
  have hH_mem : ∀ (c : Fin n) (r : Fin (2 * k)),
      r ∈ H c ↔ (prefixProd d.ρ c.val (by have := c.isLt; omega))⁻¹ r ∈ d.H₀ := by
    intro c r; rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro h; exact ⟨_, h, perm_apply_inv _ r⟩
  have hH_0 : ∀ r, r ∈ H ⟨0, by omega⟩ ↔ r ∈ d.H₀ := fun r => by simp [H, prefixProd_zero]
  have hstep_R : ∀ (c : Fin n) (r : Fin (2 * k)), r ∈ H c → (hc : c.val + 1 < n) →
      π (c, r) = (⟨c.val + 1, hc⟩, d.ρ ⟨c.val, by omega⟩ r) := by
    intro c r hr hc
    simp only [π, niceCyclePerm, Equiv.coe_fn_mk, H] at hr ⊢
    simp [hr, hc]
  have hstep_R_end : ∀ (r : Fin (2 * k)), r ∈ H ⟨n - 1, by omega⟩ →
      π (⟨n - 1, by omega⟩, r) = (⟨n - 1, by omega⟩, d.ρR r) := by
    intro r hr
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    simp only [π, niceCyclePerm, Equiv.coe_fn_mk, H] at hr ⊢
    simp [hr, hnot]
  have hstep_L : ∀ (c : Fin n) (r : Fin (2 * k)), r ∉ H c → (hc : 0 < c.val) →
      π (c, r) = (⟨c.val - 1, by have := c.isLt; omega⟩,
        (d.ρ ⟨c.val - 1, by have := c.isLt; omega⟩)⁻¹ r) := by
    intro c r hr hc
    simp only [π, niceCyclePerm, Equiv.coe_fn_mk, H] at hr ⊢
    simp [hr, hc]
  have hstep_L_end : ∀ (r : Fin (2 * k)), r ∉ d.H₀ →
      π (⟨0, by omega⟩, r) = (⟨0, by omega⟩, d.ρL r) := by
    intro r hr
    have hr' : r ∉ H ⟨0, by omega⟩ := fun h => hr ((hH_0 r).mp h)
    simp only [π, niceCyclePerm, Equiv.coe_fn_mk, H] at hr' ⊢
    simp [hr']
  -- Forward sweep along `H`: `(π ^ t) (0, r) = (t, prefixProd d.ρ t r)` for `r ∈ d.H₀`.
  have hfwd : ∀ (t : ℕ) (ht : t ≤ n - 1) (r : Fin (2 * k)), r ∈ d.H₀ →
      (π ^ t) (⟨0, by omega⟩, r) = (⟨t, by omega⟩, prefixProd d.ρ t ht r) := by
    intro t
    induction t with
    | zero => intro _ r _; simp [prefixProd_zero]
    | succ t ih =>
      intro ht r hr
      rw [_root_.pow_succ']
      change π ((π ^ t) (⟨0, by omega⟩, r)) = _
      rw [ih (by omega) r hr, hstep_R ⟨t, by omega⟩ _ (by
        rw [hH_mem]; simpa using hr) (by dsimp; omega)]
      rfl
  -- Backward sweep along `Hᶜ`.
  have hbwd : ∀ (t : ℕ) (ht : t ≤ n - 1) (r : Fin (2 * k)), r ∉ d.H₀ →
      (π ^ t) (⟨n - 1, by omega⟩, layerProd d.ρ r) =
        (⟨n - 1 - t, by omega⟩, prefixProd d.ρ (n - 1 - t) (by omega) r) := by
    intro t
    induction t with
    | zero => intro _ r _; simp [prefixProd_self]
    | succ t ih =>
      intro ht r hr
      rw [_root_.pow_succ']
      change π ((π ^ t) (⟨n - 1, by omega⟩, layerProd d.ρ r)) = _
      rw [ih (by omega) r hr, hstep_L ⟨n - 1 - t, by omega⟩ _ (by
        rw [hH_mem]; simpa using hr) (by dsimp; omega)]
      refine Prod.ext (Fin.ext (by dsimp; omega)) ?_
      have heq : n - 1 - t = (n - 1 - (t + 1)) + 1 := by omega
      have hpf : prefixProd d.ρ (n - 1 - t) (by omega) =
          d.ρ ⟨n - 1 - t - 1, by omega⟩ * prefixProd d.ρ (n - 1 - (t + 1)) (by omega) := by
        have h1 : ∀ (a b : ℕ) (ha : a ≤ n - 1) (hb : b < n - 1), a = b + 1 →
            prefixProd d.ρ a ha = d.ρ ⟨b, hb⟩ * prefixProd d.ρ b (by omega) := by
          rintro _ b ha hb rfl; rfl
        have hstep := h1 (n - 1 - t) (n - 1 - (t + 1)) (by omega) (by omega) heq
        convert hstep using 2
      rw [hpf, Equiv.Perm.mul_apply, perm_inv_apply]
  -- Full round trip `2 * n` steps: `(π ^ (2 * n)) (0, r) = (0, (ρL * σR) r)` for `r ∈ d.H₀`!
  set σR := (layerProd d.ρ)⁻¹ * d.ρR * layerProd d.ρ
  have hround : ∀ r ∈ d.H₀, (π ^ (2 * n)) (⟨0, by omega⟩, r) = (⟨0, by omega⟩, (d.ρL * σR) r) := by
    intro r hr
    have hσR_not : σR r ∉ d.H₀ := (d.hR_trans r).mp hr
    have hsplit : 2 * n = 1 + ((n - 1) + (1 + (n - 1))) := by omega
    rw [hsplit, pow_add, pow_add, pow_add, pow_one]
    change π ((π ^ (n - 1)) (π ((π ^ (n - 1)) (⟨0, by omega⟩, r)))) = _
    rw [hfwd (n - 1) le_rfl r hr]
    have hlast_mem : layerProd d.ρ r ∈ H ⟨n - 1, by omega⟩ := by
      rw [hH_mem, prefixProd_self]; simpa using hr
    rw [show prefixProd d.ρ (n - 1) le_rfl r = layerProd d.ρ r from rfl,
      hstep_R_end _ hlast_mem]
    have hR_eq : d.ρR (layerProd d.ρ r) = layerProd d.ρ (σR r) := by
      simp [σR, Equiv.Perm.mul_apply]
    rw [hR_eq, hbwd (n - 1) le_rfl (σR r) hσR_not]
    have h0 : n - 1 - (n - 1) = 0 := by omega
    have hpf0 : (⟨n - 1 - (n - 1), by omega⟩, prefixProd d.ρ (n - 1 - (n - 1)) (by omega) (σR r)) =
        ((⟨0, by omega⟩, σR r) : DSTVertex n k) := by
      refine Prod.ext (Fin.ext h0) ?_
      have : ∀ (a : ℕ) (ha : a ≤ n - 1), a = 0 → prefixProd d.ρ a ha (σR r) = σR r := by
        rintro _ ha rfl; rfl
      exact this _ _ h0
    rw [hpf0, hstep_L_end (σR r) hσR_not]
    rfl
  -- Iterate `hround` to arbitrary `z : ℤ`!
  have hround_z : ∀ (z : ℤ) (r : Fin (2 * k)), r ∈ d.H₀ →
      ((d.ρL * σR) ^ z) r ∈ d.H₀ ∧
      (π ^ ((2 * n : ℤ) * z)) (⟨0, by omega⟩, r) = (⟨0, by omega⟩, ((d.ρL * σR) ^ z) r) := by
    have hstep_H0 : ∀ x ∈ d.H₀, (d.ρL * σR) x ∈ d.H₀ := by
      intro x hx
      have h1 : σR x ∉ d.H₀ := (d.hR_trans x).mp hx
      by_contra h2
      have h3 := (d.hH₀ (σR x)).mpr h2
      exact h1 h3
    have hstep_H0_inv : ∀ x ∈ d.H₀, (d.ρL * σR)⁻¹ x ∈ d.H₀ := by
      intro x hx
      have hL_inv : d.ρL⁻¹ = d.ρL := inv_eq_of_mul_eq_one_right (matchingPerms_sq_eq_one d.hρL)
      have hσR_sq : σR * σR = 1 := by
        have hsq := matchingPerms_sq_eq_one d.hρR
        dsimp only [σR]
        calc ((layerProd d.ρ)⁻¹ * d.ρR * layerProd d.ρ) * ((layerProd d.ρ)⁻¹ * d.ρR * layerProd d.ρ)
            = (layerProd d.ρ)⁻¹ * (d.ρR * d.ρR) * layerProd d.ρ := by group
          _ = 1 := by rw [hsq]; group
      have hσR_inv : σR⁻¹ = σR := inv_eq_of_mul_eq_one_right hσR_sq
      rw [mul_inv_rev, hL_inv, hσR_inv, Equiv.Perm.mul_apply]
      have h1 : d.ρL x ∉ d.H₀ := (d.hH₀ x).mp hx
      by_contra h2
      exact h1 ((d.hR_trans (d.ρL x)).mpr h2)
    intro z
    induction z using Int.induction_on with
    | zero => intro r hr; simp [hr]
    | succ m ih =>
      intro r hr
      obtain ⟨hm_in, hm_eq⟩ := ih r hr
      refine ⟨?_, ?_⟩
      · rw [add_comm (m : ℤ) 1, zpow_one_add]
        exact hstep_H0 _ hm_in
      · rw [mul_add, mul_one, add_comm ((2 * n : ℤ) * m) (2 * n), zpow_add,
          add_comm (m : ℤ) 1, zpow_one_add]
        change (π ^ ((2 * n : ℕ) : ℤ)) ((π ^ ((2 * n : ℤ) * m)) (⟨0, by omega⟩, r)) = _
        rw [hm_eq, zpow_natCast, hround _ hm_in]; rfl
    | pred m ih =>
      intro r hr
      obtain ⟨hm_in, hm_eq⟩ := ih r hr
      have hprev_in : (d.ρL * σR)⁻¹ (((d.ρL * σR) ^ (-(m : ℤ))) r) ∈ d.H₀ :=
        hstep_H0_inv _ hm_in
      refine ⟨?_, ?_⟩
      · rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
        exact hprev_in
      · rw [show (2 * n : ℤ) * (-(m : ℤ) - 1) = -((2 * n : ℕ) : ℤ) + (2 * n : ℤ) * -(m : ℤ) by
          push_cast; ring, zpow_add, zpow_neg, zpow_natCast,
          show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
        change (π ^ (2 * n))⁻¹ ((π ^ ((2 * n : ℤ) * -(m : ℤ))) (⟨0, by omega⟩, r)) = _
        rw [hm_eq]
        apply (π ^ (2 * n)).injective
        rw [perm_apply_inv, Equiv.Perm.mul_apply, hround _ hprev_in]
        exact Prod.ext rfl (perm_apply_inv _ _).symm
  -- Now prove `IsDirHamCycle`: (1) single cycle, (2) every arc in `dstGraph n k`.
  refine ⟨?_, ?_⟩
  · -- Every vertex `v` is in the same cycle as some `(0, r)` with `r ∈ d.H₀`!
    have hreach0 : ∀ v : DSTVertex n k, ∃ r ∈ d.H₀, π.SameCycle (⟨0, by omega⟩, r) v := by
      intro ⟨c, r⟩
      by_cases hr : r ∈ H c
      · let r₀ := (prefixProd d.ρ c.val (by have := c.isLt; omega))⁻¹ r
        have hr₀ : r₀ ∈ d.H₀ := (hH_mem c r).mp hr
        refine ⟨r₀, hr₀, (c.val : ℤ), ?_⟩
        rw [zpow_natCast, hfwd c.val (by have := c.isLt; omega) r₀ hr₀]
        exact Prod.ext (Fin.ext rfl) (perm_apply_inv _ r)
      · let r₁ := (prefixProd d.ρ c.val (by have := c.isLt; omega))⁻¹ r
        have hr₁ : r₁ ∉ d.H₀ := fun h => hr ((hH_mem c r).mpr h)
        let r₀ := σR r₁
        have hr₀ : r₀ ∈ d.H₀ := by
          by_contra hnr
          dsimp only [r₀, σR] at hnr
          exact hr₁ ((d.hR_trans r₁).mpr hnr)
        have hσR_r₀ : σR r₀ = r₁ := by
          have hsq := matchingPerms_sq_eq_one d.hρR
          have : σR * σR = 1 := by
            dsimp only [σR]
            calc ((layerProd d.ρ)⁻¹ * d.ρR * layerProd d.ρ) *
                    ((layerProd d.ρ)⁻¹ * d.ρR * layerProd d.ρ)
                = (layerProd d.ρ)⁻¹ * (d.ρR * d.ρR) * layerProd d.ρ := by group
              _ = 1 := by rw [hsq]; group
          change (σR * σR) r₁ = r₁; rw [this]; rfl
        refine ⟨r₀, hr₀, ((n - 1 - c.val + 1 + (n - 1) : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast, pow_add, pow_add, pow_one]
        change (π ^ (n - 1 - c.val)) (π ((π ^ (n - 1)) (⟨0, by omega⟩, r₀))) = _
        rw [hfwd (n - 1) le_rfl r₀ hr₀,
          show prefixProd d.ρ (n - 1) le_rfl r₀ = layerProd d.ρ r₀ from rfl,
          hstep_R_end _ (by rw [hH_mem, prefixProd_self]; simpa using hr₀)]
        have hR_eq : d.ρR (layerProd d.ρ r₀) = layerProd d.ρ r₁ := by
          rw [← hσR_r₀]; simp [σR, Equiv.Perm.mul_apply]
        rw [hR_eq, hbwd (n - 1 - c.val) (by omega) r₁ hr₁]
        have hc_eq : n - 1 - (n - 1 - c.val) = c.val := by have := c.isLt; omega
        refine Prod.ext (Fin.ext hc_eq) ?_
        have hpf : prefixProd d.ρ (n - 1 - (n - 1 - c.val)) (by omega) r₁ =
            prefixProd d.ρ c.val (by have := c.isLt; omega) r₁ := by
          have hgen : ∀ (a b : ℕ) (ha : a ≤ n - 1) (hb : b ≤ n - 1), a = b →
              prefixProd d.ρ a ha r₁ = prefixProd d.ρ b hb r₁ := by
            rintro a _ ha hb rfl; rfl
          exact hgen _ _ _ _ hc_eq
        rw [hpf]
        exact perm_apply_inv _ r
    intro u v
    obtain ⟨ru, hru, hu⟩ := hreach0 u
    obtain ⟨rv, hrv, hv⟩ := hreach0 v
    obtain ⟨z, hz⟩ := d.hcyc ru hru rv hrv
    have h0 : π.SameCycle (⟨0, by omega⟩, ru) (⟨0, by omega⟩, rv) :=
      ⟨(2 * n : ℤ) * z, by rw [(hround_z z ru hru).2, hz]⟩
    exact hu.symm.trans (h0.trans hv)
  · intro ⟨c, r⟩
    simp only [π, niceCyclePerm, Equiv.coe_fn_mk]
    split_ifs with hr hc hc
    · left; left; rfl
    · right
      have hclast : c.val + 1 = n := by have := c.isLt; omega
      exact ⟨Or.inr hclast, rfl, (matchingPerms_ne_self d.hρR r).symm⟩
    · left; right; dsimp; omega
    · right
      have hc0 : c.val = 0 := by omega
      exact ⟨Or.inl hc0, rfl, (matchingPerms_ne_self d.hρL r).symm⟩

lemma niceCyclePerm_injective {n k : ℕ} (hn : 2 ≤ n) :
    Function.Injective (niceCyclePerm (k := k) hn) := by
  classical
  intro d₁ d₂ heq
  have hH₀ : d₁.H₀ = d₂.H₀ := by
    ext r
    have h0 := congrArg (fun π => (π (⟨0, by omega⟩, r)).1.val) heq
    have h_iff : ∀ d : NiceCycleData n k,
        (niceCyclePerm hn d (⟨0, by omega⟩, r)).1.val = 1 ↔ r ∈ d.H₀ := by
      intro d
      simp only [niceCyclePerm, Equiv.coe_fn_mk]
      have hmem : r ∈ d.H₀.image (prefixProd d.ρ 0 (by omega)) ↔ r ∈ d.H₀ := by
        simp [prefixProd_zero]
      by_cases hr : r ∈ d.H₀.image (prefixProd d.ρ 0 (by omega))
      · have h1 : 0 + 1 < n := by omega
        simp [hr, h1, hmem.mp hr]
      · simp [hr, mt hmem.mpr hr]
    rw [← h_iff d₁, h0, h_iff d₂]
  have hρL : d₁.ρL = d₂.ρL := by
    have hinv1 := matchingPerms_sq_eq_one d₁.hρL
    have hinv2 := matchingPerms_sq_eq_one d₂.hρL
    apply Equiv.ext; intro r
    by_cases hr : r ∈ d₁.H₀
    · have hr' : d₁.ρL r ∉ d₁.H₀ := (d₁.hH₀ r).mp hr
      have hr2' : d₁.ρL r ∉ d₂.H₀ := hH₀ ▸ hr'
      have hval := congrArg (fun π => (π (⟨0, by omega⟩, d₁.ρL r)).2) heq
      have h1 : (niceCyclePerm hn d₁ (⟨0, by omega⟩, d₁.ρL r)).2 = d₁.ρL (d₁.ρL r) := by
        simp only [niceCyclePerm, Equiv.coe_fn_mk]
        have hm : d₁.ρL r ∉ d₁.H₀.image (prefixProd d₁.ρ 0 (by omega)) := by
          simpa [prefixProd_zero] using hr'
        simp [hm]
      have h2 : (niceCyclePerm hn d₂ (⟨0, by omega⟩, d₁.ρL r)).2 = d₂.ρL (d₁.ρL r) := by
        simp only [niceCyclePerm, Equiv.coe_fn_mk]
        have hm : d₁.ρL r ∉ d₂.H₀.image (prefixProd d₂.ρ 0 (by omega)) := by
          simpa [prefixProd_zero] using hr2'
        simp [hm]
      rw [h1, h2] at hval
      have hrr : d₁.ρL (d₁.ρL r) = r := by change (d₁.ρL * d₁.ρL) r = r; rw [hinv1]; rfl
      rw [hrr] at hval
      have := congrArg d₂.ρL hval
      have hrr2 : d₂.ρL (d₂.ρL (d₁.ρL r)) = d₁.ρL r := by
        change (d₂.ρL * d₂.ρL) _ = _; rw [hinv2]; rfl
      rw [hrr2] at this
      exact this.symm
    · have hr2 : r ∉ d₂.H₀ := hH₀ ▸ hr
      have hval := congrArg (fun π => (π (⟨0, by omega⟩, r)).2) heq
      have h1 : (niceCyclePerm hn d₁ (⟨0, by omega⟩, r)).2 = d₁.ρL r := by
        simp only [niceCyclePerm, Equiv.coe_fn_mk]
        have hm : r ∉ d₁.H₀.image (prefixProd d₁.ρ 0 (by omega)) := by
          simpa [prefixProd_zero] using hr
        simp [hm]
      have h2 : (niceCyclePerm hn d₂ (⟨0, by omega⟩, r)).2 = d₂.ρL r := by
        simp only [niceCyclePerm, Equiv.coe_fn_mk]
        have hm : r ∉ d₂.H₀.image (prefixProd d₂.ρ 0 (by omega)) := by
          simpa [prefixProd_zero] using hr2
        simp [hm]
      rw [h1, h2] at hval; exact hval
  have hρ : d₁.ρ = d₂.ρ := by
    funext i
    -- Prove `d₁.ρ j = d₂.ρ j` by strong induction on `j.val`!
    suffices ∀ (m : ℕ) (hm : m < n - 1), d₁.ρ ⟨m, hm⟩ = d₂.ρ ⟨m, hm⟩ from
      this i.val i.isLt
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      have hpf : prefixProd d₁.ρ m (by omega) = prefixProd d₂.ρ m (by omega) := by
        rw [← segProd_zero_eq_prefixProd, ← segProd_zero_eq_prefixProd]
        exact segProd_congr (by omega) fun j _ hj => ih j.val hj j.isLt
      have hHm : d₁.H₀.image (prefixProd d₁.ρ m (by omega)) =
          d₂.H₀.image (prefixProd d₂.ρ m (by omega)) := by rw [hH₀, hpf]
      apply Equiv.ext; intro r
      by_cases hr : r ∈ d₁.H₀.image (prefixProd d₁.ρ m (by omega))
      · have hr2 : r ∈ d₂.H₀.image (prefixProd d₂.ρ m (by omega)) := hHm ▸ hr
        have hval := congrArg (fun π => (π (⟨m, by omega⟩, r)).2) heq
        have h1 : (niceCyclePerm hn d₁ (⟨m, by omega⟩, r)).2 = d₁.ρ ⟨m, hm⟩ r := by
          simp only [niceCyclePerm, Equiv.coe_fn_mk]
          have hlt : m + 1 < n := by omega
          simp [hr, hlt]
        have h2 : (niceCyclePerm hn d₂ (⟨m, by omega⟩, r)).2 = d₂.ρ ⟨m, hm⟩ r := by
          simp only [niceCyclePerm, Equiv.coe_fn_mk]
          have hlt : m + 1 < n := by omega
          simp [hr2, hlt]
        rw [h1, h2] at hval; exact hval
      · have hr2 : r ∉ d₂.H₀.image (prefixProd d₂.ρ m (by omega)) := hHm ▸ hr
        have heq_inv : (niceCyclePerm hn d₁)⁻¹ = (niceCyclePerm hn d₂)⁻¹ := by rw [heq]
        have hval := congrArg (fun π => (π (⟨m, by omega⟩, r)).2) heq_inv
        have h1 : ((niceCyclePerm hn d₁)⁻¹ (⟨m, by omega⟩, r)).2 = d₁.ρ ⟨m, hm⟩ r := by
          simp only [niceCyclePerm, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk]
          have hlt : m + 1 < n := by omega
          simp [hr, hlt]
        have h2 : ((niceCyclePerm hn d₂)⁻¹ (⟨m, by omega⟩, r)).2 = d₂.ρ ⟨m, hm⟩ r := by
          simp only [niceCyclePerm, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk]
          have hlt : m + 1 < n := by omega
          simp [hr2, hlt]
        rw [h1, h2] at hval; exact hval
  have hρR : d₁.ρR = d₂.ρR := by
    have hinv1 := matchingPerms_sq_eq_one d₁.hρR
    have hinv2 := matchingPerms_sq_eq_one d₂.hρR
    have hHlast : d₁.H₀.image (prefixProd d₁.ρ (n - 1) le_rfl) =
        d₂.H₀.image (prefixProd d₂.ρ (n - 1) le_rfl) := by rw [hH₀, hρ]
    apply Equiv.ext; intro r
    by_cases hr : r ∈ d₁.H₀.image (prefixProd d₁.ρ (n - 1) le_rfl)
    · have hr2 : r ∈ d₂.H₀.image (prefixProd d₂.ρ (n - 1) le_rfl) := hHlast ▸ hr
      have hval := congrArg (fun π => (π (⟨n - 1, by omega⟩, r)).2) heq
      have hnot : ¬ (n - 1 + 1 < n) := by omega
      have h1 : (niceCyclePerm hn d₁ (⟨n - 1, by omega⟩, r)).2 = d₁.ρR r := by
        simp only [niceCyclePerm, Equiv.coe_fn_mk]; simp [hr, hnot]
      have h2 : (niceCyclePerm hn d₂ (⟨n - 1, by omega⟩, r)).2 = d₂.ρR r := by
        simp only [niceCyclePerm, Equiv.coe_fn_mk]; simp [hr2, hnot]
      rw [h1, h2] at hval; exact hval
    · have hr2 : r ∉ d₂.H₀.image (prefixProd d₂.ρ (n - 1) le_rfl) := hHlast ▸ hr
      have heq_inv : (niceCyclePerm hn d₁)⁻¹ = (niceCyclePerm hn d₂)⁻¹ := by rw [heq]
      have hval := congrArg (fun π => (π (⟨n - 1, by omega⟩, r)).2) heq_inv
      have hnot : ¬ (n - 1 + 1 < n) := by omega
      have h1 : ((niceCyclePerm hn d₁)⁻¹ (⟨n - 1, by omega⟩, r)).2 = d₁.ρR r := by
        simp only [niceCyclePerm, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk]; simp [hr, hnot]
      have h2 : ((niceCyclePerm hn d₂)⁻¹ (⟨n - 1, by omega⟩, r)).2 = d₂.ρR r := by
        simp only [niceCyclePerm, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk]; simp [hr2, hnot]
      rw [h1, h2] at hval; exact hval
  cases d₁; cases d₂; simp only [NiceCycleData.mk.injEq] at *; exact ⟨hρL, hH₀, hρ, hρR⟩

/-- Exact count of valid transversals `H₀` for a fixed matching `ρL ∈ matchingPerms k`: `2^k`. -/
lemma card_transversals {k : ℕ} {ρL : Perm (Fin (2 * k))} (hρL : ρL ∈ matchingPerms k) :
    (Finset.univ.filter fun H₀ : Finset (Fin (2 * k)) =>
      IsMatchingTransversal ρL H₀).card = 2 ^ k := by
  classical
  -- Choose canonical representatives `Reps := {r | r < ρL r}` of the `k` orbits of `ρL`!
  let Reps : Finset (Fin (2 * k)) := Finset.univ.filter fun r => r < ρL r
  have hinv := matchingPerms_sq_eq_one hρL
  have hReps_card : Reps.card = k := by
    have hbij : Reps.image ρL = Repsᶜ := by
      ext x
      simp only [Reps, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl, not_lt]
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hrr : ρL (ρL r) = r := by change (ρL * ρL) r = r; rw [hinv]; rfl
        rw [hrr]; exact le_of_lt hr
      · intro hx
        have hne : ρL x ≠ x := matchingPerms_ne_self hρL x
        have hlt : ρL x < x := lt_of_le_of_ne hx hne
        have hxx : ρL (ρL x) = x := by change (ρL * ρL) x = x; rw [hinv]; rfl
        exact ⟨ρL x, by rwa [hxx], hxx⟩
    have hc := Finset.card_add_card_compl Reps
    rw [← hbij, Finset.card_image_of_injective _ ρL.injective, Fintype.card_fin] at hc
    omega
  -- Biject transversals with subsets of `Reps` (`H₀ ↦ H₀ ∩ Reps`)!
  suffices hcard_eq : (Finset.univ.filter fun H₀ : Finset (Fin (2 * k)) =>
      IsMatchingTransversal ρL H₀).card = Reps.powerset.card by
    rw [hcard_eq, Finset.card_powerset, hReps_card]
  refine Finset.card_bij (fun H₀ _ => H₀ ∩ Reps) ?_ ?_ ?_
  · intro H₀ _; rw [Finset.mem_powerset]; exact Finset.inter_subset_right
  · intro H₁ h₁ H₂ h₂ heq
    have ht1 := (Finset.mem_filter.mp h₁).2
    have ht2 := (Finset.mem_filter.mp h₂).2
    ext r
    by_cases hr : r ∈ Reps
    · have hmem : ∀ H : Finset (Fin (2 * k)), r ∈ H ↔ r ∈ H ∩ Reps := fun H => by
        simp [hr]
      rw [hmem H₁, heq, ← hmem H₂]
    · have hρr : ρL r ∈ Reps := by
        simp only [Reps, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr ⊢
        have hrr : ρL (ρL r) = r := by change (ρL * ρL) r = r; rw [hinv]; rfl
        rw [hrr]
        exact lt_of_le_of_ne hr (matchingPerms_ne_self hρL r)
      rw [ht1 r, ht2 r]
      have hmem : ∀ H : Finset (Fin (2 * k)), ρL r ∈ H ↔ ρL r ∈ H ∩ Reps := fun H => by
        simp [hρr]
      rw [hmem H₁, heq, ← hmem H₂]
  · intro S hS
    rw [Finset.mem_powerset] at hS
    let H₀ : Finset (Fin (2 * k)) := S ∪ (Reps \ S).image ρL
    have hH₀_trans : IsMatchingTransversal ρL H₀ := by
      intro r
      have hrr : ρL (ρL r) = r := by change (ρL * ρL) r = r; rw [hinv]; rfl
      have hdisj : ∀ x ∈ Reps, ρL x ∉ Reps := by
        intro x hx hρx
        simp only [Reps, Finset.mem_filter, Finset.mem_univ, true_and] at hx hρx
        rw [hrr] at *
        have : ρL (ρL x) = x := by change (ρL * ρL) x = x; rw [hinv]; rfl
        rw [this] at hρx; exact lt_asymm hx hρx
      by_cases hr : r ∈ Reps
      · have hnotR : ρL r ∉ Reps := hdisj r hr
        have h1 : r ∈ H₀ ↔ r ∈ S := by
          simp only [H₀, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
          constructor
          · rintro (h | ⟨x, ⟨hx, _⟩, hxr⟩)
            · exact h
            · exfalso; exact hdisj x hx (hxr ▸ hr)
          · exact Or.inl
        have h2 : ρL r ∈ H₀ ↔ r ∉ S := by
          simp only [H₀, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
          constructor
          · rintro (h | ⟨x, ⟨_, hxn⟩, hxr⟩)
            · exfalso; exact hnotR (hS h)
            · rwa [← ρL.injective hxr]
          · intro hnr; right; exact ⟨r, ⟨hr, hnr⟩, rfl⟩
        rw [h1, h2, not_not]
      · have hρr : ρL r ∈ Reps := by
          simp only [Reps, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr ⊢
          rw [hrr]; exact lt_of_le_of_ne hr (matchingPerms_ne_self hρL r)
        have h1 : ρL r ∈ H₀ ↔ ρL r ∈ S := by
          simp only [H₀, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
          constructor
          · rintro (h | ⟨x, ⟨hx, _⟩, hxr⟩)
            · exact h
            · exfalso; exact hdisj x hx (hxr ▸ hρr)
          · exact Or.inl
        have h2 : r ∈ H₀ ↔ ρL r ∉ S := by
          simp only [H₀, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
          constructor
          · rintro (h | ⟨x, ⟨_, hxn⟩, hxr⟩)
            · exfalso; exact hr (hS h)
            · have hxx : ρL (ρL x) = x := by change (ρL * ρL) x = x; rw [hinv]; rfl
              have : x = ρL r := by rw [← hxr, hxx]
              rwa [← this]
          · intro hnr; right; exact ⟨ρL r, ⟨hρr, hnr⟩, hrr⟩
        rw [h1, h2]
    refine ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH₀_trans⟩, ?_⟩
    ext r
    simp only [Finset.mem_inter, H₀, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨h | ⟨x, ⟨hx, _⟩, rfl⟩, hr⟩
      · exact h
      · exfalso
        simp only [Reps, Finset.mem_filter, Finset.mem_univ, true_and] at hx hr
        have hxx : ρL (ρL x) = x := by change (ρL * ρL) x = x; rw [hinv]; rfl
        rw [hxx] at hr; exact lt_asymm hx hr
    · intro hr; exact ⟨Or.inl hr, hS hr⟩

/-- Exact count of valid closing matchings `ρR` for `(ρL, H₀, ρ)`: `(k - 1)!` (`st.tex:127`). -/
lemma card_valid_rhoR {n k : ℕ} (hk : 1 ≤ k)
    (ρL : Perm (Fin (2 * k))) (hρL : ρL ∈ matchingPerms k)
    (H₀ : Finset (Fin (2 * k))) (hH₀ : IsMatchingTransversal ρL H₀)
    (ρ : Fin (n - 1) → Perm (Fin (2 * k))) :
    Nat.card {ρR : Perm (Fin (2 * k)) //
      ρR ∈ matchingPerms k ∧
      IsMatchingTransversal ((layerProd ρ)⁻¹ * ρR * layerProd ρ) H₀ ∧
      ∀ r₁ ∈ H₀, ∀ r₂ ∈ H₀,
        (ρL * ((layerProd ρ)⁻¹ * ρR * layerProd ρ)).SameCycle r₁ r₂} = (k - 1)! := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set P := layerProd ρ
  have hH₀_card : H₀.card = k := card_transversal_eq hH₀
  let eH : Fin k ≃ H₀ := (Fintype.equivFinOfCardEq (by simp [hH₀_card])).symm
  have hL_inv : ρL⁻¹ = ρL := inv_eq_of_mul_eq_one_right (matchingPerms_sq_eq_one hρL)
  have hL_sq : ∀ x, ρL (ρL x) = x := fun x => by
    change (ρL * ρL) x = x; rw [matchingPerms_sq_eq_one hρL]; rfl
  -- Biject valid `ρR` with `τ ∈ singleCyclePerms k` via `τ i = eH.symm ((ρL * σR) (eH i))`!
  rw [← card_singleCyclePerms hk]
  -- Inverse map: given `τ ∈ singleCyclePerms k`, define `σR` sending `eH i ↦ ρL (eH (τ i))` and
  -- `ρL (eH i) ↦ eH (τ⁻¹ i)`!
  let toSigmaR (τ : Perm (Fin k)) : Perm (Fin (2 * k)) :=
    { toFun := fun x =>
        if hx : x ∈ H₀ then ρL (eH (τ (eH.symm ⟨x, hx⟩))).1
        else (eH (τ⁻¹ (eH.symm ⟨ρL x, by by_contra h; exact hx ((hH₀ x).mpr h)⟩))).1
      invFun := fun x =>
        if hx : x ∈ H₀ then ρL (eH (τ (eH.symm ⟨x, hx⟩))).1
        else (eH (τ⁻¹ (eH.symm ⟨ρL x, by by_contra h; exact hx ((hH₀ x).mpr h)⟩))).1
      left_inv := fun x => by
        by_cases hx : x ∈ H₀
        · simp only [hx, ↓reduceDIte]
          have hnot : ρL (eH (τ (eH.symm ⟨x, hx⟩))).1 ∉ H₀ :=
            (hH₀ _).mp (eH (τ (eH.symm ⟨x, hx⟩))).2
          simp only [hnot, ↓reduceDIte, hL_sq]
          have : (⟨(eH (τ (eH.symm ⟨x, hx⟩))).1, (eH (τ (eH.symm ⟨x, hx⟩))).2⟩ : H₀) =
              eH (τ (eH.symm ⟨x, hx⟩)) := rfl
          simp [this]
        · simp only [hx, ↓reduceDIte]
          have hy : (eH (τ⁻¹ (eH.symm ⟨ρL x, by by_contra h; exact hx ((hH₀ x).mpr h)⟩))).1 ∈ H₀ :=
            (eH _).2
          simp only [hy, ↓reduceDIte]
          have hsub : (⟨(eH (τ⁻¹ (eH.symm ⟨ρL x, by by_contra h; exact hx ((hH₀ x).mpr h)⟩))).1,
              hy⟩ : H₀) =
              eH (τ⁻¹ (eH.symm ⟨ρL x, by by_contra h; exact hx ((hH₀ x).mpr h)⟩)) := rfl
          rw [hsub, Equiv.symm_apply_apply, perm_apply_inv, Equiv.apply_symm_apply, hL_sq]
      right_inv := fun x => by
        by_cases hx : x ∈ H₀
        · simp only [hx, ↓reduceDIte]
          have hnot : ρL (eH (τ (eH.symm ⟨x, hx⟩))).1 ∉ H₀ :=
            (hH₀ _).mp (eH (τ (eH.symm ⟨x, hx⟩))).2
          simp only [hnot, ↓reduceDIte, hL_sq]
          have : (⟨(eH (τ (eH.symm ⟨x, hx⟩))).1, (eH (τ (eH.symm ⟨x, hx⟩))).2⟩ : H₀) =
              eH (τ (eH.symm ⟨x, hx⟩)) := rfl
          simp [this]
        · simp only [hx, ↓reduceDIte]
          have hy : (eH (τ⁻¹ (eH.symm ⟨ρL x, by by_contra h; exact hx ((hH₀ x).mpr h)⟩))).1 ∈ H₀ :=
            (eH _).2
          simp only [hy, ↓reduceDIte]
          have hsub : (⟨(eH (τ⁻¹ (eH.symm ⟨ρL x, by by_contra h; exact hx ((hH₀ x).mpr h)⟩))).1,
              hy⟩ : H₀) =
              eH (τ⁻¹ (eH.symm ⟨ρL x, by by_contra h; exact hx ((hH₀ x).mpr h)⟩)) := rfl
          rw [hsub, Equiv.symm_apply_apply, perm_apply_inv, Equiv.apply_symm_apply, hL_sq] }
  symm
  refine Finset.card_bij (fun τ _ => P * toSigmaR τ * P⁻¹) ?_ ?_ ?_
  · intro τ hτ
    set σR := toSigmaR τ
    have hconj : P⁻¹ * (P * σR * P⁻¹) * P = σR := by group
    have hσR_trans : IsMatchingTransversal σR H₀ := by
      intro x
      by_cases hx : x ∈ H₀
      · simp only [hx, true_iff, σR, toSigmaR, Equiv.coe_fn_mk, ↓reduceDIte]
        exact (hH₀ _).mp (eH _).2
      · simp only [hx, false_iff, not_not, σR, toSigmaR, Equiv.coe_fn_mk, ↓reduceDIte]
        exact (eH _).2
    have hσR_match : σR ∈ matchingPerms k := by
      rw [mem_matchingPerms_iff_sq_and_no_fixed]
      refine ⟨Equiv.ext fun x => ?_, fun x hx => ?_⟩
      · change σR (σR x) = x
        exact (toSigmaR τ).left_inv x
      · have h1 := hσR_trans x
        rw [hx] at h1; tauto
    have hR_match : P * σR * P⁻¹ ∈ matchingPerms k := matchingPerms_conj P hσR_match
    have hLσR_H₀ : ∀ i : Fin k, (ρL * σR) (eH i).1 = (eH (τ i)).1 := by
      intro i
      simp only [Equiv.Perm.mul_apply, σR, toSigmaR, Equiv.coe_fn_mk, (eH i).2, ↓reduceDIte, hL_sq]
      have : (⟨(eH i).1, (eH i).2⟩ : H₀) = eH i := rfl
      simp [this]
    have hLσR_zpow : ∀ (z : ℤ) (i : Fin k), ((ρL * σR) ^ z) (eH i).1 = (eH ((τ ^ z) i)).1 := by
      intro z
      induction z using Int.induction_on with
      | zero => intro i; simp
      | succ m ih =>
        intro i
        rw [add_comm (m : ℤ) 1, zpow_one_add, zpow_one_add]
        change (ρL * σR) (((ρL * σR) ^ (m : ℤ)) (eH i).1) = _
        rw [ih i, hLσR_H₀]; rfl
      | pred m ih =>
        intro i
        rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one, zpow_add,
          zpow_neg_one]
        change (ρL * σR)⁻¹ (((ρL * σR) ^ (-(m : ℤ))) (eH i).1) = _
        rw [ih i]
        apply (ρL * σR).injective
        rw [perm_apply_inv, hLσR_H₀, Equiv.Perm.mul_apply, perm_apply_inv]
    have htr_conj : IsMatchingTransversal (P⁻¹ * (P * σR * P⁻¹) * P) H₀ := by
      rw [hconj]; exact hσR_trans
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_match, htr_conj, ?_⟩
    rw [hconj]
    intro r₁ hr₁ r₂ hr₂
    obtain ⟨z, hz⟩ := (mem_singleCyclePerms_iff_sameCycle hk).mp hτ (eH.symm ⟨r₁, hr₁⟩)
      (eH.symm ⟨r₂, hr₂⟩)
    refine ⟨z, ?_⟩
    have h1 : (eH (eH.symm ⟨r₁, hr₁⟩)).1 = r₁ := congrArg Subtype.val (eH.apply_symm_apply _)
    have h2 : (eH (eH.symm ⟨r₂, hr₂⟩)).1 = r₂ := congrArg Subtype.val (eH.apply_symm_apply _)
    rw [← h1, hLσR_zpow z, hz, h2]
  · intro τ₁ _ τ₂ _ heq
    have hσ : toSigmaR τ₁ = toSigmaR τ₂ := by
      have := congrArg (fun x => P⁻¹ * x * P) heq
      simpa [mul_assoc] using this
    apply Equiv.ext; intro i
    have hi := congrArg (fun σ => ρL (σ (eH i).1)) hσ
    simp only [toSigmaR, Equiv.coe_fn_mk, (eH i).2, ↓reduceDIte, hL_sq] at hi
    have hfin : (⟨(eH i).1, (eH i).2⟩ : H₀) = eH i := rfl
    simp only [hfin, Equiv.symm_apply_apply] at hi
    exact eH.injective (Subtype.ext hi)
  · intro ρR hρR
    obtain ⟨hRm, hRtr, hRcyc⟩ := (Finset.mem_filter.mp hρR).2
    set σR := P⁻¹ * ρR * P
    have hσR_sq : ∀ x, σR (σR x) = x := by
      have hsq := matchingPerms_sq_eq_one hRm
      intro x
      have : σR * σR = 1 := by
        dsimp only [σR]
        calc (P⁻¹ * ρR * P) * (P⁻¹ * ρR * P) = P⁻¹ * (ρR * ρR) * P := by group
          _ = 1 := by rw [hsq]; group
      change (σR * σR) x = x; rw [this]; rfl
    have hmaps : ∀ x ∈ H₀, (ρL * σR) x ∈ H₀ := fun x hx => by
      by_contra hnr; exact (hRtr x).mp hx ((hH₀ (σR x)).mpr hnr)
    have hmaps_inv : ∀ x ∈ H₀, (ρL * σR)⁻¹ x ∈ H₀ := fun x hx => by
      have hσR_inv : σR⁻¹ = σR := inv_eq_of_mul_eq_one_right (Equiv.ext hσR_sq)
      rw [mul_inv_rev, hL_inv, hσR_inv, Equiv.Perm.mul_apply]
      by_contra hnr; exact (hH₀ x).mp hx ((hRtr (ρL x)).mpr hnr)
    let τ : Perm (Fin k) :=
      { toFun := fun i => eH.symm ⟨(ρL * σR) (eH i).1, hmaps _ (eH i).2⟩
        invFun := fun i => eH.symm ⟨(ρL * σR)⁻¹ (eH i).1, hmaps_inv _ (eH i).2⟩
        left_inv := fun i => by simp
        right_inv := fun i => by simp }
    have hτ_zpow : ∀ (z : ℤ) (i : Fin k), (eH ((τ ^ z) i)).1 = ((ρL * σR) ^ z) (eH i).1 := by
      intro z
      induction z using Int.induction_on with
      | zero => intro i; simp
      | succ m ih =>
        intro i
        rw [add_comm (m : ℤ) 1, zpow_one_add, zpow_one_add]
        change (eH (τ ((τ ^ (m : ℤ)) i))).1 = (ρL * σR) (((ρL * σR) ^ (m : ℤ)) (eH i).1)
        simp only [τ, Equiv.coe_fn_mk, Equiv.apply_symm_apply, ih i]
      | pred m ih =>
        intro i
        rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one, zpow_add,
          zpow_neg_one]
        change (eH (τ⁻¹ ((τ ^ (-(m : ℤ))) i))).1 = (ρL * σR)⁻¹ (((ρL * σR) ^ (-(m : ℤ))) (eH i).1)
        simp only [τ, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk]
        change (eH (eH.symm ⟨(ρL * σR)⁻¹ (eH ((τ ^ (-(m : ℤ))) i)).1, _⟩)).1 = _
        rw [Equiv.apply_symm_apply]
        exact congrArg (fun x => (ρL * σR)⁻¹ x) (ih i)
    have hτ_sc : τ ∈ singleCyclePerms k := by
      rw [mem_singleCyclePerms_iff_sameCycle hk]
      intro i j
      obtain ⟨z, hz⟩ := hRcyc (eH i).1 (eH i).2 (eH j).1 (eH j).2
      exact ⟨z, eH.injective (Subtype.ext ((hτ_zpow z i).trans hz))⟩
    refine ⟨τ, hτ_sc, ?_⟩
    suffices hσ : toSigmaR τ = σR by
      rw [hσ]; dsimp only [σR]; group
    apply Equiv.ext; intro x
    by_cases hx : x ∈ H₀
    · simp only [toSigmaR, Equiv.coe_fn_mk, hx, ↓reduceDIte, τ, Equiv.apply_symm_apply,
        Equiv.Perm.mul_apply, hL_sq]
    · simp only [toSigmaR, Equiv.coe_fn_mk, hx, ↓reduceDIte, τ, Equiv.Perm.inv_def,
        Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
      have hσR_inv : σR⁻¹ = σR := inv_eq_of_mul_eq_one_right (Equiv.ext hσR_sq)
      change (ρL * σR)⁻¹ (ρL x) = σR x
      rw [mul_inv_rev, hL_inv, hσR_inv, Equiv.Perm.mul_apply, hL_sq]

/-- Exact cardinality of `NiceCycleData n k`: `2 * ((2k)!)^{n - 1} * (2k - 1)!` (`st.tex:78`). -/
theorem card_niceCycleData {n k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (NiceCycleData n k) = 2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! := by
  classical
  -- Pack `NiceCycleData n k` as a sigma over `(ρL, H₀, ρ, ρR)`!
  let T1 := {ρL : Perm (Fin (2 * k)) // ρL ∈ matchingPerms k}
  let T2 (a : T1) := {H₀ : Finset (Fin (2 * k)) // IsMatchingTransversal a.1 H₀}
  let T3 := Fin (n - 1) → Perm (Fin (2 * k))
  let T4 (a : T1) (b : T2 a) (ρ : T3) :=
    {ρR : Perm (Fin (2 * k)) //
      ρR ∈ matchingPerms k ∧
      IsMatchingTransversal ((layerProd ρ)⁻¹ * ρR * layerProd ρ) b.1 ∧
      ∀ r₁ ∈ b.1, ∀ r₂ ∈ b.1, (a.1 * ((layerProd ρ)⁻¹ * ρR * layerProd ρ)).SameCycle r₁ r₂}
  let e : NiceCycleData n k ≃ Σ (a : T1) (b : T2 a) (ρ : T3), T4 a b ρ :=
    { toFun := fun d => ⟨⟨d.ρL, d.hρL⟩, ⟨d.H₀, d.hH₀⟩, d.ρ, ⟨d.ρR, d.hρR, d.hR_trans, d.hcyc⟩⟩
      invFun := fun ⟨⟨ρL, h1⟩, ⟨H₀, h2⟩, ρ, ⟨ρR, h3, h4, h5⟩⟩ => ⟨ρL, H₀, ρ, ρR, h1, h2, h3, h4, h5⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_sigma]
  have h4 : ∀ (a : T1) (b : T2 a) (ρ : T3), Fintype.card (T4 a b ρ) = (k - 1)! := fun a b ρ => by
    rw [← Nat.card_eq_fintype_card]; exact card_valid_rhoR hk a.1 a.2 b.1 b.2 ρ
  have h2 : ∀ (a : T1), Fintype.card (T2 a) = 2 ^ k := fun a => by
    rw [Fintype.card_subtype]; exact card_transversals a.2
  have h1 : Fintype.card T1 = (2 * k - 1)‼ := by
    rw [Fintype.card_coe]; exact card_matchingPerms hk
  have h3 : Fintype.card T3 = ((2 * k)!) ^ (n - 1) := by
    simp [T3, Fintype.card_perm, Fintype.card_fin]
  simp_rw [h4, Finset.sum_const, Finset.card_univ, smul_eq_mul, h3, h2]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, h1]
  -- Check `(2k - 1)!! * (2^k * (((2k)!)^{n-1} * (k - 1)!)) = 2 * ((2k)!)^{n-1} * (2k - 1)!`!
  have h2k_even : 2 ^ (k - 1) * (k - 1)! = (2 * (k - 1))‼ := by
    clear e T1 T2 T3 T4 h1 h2 h3 h4
    set m := k - 1
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : 2 * (m + 1) = (2 * m) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two, pow_succ, Nat.factorial_succ]
      calc 2 ^ m * 2 * ((m + 1) * m !) = (2 * m + 2) * (2 ^ m * m !) := by ring
        _ = (2 * m + 2) * (2 * m)‼ := by rw [ih]
  have hprod_df : (2 * k - 1)‼ * (2 * (k - 1))‼ = (2 * k - 1)! := by
    have haux : ∀ m : ℕ, (2 * m + 1)‼ * (2 * m)‼ = (2 * m + 1)! := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have ha : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        have hb : 2 * (m + 1) = (2 * m) + 2 := by omega
        rw [ha, hb, Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two,
          Nat.factorial_succ, Nat.factorial_succ]
        calc ((2 * m + 1) + 2) * (2 * m + 1)‼ * ((2 * m + 2) * (2 * m)‼)
            = (2 * m + 3) * (2 * m + 2) * ((2 * m + 1)‼ * (2 * m)‼) := by ring
          _ = (2 * m + 3) * (2 * m + 2) * (2 * m + 1)! := by rw [ih]
          _ = (2 * m + 2 + 1) * ((2 * m + 1 + 1) * (2 * m + 1)!) := by ring
    have h1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [h1]
    exact haux (k - 1)
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, _root_.pow_succ']
  calc (2 * k - 1)‼ * (2 ^ k * (((2 * k)!) ^ (n - 1) * (k - 1)!))
      = 2 * ((2 * k)!) ^ (n - 1) * ((2 * k - 1)‼ * (2 ^ (k - 1) * (k - 1)!)) := by rw [h2k]; ring
    _ = 2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! := by rw [h2k_even, hprod_df]


end Papers.arxiv_2512_23121
