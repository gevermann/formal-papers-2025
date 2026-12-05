module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Bhanja, Asaf Petruschka,
   "Near-Optimal Vertex Fault-Tolerant Labels for Steiner Connectivity", arXiv:2506.23215,
   https://arxiv.org/abs/2506.23215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2506_23215.Defs
public import Papers.arxiv_2506_23215.ForestUtils

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.Linarith

/-!
# Duan–Pettie Steiner Forest Decomposition (`thm:Decomp`)

This module gives a completely unconditional Lean 4 proof under standard Lean axioms of the
Duan–Pettie (SODA 2020) Steiner forest decomposition theorem (`thm:Decomp`, `main.tex:462-475`).

The proof follows a Fürer–Raghavachari witness-tree augmentation argument on a pruned Steiner
forest `T` minimizing total excess degree `∑ v, (T.degree v - r)` above the threshold `r ≥ 3`:
1. `AugTree`: witness trees recording sequences of edge-by-path swaps confined to pairwise-disjoint
   `T`-regions.
2. `extractShortcut` and `exists_disjoint_augTree`: strong induction on tree size resolves any
   overlap between internal vertices of bridge paths in an `AugTree`.
3. `execAugTree`: bottom-up execution of a disjoint `AugTree` via `acyclic_replace_edge_by_path`
   strictly decreases the degree of the root while never increasing any vertex degree above
   `max (old degree) r`.
4. `duan_pettie_decomp`: iterative shrinking of the high-degree set `B` from `{v | r ≤ T.degree v}`
   terminates at a decomposition `(T, B)` satisfying Properties 1–3 of Theorem `thm:Decomp`.

## Main results

- `duan_pettie_decomp`: integer-form statement of Theorem `thm:Decomp` (`main.tex:462-475`).
- `duan_pettie_decomp_real`: real-valued corollary matching the exact inequalities
  `|B| < |U| / (r - 2)` and `|B ∩ U| < |U| / (r - 1)` of `main.tex:471`.
-/

public section

namespace Papers.arxiv_2506_23215

open SimpleGraph

section WitnessTree

variable {V : Type*}

/-- A set `C` of vertices is `T`-convex if the unique `T`-path between any two `T`-reachable
vertices of `C` stays inside `C`. -/
private def IsTConvex {T : SimpleGraph V} (hT : T.IsAcyclic) (C : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ C → v ∈ C → ∀ (hr : T.Reachable u v), ∀ z ∈ (acyclicPath hT hr).support, z ∈ C

private theorem isTConvex_univ {T : SimpleGraph V} (hT : T.IsAcyclic) :
    IsTConvex hT Set.univ := fun _ _ _ _ _ _ _ ↦ trivial

private theorem isTConvex_reachableAvoid {T : SimpleGraph V} (hT : T.IsAcyclic)
    (B : Finset V) (v₀ : V) :
    IsTConvex hT {z | ReachableAvoid T B v₀ z} := by
  classical
  intro u v hu hv hr z hz
  have huv : ReachableAvoid T B u v := hu.symm.trans hv
  have hP : ∀ w ∈ (acyclicPath hT hr).support, w ∉ B :=
    (reachableAvoid_iff_acyclicPath hT hr).mp huv
  let p₁ := (acyclicPath hT hr).takeUntil z hz
  have huz : ReachableAvoid T B u z :=
    reachableAvoid_iff.mpr ⟨p₁, fun w hw ↦ hP w (Walk.support_takeUntil_subset_support _ hz hw)⟩
  exact hu.trans huz

private theorem isTConvex_inter {T : SimpleGraph V} (hT : T.IsAcyclic) {C₁ C₂ : Set V}
    (h₁ : IsTConvex hT C₁) (h₂ : IsTConvex hT C₂) :
    IsTConvex hT (C₁ ∩ C₂) :=
  fun _ _ hu hv hr z hz ↦ ⟨h₁ hu.1 hv.1 hr z hz, h₂ hu.2 hv.2 hr z hz⟩

private theorem isTConvex_branch {T : SimpleGraph V} (hT : T.IsAcyclic) {C : Set V}
    (hC : IsTConvex hT C) (w x : V) :
    IsTConvex hT {z ∈ C | ReachableAvoid T {w} x z} :=
  isTConvex_inter hT hC (isTConvex_reachableAvoid hT {w} x)

/-- Every vertex `T`-reachable from an active vertex of `T` is itself active in `T`. -/
private theorem mem_activeVerts_of_reachable [Fintype V] [DecidableEq V] {U : Finset V}
    {T : SimpleGraph V} [DecidableRel T.Adj] {x z : V} (hx : x ∈ activeVerts U T)
    (hr : T.Reachable x z) :
    z ∈ activeVerts U T := by
  by_cases hzx : z = x
  · exact hzx ▸ hx
  · obtain ⟨p⟩ := hr.symm
    cases p with
    | nil => exact (hzx rfl).elim
    | @cons _ b _ hadj _ =>
      rw [mem_activeVerts_iff]
      right
      exact Finset.card_pos.mpr ⟨b, (T.mem_neighborFinset z b).mpr hadj⟩

/-- Witness tree for decreasing the degree of `w` in `T` by executing edge-by-path replacements
confined to the `T`-region `C`. -/
private inductive AugTree [Fintype V] [DecidableEq V] (G T : SimpleGraph V) [DecidableRel T.Adj]
    (U : Finset V) (r : ℕ) (hT : T.IsAcyclic) : Set V → V → Type _ where
  | leaf {C : Set V} {w : V} (hwC : w ∈ C) (hwA : w ∈ activeVerts U T) (hdeg : T.degree w < r) :
      AugTree G T U r hT C w
  | branch {C : Set V} {w x y : V}
      (hwC : w ∈ C) (hwA : w ∈ activeVerts U T) (hdeg : r ≤ T.degree w)
      (hxC : x ∈ C) (hyC : y ∈ C)
      (hxA : x ∈ activeVerts U T) (hyA : y ∈ activeVerts U T)
      (hx_le : T.degree x ≤ r) (hy_le : T.degree y ≤ r)
      (hxy : T.Reachable x y)
      (hw_on : w ∈ (acyclicPath hT hxy).support) (hwx : w ≠ x) (hwy : w ≠ y)
      (Q : G.Walk x y) (hQpath : Q.IsPath)
      (hQint : ∀ z ∈ pathInternal Q, z ∉ activeVerts U T)
      (left : AugTree G T U r hT {z ∈ C | ReachableAvoid T {w} x z} x)
      (right : AugTree G T U r hT {z ∈ C | ReachableAvoid T {w} y z} y) :
      AugTree G T U r hT C w

private def AugTree.size [Fintype V] [DecidableEq V] {G T : SimpleGraph V} [DecidableRel T.Adj]
    {U : Finset V} {r : ℕ} {hT : T.IsAcyclic} {C : Set V} {w : V} : AugTree G T U r hT C w → ℕ
  | .leaf .. => 1
  | .branch (left := l) (right := ri) .. => 1 + l.size + ri.size

private def AugTree.internalVerts [Fintype V] [DecidableEq V] {G T : SimpleGraph V}
    [DecidableRel T.Adj] {U : Finset V} {r : ℕ} {hT : T.IsAcyclic} {C : Set V} {w : V} :
    AugTree G T U r hT C w → Finset V
  | .leaf .. => ∅
  | .branch (Q := Q) (left := l) (right := ri) .. =>
      pathInternal Q ∪ l.internalVerts ∪ ri.internalVerts

private theorem AugTree.not_mem_activeVerts_of_mem_internal [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [DecidableRel T.Adj] {U : Finset V} {r : ℕ} {hT : T.IsAcyclic}
    {C : Set V} {w z : V} (t : AugTree G T U r hT C w) (hz : z ∈ t.internalVerts) :
    z ∉ activeVerts U T := by
  induction t with
  | leaf => simp [AugTree.internalVerts] at hz
  | branch _ _ _ _ _ _ _ _ _ _ _ _ _ Q _ hQint l ri ihl ihr =>
    simp only [AugTree.internalVerts, Finset.mem_union] at hz
    rcases hz with (h1 | h2) | h3
    · exact hQint z h1
    · exact ihl h2
    · exact ihr h3

private def AugTree.IsDisjoint [Fintype V] [DecidableEq V] {G T : SimpleGraph V}
    [DecidableRel T.Adj] {U : Finset V} {r : ℕ} {hT : T.IsAcyclic} {C : Set V} {w : V} :
    AugTree G T U r hT C w → Prop
  | .leaf .. => True
  | .branch (Q := Q) (left := l) (right := ri) .. =>
      l.IsDisjoint ∧ ri.IsDisjoint ∧
      Disjoint (pathInternal Q) l.internalVerts ∧
      Disjoint (pathInternal Q) ri.internalVerts ∧
      Disjoint l.internalVerts ri.internalVerts

private def AugTree.mono [Fintype V] [DecidableEq V] {G T : SimpleGraph V} [DecidableRel T.Adj]
    {U : Finset V} {r : ℕ} {hT : T.IsAcyclic} {C₁ C₂ : Set V} {w : V}
    (t : AugTree G T U r hT C₁ w) (hsub : ∀ z, z ∈ C₁ → z ∈ C₂) : AugTree G T U r hT C₂ w :=
  match t with
  | .leaf hwC hwA hdeg => .leaf (hsub _ hwC) hwA hdeg
  | .branch hwC hwA hdeg hxC hyC hxA hyA hx_le hy_le hxy hw_on hwx hwy Q hQpath hQint l ri =>
      .branch (hsub _ hwC) hwA hdeg (hsub _ hxC) (hsub _ hyC) hxA hyA hx_le hy_le hxy hw_on hwx hwy
        Q hQpath hQint
        (l.mono fun _ hz ↦ ⟨hsub _ hz.1, hz.2⟩)
        (ri.mono fun _ hz ↦ ⟨hsub _ hz.1, hz.2⟩)

private theorem AugTree.size_mono [Fintype V] [DecidableEq V] {G T : SimpleGraph V}
    [DecidableRel T.Adj] {U : Finset V} {r : ℕ} {hT : T.IsAcyclic} {C₁ C₂ : Set V} {w : V}
    (t : AugTree G T U r hT C₁ w) (hsub : ∀ z, z ∈ C₁ → z ∈ C₂) : (t.mono hsub).size = t.size := by
  induction t generalizing C₂ with
  | leaf => rfl
  | branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l ri ihl ihr =>
    simp only [AugTree.mono, AugTree.size]
    rw [ihl, ihr]

private theorem AugTree.internalVerts_mono [Fintype V] [DecidableEq V] {G T : SimpleGraph V}
    [DecidableRel T.Adj] {U : Finset V} {r : ℕ} {hT : T.IsAcyclic} {C₁ C₂ : Set V} {w : V}
    (t : AugTree G T U r hT C₁ w) (hsub : ∀ z, z ∈ C₁ → z ∈ C₂) :
    (t.mono hsub).internalVerts = t.internalVerts := by
  induction t generalizing C₂ with
  | leaf => rfl
  | branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l ri ihl ihr =>
    simp only [AugTree.mono, AugTree.internalVerts]
    rw [ihl, ihr]

/-- For a simple path `Q : G.Walk x y` and `z ∈ pathInternal Q`, `y` does not lie in
`(Q.takeUntil z hz).support`. -/
private theorem end_not_mem_takeUntil_of_ne [DecidableEq V] {G : SimpleGraph V} {x y z : V}
    {Q : G.Walk x y} (hQ : Q.IsPath) (hz : z ∈ Q.support) (hzy : z ≠ y) :
    y ∉ (Q.takeUntil z hz).support := by
  have hspec := Walk.take_spec Q hz
  have hsupp : Q.support = (Q.takeUntil z hz).support ++ (Q.dropUntil z hz).support.tail := by
    rw [← Walk.support_append, hspec]
  have hnd : Q.support.Nodup := hQ.support_nodup
  rw [hsupp, List.nodup_append] at hnd
  have hy_tail : y ∈ (Q.dropUntil z hz).support.tail := by
    cases h : Q.dropUntil z hz with
    | nil => exact (hzy rfl).elim
    | @cons _ b _ _ q' =>
      rw [Walk.support_cons, List.tail_cons]
      exact q'.end_mem_support
  intro hy_take
  exact hnd.2.2 y hy_take y hy_tail rfl

/-- For a simple path `Q : G.Walk x y` and `z ∈ pathInternal Q`, `x` does not lie in
`(Q.dropUntil z hz).support`. -/
private theorem start_not_mem_dropUntil_of_ne [DecidableEq V] {G : SimpleGraph V} {x y z : V}
    {Q : G.Walk x y} (hQ : Q.IsPath) (hz : z ∈ Q.support) (hxz : z ≠ x) :
    x ∉ (Q.dropUntil z hz).support := by
  have hspec := Walk.take_spec Q hz
  have hsupp : Q.support = (Q.takeUntil z hz).support ++ (Q.dropUntil z hz).support.tail := by
    rw [← Walk.support_append, hspec]
  have hnd : Q.support.Nodup := hQ.support_nodup
  rw [hsupp, List.nodup_append] at hnd
  intro hx_drop
  cases h : Q.dropUntil z hz with
  | nil =>
    rw [h, Walk.support_nil, List.mem_singleton] at hx_drop
    exact hxz hx_drop.symm
  | @cons _ b _ _ q' =>
    rw [h, Walk.support_cons, List.mem_cons] at hx_drop
    rcases hx_drop with hxz' | hx_tail
    · exact hxz hxz'.symm
    · have hx_take : x ∈ (Q.takeUntil z hz).support := Walk.start_mem_support _
      have hx_t : x ∈ (Q.dropUntil z hz).support.tail := by
        rw [h, Walk.support_cons, List.tail_cons]
        exact hx_tail
      exact hnd.2.2 x hx_take x hx_t rfl

/-- Given any internal vertex `z ∈ t.internalVerts`, extract a strictly smaller subtree rooted at
some vertex `a ∈ C ∩ activeVerts U T` with `T.degree a ≤ r` and a simple path `R : G.Walk a z`
whose non-`a` vertices all lie in `t.internalVerts`. -/
private theorem extractShortcut [Fintype V] [DecidableEq V] {G T : SimpleGraph V}
    [DecidableRel T.Adj] {U : Finset V} {r : ℕ} {hT : T.IsAcyclic} {C : Set V} {w z : V}
    (t : AugTree G T U r hT C w) (hz : z ∈ t.internalVerts) :
    ∃ (a : V) (_ : a ∈ C) (_ : a ∈ activeVerts U T) (_ : T.degree a ≤ r)
      (ta : AugTree G T U r hT C a) (R : G.Walk a z),
      ta.size < t.size ∧ R.IsPath ∧ ∀ v ∈ R.support, v ≠ a → v ∈ t.internalVerts := by
  induction t with
  | leaf => simp [AugTree.internalVerts] at hz
  | @branch C w x y hwC hwA hdeg hxC hyC hxA hyA hx_le hy_le hxy hw_on hwx hwy
      Q hQpath hQint l ri ihl ihr =>
    simp only [AugTree.internalVerts, Finset.mem_union] at hz
    rcases hz with (hzQ | hzl) | hzr
    · have hz_supp : z ∈ Q.support := ((mem_pathInternal_iff Q).mp hzQ).1
      have hzy : z ≠ y := ((mem_pathInternal_iff Q).mp hzQ).2.2
      refine ⟨x, hxC, hxA, hx_le, l.mono (fun _ h ↦ h.1), Q.takeUntil z hz_supp, ?_,
        hQpath.takeUntil hz_supp, ?_⟩
      · simp only [AugTree.size]
        rw [AugTree.size_mono]
        omega
      · intro v hv hvx
        have hvQ : v ∈ Q.support := Walk.support_takeUntil_subset_support Q hz_supp hv
        have hvy : v ≠ y := fun h ↦ end_not_mem_takeUntil_of_ne hQpath hz_supp hzy (h ▸ hv)
        simp only [AugTree.internalVerts, Finset.mem_union]
        exact Or.inl (Or.inl ((mem_pathInternal_iff Q).mpr ⟨hvQ, hvx, hvy⟩))
    · obtain ⟨a, haC, haA, ha_le, ta, R, hsz, hRp, hRint⟩ := ihl hzl
      refine ⟨a, haC.1, haA, ha_le, ta.mono (fun _ h ↦ h.1), R, ?_, hRp, ?_⟩
      · simp only [AugTree.size]
        rw [AugTree.size_mono]
        omega
      · intro v hv hva
        simp only [AugTree.internalVerts, Finset.mem_union]
        exact Or.inl (Or.inr (hRint v hv hva))
    · obtain ⟨a, haC, haA, ha_le, ta, R, hsz, hRp, hRint⟩ := ihr hzr
      refine ⟨a, haC.1, haA, ha_le, ta.mono (fun _ h ↦ h.1), R, ?_, hRp, ?_⟩
      · simp only [AugTree.size]
        rw [AugTree.size_mono]
        omega
      · intro v hv hva
        simp only [AugTree.internalVerts, Finset.mem_union]
        exact Or.inr (hRint v hv hva)

/-- Every `AugTree` on a `T`-convex region `C` can be shortcut to a disjoint `AugTree` of no
larger size. -/
private theorem exists_disjoint_augTree [Fintype V] [DecidableEq V] {G T : SimpleGraph V}
    [DecidableRel T.Adj] {U : Finset V} {r : ℕ} {hT : T.IsAcyclic} :
    ∀ (m : ℕ) {C : Set V} {w : V}, IsTConvex hT C → ∀ (t : AugTree G T U r hT C w),
      t.size ≤ m → ∃ t' : AugTree G T U r hT C w, t'.IsDisjoint ∧ t'.size ≤ t.size := by
  intro m
  induction m with
  | zero =>
    intro C w _ t hsz
    cases t with
    | leaf => simp [AugTree.size] at hsz
    | branch => simp [AugTree.size] at hsz
  | succ m ih =>
    intro C w hC t hsz
    cases t with
    | leaf hwC hwA hdeg =>
      exact ⟨.leaf hwC hwA hdeg, trivial, le_rfl⟩
    | @branch _ _ x y hwC hwA hdeg hxC hyC hxA hyA hx_le hy_le hxy hw_on hwx hwy
        Q hQpath hQint l ri =>
      have hsz_eq : (AugTree.branch hwC hwA hdeg hxC hyC hxA hyA hx_le hy_le hxy hw_on hwx hwy
          Q hQpath hQint l ri).size = 1 + l.size + ri.size := rfl
      have hCL_conv : IsTConvex hT {z ∈ C | ReachableAvoid T {w} x z} :=
        isTConvex_branch hT hC w x
      have hCR_conv : IsTConvex hT {z ∈ C | ReachableAvoid T {w} y z} :=
        isTConvex_branch hT hC w y
      obtain ⟨l', hl'd, hl'sz⟩ := ih hCL_conv l (by omega)
      obtain ⟨r', hr'd, hr'sz⟩ := ih hCR_conv ri (by omega)
      by_cases hQL : Disjoint (pathInternal Q) l'.internalVerts
      · by_cases hQR : Disjoint (pathInternal Q) r'.internalVerts
        · by_cases hLR : Disjoint l'.internalVerts r'.internalVerts
          · exact ⟨.branch hwC hwA hdeg hxC hyC hxA hyA hx_le hy_le hxy hw_on hwx hwy
              Q hQpath hQint l' r', ⟨hl'd, hr'd, hQL, hQR, hLR⟩, by simp [AugTree.size]; omega⟩
          · -- Case 3: overlap between `l'.internalVerts` and `r'.internalVerts`.
            rw [Finset.not_disjoint_iff] at hLR
            obtain ⟨z, hzl, hzr⟩ := hLR
            obtain ⟨a, haCL, haA, ha_le, ta, R₁, hta_sz, _, hR₁int⟩ := extractShortcut l' hzl
            obtain ⟨c, hcCR, hcA, hc_le, tc, R₂, htc_sz, _, hR₂int⟩ := extractShortcut r' hzr
            let W : G.Walk a c := R₁.append R₂.reverse
            let Q' : G.Walk a c := W.toPath
            have hQ'path : Q'.IsPath := W.toPath.isPath
            have hQ'int : ∀ v ∈ pathInternal Q', v ∉ activeVerts U T := by
              intro v hv
              obtain ⟨hvQ', hva, hvc⟩ := (mem_pathInternal_iff Q').mp hv
              have hvW : v ∈ W.support := Walk.support_toPath_subset_support W hvQ'
              rw [Walk.support_append, List.mem_append] at hvW
              rcases hvW with hvR₁ | hvR₂
              · exact l'.not_mem_activeVerts_of_mem_internal (hR₁int v hvR₁ hva)
              · have hvR₂' : v ∈ R₂.support := by
                  have h1 := List.mem_of_mem_tail hvR₂
                  rwa [Walk.support_reverse, List.mem_reverse] at h1
                exact r'.not_mem_activeVerts_of_mem_internal (hR₂int v hvR₂' hvc)
            obtain ⟨hac, hw_on', hwa, hwc⟩ :=
              mem_acyclicPath_of_split hT hxy hw_on haCL.2 hcCR.2
            let hta' : AugTree G T U r hT {v ∈ C | ReachableAvoid T {w} a v} a :=
              ta.mono fun v hv ↦ ⟨hv.1, haCL.2.symm.trans hv.2⟩
            let htc' : AugTree G T U r hT {v ∈ C | ReachableAvoid T {w} c v} c :=
              tc.mono fun v hv ↦ ⟨hv.1, hcCR.2.symm.trans hv.2⟩
            let t_new : AugTree G T U r hT C w :=
              .branch hwC hwA hdeg haCL.1 hcCR.1 haA hcA ha_le hc_le hac hw_on' hwa hwc
                Q' hQ'path hQ'int hta' htc'
            have ht_new_sz : t_new.size < 1 + l.size + ri.size := by
              simp only [t_new, hta', htc', AugTree.size]
              rw [AugTree.size_mono, AugTree.size_mono]
              omega
            obtain ⟨t', ht'd, ht'sz⟩ := ih hC t_new (by omega)
            exact ⟨t', ht'd, by omega⟩
        · -- Case 2: overlap between `pathInternal Q` and `r'.internalVerts`.
          rw [Finset.not_disjoint_iff] at hQR
          obtain ⟨z, hzQ, hzr⟩ := hQR
          obtain ⟨hz_supp, hzx, hzy⟩ := (mem_pathInternal_iff Q).mp hzQ
          obtain ⟨c, hcCR, hcA, hc_le, tc, R, htc_sz, _, hRint⟩ := extractShortcut r' hzr
          let W : G.Walk x c := (Q.takeUntil z hz_supp).append R.reverse
          let Q' : G.Walk x c := W.toPath
          have hQ'path : Q'.IsPath := W.toPath.isPath
          have hQ'int : ∀ v ∈ pathInternal Q', v ∉ activeVerts U T := by
            intro v hv
            obtain ⟨hvQ', hvx, hvc⟩ := (mem_pathInternal_iff Q').mp hv
            have hvW : v ∈ W.support := Walk.support_toPath_subset_support W hvQ'
            rw [Walk.support_append, List.mem_append] at hvW
            rcases hvW with hvQ₁ | hvR
            · have hvQ : v ∈ Q.support := Walk.support_takeUntil_subset_support Q hz_supp hvQ₁
              have hvy : v ≠ y := fun h ↦ end_not_mem_takeUntil_of_ne hQpath hz_supp hzy (h ▸ hvQ₁)
              exact hQint v ((mem_pathInternal_iff Q).mpr ⟨hvQ, hvx, hvy⟩)
            · have hvR' : v ∈ R.support := by
                have h1 := List.mem_of_mem_tail hvR
                rwa [Walk.support_reverse, List.mem_reverse] at h1
              exact r'.not_mem_activeVerts_of_mem_internal (hRint v hvR' hvc)
          have hxx : ReachableAvoid T {w} x x :=
            ReachableAvoid.refl (by simp [hwx.symm])
          obtain ⟨hxc, hw_on', hwx', hwc⟩ :=
            mem_acyclicPath_of_split hT hxy hw_on hxx hcCR.2
          let htc' : AugTree G T U r hT {v ∈ C | ReachableAvoid T {w} c v} c :=
            tc.mono fun v hv ↦ ⟨hv.1, hcCR.2.symm.trans hv.2⟩
          let t_new : AugTree G T U r hT C w :=
            .branch hwC hwA hdeg hxC hcCR.1 hxA hcA hx_le hc_le hxc hw_on' hwx' hwc
              Q' hQ'path hQ'int l' htc'
          have ht_new_sz : t_new.size < 1 + l.size + ri.size := by
            simp only [t_new, htc', AugTree.size]
            rw [AugTree.size_mono]
            omega
          obtain ⟨t', ht'd, ht'sz⟩ := ih hC t_new (by omega)
          exact ⟨t', ht'd, by omega⟩
      · -- Case 1: overlap between `pathInternal Q` and `l'.internalVerts`.
        rw [Finset.not_disjoint_iff] at hQL
        obtain ⟨z, hzQ, hzl⟩ := hQL
        obtain ⟨hz_supp, hzx, hzy⟩ := (mem_pathInternal_iff Q).mp hzQ
        obtain ⟨a, haCL, haA, ha_le, ta, R, hta_sz, _, hRint⟩ := extractShortcut l' hzl
        let W : G.Walk a y := R.append (Q.dropUntil z hz_supp)
        let Q' : G.Walk a y := W.toPath
        have hQ'path : Q'.IsPath := W.toPath.isPath
        have hQ'int : ∀ v ∈ pathInternal Q', v ∉ activeVerts U T := by
          intro v hv
          obtain ⟨hvQ', hva, hvy⟩ := (mem_pathInternal_iff Q').mp hv
          have hvW : v ∈ W.support := Walk.support_toPath_subset_support W hvQ'
          rw [Walk.support_append, List.mem_append] at hvW
          rcases hvW with hvR | hvQ₂
          · exact l'.not_mem_activeVerts_of_mem_internal (hRint v hvR hva)
          · have hvQ₂' : v ∈ (Q.dropUntil z hz_supp).support := List.mem_of_mem_tail hvQ₂
            have hvQ : v ∈ Q.support := Walk.support_dropUntil_subset_support Q hz_supp hvQ₂'
            have hvx : v ≠ x := fun h ↦
              start_not_mem_dropUntil_of_ne hQpath hz_supp hzx (h ▸ hvQ₂')
            exact hQint v ((mem_pathInternal_iff Q).mpr ⟨hvQ, hvx, hvy⟩)
        have hyy : ReachableAvoid T {w} y y :=
          ReachableAvoid.refl (by simp [hwy.symm])
        obtain ⟨hay, hw_on', hwa, hwy'⟩ :=
          mem_acyclicPath_of_split hT hxy hw_on haCL.2 hyy
        let hta' : AugTree G T U r hT {v ∈ C | ReachableAvoid T {w} a v} a :=
          ta.mono fun v hv ↦ ⟨hv.1, haCL.2.symm.trans hv.2⟩
        let t_new : AugTree G T U r hT C w :=
          .branch hwC hwA hdeg haCL.1 hyC haA hyA ha_le hy_le hay hw_on' hwa hwy'
            Q' hQ'path hQ'int hta' r'
        have ht_new_sz : t_new.size < 1 + l.size + ri.size := by
          simp only [t_new, hta', AugTree.size]
          rw [AugTree.size_mono]
          omega
        obtain ⟨t', ht'd, ht'sz⟩ := ih hC t_new (by omega)
        exact ⟨t', ht'd, by omega⟩

/-! ### Bottom-Up Execution of a Disjoint Witness Tree -/

/-- Helper: if two graphs agree on all edges incident to a vertex `v`, then `v` has the same
degree in both graphs. -/
private theorem degree_eq_of_adj_iff [Fintype V] {H₁ H₂ : SimpleGraph V} [DecidableRel H₁.Adj]
    [DecidableRel H₂.Adj] {v : V} (h : ∀ u, H₁.Adj v u ↔ H₂.Adj v u) :
    H₁.degree v = H₂.degree v := by
  classical
  have hnf : H₁.neighborFinset v = H₂.neighborFinset v := by
    ext u
    simp [SimpleGraph.mem_neighborFinset, h u]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, SimpleGraph.card_neighborFinset_eq_degree]

/-- Helper: extracting the first neighbor `x₀` along a simple path from `w` to `x` (`w ≠ x`) in
an acyclic graph `T`, together with the rest of the path avoiding `w` and staying inside any
`T`-convex region containing `w` and `x`. -/
private theorem exists_first_step_avoiding {T : SimpleGraph V} (hT : T.IsAcyclic) {C : Set V}
    (hC : IsTConvex hT C) {w x : V} (hwC : w ∈ C) (hxC : x ∈ C)
    (hr : T.Reachable w x) (hwx : w ≠ x) :
    ∃ (x₀ : V) (p : T.Walk x₀ x),
      T.Adj w x₀ ∧ x₀ ∈ C ∧ ReachableAvoid T {w} x x₀ ∧
      ∀ z ∈ p.support, z ∈ C ∧ ReachableAvoid T {w} x z := by
  classical
  let P := acyclicPath hT hr
  have hPpath : P.IsPath := acyclicPath_isPath hT hr
  have hP_in_C : ∀ z ∈ P.support, z ∈ C := fun z hz ↦ hC hwC hxC hr z hz
  cases hP : P with
  | nil => exact (hwx rfl).elim
  | @cons _ x₀ _ hwx₀ q =>
    rw [hP, Walk.cons_isPath_iff] at hPpath
    have hq_sub : ∀ z ∈ q.support, z ∈ P.support := fun z hz ↦ by
      rw [hP, Walk.support_cons, List.mem_cons]
      exact Or.inr hz
    have hq_not_w : ∀ z ∈ q.support, z ∉ ({w} : Finset V) := fun z hz hzw ↦ by
      rw [Finset.mem_singleton] at hzw
      exact hPpath.2 (hzw ▸ hz)
    have hx₀_C : x₀ ∈ C := hP_in_C x₀ (hq_sub x₀ q.start_mem_support)
    have hq_reach : ∀ z ∈ q.support, ReachableAvoid T {w} x z := fun z hz ↦ by
      let q₂ := q.dropUntil z hz
      have hzq : ReachableAvoid T {w} z x :=
        reachableAvoid_iff.mpr ⟨q₂, fun u hu ↦
          hq_not_w u (Walk.support_dropUntil_subset_support q hz hu)⟩
      exact hzq.symm
    exact ⟨x₀, q, hwx₀, hx₀_C, hq_reach x₀ q.start_mem_support,
      fun z hz ↦ ⟨hP_in_C z (hq_sub z hz), hq_reach z hz⟩⟩

/-- Executing a disjoint `AugTree` on an acyclic subgraph `T₀ ≤ G` agreeing with `T` on `C`
produces an acyclic subgraph `T₁ ≤ G` that preserves connectivity inside `C ∪ t.internalVerts`,
leaves all edges outside `C ∪ t.internalVerts` unchanged, strictly reduces `w`'s degree when
`r ≤ T.degree w`, and never raises any vertex degree above `max (T₀.degree v) r`. -/
private theorem execAugTree [Fintype V] [DecidableEq V] {G T : SimpleGraph V} [DecidableRel T.Adj]
    {U : Finset V} {r : ℕ} (hr : 3 ≤ r) (hT : T.IsAcyclic) :
    ∀ {C : Set V} {w : V} (t : AugTree G T U r hT C w), IsTConvex hT C → t.IsDisjoint →
      ∀ (T₀ : SimpleGraph V) [DecidableRel T₀.Adj],
        T₀ ≤ G → T₀.IsAcyclic →
        (∀ u ∈ C, ∀ v ∈ C, T₀.Adj u v ↔ T.Adj u v) →
        (∀ v ∈ C, T₀.degree v = T.degree v) →
        (∀ z ∈ t.internalVerts, T₀.degree z = 0) →
        ∃ (T₁ : SimpleGraph V) (_ : DecidableRel T₁.Adj),
          T₁ ≤ G ∧ T₁.IsAcyclic ∧
          (∀ u v, (u ∉ C ∧ u ∉ t.internalVerts) ∨ (v ∉ C ∧ v ∉ t.internalVerts) →
            (T₁.Adj u v ↔ T₀.Adj u v)) ∧
          (∀ u v, (∃ p : T₀.Walk u v, ∀ z ∈ p.support, z ∈ C) →
            ∃ q : T₁.Walk u v, ∀ z ∈ q.support, z ∈ C ∨ z ∈ t.internalVerts) ∧
          (T.degree w < r → T₁.degree w < r) ∧
          (r ≤ T.degree w → T₁.degree w = T₀.degree w - 1) ∧
          (∀ v, T₁.degree v ≤ max (T₀.degree v) r) := by
  classical
  intro C w t
  induction t with
  | @leaf C w hwC hwA hdeg =>
    intro _ _ T₀ _ hT₀G hT₀acyc _ hdegC _
    refine ⟨T₀, inferInstance, hT₀G, hT₀acyc, fun _ _ _ ↦ Iff.rfl, ?_,
      fun _ ↦ by rw [hdegC w hwC]; exact hdeg, fun h ↦ by omega, fun v ↦ le_max_left _ _⟩
    rintro u v ⟨p, hp⟩
    exact ⟨p, fun z hz ↦ Or.inl (hp z hz)⟩
  | @branch C w x y hwC hwA hdeg hxC hyC hxA hyA hx_le hy_le hxy hw_on hwx hwy
      Q hQpath hQint l ri ihl ihr =>
    intro hC hdisj T₀ _ hT₀G hT₀acyc hagree hdegC hiso
    obtain ⟨hld, hrd, hQL, hQR, hLR⟩ := hdisj
    let C_L : Set V := {z ∈ C | ReachableAvoid T {w} x z}
    let C_R : Set V := {z ∈ C | ReachableAvoid T {w} y z}
    have hCL_sub : C_L ⊆ C := fun _ h ↦ h.1
    have hCR_sub : C_R ⊆ C := fun _ h ↦ h.1
    have hCL_conv : IsTConvex hT C_L := isTConvex_branch hT hC w x
    have hCR_conv : IsTConvex hT C_R := isTConvex_branch hT hC w y
    -- `C_L` and `C_R` are disjoint subsets of `activeVerts U T`, both omitting `w`.
    have hCL_active : ∀ z ∈ C_L, z ∈ activeVerts U T := fun z hz ↦
      mem_activeVerts_of_reachable hxA hz.2.reachable
    have hCR_active : ∀ z ∈ C_R, z ∈ activeVerts U T := fun z hz ↦
      mem_activeVerts_of_reachable hyA hz.2.reachable
    have hCL_CR_disj : ∀ z, z ∈ C_L → z ∉ C_R := by
      intro z hzL hzR
      have hrxy : ReachableAvoid T {w} x y := hzL.2.trans hzR.2.symm
      exact (reachableAvoid_iff_acyclicPath hT hxy).mp hrxy w hw_on (Finset.mem_singleton_self w)
    have hw_not_CL : w ∉ C_L := fun h ↦ h.2.not_mem_right (Finset.mem_singleton_self w)
    have hw_not_CR : w ∉ C_R := fun h ↦ h.2.not_mem_right (Finset.mem_singleton_self w)
    -- Step 1: execute `l` on `T₀` to obtain `T₁`.
    have hiso_l : ∀ z ∈ l.internalVerts, T₀.degree z = 0 := fun z hz ↦
      hiso z (by simp [AugTree.internalVerts, hz])
    obtain ⟨T₁, _, hT₁G, hT₁acyc, hT₁adj, hT₁walk, hT₁deg_lt, hT₁deg_ge, hT₁deg_max⟩ :=
      ihl hCL_conv hld T₀ hT₀G hT₀acyc
        (fun u hu v hv ↦ hagree u (hCL_sub hu) v (hCL_sub hv))
        (fun v hv ↦ hdegC v (hCL_sub hv)) hiso_l
    -- Helper: any vertex outside `C_L ∪ l.internalVerts` has unchanged incident edges and degree.
    have hT₁_deg_out : ∀ v, v ∉ C_L → v ∉ l.internalVerts → T₁.degree v = T₀.degree v := by
      intro v hv1 hv2
      exact degree_eq_of_adj_iff fun u ↦ hT₁adj v u (Or.inl ⟨hv1, hv2⟩)
    -- Step 2: execute `ri` on `T₁` to obtain `T₂`.
    have hCR_not_l : ∀ v ∈ C_R, v ∉ C_L ∧ v ∉ l.internalVerts := fun v hv ↦
      ⟨fun hL ↦ hCL_CR_disj v hL hv,
       fun hl ↦ l.not_mem_activeVerts_of_mem_internal hl (hCR_active v hv)⟩
    have hiso_r : ∀ z ∈ ri.internalVerts, T₁.degree z = 0 := by
      intro z hz
      have hz_not_CL : z ∉ C_L := fun hL ↦
        ri.not_mem_activeVerts_of_mem_internal hz (hCL_active z hL)
      have hz_not_l : z ∉ l.internalVerts := Finset.disjoint_right.mp hLR hz
      rw [hT₁_deg_out z hz_not_CL hz_not_l]
      exact hiso z (by simp [AugTree.internalVerts, hz])
    obtain ⟨T₂, _, hT₂G, hT₂acyc, hT₂adj, hT₂walk, hT₂deg_lt, hT₂deg_ge, hT₂deg_max⟩ :=
      ihr hCR_conv hrd T₁ hT₁G hT₁acyc
        (fun u hu v hv ↦ by
          rw [hT₁adj u v (Or.inl (hCR_not_l u hu))]
          exact hagree u (hCR_sub hu) v (hCR_sub hv))
        (fun v hv ↦ by
          rw [hT₁_deg_out v (hCR_not_l v hv).1 (hCR_not_l v hv).2]
          exact hdegC v (hCR_sub hv))
        hiso_r
    have hT₂_deg_out : ∀ v, v ∉ C_R → v ∉ ri.internalVerts → T₂.degree v = T₁.degree v := by
      intro v hv1 hv2
      exact degree_eq_of_adj_iff fun u ↦ hT₂adj v u (Or.inl ⟨hv1, hv2⟩)
    -- Step 3: extract `x₀ ∈ C_L`, `y₀ ∈ C_R` adjacent to `w` and build paths in `T₂ - s(w, x₀)`.
    have hwx_reach : T.Reachable w x :=
      ⟨((acyclicPath hT hxy).takeUntil w hw_on).reverse⟩
    have hwy_reach : T.Reachable w y :=
      ⟨(acyclicPath hT hxy).dropUntil w hw_on⟩
    obtain ⟨x₀, px, hwx₀_T, hx₀C, hx₀_ra, hpx_in⟩ :=
      exists_first_step_avoiding hT hC hwC hxC hwx_reach hwx
    obtain ⟨y₀, py, hwy₀_T, hy₀C, hy₀_ra, hpy_in⟩ :=
      exists_first_step_avoiding hT hC hwC hyC hwy_reach hwy
    have hx₀_CL : x₀ ∈ C_L := ⟨hx₀C, hx₀_ra⟩
    have hy₀_CR : y₀ ∈ C_R := ⟨hy₀C, hy₀_ra⟩
    have hw_not_l : w ∉ l.internalVerts := fun h ↦
      l.not_mem_activeVerts_of_mem_internal h hwA
    have hw_not_r : w ∉ ri.internalVerts := fun h ↦
      ri.not_mem_activeVerts_of_mem_internal h hwA
    have hwx₀_T₂ : T₂.Adj w x₀ := by
      rw [hT₂adj w x₀ (Or.inl ⟨hw_not_CR, hw_not_r⟩),
        hT₁adj w x₀ (Or.inl ⟨hw_not_CL, hw_not_l⟩),
        hagree w hwC x₀ hx₀C]
      exact hwx₀_T
    have hwy₀_T₂ : T₂.Adj w y₀ := by
      rw [hT₂adj w y₀ (Or.inl ⟨hw_not_CR, hw_not_r⟩),
        hT₁adj w y₀ (Or.inl ⟨hw_not_CL, hw_not_l⟩),
        hagree w hwC y₀ hy₀C]
      exact hwy₀_T
    -- Lift `px : T.Walk x₀ x` inside `C_L` to `T₁` inside `C_L ∪ l.internalVerts`, then to `T₂`.
    have hpx_T₀ : ∃ p : T₀.Walk x₀ x, ∀ z ∈ p.support, z ∈ C_L := by
      have htr : ∀ {a b : V} (p : T.Walk a b), (∀ z ∈ p.support, z ∈ C_L) →
          ∃ p₀ : T₀.Walk a b, ∀ z ∈ p₀.support, z ∈ C_L := by
        intro a b p hp
        induction p with
        | nil => exact ⟨.nil, fun z hz ↦ by simpa using hp z (by simpa using hz)⟩
        | @cons a d b hadj q ihq =>
          have haL : a ∈ C_L := hp a (by simp)
          have hdL : d ∈ C_L := hp d (by simp)
          have hadj₀ : T₀.Adj a d := (hagree a haL.1 d hdL.1).mpr hadj
          obtain ⟨q₀, hq₀⟩ := ihq (fun z hz ↦ hp z (by simp [hz]))
          exact ⟨.cons hadj₀ q₀, fun z hz ↦ by
            simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact haL
            · exact hq₀ z hz'⟩
      exact htr px hpx_in
    obtain ⟨qx₁, hqx₁⟩ := hT₁walk x₀ x hpx_T₀
    have hqx₂ : ∃ q : T₂.Walk x₀ x, ∀ z ∈ q.support, z ∈ C_L ∨ z ∈ l.internalVerts := by
      have htr : ∀ {a b : V} (q : T₁.Walk a b), (∀ z ∈ q.support, z ∈ C_L ∨ z ∈ l.internalVerts) →
          ∃ q₂ : T₂.Walk a b, ∀ z ∈ q₂.support, z ∈ C_L ∨ z ∈ l.internalVerts := by
        intro a b q hq
        induction q with
        | nil => exact ⟨.nil, fun z hz ↦ by simpa using hq z (by simpa using hz)⟩
        | @cons a d b hadj q' ihq =>
          have ha : a ∈ C_L ∨ a ∈ l.internalVerts := hq a (by simp)
          have ha_out : a ∉ C_R ∧ a ∉ ri.internalVerts := by
            rcases ha with haL | hal
            · exact ⟨hCL_CR_disj a haL,
                fun har ↦ ri.not_mem_activeVerts_of_mem_internal har (hCL_active a haL)⟩
            · exact ⟨fun haR ↦ l.not_mem_activeVerts_of_mem_internal hal (hCR_active a haR),
                Finset.disjoint_left.mp hLR hal⟩
          have hadj₂ : T₂.Adj a d := (hT₂adj a d (Or.inl ha_out)).mpr hadj
          obtain ⟨q₂', hq₂'⟩ := ihq (fun z hz ↦ hq z (by simp [hz]))
          exact ⟨.cons hadj₂ q₂', fun z hz ↦ by
            simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact ha
            · exact hq₂' z hz'⟩
      exact htr qx₁ hqx₁
    obtain ⟨qx, hqx⟩ := hqx₂
    have hqx_del : (T₂.deleteEdges {s(w, x₀)}).Reachable x₀ x := by
      refine ⟨qx.transfer _ (fun e he ↦ ?_)⟩
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨qx.edges_subset_edgeSet he, ?_⟩
      intro heq
      subst heq
      have hwm : w ∈ qx.support := Walk.fst_mem_support_of_mem_edges qx he
      rcases hqx w hwm with hwL | hwl
      · exact hw_not_CL hwL
      · exact hw_not_l hwl
    -- Lift `py : T.Walk y₀ y` inside `C_R` to `T₁`, then to `T₂` inside `C_R ∪ ri.internalVerts`.
    have hpy_T₁ : ∃ p : T₁.Walk y₀ y, ∀ z ∈ p.support, z ∈ C_R := by
      have htr : ∀ {a b : V} (p : T.Walk a b), (∀ z ∈ p.support, z ∈ C_R) →
          ∃ p₁ : T₁.Walk a b, ∀ z ∈ p₁.support, z ∈ C_R := by
        intro a b p hp
        induction p with
        | nil => exact ⟨.nil, fun z hz ↦ by simpa using hp z (by simpa using hz)⟩
        | @cons a d b hadj q ihq =>
          have haR : a ∈ C_R := hp a (by simp)
          have hdR : d ∈ C_R := hp d (by simp)
          have hadj₁ : T₁.Adj a d := by
            rw [hT₁adj a d (Or.inl (hCR_not_l a haR)), hagree a haR.1 d hdR.1]
            exact hadj
          obtain ⟨q₁, hq₁⟩ := ihq (fun z hz ↦ hp z (by simp [hz]))
          exact ⟨.cons hadj₁ q₁, fun z hz ↦ by
            simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact haR
            · exact hq₁ z hz'⟩
      exact htr py hpy_in
    obtain ⟨qy, hqy⟩ := hT₂walk y₀ y hpy_T₁
    have hy₀_ne_x₀ : y₀ ≠ x₀ := fun h ↦ hCL_CR_disj y₀ (h ▸ hx₀_CL) hy₀_CR
    have hwy₀_del : (T₂.deleteEdges {s(w, x₀)}).Adj w y₀ := by
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨hwy₀_T₂, ?_⟩
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact hy₀_ne_x₀ h
      · exact T₂.ne_of_adj hwx₀_T₂ h
    have hqy_del : (T₂.deleteEdges {s(w, x₀)}).Reachable w y := by
      refine hwy₀_del.reachable.trans ⟨qy.transfer _ (fun e he ↦ ?_)⟩
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨qy.edges_subset_edgeSet he, ?_⟩
      intro heq
      subst heq
      have hwm : w ∈ qy.support := Walk.fst_mem_support_of_mem_edges qy he
      rcases hqy w hwm with hwR | hwr
      · exact hw_not_CR hwR
      · exact hw_not_r hwr
    -- Step 4: apply `acyclic_replace_edge_by_path` to `T₂`, replacing `s(w, x₀)` by `Q`.
    have hQiso_T₂ : ∀ z ∈ pathInternal Q, T₂.degree z = 0 := by
      intro z hz
      have hz_not_A : z ∉ activeVerts U T := hQint z hz
      have hz_not_CR : z ∉ C_R := fun hR ↦ hz_not_A (hCR_active z hR)
      have hz_not_CL : z ∉ C_L := fun hL ↦ hz_not_A (hCL_active z hL)
      have hz_not_r : z ∉ ri.internalVerts := Finset.disjoint_left.mp hQR hz
      have hz_not_l : z ∉ l.internalVerts := Finset.disjoint_left.mp hQL hz
      rw [hT₂_deg_out z hz_not_CR hz_not_r, hT₁_deg_out z hz_not_CL hz_not_l]
      exact hiso z (by simp [AugTree.internalVerts, hz])
    set T₃ := T₂.deleteEdges {s(w, x₀)} ⊔
      SimpleGraph.fromEdgeSet (Q.edges.toFinset : Set (Sym2 V))
    obtain ⟨hT₃G, hT₃acyc, _, hT₃deg⟩ :=
      acyclic_replace_edge_by_path hT₂G hT₂acyc hwx₀_T₂ hwy hqx_del hqy_del hQpath hQiso_T₂
    obtain ⟨hT₃w, hT₃x, hT₃y, hT₃x₀, hT₃int, hT₃other⟩ := hT₃deg
    change T₃.degree w = T₂.degree w - 1 at hT₃w
    change T₃.degree x ≤ T₂.degree x + 1 at hT₃x
    change T₃.degree y ≤ T₂.degree y + 1 at hT₃y
    change T₃.degree x₀ ≤ T₂.degree x₀ at hT₃x₀
    change ∀ z ∈ pathInternal Q, T₃.degree z = 2 at hT₃int
    change ∀ v, v ≠ w → v ≠ x₀ → v ≠ x → v ≠ y → v ∉ pathInternal Q →
      T₃.degree v = T₂.degree v at hT₃other
    -- Verify all 5 postconditions for `T₃`.
    have hT₃adj_out : ∀ u v, (u ∉ C ∧ u ∉ (AugTree.branch hwC hwA hdeg hxC hyC hxA hyA hx_le hy_le
        hxy hw_on hwx hwy Q hQpath hQint l ri).internalVerts) ∨
        (v ∉ C ∧ v ∉ (AugTree.branch hwC hwA hdeg hxC hyC hxA hyA hx_le hy_le
        hxy hw_on hwx hwy Q hQpath hQint l ri).internalVerts) → (T₃.Adj u v ↔ T₀.Adj u v) := by
      have hout_one : ∀ {u v : V},
          u ∉ C → u ∉ pathInternal Q → u ∉ l.internalVerts → u ∉ ri.internalVerts →
          (T₃.Adj u v ↔ T₀.Adj u v) := by
        intro u v huC huQ hul hur
        have hu_ne_w : u ≠ w := fun h ↦ huC (h ▸ hwC)
        have hu_ne_x₀ : u ≠ x₀ := fun h ↦ huC (h ▸ hx₀C)
        have hu_not_Qsupp : u ∉ Q.support := fun h ↦
          huQ ((mem_pathInternal_iff Q).mpr ⟨h, fun h' ↦ huC (h' ▸ hxC), fun h' ↦ huC (h' ▸ hyC)⟩)
        have hstep3 : T₃.Adj u v ↔ T₂.Adj u v := by
          simp only [T₃, sup_adj, deleteEdges_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
            Finset.mem_coe, List.mem_toFinset, Sym2.eq_iff]
          constructor
          · rintro (⟨h2, _⟩ | ⟨heQ, _⟩)
            · exact h2
            · exact (hu_not_Qsupp (Walk.fst_mem_support_of_mem_edges Q heQ)).elim
          · intro h2
            left
            refine ⟨h2, ?_⟩
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hu_ne_w h
            · exact hu_ne_x₀ h
        rw [hstep3, hT₂adj u v (Or.inl ⟨fun hR ↦ huC (hCR_sub hR), hur⟩),
          hT₁adj u v (Or.inl ⟨fun hL ↦ huC (hCL_sub hL), hul⟩)]
      intro u v h
      simp only [AugTree.internalVerts, Finset.mem_union, not_or] at h
      rcases h with ⟨huC, ⟨huQ, hul⟩, hur⟩ | ⟨hvC, ⟨hvQ, hvl⟩, hvr⟩
      · exact hout_one huC huQ hul hur
      · rw [T₃.adj_comm, T₀.adj_comm]
        exact hout_one hvC hvQ hvl hvr
    -- Walk lifting postcondition: `T₀` walk in `C` -> `T₁` -> `T₂` -> `T₃` in `C ∪ internalVerts`.
    have hT₃walk : ∀ u v, (∃ p : T₀.Walk u v, ∀ z ∈ p.support, z ∈ C) →
        ∃ q : T₃.Walk u v, ∀ z ∈ q.support, z ∈ C ∨ z ∈ (AugTree.branch hwC hwA hdeg hxC hyC
          hxA hyA hx_le hy_le hxy hw_on hwx hwy Q hQpath hQint l ri).internalVerts := by
      -- First lift any `T₀`-walk in `C` to a `T₁`-walk in `C ∪ l.internalVerts`.
      have hlift₁ : ∀ {u v : V} (p : T₀.Walk u v), (∀ z ∈ p.support, z ∈ C) →
          ∃ q : T₁.Walk u v, ∀ z ∈ q.support, z ∈ C ∨ z ∈ l.internalVerts := by
        intro u v p hp
        induction p with
        | nil => exact ⟨.nil, fun z hz ↦ Or.inl (hp z (by simpa using hz))⟩
        | @cons a d b hadj rest ihp =>
          obtain ⟨q', hq'⟩ := ihp (fun z hz ↦ hp z (by simp [hz]))
          have haC : a ∈ C := hp a (by simp)
          have hdC : d ∈ C := hp d (by simp)
          have hstep : ∃ s : T₁.Walk a d, ∀ z ∈ s.support, z ∈ C ∨ z ∈ l.internalVerts := by
            by_cases hboth : a ∈ C_L ∧ d ∈ C_L
            · obtain ⟨s, hs⟩ := hT₁walk a d ⟨Walk.cons hadj .nil, fun z hz ↦ by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl
                · exact hboth.1
                · exact hboth.2⟩
              exact ⟨s, fun z hz ↦ (hs z hz).imp (fun h ↦ hCL_sub h) id⟩
            · have ha_not_l : a ∉ l.internalVerts := fun hl ↦ by
                have h0 := hiso_l a hl
                have hpos : 0 < T₀.degree a :=
                  Finset.card_pos.mpr ⟨d, (T₀.mem_neighborFinset a d).mpr hadj⟩
                omega
              have hd_not_l : d ∉ l.internalVerts := fun hl ↦ by
                have h0 := hiso_l d hl
                have hpos : 0 < T₀.degree d :=
                  Finset.card_pos.mpr ⟨a, (T₀.mem_neighborFinset d a).mpr hadj.symm⟩
                omega
              have hout : (a ∉ C_L ∧ a ∉ l.internalVerts) ∨ (d ∉ C_L ∧ d ∉ l.internalVerts) := by
                by_cases haL : a ∈ C_L
                · exact Or.inr ⟨fun hdL ↦ hboth ⟨haL, hdL⟩, hd_not_l⟩
                · exact Or.inl ⟨haL, ha_not_l⟩
              refine ⟨Walk.cons ((hT₁adj a d hout).mpr hadj) .nil, fun z hz ↦ ?_⟩
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hz
              rcases hz with rfl | rfl
              · exact Or.inl haC
              · exact Or.inl hdC
          obtain ⟨s, hs⟩ := hstep
          refine ⟨s.append q', fun z hz ↦ ?_⟩
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hz1 | hz2
          · exact hs z hz1
          · exact hq' z (List.mem_of_mem_tail hz2)
      -- Next lift any `T₁`-walk in `C ∪ l.internalVerts` to `T₂` in `C ∪ l ∪ r`.
      have hlift₂ : ∀ {u v : V} (p : T₁.Walk u v),
          (∀ z ∈ p.support, z ∈ C ∨ z ∈ l.internalVerts) →
          ∃ q : T₂.Walk u v, ∀ z ∈ q.support,
            z ∈ C ∨ z ∈ l.internalVerts ∨ z ∈ ri.internalVerts := by
        intro u v p hp
        induction p with
        | nil =>
          exact ⟨.nil, fun z hz ↦ by
            rcases hp z (by simpa using hz) with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)⟩
        | @cons a d b hadj rest ihp =>
          obtain ⟨q', hq'⟩ := ihp (fun z hz ↦ hp z (by simp [hz]))
          have ha : a ∈ C ∨ a ∈ l.internalVerts := hp a (by simp)
          have hd : d ∈ C ∨ d ∈ l.internalVerts := hp d (by simp)
          have hstep : ∃ s : T₂.Walk a d, ∀ z ∈ s.support,
              z ∈ C ∨ z ∈ l.internalVerts ∨ z ∈ ri.internalVerts := by
            by_cases hboth : a ∈ C_R ∧ d ∈ C_R
            · obtain ⟨s, hs⟩ := hT₂walk a d ⟨Walk.cons hadj .nil, fun z hz ↦ by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl
                · exact hboth.1
                · exact hboth.2⟩
              exact ⟨s, fun z hz ↦ by
                rcases hs z hz with h1 | h2
                · exact Or.inl (hCR_sub h1)
                · exact Or.inr (Or.inr h2)⟩
            · have ha_not_r : a ∉ ri.internalVerts := fun hr' ↦ by
                have h0 := hiso_r a hr'
                have hpos : 0 < T₁.degree a :=
                  Finset.card_pos.mpr ⟨d, (T₁.mem_neighborFinset a d).mpr hadj⟩
                omega
              have hd_not_r : d ∉ ri.internalVerts := fun hr' ↦ by
                have h0 := hiso_r d hr'
                have hpos : 0 < T₁.degree d :=
                  Finset.card_pos.mpr ⟨a, (T₁.mem_neighborFinset d a).mpr hadj.symm⟩
                omega
              have hout : (a ∉ C_R ∧ a ∉ ri.internalVerts) ∨ (d ∉ C_R ∧ d ∉ ri.internalVerts) := by
                by_cases haR : a ∈ C_R
                · exact Or.inr ⟨fun hdR ↦ hboth ⟨haR, hdR⟩, hd_not_r⟩
                · exact Or.inl ⟨haR, ha_not_r⟩
              refine ⟨Walk.cons ((hT₂adj a d hout).mpr hadj) .nil, fun z hz ↦ ?_⟩
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hz
              rcases hz with rfl | rfl
              · exact ha.imp id Or.inl
              · exact hd.imp id Or.inl
          obtain ⟨s, hs⟩ := hstep
          refine ⟨s.append q', fun z hz ↦ ?_⟩
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hz1 | hz2
          · exact hs z hz1
          · exact hq' z (List.mem_of_mem_tail hz2)
      -- Replacement walk in `T₃` between `w` and `x₀` staying in `C ∪ internalVerts`.
      have hwx₀_walk : ∃ s : T₃.Walk w x₀, ∀ z ∈ s.support,
          z ∈ C ∨ z ∈ pathInternal Q ∨ z ∈ l.internalVerts ∨ z ∈ ri.internalVerts := by
        have hTdel_le : T₂.deleteEdges {s(w, x₀)} ≤ T₃ := le_sup_left
        let s_wy : T₃.Walk w y :=
          (Walk.cons hwy₀_del (qy.transfer _ fun e he ↦ by
            rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
            refine ⟨qy.edges_subset_edgeSet he, fun heq ↦ ?_⟩
            subst heq
            rcases hqy w (Walk.fst_mem_support_of_mem_edges qy he) with h1 | h2
            · exact hw_not_CR h1
            · exact hw_not_r h2)).map (Hom.ofLE hTdel_le)
        let s_yx : T₃.Walk y x :=
          (Q.transfer T₃ fun e he ↦ by
            simp only [T₃, edgeSet_sup, Set.mem_union]
            right
            rw [edgeSet_fromEdgeSet, Set.mem_sdiff]
            exact ⟨List.mem_toFinset.mpr he,
              G.not_isDiag_of_mem_edgeSet (Q.edges_subset_edgeSet he)⟩).reverse
        let s_xx₀ : T₃.Walk x x₀ :=
          ((qx.transfer _ fun e he ↦ by
            rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
            refine ⟨qx.edges_subset_edgeSet he, fun heq ↦ ?_⟩
            subst heq
            rcases hqx w (Walk.fst_mem_support_of_mem_edges qx he) with h1 | h2
            · exact hw_not_CL h1
            · exact hw_not_l h2).map (Hom.ofLE hTdel_le)).reverse
        refine ⟨(s_wy.append s_yx).append s_xx₀, fun z hz ↦ ?_⟩
        rw [Walk.support_append, List.mem_append] at hz
        rcases hz with hz12 | hz3
        · rw [Walk.support_append, List.mem_append] at hz12
          rcases hz12 with hz1 | hz2
          · simp only [s_wy, Walk.support_map, List.mem_map, Walk.support_cons,
              List.mem_cons] at hz1
            obtain ⟨z', hz', rfl⟩ := hz1
            rcases hz' with rfl | hz'
            · exact Or.inl hwC
            · rw [Walk.support_transfer] at hz'
              rcases hqy z' hz' with hR | hr'
              · exact Or.inl (hCR_sub hR)
              · exact Or.inr (Or.inr (Or.inr hr'))
          · have hz2' := List.mem_of_mem_tail hz2
            simp only [s_yx, Walk.support_reverse, List.mem_reverse, Walk.support_transfer] at hz2'
            by_cases hzx : z = x
            · exact Or.inl (hzx ▸ hxC)
            · by_cases hzy : z = y
              · exact Or.inl (hzy ▸ hyC)
              · exact Or.inr (Or.inl ((mem_pathInternal_iff Q).mpr ⟨hz2', hzx, hzy⟩))
        · have hz3' := List.mem_of_mem_tail hz3
          simp only [s_xx₀, Walk.support_reverse, List.mem_reverse, Walk.support_map, List.mem_map,
            Walk.support_transfer] at hz3'
          obtain ⟨z', hz', rfl⟩ := hz3'
          rcases hqx z' hz' with hL | hl'
          · exact Or.inl (hCL_sub hL)
          · exact Or.inr (Or.inr (Or.inl hl'))
      have hlift₃ : ∀ {u v : V} (p : T₂.Walk u v),
          (∀ z ∈ p.support, z ∈ C ∨ z ∈ l.internalVerts ∨ z ∈ ri.internalVerts) →
          ∃ q : T₃.Walk u v, ∀ z ∈ q.support,
            z ∈ C ∨ z ∈ pathInternal Q ∨ z ∈ l.internalVerts ∨ z ∈ ri.internalVerts := by
        intro u v p hp
        induction p with
        | nil =>
          exact ⟨.nil, fun z hz ↦ by
            rcases hp z (by simpa using hz) with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inr (Or.inl h2))
            · exact Or.inr (Or.inr (Or.inr h3))⟩
        | @cons a d b hadj rest ihp =>
          obtain ⟨q', hq'⟩ := ihp (fun z hz ↦ hp z (by simp [hz]))
          have hstep : ∃ s : T₃.Walk a d, ∀ z ∈ s.support,
              z ∈ C ∨ z ∈ pathInternal Q ∨ z ∈ l.internalVerts ∨ z ∈ ri.internalVerts := by
            by_cases he : s(a, d) = s(w, x₀)
            · rw [Sym2.eq_iff] at he
              obtain ⟨s₀, hs₀⟩ := hwx₀_walk
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨s₀, hs₀⟩
              · exact ⟨s₀.reverse, fun z hz ↦ hs₀ z (by simpa [Walk.support_reverse] using hz)⟩
            · have hadj₃ : T₃.Adj a d :=
                Or.inl (deleteEdges_adj.mpr ⟨hadj, by simp [he]⟩)
              refine ⟨Walk.cons hadj₃ .nil, fun z hz ↦ ?_⟩
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hz
              rcases hz with hza | hzd
              · subst z
                rcases hp a (by simp) with h1 | h2 | h3
                · exact Or.inl h1
                · exact Or.inr (Or.inr (Or.inl h2))
                · exact Or.inr (Or.inr (Or.inr h3))
              · subst z
                rcases hp d (by simp) with h1 | h2 | h3
                · exact Or.inl h1
                · exact Or.inr (Or.inr (Or.inl h2))
                · exact Or.inr (Or.inr (Or.inr h3))
          obtain ⟨s, hs⟩ := hstep
          refine ⟨s.append q', fun z hz ↦ ?_⟩
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hz1 | hz2
          · exact hs z hz1
          · exact hq' z (List.mem_of_mem_tail hz2)
      rintro u v ⟨p, hp⟩
      obtain ⟨p₁, hp₁⟩ := hlift₁ p hp
      obtain ⟨p₂, hp₂⟩ := hlift₂ p₁ hp₁
      obtain ⟨p₃, hp₃⟩ := hlift₃ p₂ hp₂
      refine ⟨p₃, fun z hz ↦ ?_⟩
      rcases hp₃ z hz with hC' | hQ' | hl' | hr'
      · exact Or.inl hC'
      · exact Or.inr (by simp [AugTree.internalVerts, hQ'])
      · exact Or.inr (by simp [AugTree.internalVerts, hl'])
      · exact Or.inr (by simp [AugTree.internalVerts, hr'])
    -- Degree bounds for `T₃`.
    have hT₂_w : T₂.degree w = T₀.degree w := by
      rw [hT₂_deg_out w hw_not_CR hw_not_r, hT₁_deg_out w hw_not_CL hw_not_l]
    have hT₂_x_lt : T₂.degree x < r := by
      have hx_CL : x ∈ C_L := ⟨hxC, ReachableAvoid.refl (by simp [hwx.symm])⟩
      have hx_not_CR : x ∉ C_R := hCL_CR_disj x hx_CL
      have hx_not_r : x ∉ ri.internalVerts := fun h ↦
        ri.not_mem_activeVerts_of_mem_internal h hxA
      rw [hT₂_deg_out x hx_not_CR hx_not_r]
      by_cases hlt : T.degree x < r
      · exact hT₁deg_lt hlt
      · have hge := hT₁deg_ge (by omega)
        rw [hdegC x hxC] at hge
        omega
    have hT₂_y_lt : T₂.degree y < r := by
      by_cases hlt : T.degree y < r
      · exact hT₂deg_lt hlt
      · have hge := hT₂deg_ge (by omega)
        have hy_CR : y ∈ C_R := ⟨hyC, ReachableAvoid.refl (by simp [hwy.symm])⟩
        rw [hT₁_deg_out y (hCR_not_l y hy_CR).1 (hCR_not_l y hy_CR).2, hdegC y hyC] at hge
        omega
    refine ⟨T₃, inferInstance, hT₃G, hT₃acyc, hT₃adj_out, hT₃walk,
      fun hlt ↦ by omega, fun _ ↦ by rw [hT₃w, hT₂_w], ?_⟩
    intro v
    have hT₂_max : T₂.degree v ≤ max (T₀.degree v) r := by
      have h1 := hT₂deg_max v
      have h2 := hT₁deg_max v
      omega
    by_cases hvw : v = w
    · subst v; omega
    by_cases hvx₀ : v = x₀
    · subst v; omega
    by_cases hvx : v = x
    · subst v; omega
    by_cases hvy : v = y
    · subst v; omega
    by_cases hvQ : v ∈ pathInternal Q
    · have h2 := hT₃int v hvQ
      omega
    · rw [hT₃other v hvw hvx₀ hvx hvy hvQ]
      exact hT₂_max

/-- Excess degree above `r` for a finite graph `T`. -/
private def excessDeg [Fintype V] (r : ℕ) (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ :=
  ∑ v : V, (T.degree v - r)

/-- If `T' ≤ T`, then `excessDeg r T' ≤ excessDeg r T`. -/
private theorem excessDeg_mono [Fintype V] {r : ℕ} {T' T : SimpleGraph V} [DecidableRel T'.Adj]
    [DecidableRel T.Adj] (hle : T' ≤ T) :
    excessDeg r T' ≤ excessDeg r T := by
  classical
  apply Finset.sum_le_sum
  intro v _
  have hd : T'.degree v ≤ T.degree v :=
    Finset.card_le_card fun u hu ↦ (T.mem_neighborFinset v u).mpr
      (hle ((T'.mem_neighborFinset v u).mp hu))
  omega

/-- Theorem `thm:Decomp` (Duan–Pettie, SODA 2020; `main.tex:462-475`, integer form):
for every finite graph `G`, terminal set `U`, and parameter `r ≥ 3`, there exist a Steiner forest
`T` for `U` in `G` and a vertex set `B` such that:
1. `T` is a Steiner forest for `U` in `G`;
2. `T - B` is a Steiner forest for `U - B` in `G - B` with maximum degree at most `r` (in fact
   every vertex outside `B` already has degree at most `r` in `T`);
3. if `U` is nonempty, `(r - 2) * |B| < |U|` and `(r - 1) * |B ∩ U| < |U|` (and `B = ∅` if `U = ∅`).
-/
theorem duan_pettie_decomp [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    {r : ℕ} (hr : 3 ≤ r) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj) (B : Finset V),
      IsSteinerForest G U T ∧
      IsSteinerForestAvoid G U B T ∧
      (∀ v ∉ B, T.degree v ≤ r) ∧
      (∀ v, (deleteVertsGraph T B).degree v ≤ r) ∧
      (U.Nonempty → (r - 2) * B.card < U.card ∧ (r - 1) * (B ∩ U).card < U.card) ∧
      (U = ∅ → B = ∅) := by
  classical
  -- Choose a pruned Steiner forest `T` minimizing `excessDeg r T`.
  have hex : ∃ n : ℕ, ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      IsPrunedSteinerForest G U T ∧ excessDeg r T = n := by
    obtain ⟨T, _, hpr⟩ := exists_pruned_steinerForest G U
    exact ⟨excessDeg r T, T, inferInstance, hpr, rfl⟩
  let m := Nat.find hex
  obtain ⟨T, _, hTpr, hTex⟩ := Nat.find_spec hex
  have hTmin : ∀ (T' : SimpleGraph V) [DecidableRel T'.Adj],
      IsPrunedSteinerForest G U T' → m ≤ excessDeg r T' := fun T' _ hpr' ↦
    Nat.find_min' hex ⟨T', inferInstance, hpr', rfl⟩
  obtain ⟨hTsf, hTleaves⟩ := isPrunedSteinerForest_iff.mp hTpr
  obtain ⟨hTG, hTacyc, hTreach⟩ := isSteinerForest_iff.mp hTsf
  -- Helper: no vertex `w` with `r < T.degree w` admits an `AugTree` on `Set.univ`.
  have hno_root_aug : ∀ w : V, r < T.degree w → IsEmpty (AugTree G T U r hTacyc Set.univ w) := by
    intro w hgt
    constructor
    intro t
    obtain ⟨t', ht'd, _⟩ := exists_disjoint_augTree t.size (isTConvex_univ hTacyc) t le_rfl
    have hiso : ∀ z ∈ t'.internalVerts, T.degree z = 0 := by
      intro z hz
      have hnotA := t'.not_mem_activeVerts_of_mem_internal hz
      rw [mem_activeVerts_iff, not_or] at hnotA
      omega
    obtain ⟨T₁, _, hT₁G, hT₁acyc, _, hT₁walk, _, hT₁deg_w, hT₁deg_max⟩ :=
      execAugTree hr hTacyc t' (isTConvex_univ hTacyc) ht'd T hTG hTacyc
        (fun _ _ _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl) hiso
    have hT₁sf : IsSteinerForest G U T₁ := by
      rw [isSteinerForest_iff]
      refine ⟨hT₁G, hT₁acyc, fun u₁ hu₁ u₂ hu₂ hGr ↦ ?_⟩
      obtain ⟨p⟩ := hTreach u₁ hu₁ u₂ hu₂ hGr
      obtain ⟨q, _⟩ := hT₁walk u₁ u₂ ⟨p, fun _ _ ↦ trivial⟩
      exact ⟨q⟩
    have hT₁ex_lt : excessDeg r T₁ < excessDeg r T := by
      unfold excessDeg
      apply Finset.sum_lt_sum
      · intro v _
        have hmv := hT₁deg_max v
        omega
      · refine ⟨w, Finset.mem_univ w, ?_⟩
        have hdw := hT₁deg_w (by omega)
        omega
    obtain ⟨T', _, hT'le, hT'pr⟩ := exists_pruned_steinerForest_le G U T₁ hT₁sf
    have hle' := excessDeg_mono (r := r) hT'le
    have hmin' := hTmin T' hT'pr
    omega
  -- Iterative shrinking of `B` starting from `B₀ = {v | r ≤ T.degree v}`.
  set B₀ : Finset V := Finset.univ.filter fun v ↦ r ≤ T.degree v
  have hloop : ∀ k : ℕ, ∀ B : Finset V, B.card ≤ k →
      B ⊆ B₀ →
      (∀ v, r < T.degree v → v ∈ B) →
      (∀ v ∈ activeVerts U T, v ∉ B →
        Nonempty (AugTree G T U r hTacyc {z | ReachableAvoid T B v z} v)) →
      ∃ B' : Finset V,
        B' ⊆ B₀ ∧ (∀ v, r < T.degree v → v ∈ B') ∧ IsSteinerForestAvoid G U B' T := by
    intro k
    induction k with
    | zero =>
      intro B hk hsub hH haug
      have hBe : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      refine ⟨B, hsub, hH, ?_⟩
      rw [hBe]
      rw [isSteinerForestAvoid_iff]
      refine ⟨hTG, hTacyc, fun u₁ hu₁ _ u₂ hu₂ _ hGr ↦ ?_⟩
      have hGu : G.Reachable u₁ u₂ := hGr.reachable
      obtain ⟨p⟩ := hTreach u₁ hu₁ u₂ hu₂ hGu
      exact reachableAvoid_iff.mpr ⟨p, fun _ _ ↦ Finset.notMem_empty _⟩
    | succ k ih =>
      intro B hk hsub hH haug
      by_cases hsfB : IsSteinerForestAvoid G U B T
      · exact ⟨B, hsub, hH, hsfB⟩
      · rw [isSteinerForestAvoid_iff] at hsfB
        have hfail : ¬ ∀ u₁ ∈ U, u₁ ∉ B → ∀ u₂ ∈ U, u₂ ∉ B →
            ReachableAvoid G B u₁ u₂ → ReachableAvoid T B u₁ u₂ :=
          fun hall ↦ hsfB ⟨hTG, hTacyc, hall⟩
        push Not at hfail
        obtain ⟨u₁, hu₁, _, u₂, hu₂, _, hGr, hTnr⟩ := hfail
        have hu₁A : u₁ ∈ activeVerts U T := mem_activeVerts_iff.mpr (Or.inl hu₁)
        have hu₂A : u₂ ∈ activeVerts U T := mem_activeVerts_iff.mpr (Or.inl hu₂)
        obtain ⟨x, y, Q, hxA, hyA, hQpath, hQB, hQint_raw, hTnr_xy⟩ :=
          exists_bridge_path (T := T) hu₁A hu₂A hGr hTnr
        have hxB : x ∉ B := hQB x Q.start_mem_support
        have hyB : y ∉ B := hQB y Q.end_mem_support
        have hx_le : T.degree x ≤ r := by
          by_contra hgt
          exact hxB (hH x (by omega))
        have hy_le : T.degree y ≤ r := by
          by_contra hgt
          exact hyB (hH y (by omega))
        have hxy : T.Reachable x y := reachable_of_mem_activeVerts hTpr hxA hyA ⟨Q⟩
        have hQint : ∀ z ∈ pathInternal Q, z ∉ activeVerts U T := fun z hz ↦ by
          obtain ⟨hz1, hz2, hz3⟩ := (mem_pathInternal_iff Q).mp hz
          exact hQint_raw z hz1 hz2 hz3
        obtain ⟨tx⟩ := haug x hxA hxB
        obtain ⟨ty⟩ := haug y hyA hyB
        set P := acyclicPath hTacyc hxy
        set S := B.filter fun w ↦ w ∈ P.support
        have hSne : S.Nonempty := by
          by_contra hsemp
          rw [Finset.not_nonempty_iff_eq_empty] at hsemp
          apply hTnr_xy
          rw [reachableAvoid_iff_acyclicPath hTacyc hxy]
          intro z hz hzB
          have : z ∈ S := Finset.mem_filter.mpr ⟨hzB, hz⟩
          rw [hsemp] at this
          exact Finset.notMem_empty z this
        by_cases hhitH : ∃ w ∈ S, r < T.degree w
        · -- Contradiction: build an `AugTree Set.univ w` for `w` with `r < T.degree w`.
          obtain ⟨w, hwS, hwgt⟩ := hhitH
          obtain ⟨hwB, hwP⟩ := Finset.mem_filter.mp hwS
          have hwA : w ∈ activeVerts U T := mem_activeVerts_iff.mpr (Or.inr (by omega))
          have hwx : w ≠ x := fun h ↦ hxB (h ▸ hwB)
          have hwy : w ≠ y := fun h ↦ hyB (h ▸ hwB)
          have htx' : AugTree G T U r hTacyc {z ∈ Set.univ | ReachableAvoid T {w} x z} x :=
            tx.mono fun z hz ↦ ⟨trivial, hz.anti_faults (Finset.singleton_subset_iff.mpr hwB)⟩
          have hty' : AugTree G T U r hTacyc {z ∈ Set.univ | ReachableAvoid T {w} y z} y :=
            ty.mono fun z hz ↦ ⟨trivial, hz.anti_faults (Finset.singleton_subset_iff.mpr hwB)⟩
          exact ((hno_root_aug w hwgt).false
            (.branch trivial hwA (by omega) trivial trivial hxA hyA hx_le hy_le hxy hwP hwx hwy
              Q hQpath hQint htx' hty')).elim
        · -- Every vertex in `S` has degree `r`: remove `S` from `B` and recurse.
          push Not at hhitH
          set B' := B \ S with hB'_def
          have hS_sub_B : S ⊆ B := Finset.filter_subset _ _
          have hB'_card : B'.card < B.card := by
            have hadd := Finset.card_sdiff_add_card_eq_card hS_sub_B
            rw [← hB'_def] at hadd
            have hpos := Finset.card_pos.mpr hSne
            omega
          have hB'_sub_B : B' ⊆ B := Finset.sdiff_subset
          have hB'_sub : B' ⊆ B₀ := hB'_sub_B.trans hsub
          have hB'_H : ∀ v, r < T.degree v → v ∈ B' := by
            intro v hgt
            rw [Finset.mem_sdiff]
            refine ⟨hH v hgt, fun hvS ↦ ?_⟩
            have := hhitH v hvS
            omega
          have hP_avoid_B' : ∀ z ∈ P.support, z ∉ B' := by
            intro z hz hzB'
            obtain ⟨hzB, hznotS⟩ := Finset.mem_sdiff.mp hzB'
            exact hznotS (Finset.mem_filter.mpr ⟨hzB, hz⟩)
          have haug' : ∀ v ∈ activeVerts U T, v ∉ B' →
              Nonempty (AugTree G T U r hTacyc {z | ReachableAvoid T B' v z} v) := by
            intro v hvA hvnotB'
            by_cases hvB : v ∈ B
            · have hvS : v ∈ S := by
                by_contra hnotS
                exact hvnotB' (Finset.mem_sdiff.mpr ⟨hvB, hnotS⟩)
              have hvP : v ∈ P.support := (Finset.mem_filter.mp hvS).2
              have hvdeg : r ≤ T.degree v := (Finset.mem_filter.mp (hsub hvB)).2
              have hvx : v ≠ x := fun h ↦ hxB (h ▸ hvB)
              have hvy : v ≠ y := fun h ↦ hyB (h ▸ hvB)
              have hvv : ReachableAvoid T B' v v := ReachableAvoid.refl hvnotB'
              have hvx_ra : ReachableAvoid T B' v x := by
                let p₁ := P.takeUntil v hvP
                have h1 : ReachableAvoid T B' x v :=
                  reachableAvoid_iff.mpr ⟨p₁, fun z hz ↦
                    hP_avoid_B' z (Walk.support_takeUntil_subset_support P hvP hz)⟩
                exact h1.symm
              have hvy_ra : ReachableAvoid T B' v y := by
                let p₂ := P.dropUntil v hvP
                exact reachableAvoid_iff.mpr ⟨p₂, fun z hz ↦
                  hP_avoid_B' z (Walk.support_dropUntil_subset_support P hvP hz)⟩
              have htx' : AugTree G T U r hTacyc
                  {z ∈ {u | ReachableAvoid T B' v u} | ReachableAvoid T {v} x z} x :=
                tx.mono fun z hz ↦
                  ⟨hvx_ra.trans (hz.anti_faults hB'_sub_B),
                   hz.anti_faults (Finset.singleton_subset_iff.mpr hvB)⟩
              have hty' : AugTree G T U r hTacyc
                  {z ∈ {u | ReachableAvoid T B' v u} | ReachableAvoid T {v} y z} y :=
                ty.mono fun z hz ↦
                  ⟨hvy_ra.trans (hz.anti_faults hB'_sub_B),
                   hz.anti_faults (Finset.singleton_subset_iff.mpr hvB)⟩
              exact ⟨.branch hvv hvA hvdeg hvx_ra hvy_ra hxA hyA hx_le hy_le hxy hvP hvx hvy
                Q hQpath hQint htx' hty'⟩
            · obtain ⟨tv⟩ := haug v hvA hvB
              exact ⟨tv.mono fun z hz ↦ hz.anti_faults hB'_sub_B⟩
          exact ih B' (by omega) hB'_sub hB'_H haug'
  -- Initialize the shrinking loop at `B₀`.
  have haug₀ : ∀ v ∈ activeVerts U T, v ∉ B₀ →
      Nonempty (AugTree G T U r hTacyc {z | ReachableAvoid T B₀ v z} v) := by
    intro v hvA hvB₀
    have hlt : T.degree v < r := by
      simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvB₀
      exact hvB₀
    exact ⟨.leaf (ReachableAvoid.refl hvB₀) hvA hlt⟩
  obtain ⟨B, hBsub, hBH, hsfB⟩ := hloop B₀.card B₀ le_rfl (Finset.Subset.refl _)
    (fun v hgt ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩) haug₀
  have hBdeg_ge : ∀ b ∈ B, r ≤ T.degree b := fun b hb ↦
    (Finset.mem_filter.mp (hBsub hb)).2
  have hnotB_le : ∀ v ∉ B, T.degree v ≤ r := by
    intro v hv
    by_contra hgt
    exact hv (hBH v (by omega))
  have hdel_deg_le : ∀ v, (deleteVertsGraph T B).degree v ≤ r := by
    intro v
    by_cases hvB : v ∈ B
    · have hnf : (deleteVertsGraph T B).neighborFinset v = ∅ := by
        ext u
        simp only [SimpleGraph.mem_neighborFinset, deleteVertsGraph_adj, Finset.notMem_empty,
          iff_false, not_and]
        intro h
        exact (h hvB).elim
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
      simp
    · have hle : (deleteVertsGraph T B).degree v ≤ T.degree v :=
        Finset.card_le_card fun u hu ↦
          (T.mem_neighborFinset v u).mpr (((deleteVertsGraph_adj T B v u).mp
            ((deleteVertsGraph T B).mem_neighborFinset v u |>.mp hu)).2.2)
      exact hle.trans (hnotB_le v hvB)
  refine ⟨T, inferInstance, B, hTsf, hsfB, hnotB_le, hdel_deg_le, ?_, ?_⟩
  · intro hU
    exact pruned_forest_high_degree_bounds T hTacyc U B hr hTleaves hBdeg_ge hU
  · intro hUe
    subst hUe
    by_contra hBne
    have hne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBne
    obtain ⟨b₀, hb₀⟩ := hne
    have hpos : 0 < T.degree b₀ := by
      have := hBdeg_ge b₀ hb₀
      omega
    have hb₀A : b₀ ∈ activeVerts ∅ T := mem_activeVerts_iff.mpr (Or.inr hpos)
    obtain ⟨u, hu, _⟩ := exists_terminal_reachable_of_mem_activeVerts hTpr hb₀A
    exact Finset.notMem_empty u hu

/-- Theorem `thm:Decomp` (Duan–Pettie, SODA 2020; `main.tex:462-475`, real-valued form):
for every finite graph `G`, nonempty terminal set `U`, and parameter `r ≥ 3`, there exist a
Steiner forest `T` for `U` in `G` and a vertex set `B` with `|B| < |U| / (r - 2)` and
`|B ∩ U| < |U| / (r - 1)`. -/
theorem duan_pettie_decomp_real [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (hU : U.Nonempty) {r : ℕ} (hr : 3 ≤ r) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj) (B : Finset V),
      IsSteinerForest G U T ∧
      IsSteinerForestAvoid G U B T ∧
      (∀ v ∉ B, T.degree v ≤ r) ∧
      (∀ v, (deleteVertsGraph T B).degree v ≤ r) ∧
      (B.card : ℝ) < (U.card : ℝ) / ((r : ℝ) - 2) ∧
      ((B ∩ U).card : ℝ) < (U.card : ℝ) / ((r : ℝ) - 1) := by
  obtain ⟨T, _, B, h1, h2, h3, h4, h5, _⟩ := duan_pettie_decomp G U hr
  obtain ⟨hb1, hb2⟩ := h5 hU
  have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  refine ⟨T, inferInstance, B, h1, h2, h3, h4, ?_, ?_⟩
  · rw [lt_div_iff₀ hr2]
    have hcast : (((r - 2) * B.card : ℕ) : ℝ) < (U.card : ℝ) := by exact_mod_cast hb1
    push_cast at hcast
    rw [Nat.cast_sub (by omega : 2 ≤ r)] at hcast
    push_cast at hcast
    linarith
  · rw [lt_div_iff₀ hr1]
    have hcast : (((r - 1) * (B ∩ U).card : ℕ) : ℝ) < (U.card : ℝ) := by exact_mod_cast hb2
    push_cast at hcast
    rw [Nat.cast_sub (by omega : 1 ≤ r)] at hcast
    push_cast at hcast
    linarith

end WitnessTree

end Papers.arxiv_2506_23215

end
