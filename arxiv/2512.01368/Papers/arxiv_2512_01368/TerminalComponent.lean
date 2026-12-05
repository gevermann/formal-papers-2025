module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Thomsen, "On the future cover of a
   sofic shift", arXiv:2512.01368, https://arxiv.org/abs/2512.01368v4. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01368.KriegerTheorem

/-!
# The Terminal Component in the Future Cover of an Irreducible Sofic Shift (§2.5)

Formalization of §2.5 of Klaus Thomsen, *On the future cover of a sofic shift*
(`arXiv:2512.01368` `v4`), under standard Lean axioms.

## Main declarations

* `lemma_01_10_25`: for a right-resolving, sink-free, follower-separated
  finite labeled graph `H` and terminal component `C`, `(H_C, L_H)` is a minimal right-resolving
  presentation of `L_H(X_C)` and is isomorphic to every such presentation.
* `lemma_01_10_25a`: for a right-resolving, regular, follower-separated
  finite labeled graph `H`, terminal component `C`, and vertex `v ∈ C`, there is a positive-length
  walk terminating at `v` whose label is a magic word terminating at `v` (in particular,
  synchronizing for `L_H(X_H)` with word follower set `f_H(v)`).
* `prop_29_09_25bx`: for an irreducible sofic shift `Y`, `\mathbb{K}(Y)`
  has a unique terminal component `C`, and `(\mathbb{K}(Y)_C, L_{\mathbb{K}(Y)})` is a minimal
  right-resolving presentation of `Y` (isomorphic to every minimal right-resolving presentation).
* `lemma_30_09_25a`: any topological conjugacy `χ : X_G ≃ X_H` between edge
  shifts of finite essential graphs with unique terminal components `C, C'` maps `X_C` onto
  `X_{C'}`.
* `cor_30_09_25x`: for a conjugacy `ψ : Y ≃ Z` of irreducible sofic shifts,
  Krieger's lift `\psi_{\mathbb{K}}` maps the terminal component `X_C` onto `X_{C'}`.
* `cor_30_09_25b` (`\label{30-09-25b}`, `\eqref{30-09-25c}`): Krieger's Corollary 2.16 — every
  conjugacy `ψ : Y ≃ Z` between irreducible sofic shifts lifts uniquely to a conjugacy
  `φ : X_G ≃ X_H` between their minimal right-resolving presentations intertwining `L_G` and `L_H`.
* `cor_30_09_25bx` (`\label{30-09-25bx}`, `\eqref{30-09-25c}`): Fischer-cover formulation
  `\mathbb{F}(Y) := \mathbb{K}(Y)_C` of Krieger's Corollary 2.16.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01368

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

universe u v w u' v' w'

/-! ### 1. Auxiliary walk and periodicity helpers -/

section Helpers

private theorem anchoredWalk_tgt_mem_of_isHereditary {V : Type u} {E : Type v} {A : Type w}
    {H : LabeledGraph V E A} {U : Set V} (hU : H.IsHereditarySet U) {u v : V} {n : ℕ}
    (p : H.AnchoredWalk u v n) (hu : u ∈ U) : v ∈ U := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact p.eq_of_zero rfl ▸ hu
  · have hher := LabeledGraph.isHereditarySet_iff.mp hU
    have hstep : ∀ i (hi : i < n), H.tgt (p.toWalk.edges ⟨i, hi⟩) ∈ U := by
      intro i
      induction i with
      | zero =>
        intro hi
        refine hher (p.toWalk.edges ⟨0, hi⟩) ?_
        have hsrc : H.src (p.toWalk.edges ⟨0, hi⟩) = u := by
          simpa [LabeledGraph.Walk.src_apply] using p.src_eq hn
        rwa [hsrc]
      | succ k ih =>
        intro hi
        have hk : k < n := Nat.lt_of_succ_lt hi
        refine hher (p.toWalk.edges ⟨k + 1, hi⟩) ?_
        rw [← p.toWalk.adj k hi]
        exact ih hk
    have htgt := p.tgt_eq hn
    rw [LabeledGraph.Walk.tgt_apply] at htgt
    rw [← htgt]
    exact hstep (n - 1) (Nat.sub_lt hn Nat.one_pos)

private theorem anchoredWalk_edges_mem_of_isHereditary {V : Type u} {E : Type v} {A : Type w}
    {H : LabeledGraph V E A} {U : Set V} (hU : H.IsHereditarySet U) {u v : V} {n : ℕ}
    (p : H.AnchoredWalk u v n) (hu : u ∈ U) (i : Fin n) :
    H.src (p.toWalk.edges i) ∈ U ∧ H.tgt (p.toWalk.edges i) ∈ U := by
  have hher := LabeledGraph.isHereditarySet_iff.mp hU
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hsrc : ∀ k (hk : k < n), H.src (p.toWalk.edges ⟨k, hk⟩) ∈ U := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : H.src (p.toWalk.edges ⟨0, hk⟩) = u := by
        simpa [LabeledGraph.Walk.src_apply] using p.src_eq hn
      rwa [h0]
    | succ k ih =>
      intro hk
      rw [← p.toWalk.adj k hk]
      exact hher _ (ih (Nat.lt_of_succ_lt hk))
  have hs := hsrc i.1 i.2
  exact ⟨hs, hher _ hs⟩

private theorem restrictShift_one_iterate_eq {A : Type*} [TopologicalSpace A]
    (X : Subshift A ℤ) (k : ℕ) (x : X) :
    (X.restrictShift 1)^[k] x = X.restrictShift (k : ℤ) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Subshift.restrictShift_add]
    exact congrArg (fun m : ℤ ↦ X.restrictShift m x) (by omega)

private theorem periodic_add_mul {A : Type*} [TopologicalSpace A] {X : Subshift A ℤ} {p : X}
    {q : ℕ} (hp : (X.restrictShift 1)^[q] p = p) (t : ℕ) (j : ℤ) :
    p.1 (((t * q : ℕ) : ℤ) + j) = p.1 j := by
  have hstep : ∀ i : ℤ, p.1 ((q : ℤ) + i) = p.1 i := fun i ↦ by
    have hq : X.restrictShift (q : ℤ) p = p := (restrictShift_one_iterate_eq X q p).symm.trans hp
    simpa [Subshift.coe_restrictShift, shift_apply] using congrFun (congrArg Subtype.val hq) i
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, Nat.cast_add, add_assoc]
    simpa [add_comm] using (ih ((q : ℤ) + j)).trans (hstep j)

private theorem exists_min_nat_image {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℕ) :
    ∃ x ∈ S, ∀ y ∈ S, f x ≤ f y := by
  obtain ⟨x, hx, hfx⟩ :=
    (Set.mem_image _ _ _).mp (WellFounded.min_mem Nat.lt_wfRel.wf (f '' S) (hS.image f))
  exact ⟨x, hx, fun y hy ↦
    not_lt.mp fun hlt ↦ WellFounded.not_lt_min Nat.lt_wfRel.wf (f '' S) ⟨y, hy, rfl⟩ (hfx ▸ hlt)⟩

private theorem walk_label_getElem_of_eq {V E A : Type*} {G : LabeledGraph V E A} {n : ℕ}
    {w : G.Walk n} {s : List A} (hw : w.label = s) (i : ℕ) (hi : i < s.length) :
    G.label (w.edges ⟨i, by rw [← w.length_label, hw]; exact hi⟩) = s[i] := by
  have hi' : i < w.label.length := hw ▸ hi
  rw [← LabeledGraph.Walk.getElem_label w i hi']
  simp [hw]

private def walkCast {V E A : Type*} {G : LabeledGraph V E A} {n m : ℕ} (h : n = m)
    (w : G.Walk n) : G.Walk m :=
  ⟨fun i ↦ w.edges ⟨i.1, h ▸ i.2⟩, fun i hi ↦ w.adj i (h ▸ hi)⟩

private theorem walkCast_label {V E A : Type*} {G : LabeledGraph V E A} {n m : ℕ} (h : n = m)
    (w : G.Walk n) : (walkCast h w).label = w.label := by
  subst h
  ext
  simp [walkCast, LabeledGraph.Walk.label_def]

private def anchoredWalkCast {V E A : Type*} {G : LabeledGraph V E A}
    {u v : V} {n m : ℕ} (h : n = m) (w : G.AnchoredWalk u v n) : G.AnchoredWalk u v m where
  toWalk := walkCast h w.toWalk
  src_eq hm := by simpa [walkCast, LabeledGraph.Walk.src_apply] using w.src_eq (h ▸ hm)
  tgt_eq hm := by
    have hn : 0 < n := h ▸ hm
    have ht := w.tgt_eq hn
    rw [LabeledGraph.Walk.tgt_apply] at ht
    simpa [walkCast, LabeledGraph.Walk.tgt_apply,
      (Fin.ext (by dsimp; omega) : (⟨m - 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩)] using ht
  eq_of_zero hm := w.eq_of_zero (h ▸ hm)

private theorem anchoredWalkCast_label {V E A : Type*} {G : LabeledGraph V E A} {u v : V}
    {n m : ℕ} (h : n = m) (w : G.AnchoredWalk u v n) :
    (anchoredWalkCast h w).toWalk.label = w.toWalk.label := walkCast_label h w.toWalk

private def anchoredWalkTakePos {V E A : Type*} {G : LabeledGraph V E A} {u v : V} {n : ℕ}
    (p : G.AnchoredWalk u v n) {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    G.AnchoredWalk u (G.src (p.toWalk.edges ⟨k, hkn⟩)) k where
  toWalk := p.toWalk.take k (Nat.le_of_lt hkn)
  src_eq _ := by
    simpa [LabeledGraph.Walk.src_apply, LabeledGraph.Walk.take_def] using
      p.src_eq (Nat.lt_trans hk0 hkn)
  tgt_eq _ := by
    simp only [LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.take_def]
    simpa [show k - 1 + 1 = k by omega] using p.toWalk.adj (k - 1) (by omega)
  eq_of_zero h0 := absurd h0 (Nat.ne_of_gt hk0)

private def anchoredWalkDropPos {V E A : Type*} {G : LabeledGraph V E A} {u v : V} {n : ℕ}
    (p : G.AnchoredWalk u v n) {k : ℕ} (hkn : k < n) :
    G.AnchoredWalk (G.src (p.toWalk.edges ⟨k, hkn⟩)) v (n - k) where
  toWalk := p.toWalk.drop k (Nat.le_of_lt hkn)
  src_eq _ := by simp [LabeledGraph.Walk.src_apply, LabeledGraph.Walk.drop_def]
  tgt_eq _ := by
    have ht := p.tgt_eq (Nat.lt_of_le_of_lt (Nat.zero_le k) hkn)
    rw [LabeledGraph.Walk.tgt_apply] at ht
    simpa [LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.drop_def,
      show k + (n - k - 1) = n - 1 by omega] using ht
  eq_of_zero _ := by omega

private def glueWalkAndRay {V E A : Type*} {G : LabeledGraph V E A} {k : ℕ} (W : G.Walk k)
    (γ : ℕ → E) : ℕ → E :=
  fun n ↦ if hn : n < k then W.edges ⟨n, hn⟩ else γ (n - k)

private theorem glueWalkAndRay_mem_oneSidedShift {V E A : Type*} [TopologicalSpace E]
    [DiscreteTopology E] {G : LabeledGraph V E A} {k : ℕ} (hk : 0 < k) (W : G.Walk k)
    {γ : ℕ → E} (hγ : γ ∈ G.oneSidedShift) (h0 : G.src (γ 0) = W.tgt hk) :
    glueWalkAndRay W γ ∈ G.oneSidedShift :=
  LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by
    dsimp only [glueWalkAndRay]
    by_cases hn1 : n + 1 < k
    · simp only [show n < k by omega, hn1, ↓reduceDIte]
      exact W.adj n hn1
    · by_cases hn0 : n < k
      · simp only [hn0, hn1, ↓reduceDIte, show n + 1 - k = 0 by omega]
        rw [← (Fin.ext (by dsimp; omega) :
            (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k) = ⟨n, hn0⟩),
          ← LabeledGraph.Walk.tgt_apply]
        exact h0.symm
      · simp only [hn0, hn1, ↓reduceDIte, show n + 1 - k = n - k + 1 by omega]
        exact LabeledGraph.mem_oneSidedShift_iff.mp hγ (n - k)

private theorem glueWalkAndRay_src_zero {V E A : Type*} {G : LabeledGraph V E A} {k : ℕ}
    (hk : 0 < k) (W : G.Walk k) (γ : ℕ → E) : G.src (glueWalkAndRay W γ 0) = W.src hk := by
  dsimp only [glueWalkAndRay]
  simp only [hk, ↓reduceDIte, LabeledGraph.Walk.src_apply]

private theorem exists_atTop_eq_of_clusterPt_comp {β α : Type*} [TopologicalSpace β]
    [TopologicalSpace α] [DiscreteTopology α] {seq : ℕ → β} {γ : β}
    (hcl : ClusterPt γ (Filter.map seq Filter.atTop)) {g : β → α} (hg : Continuous g) (N : ℕ) :
    ∃ k ≥ N, g (seq k) = g γ := by
  have hfreq : ∃ᶠ k in Filter.atTop, seq k ∈ g ⁻¹' {g γ} := Filter.frequently_map.mp
    (clusterPt_iff_frequently.mp hcl _ (((isOpen_discrete _).preimage hg).mem_nhds rfl))
  obtain ⟨k, hkx, hkN⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop N)).exists
  exact ⟨k, hkN, hkx⟩

private theorem mem_vertexFollowerSet_iff_forall_prefix {V : Type u} {E : Type v} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E] {G : LabeledGraph V E A}
    {v : V} {z : ℕ → A} : z ∈ G.vertexFollowerSet v ↔
      ∀ k : ℕ, ∃ (v' : V) (p : G.AnchoredWalk v v' (k + 1)),
        p.toWalk.label = List.ofFn fun i : Fin (k + 1) ↦ z i.1 := by
  refine ⟨fun h k ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨γ, hγ, hsrc, hlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp h
    let w := LabeledGraph.Walk.ofOneSidedShift hγ (k + 1)
    refine ⟨w.tgt (Nat.succ_pos k), ⟨w, fun _ ↦ by simpa [w] using hsrc, fun _ ↦ rfl, fun h0 ↦
      absurd h0 (Nat.succ_ne_zero k)⟩, List.ext_getElem (by simp) fun i _ _ ↦ ?_⟩
    rw [LabeledGraph.Walk.getElem_label]
    simp only [w, LabeledGraph.Walk.edges_ofOneSidedShift, List.getElem_ofFn]
    simpa [oneBlockCode_apply] using congrFun hlbl i
  · choose v' p hp using hall
    let seq : ℕ → (ℕ → E) := fun k i ↦
      if hi : i ≤ k then (p k).toWalk.edges ⟨i, by omega⟩ else (p 0).toWalk.edges 0
    obtain ⟨γ, hcl⟩ := exists_clusterPt_of_compactSpace (Filter.map seq Filter.atTop)
    exact LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨γ,
      LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by
        obtain ⟨k, _, heq⟩ := exists_atTop_eq_of_clusterPt_comp hcl
          ((continuous_apply n).prodMk (continuous_apply (n + 1))) (n + 1)
        have he1 : seq k n = γ n := congrArg Prod.fst heq
        have he2 : seq k (n + 1) = γ (n + 1) := congrArg Prod.snd heq
        dsimp only [seq] at he1 he2
        simp only [show n ≤ k by omega, show n + 1 ≤ k by omega, ↓reduceDIte] at he1 he2
        rw [← he1, ← he2]
        exact (p k).toWalk.adj n (by omega), by
        obtain ⟨k, _, heq⟩ := exists_atTop_eq_of_clusterPt_comp hcl (continuous_apply 0) 0
        dsimp only [seq] at heq
        simp only [zero_le, ↓reduceDIte] at heq
        rw [← heq, ← LabeledGraph.Walk.src_apply _ (Nat.succ_pos k)]
        exact (p k).src_eq (Nat.succ_pos k),
      funext fun n ↦ by
        obtain ⟨k, hk, heq⟩ := exists_atTop_eq_of_clusterPt_comp hcl (continuous_apply n) n
        dsimp only [seq] at heq
        simp only [hk, ↓reduceDIte] at heq
        have h1 := walk_label_getElem_of_eq (hp k) n (by rw [List.length_ofFn]; omega)
        simp only [List.getElem_ofFn] at h1
        simpa [← heq] using h1⟩

private theorem exists_focusing_word_extension {V : Type u} {E : Type v} {A : Type w}
    [Finite V] [Finite E] [TopologicalSpace E] [DiscreteTopology E]
    {H : LabeledGraph V E A} (hns : H.HasNoSinks) (hrr : H.IsRightResolving)
    {w₀ : List A} (hw₀_pos : 0 < w₀.length)
    (hw₀_real : ∃ (u : V) (v : V) (p : H.AnchoredWalk u v w₀.length), p.toWalk.label = w₀) :
    ∃ (u : List A) (v₀ : V),
      (∃ (u' : V) (w : H.AnchoredWalk u' v₀ (w₀ ++ u).length), w.toWalk.label = w₀ ++ u) ∧
      ∀ (u₁ v₁ : V) (W : H.AnchoredWalk u₁ v₁ (w₀ ++ u).length),
        W.toWalk.label = w₀ ++ u → H.vertexFollowerSet v₁ = H.vertexFollowerSet v₀ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let termSet : List A → Finset V := fun m ↦ Finset.univ.filter fun v ↦
    ∃ (u : V) (w : H.AnchoredWalk u v m.length), w.toWalk.label = m
  let follImg : List A → Finset (Set (ℕ → A)) := fun m ↦ (termSet m).image H.vertexFollowerSet
  let S : Set (List A) := {m : List A | (∃ u : List A, m = w₀ ++ u) ∧ (termSet m).Nonempty}
  obtain ⟨u_init, v_init, p_init, hp_init⟩ := hw₀_real
  have hS_ne : S.Nonempty := ⟨w₀, ⟨[], by simp⟩, v_init, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, u_init, p_init, hp_init⟩⟩
  obtain ⟨m, ⟨⟨u_m, hm_eq⟩, v₀, hv₀_mem⟩, hmin⟩ :=
    exists_min_nat_image hS_ne fun m ↦ (follImg m).card
  have hm_pos : 0 < m.length := by
    rw [hm_eq, List.length_append]
    exact Nat.add_pos_left hw₀_pos _
  obtain ⟨_, u₀, walk₀, hwalk₀⟩ := Finset.mem_filter.mp hv₀_mem
  refine ⟨u_m, v₀, ⟨u₀, anchoredWalkCast (congrArg List.length hm_eq) walk₀,
      (anchoredWalkCast_label _ walk₀).trans (hwalk₀.trans hm_eq)⟩,
    fun u₁ v₁ W hW ↦ ?_⟩
  let W₁ : H.AnchoredWalk u₁ v₁ m.length := anchoredWalkCast (congrArg List.length hm_eq.symm) W
  have hW₁ : W₁.toWalk.label = m := (anchoredWalkCast_label _ W).trans (hW.trans hm_eq.symm)
  by_contra hne
  have hv₁_mem : v₁ ∈ termSet m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, W₁, hW₁⟩
  obtain ⟨va, hva_mem, vb, hvb_mem, z, hza, hzb⟩ : ∃ va ∈ termSet m, ∃ vb ∈ termSet m,
      ∃ z ∈ H.vertexFollowerSet va, z ∉ H.vertexFollowerSet vb := by
    by_cases hsub : H.vertexFollowerSet v₁ ⊆ H.vertexFollowerSet v₀
    · obtain ⟨z, hz₀, hz₁⟩ := Set.not_subset.mp fun h0 ↦ hne (Set.Subset.antisymm hsub h0)
      exact ⟨v₀, hv₀_mem, v₁, hv₁_mem, z, hz₀, hz₁⟩
    · obtain ⟨z, hz₁, hz₀⟩ := Set.not_subset.mp hsub
      exact ⟨v₁, hv₁_mem, v₀, hv₀_mem, z, hz₁, hz₀⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ¬ ∃ (v' : V) (p : H.AnchoredWalk vb v' (r + 1)),
      p.toWalk.label = List.ofFn fun i : Fin (r + 1) ↦ z i.1 := by
    by_contra hall
    push Not at hall
    exact hzb (mem_vertexFollowerSet_iff_forall_prefix.mpr hall)
  let u_ext : List A := List.ofFn fun i : Fin (r + 1) ↦ z i.1
  have hu_len : u_ext.length = r + 1 := List.length_ofFn
  have hu_pos : 0 < u_ext.length := by rw [hu_len]; exact Nat.succ_pos r
  obtain ⟨va', pa, hpa⟩ := mem_vertexFollowerSet_iff_forall_prefix.mp hza r
  obtain ⟨_, ua, wa, hwa⟩ := Finset.mem_filter.mp hva_mem
  let m' : List A := m ++ u_ext
  have hm'_pfx : ∃ u' : List A, m' = w₀ ++ u' :=
    ⟨u_m ++ u_ext, by simp [m', hm_eq, List.append_assoc]⟩
  have hlen_m' : m.length + (r + 1) = m'.length := by simp [m', hu_len]
  have hva'_mem : va' ∈ termSet m' := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ua, anchoredWalkCast hlen_m' (wa.append pa),
      (anchoredWalkCast_label hlen_m' _).trans <| by
        rw [LabeledGraph.AnchoredWalk.label_append, hwa, hpa]⟩
  have hsub_img : follImg m' ⊆ ((follImg m).erase (H.vertexFollowerSet vb)).image
      (wordSeqLeftQuotient u_ext) := fun F hF ↦ by
    obtain ⟨v', hv'_mem, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨_, u, W₂_all, hW_lbl⟩ := Finset.mem_filter.mp hv'_mem
    let W' : H.AnchoredWalk u v' (m.length + u_ext.length) :=
      anchoredWalkCast List.length_append W₂_all
    have hW'_lbl : W'.toWalk.label = m ++ u_ext := (anchoredWalkCast_label _ W₂_all).trans hW_lbl
    have hlen_pos : m.length < m.length + u_ext.length := by omega
    let v_mid : V := H.src (W'.toWalk.edges ⟨m.length, hlen_pos⟩)
    let W_pref : H.AnchoredWalk u v_mid m.length := anchoredWalkTakePos W' hm_pos hlen_pos
    let W_suf : H.AnchoredWalk v_mid v' u_ext.length :=
      anchoredWalkCast (Nat.add_sub_cancel_left _ _) (anchoredWalkDropPos W' hlen_pos)
    have hW_pref_lbl : W_pref.toWalk.label = m := by
      change (W'.toWalk.take m.length (Nat.le_of_lt hlen_pos)).label = m
      rw [LabeledGraph.Walk.label_take, hW'_lbl, List.take_left]
    have hW_suf_lbl : W_suf.toWalk.label = u_ext :=
      (anchoredWalkCast_label _ _).trans <| by
        change (W'.toWalk.drop m.length (Nat.le_of_lt hlen_pos)).label = u_ext
        rw [LabeledGraph.Walk.label_drop, hW'_lbl, List.drop_left]
    have hvmid_ne : H.vertexFollowerSet v_mid ≠ H.vertexFollowerSet vb := fun heq ↦ by
      obtain ⟨γ, hγ, hγ0⟩ := hns.exists_mem_oneSidedShift_src_eq v'
      let γ' : ℕ → E := glueWalkAndRay W_suf.toWalk γ
      have hy_in : oneBlockCode H.label γ' ∈ H.vertexFollowerSet vb :=
        heq ▸ LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨γ',
          glueWalkAndRay_mem_oneSidedShift hu_pos W_suf.toWalk hγ
            (hγ0.trans (W_suf.tgt_eq hu_pos).symm),
          (glueWalkAndRay_src_zero hu_pos W_suf.toWalk γ).trans (W_suf.src_eq hu_pos), rfl⟩
      obtain ⟨v_b', pb, hpb⟩ := mem_vertexFollowerSet_iff_forall_prefix.mp hy_in r
      refine hr ⟨v_b', pb, hpb.trans (List.ext_getElem (by simp) fun idx h₁ _ ↦ ?_)⟩
      have hidx_r : idx < r + 1 := by simpa using h₁
      have hidx_w : idx < u_ext.length := hu_len ▸ hidx_r
      simp only [List.getElem_ofFn, oneBlockCode_apply, γ', glueWalkAndRay, hidx_w, ↓reduceDIte]
      have h3 := walk_label_getElem_of_eq hW_suf_lbl idx hidx_w
      simp only [u_ext, List.getElem_ofFn] at h3
      exact h3
    refine Finset.mem_image.mpr ⟨H.vertexFollowerSet v_mid, Finset.mem_erase.mpr ⟨hvmid_ne,
      Finset.mem_image.mpr ⟨v_mid, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, W_pref,
        hW_pref_lbl⟩, rfl⟩⟩, hW_suf_lbl ▸ hrr.wordSeqLeftQuotient_vertexFollowerSet W_suf⟩
  have hle1 := Finset.card_le_card hsub_img
  have hle2 := Finset.card_image_le (s := (follImg m).erase (H.vertexFollowerSet vb))
    (f := wordSeqLeftQuotient u_ext)
  have hlt3 :=
    Finset.card_erase_lt_of_mem (s := follImg m) (Finset.mem_image.mpr ⟨vb, hvb_mem, rfl⟩)
  have hge := hmin m' ⟨hm'_pfx, va', hva'_mem⟩
  omega

end Helpers

/-! ### 2. Terminal components, synchronizing walks, and the future cover (§2.5) -/

section TerminalSynchronizing

/-- **Lemma 2.20**: for a finite right-resolving, sink-free,
follower-separated labeled graph `(H, L_H)` and a terminal component `C` in `H`, `(H_C, L_H)` is
a minimal right-resolving presentation of `L_H(X_C)` and is isomorphic as a labeled graph to any
minimal right-resolving presentation of `L_H(X_C)`. -/
theorem lemma_01_10_25 {V : Type u} {E : Type v} {A : Type w}
    [Finite V] [Finite E] [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace A] [T2Space A]
    {H : LabeledGraph V E A} (hrr : H.IsRightResolving) (hns : H.HasNoSinks)
    (hsep : H.IsFollowerSeparated) {C : H.Component} (hC : H.IsTerminalComponent C) :
    IsMinimalRightResolvingPresentation (H.componentSubgraph C)
      (H.componentSubgraph C).presentedShift ∧
    ∀ {V' : Type u'} {E' : Type v'} [Finite V'] [Finite E']
      [TopologicalSpace E'] [DiscreteTopology E'] (G : LabeledGraph V' E' A),
      IsMinimalRightResolvingPresentation G (H.componentSubgraph C).presentedShift →
        Nonempty (LabeledGraphEquiv (H.componentSubgraph C) G) := by
  have hmin : IsMinimalRightResolvingPresentation (H.componentSubgraph C)
      (H.componentSubgraph C).presentedShift :=
    isMinimalRightResolvingPresentation_iff.mpr
      ⟨H.componentSubgraph_isStronglyConnected C, hrr.componentSubgraph C,
        hC.componentSubgraph_isFollowerSeparated hns hsep, rfl⟩
  exact ⟨hmin, fun G hG ↦ ⟨hmin.equiv hG⟩⟩

/-- **Lemma 2.21**: in a finite right-resolving, regular, and
follower-separated labeled graph `(H, L_H)` with terminal component `C`, every vertex `v ∈ C` is
the terminal vertex of a positive-length walk `p` in `H` whose label is a magic word terminating
at `v` (in particular, synchronizing for `L_H(X_H)` with
`twoSidedWordFollowerSet L_H(X_H) p.toWalk.label = f_H(v)`). -/
theorem lemma_01_10_25a {V : Type u} {E : Type v} {A : Type w}
    [Finite V] [Finite E] [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {H : LabeledGraph V E A} (hrr : H.IsRightResolving) (hreg : IsRegularGraph H)
    (hsep : H.IsFollowerSeparated)
    {C : H.Component} (hC : H.IsTerminalComponent C) {v : V} (hv : v ∈ C.carrier) :
    ∃ (u₀ : V) (n : ℕ) (p : H.AnchoredWalk u₀ v n),
      0 < n ∧
      H.IsMagicWord p.toWalk.label v ∧
      IsTwoSidedSynchronizingWord (H.presentedShift : Set (ℤ → A)) p.toWalk.label ∧
      twoSidedWordFollowerSet (H.presentedShift : Set (ℤ → A)) p.toWalk.label =
        H.vertexFollowerSet v := by
  have hess : H.IsEssential := hreg.isEssential
  have hsofic : H.presentedShift.IsSofic := H.presentedShift_isSofic
  obtain ⟨z, hz, hztgt, hzfoll⟩ := isRegularVertex_iff.mp ((isRegularGraph_iff.mp hreg) v)
  let y : ℤ → A := oneBlockCode H.label z
  have hy : y ∈ H.presentedShift := LabeledGraph.mem_presentedShift_iff.mpr ⟨z, hz, rfl⟩
  obtain ⟨N, hN_pos, hN_eq⟩ := lemma_27e_09_25 hsofic hy
  let w₀ : List A := List.ofFn fun i : Fin N ↦ y (-(N : ℤ) + (i.1 : ℤ))
  have hw₀_foll : twoSidedWordFollowerSet (H.presentedShift : Set (ℤ → A)) w₀ =
      H.vertexFollowerSet v := (hN_eq N le_rfl).trans hzfoll.symm
  let walk₀ : H.Walk N := LabeledGraph.Walk.ofEdgeShift hz (-(N : ℤ)) N
  let u₀ : V := walk₀.src hN_pos
  have hwalk₀_tgt : walk₀.tgt hN_pos = v := by
    simp only [walk₀, LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.edges_ofEdgeShift]
    rw [show -(N : ℤ) + ((N - 1 : ℕ) : ℤ) = -1 by omega]
    exact hztgt
  let p₀ : H.AnchoredWalk u₀ v N :=
    ⟨walk₀, fun _ ↦ rfl, fun _ ↦ hwalk₀_tgt, fun h0 ↦ absurd h0 (Nat.ne_of_gt hN_pos)⟩
  have hp₀_lbl : p₀.toWalk.label = w₀ :=
    List.ext_getElem (by simp [w₀]) fun i hi _ ↦ by
      rw [LabeledGraph.Walk.getElem_label]
      simp [p₀, walk₀, w₀, y, oneBlockCode_apply]
  have hw₀_len : w₀.length = N := List.length_ofFn
  have hw₀_pos : 0 < w₀.length := hw₀_len ▸ hN_pos
  let p₀' : H.AnchoredWalk u₀ v w₀.length := anchoredWalkCast hw₀_len.symm p₀
  have hp₀'_lbl : p₀'.toWalk.label = w₀ := (anchoredWalkCast_label _ p₀).trans hp₀_lbl
  obtain ⟨u, _, ⟨_, w_focus, hw_focus⟩, hfocus⟩ :=
    exists_focusing_word_extension hess.hasNoSinks hrr hw₀_pos ⟨u₀, v, p₀', hp₀'_lbl⟩
  have hm_ne : w₀ ++ u ≠ [] :=
    List.length_pos_iff.mp (by rw [List.length_append]; exact Nat.add_pos_left hw₀_pos u.length)
  have hm_mem : w₀ ++ u ∈ biLanguage (H.presentedShift : Set (ℤ → A)) :=
    (hess.mem_biLanguage_presentedShift_iff_of_ne_nil hm_ne).mpr ⟨w_focus.toWalk, hw_focus⟩
  have hex_γ₁ : ∃ (v₁ : V) (γ₁ : H.AnchoredWalk v v₁ u.length), γ₁.toWalk.label = u := by
    rcases Nat.eq_zero_or_pos u.length with hu0 | hu_pos
    · obtain rfl : u = [] := List.eq_nil_of_length_eq_zero hu0
      exact ⟨v, LabeledGraph.AnchoredWalk.nil H v, by simp [LabeledGraph.AnchoredWalk.nil_def]⟩
    · obtain ⟨r, hr⟩ := twoSidedWordFollowerSet_nonempty_iff.mpr hm_mem
      rw [twoSidedWordFollowerSet_append, hw₀_foll, mem_wordSeqLeftQuotient_iff] at hr
      obtain ⟨η, hη, hη0, hηlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hr
      let w₁ : H.Walk u.length := LabeledGraph.Walk.ofOneSidedShift hη u.length
      refine ⟨w₁.tgt hu_pos,
        ⟨w₁, fun _ ↦ by simpa [w₁] using hη0, fun _ ↦ rfl,
          fun h0 ↦ absurd h0 (Nat.ne_of_gt hu_pos)⟩,
        List.ext_getElem (by simp) fun i _ hi ↦ ?_⟩
      rw [LabeledGraph.Walk.getElem_label]
      have hi' := congrFun hηlbl i
      rw [oneBlockCode_apply, PiNat.prependWord_apply_of_lt hi] at hi'
      simpa [w₁] using hi'
  obtain ⟨v₁, γ₁, hγ₁_lbl⟩ := hex_γ₁
  have hv₁ : v₁ ∈ C.carrier :=
    anchoredWalk_tgt_mem_of_isHereditary (hC.isHereditarySet_carrier hess.hasNoSinks) γ₁ hv
  obtain ⟨m, hm_pos, ⟨γ₂⟩⟩ :=
    LabeledGraph.hasPosPath_iff.mp (LabeledGraph.Component.hasPosPath_of_mem hv₁ hv)
  let p : H.AnchoredWalk u₀ v (N + (u.length + m)) := p₀.append (γ₁.append γ₂)
  have hp_pos : 0 < N + (u.length + m) := by omega
  have hp_lbl : p.toWalk.label = (w₀ ++ u) ++ γ₂.toWalk.label := by
    simp [p, hp₀_lbl, hγ₁_lbl, List.append_assoc]
  have hp_magic : H.IsMagicWord p.toWalk.label v := by
    rw [LabeledGraph.isMagicWord_iff]
    refine ⟨by rw [LabeledGraph.Walk.length_label]; exact hp_pos,
      ⟨u₀, anchoredWalkCast (LabeledGraph.Walk.length_label p.toWalk).symm p,
        anchoredWalkCast_label _ p⟩,
      fun u' v' W hW ↦ ?_⟩
    have hm_len : p.toWalk.label.length = (w₀ ++ u).length + m := by
      rw [hp_lbl, List.length_append, LabeledGraph.Walk.length_label]
    let W' : H.AnchoredWalk u' v' ((w₀ ++ u).length + m) := anchoredWalkCast hm_len W
    have hW' : W'.toWalk.label = (w₀ ++ u) ++ γ₂.toWalk.label :=
      (anchoredWalkCast_label hm_len W).trans (hW.trans hp_lbl)
    have hm₁_pos : 0 < (w₀ ++ u).length := by
      rw [List.length_append]
      exact Nat.add_pos_left hw₀_pos u.length
    have hlt_len : (w₀ ++ u).length < (w₀ ++ u).length + m := Nat.lt_add_of_pos_right hm_pos
    let v_mid : V := H.src (W'.toWalk.edges ⟨(w₀ ++ u).length, hlt_len⟩)
    let W₁ : H.AnchoredWalk u' v_mid (w₀ ++ u).length :=
      anchoredWalkTakePos W' hm₁_pos hlt_len
    let W₂ : H.AnchoredWalk v_mid v' m :=
      anchoredWalkCast (Nat.add_sub_cancel_left _ _) (anchoredWalkDropPos W' hlt_len)
    have hW₁_lbl : W₁.toWalk.label = w₀ ++ u := by
      change (W'.toWalk.take (w₀ ++ u).length (Nat.le_of_lt hlt_len)).label = w₀ ++ u
      rw [LabeledGraph.Walk.label_take, hW', List.take_left]
    have hW₂_lbl : W₂.toWalk.label = γ₂.toWalk.label :=
      (anchoredWalkCast_label _ _).trans <| by
        change (W'.toWalk.drop (w₀ ++ u).length (Nat.le_of_lt hlt_len)).label = γ₂.toWalk.label
        rw [LabeledGraph.Walk.label_drop, hW', List.drop_left]
    have hp_mid_len : N + u.length = (w₀ ++ u).length := by rw [List.length_append, hw₀_len]
    let p_mid : H.AnchoredWalk u₀ v₁ (w₀ ++ u).length :=
      anchoredWalkCast hp_mid_len (p₀.append γ₁)
    have hp_mid_lbl : p_mid.toWalk.label = w₀ ++ u :=
      (anchoredWalkCast_label hp_mid_len _).trans <| by
        rw [LabeledGraph.AnchoredWalk.label_append, hp₀_lbl, hγ₁_lbl]
    have hvmid_eq : H.vertexFollowerSet v_mid = H.vertexFollowerSet v₁ :=
      (hfocus u' v_mid W₁ hW₁_lbl).trans (hfocus u₀ v₁ p_mid hp_mid_lbl).symm
    have hv'_foll : H.vertexFollowerSet v' = H.vertexFollowerSet v := by
      rw [← hrr.wordSeqLeftQuotient_vertexFollowerSet W₂, hW₂_lbl, hvmid_eq,
        hrr.wordSeqLeftQuotient_vertexFollowerSet γ₂]
    exact LabeledGraph.isFollowerSeparated_iff.mp hsep hv'_foll
  exact ⟨u₀, N + (u.length + m), p, hp_pos, hp_magic,
    hp_magic.isTwoSidedSynchronizingWord hess,
    (hp_magic.vertexFollowerSet_eq_twoSidedWordFollowerSet hess).symm⟩

/-- **Proposition 2.22**: for an irreducible sofic shift `Y`, the future
cover `\mathbb{K}(Y)` has a unique terminal component `C`, and
`(\mathbb{K}(Y)_C, L_{\mathbb{K}(Y)})` presents `Y`, is a minimal right-resolving presentation
of `Y`, and is isomorphic as a labeled graph to every minimal right-resolving presentation
of `Y`. -/
theorem prop_29_09_25bx {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible) :
    let _ := finite_futureCoverVertex hY
    (∃! C : (futureCoverGraph (Y : Set (ℤ → A))).Component,
        (futureCoverGraph (Y : Set (ℤ → A))).IsTerminalComponent C) ∧
    ∀ C : (futureCoverGraph (Y : Set (ℤ → A))).Component,
      (futureCoverGraph (Y : Set (ℤ → A))).IsTerminalComponent C →
        ((futureCoverGraph (Y : Set (ℤ → A))).componentSubgraph C).presentedShift = Y ∧
        IsMinimalRightResolvingPresentation
          ((futureCoverGraph (Y : Set (ℤ → A))).componentSubgraph C) Y ∧
        ∀ {V' : Type u'} {E' : Type v'} [Finite V'] [Finite E']
          [TopologicalSpace E'] [DiscreteTopology E'] (G : LabeledGraph V' E' A),
          IsMinimalRightResolvingPresentation G Y →
            Nonempty (LabeledGraphEquiv
              ((futureCoverGraph (Y : Set (ℤ → A))).componentSubgraph C) G) := by
  intro _
  let KY := futureCoverGraph (Y : Set (ℤ → A))
  have hrr : KY.IsRightResolving := futureCoverGraph_isRightResolving _
  have hns : KY.HasNoSinks :=
    futureCoverGraph_hasNoSinks (fun k _ hx ↦ SetLike.mem_coe.mpr (Y.mapsTo k hx))
  have hreg : IsRegularGraph KY := lemma_04_09_25h Y
  have hpres : KY.presentedShift = Y := lemma_04_09_25f Y
  have hfoll : ∀ v : FutureCoverVertex (Y : Set (ℤ → A)), KY.vertexFollowerSet v = v.1 :=
    (lemma_02_10_24fx Y).1
  have hsep : KY.IsFollowerSeparated := (lemma_02_10_24fx Y).2
  obtain ⟨⟨y₀, hy₀⟩, hbr⟩ := Subshift.isIrreducible_iff.mp hY_irr
  have _ : Nonempty (FutureCoverVertex (Y : Set (ℤ → A))) :=
    ⟨⟨rayFollowerSet (Y : Set (ℤ → A)) y₀, y₀, hy₀, rfl⟩⟩
  have hconnect : ∀ {C₁ C₂ : KY.Component}, KY.IsTerminalComponent C₁ →
      KY.IsTerminalComponent C₂ → ∀ {v₁ v₂}, v₁ ∈ C₁.carrier → v₂ ∈ C₂.carrier →
      ∀ u ∈ biLanguage (Y : Set (ℤ → A)),
        ∃ (x₁ x₂ t : List A) (W : KY.AnchoredWalk v₁ v₂ (x₁ ++ u ++ x₂ ++ t).length),
          0 < (x₁ ++ u ++ x₂ ++ t).length ∧
          W.toWalk.label = x₁ ++ u ++ x₂ ++ t := by
    intro C₁ C₂ hC₁ hC₂ v₁ v₂ hv₁ hv₂ u hu
    obtain ⟨_, n₁, p₁, _, _, hs_sync, hs_foll⟩ := lemma_01_10_25a hrr hreg hsep hC₁ hv₁
    obtain ⟨_, n₂, p₂, hn₂_pos, _, ht_sync, ht_foll⟩ := lemma_01_10_25a hrr hreg hsep hC₂ hv₂
    let s := p₁.toWalk.label
    let t := p₂.toWalk.label
    have hs_sync' : IsTwoSidedSynchronizingWord (Y : Set (ℤ → A)) s := by
      simpa [hpres, s] using hs_sync
    have hs_foll' : twoSidedWordFollowerSet (Y : Set (ℤ → A)) s = v₁.1 := by
      simpa [hpres, hfoll v₁, s] using hs_foll
    have ht_sync' : IsTwoSidedSynchronizingWord (Y : Set (ℤ → A)) t := by
      simpa [hpres, t] using ht_sync
    have ht_foll' : twoSidedWordFollowerSet (Y : Set (ℤ → A)) t = v₂.1 := by
      simpa [hpres, hfoll v₂, t] using ht_foll
    have ht_pos : 0 < t.length := by simpa [t] using hn₂_pos
    obtain ⟨x₁, hsx₁u⟩ := hbr s (isTwoSidedSynchronizingWord_iff.mp hs_sync').1 u hu
    obtain ⟨x₂, hsx₁ux₂t⟩ :=
      hbr (s ++ x₁ ++ u) hsx₁u t (isTwoSidedSynchronizingWord_iff.mp ht_sync').1
    let w : List A := x₁ ++ u ++ x₂ ++ t
    have hw_pos : 0 < w.length := by simp [w]; omega
    have hsw_mem : s ++ w ∈ biLanguage (Y : Set (ℤ → A)) := by
      simpa [w, List.append_assoc] using hsx₁ux₂t
    obtain ⟨r, hr⟩ := twoSidedWordFollowerSet_nonempty_iff.mpr hsw_mem
    rw [twoSidedWordFollowerSet_append, hs_foll', ← hfoll v₁, mem_wordSeqLeftQuotient_iff] at hr
    obtain ⟨η, hη, hη0, hηlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hr
    let walkW : KY.Walk w.length := LabeledGraph.Walk.ofOneSidedShift hη w.length
    let v' : FutureCoverVertex (Y : Set (ℤ → A)) := walkW.tgt hw_pos
    let W' : KY.AnchoredWalk v₁ v' w.length :=
      ⟨walkW, fun _ ↦ by simpa [walkW] using hη0, fun _ ↦ rfl,
        fun h0 ↦ absurd h0 (Nat.ne_of_gt hw_pos)⟩
    have hW'_lbl : W'.toWalk.label = w :=
      List.ext_getElem (by simp) fun i _ hi ↦ by
        rw [LabeledGraph.Walk.getElem_label]
        have hi' := congrFun hηlbl i
        rw [oneBlockCode_apply, PiNat.prependWord_apply_of_lt hi] at hi'
        simpa [W', walkW] using hi'
    have hv'_eq : v' = v₂ := by
      apply Subtype.ext
      rw [← hfoll v', ← hrr.wordSeqLeftQuotient_vertexFollowerSet W', hW'_lbl, hfoll v₁,
        ← hs_foll', ← twoSidedWordFollowerSet_append,
        show s ++ w = (s ++ x₁ ++ u ++ x₂) ++ t by simp [w, List.append_assoc]]
      exact (ht_sync'.twoSidedWordFollowerSet_append_left Y
        (by simpa [List.append_assoc] using hsx₁ux₂t)).trans ht_foll'
    let W : KY.AnchoredWalk v₁ v₂ w.length :=
      ⟨walkW, fun _ ↦ by simpa [walkW] using hη0, fun _ ↦ hv'_eq,
        fun h0 ↦ absurd h0 (Nat.ne_of_gt hw_pos)⟩
    exact ⟨x₁, x₂, t, W, hw_pos, hW'_lbl⟩
  obtain ⟨C₀, hC₀⟩ := hns.exists_isTerminalComponent
  have huniq : ∀ C : KY.Component, KY.IsTerminalComponent C → C = C₀ := by
    intro C hC
    obtain ⟨v₁, hv₁⟩ := C₀.carrier_nonempty
    obtain ⟨v₂, hv₂⟩ := C.carrier_nonempty
    obtain ⟨x₁, x₂, t, W, hw_pos, _⟩ :=
      hconnect hC₀ hC hv₁ hv₂ [] (nil_mem_biLanguage_iff.mpr ⟨y₀, hy₀⟩)
    exact (LabeledGraph.isTerminalComponent_iff.mp hC₀) C
      (LabeledGraph.connectsTo_iff.mpr
        ⟨v₁, hv₁, v₂, hv₂, LabeledGraph.hasPosPath_iff.mpr ⟨_, hw_pos, ⟨W⟩⟩⟩)
  refine ⟨⟨C₀, hC₀, huniq⟩, fun C hC ↦ ?_⟩
  have hC_pres : (KY.componentSubgraph C).presentedShift = Y := by
    refine le_antisymm ((KY.componentInclusion C).presentedShift_le.trans hpres.le) ?_
    rw [Subshift.le_iff_biLanguage_subset]
    intro u hu
    rcases eq_or_ne u [] with rfl | hu_ne
    · exact nil_mem_biLanguage_iff.mpr
        (Subshift.isIrreducible_iff.mp
          (KY.componentSubgraph_isStronglyConnected C).isIrreducible_presentedShift).1
    · obtain ⟨v, hv⟩ := C.carrier_nonempty
      obtain ⟨x₁, x₂, t, W, _, hW_lbl⟩ := hconnect hC hC hv hv u hu
      have hher : KY.IsHereditarySet C.carrier := hC.isHereditarySet_carrier hns
      have hsub_len : x₁.length + u.length ≤ (x₁ ++ u ++ x₂ ++ t).length := by simp
      let wSub : (KY.componentSubgraph C).Walk u.length :=
        ⟨fun i ↦
            ⟨W.toWalk.edges ⟨x₁.length + i.1, by omega⟩,
              anchoredWalk_edges_mem_of_isHereditary hher W hv ⟨x₁.length + i.1, by omega⟩⟩,
          fun i hi ↦ Subtype.ext <| by
            simpa [Nat.add_assoc] using W.toWalk.adj (x₁.length + i) (by omega)⟩
      have hwSub_lbl : wSub.label = u :=
        List.ext_getElem (by simp) fun i _ hi ↦ by
          rw [LabeledGraph.Walk.getElem_label]
          have hidx : x₁.length + i < (x₁ ++ u ++ x₂ ++ t).length := by omega
          have hget : W.toWalk.label[x₁.length + i]'(by simpa using hidx) =
              (x₁ ++ u ++ x₂ ++ t)[x₁.length + i]'hidx := by simp [hW_lbl]
          rw [LabeledGraph.Walk.getElem_label] at hget
          have hu_get : (x₁ ++ u ++ x₂ ++ t)[x₁.length + i]'hidx = u[i] := by
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (Nat.le_add_right x₁.length i)]
            simp
          rw [LabeledGraph.componentSubgraph_label]
          exact hget.trans hu_get
      exact ((KY.componentSubgraph_isEssential C).mem_biLanguage_presentedShift_iff_of_ne_nil
        hu_ne).mpr ⟨wSub, hwSub_lbl⟩
  obtain ⟨hmin, hiso⟩ := lemma_01_10_25 hrr hns hsep hC
  rw [hC_pres] at hmin hiso
  exact ⟨hC_pres, hmin, fun G hG ↦ hiso G hG⟩

end TerminalSynchronizing

/-! ### 3. Conjugacy invariance of unique terminal components (§2.5) -/

section TerminalConjugacy

private theorem periodic_mem_componentShift_iff {V : Type u} {E : Type v} {A : Type w}
    [Finite V] [TopologicalSpace E] [DiscreteTopology E]
    {G : LabeledGraph V E A} (hG : G.IsEssential) {C : G.Component}
    (hC : G.IsTerminalComponent C)
    (hC_uniq : ∀ C₁ : G.Component, G.IsTerminalComponent C₁ → C₁ = C)
    {p : G.edgeShift} {q : ℕ} (hq : 0 < q) (hp : (G.edgeShift.restrictShift 1)^[q] p = p) :
    p.1 ∈ G.componentShift C ↔
      ∀ x : G.edgeShift, ∃ y : G.edgeShift,
        G.edgeShift.IsBackwardAsymptotic x y ∧
        ∃ k : ℕ, G.edgeShift.IsForwardAsymptotic y (G.edgeShift.restrictShift (k : ℤ) p) := by
  have hher := LabeledGraph.isHereditarySet_iff.mp (hC.isHereditarySet_carrier hG.hasNoSinks)
  constructor
  · intro hpC x
    obtain ⟨C₁, hC₁, w, hw, hxw⟩ :=
      hG.hasNoSinks.exists_isTerminalComponent_reachable (G.src (x.1 0))
    rw [hC_uniq C₁ hC₁] at hw
    have hp0 : G.src (p.1 0) ∈ C.carrier := (LabeledGraph.mem_componentShift_iff.mp hpC).2 0
    have hpath : G.HasPosPath (G.src (x.1 0)) (G.src (p.1 0)) :=
      hxw.trans (LabeledGraph.Component.hasPosPath_of_mem hw hp0)
    obtain ⟨m, hm_pos, ⟨W⟩⟩ := LabeledGraph.hasPosPath_iff.mp hpath
    let yf : ℤ → E := fun i ↦
      if hi0 : i < 0 then x.1 i
      else if him : i < (m : ℤ) then W.toWalk.edges ⟨i.toNat, by omega⟩
      else p.1 (i - (m : ℤ))
    have hy : yf ∈ G.edgeShift := by
      rw [LabeledGraph.mem_edgeShift_iff]
      intro i
      dsimp only [yf]
      by_cases hi1 : i + 1 < 0
      · simp only [show i < 0 by omega, hi1, ↓reduceDIte]
        exact LabeledGraph.mem_edgeShift_iff.mp x.2 i
      · by_cases hi0 : i < 0
        · obtain rfl : i = -1 := by omega
          simp only [hi0, hi1, show (-1 : ℤ) + 1 < (m : ℤ) by omega, ↓reduceDIte]
          have hx0 : G.tgt (x.1 (-1)) = G.src (x.1 0) := by
            simpa using LabeledGraph.mem_edgeShift_iff.mp x.2 (-1)
          have hW0 : G.src (W.toWalk.edges ⟨0, hm_pos⟩) = G.src (x.1 0) := by
            simpa [LabeledGraph.Walk.src_apply] using W.src_eq hm_pos
          simpa using hx0.trans hW0.symm
        · by_cases him1 : i + 1 < (m : ℤ)
          · simp only [hi0, hi1, show i < (m : ℤ) by omega, him1, ↓reduceDIte]
            have hidx : (i + 1).toNat = i.toNat + 1 := by omega
            simpa [hidx] using W.toWalk.adj i.toNat (by omega)
          · by_cases him0 : i < (m : ℤ)
            · have hi_eq : i = (m : ℤ) - 1 := by omega
              simp only [hi0, hi1, him0, him1, ↓reduceDIte, show i + 1 - (m : ℤ) = 0 by omega]
              have hfin : (⟨i.toNat, by omega⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hfin, ← LabeledGraph.Walk.tgt_apply _ hm_pos, W.tgt_eq hm_pos]
            · simp only [hi0, hi1, him0, him1, ↓reduceDIte]
              simpa [show i + 1 - (m : ℤ) = (i - (m : ℤ)) + 1 by omega] using
                LabeledGraph.mem_edgeShift_iff.mp p.2 (i - (m : ℤ))
    refine ⟨⟨yf, hy⟩,
      Subshift.isBackwardAsymptotic_iff.mpr ⟨-1, fun i hi ↦ by
        simp [yf, show i < 0 by omega]⟩,
      m * (q - 1),
      Subshift.isForwardAsymptotic_iff.mpr ⟨(m : ℤ), fun i hi ↦ ?_⟩⟩
    simp only [Subshift.coe_restrictShift, shift_apply, yf, show ¬ i < 0 by omega,
      show ¬ i < (m : ℤ) by omega, ↓reduceDIte]
    have hshift : ((m * (q - 1) : ℕ) : ℤ) + i = ((m * q : ℕ) : ℤ) + (i - (m : ℤ)) := by
      have : m * (q - 1) + m = m * q := by
        calc
          m * (q - 1) + m = m * (q - 1 + 1) := by ring
          _ = m * q := by rw [Nat.sub_add_cancel hq]
      omega
    rw [hshift]
    exact periodic_add_mul hp m (i - (m : ℤ))
  · intro hall
    refine LabeledGraph.mem_componentShift_iff.mpr ⟨p.2, fun n ↦ ?_⟩
    obtain ⟨v₀, hv₀⟩ := C.carrier_nonempty
    obtain ⟨γ, hγ, _⟩ :=
      (G.componentSubgraph_isEssential C).hasNoSinks.exists_mem_oneSidedShift_src_eq ⟨v₀, hv₀⟩
    obtain ⟨zC, hzC, _⟩ :=
      (G.componentSubgraph_isEssential C).hasNoSources.exists_mem_edgeShift_of_mem_oneSidedShift hγ
    let xC : G.componentShift C := G.componentShiftEquiv C ⟨zC, hzC⟩
    let x : G.edgeShift := ⟨xC.1, (LabeledGraph.mem_componentShift_iff.mp xC.2).1⟩
    obtain ⟨y, hy_bwd, k, hy_fwd⟩ := hall x
    obtain ⟨N₁, hN₁⟩ := Subshift.isBackwardAsymptotic_iff.mp hy_bwd
    obtain ⟨N₂, hN₂⟩ := Subshift.isForwardAsymptotic_iff.mp hy_fwd
    have hyN₁ : G.src (y.1 N₁) ∈ C.carrier := by
      rw [hN₁ N₁ le_rfl]
      exact (LabeledGraph.mem_componentShift_iff.mp xC.2).2 N₁
    have hy_ge : ∀ i ≥ N₁, G.src (y.1 i) ∈ C.carrier := fun i hi ↦ by
      have hdiff : i = N₁ + ((i - N₁).toNat : ℤ) := by omega
      rw [hdiff]
      generalize (i - N₁).toNat = d
      induction d with
      | zero => simpa using hyN₁
      | succ d ih =>
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
          ← LabeledGraph.mem_edgeShift_iff.mp y.2 (N₁ + (d : ℤ))]
        exact hher _ ih
    let M : ℤ := max N₁ N₂
    let t : ℕ := ((k : ℤ) + M - n).toNat + 1
    have htq : (k : ℤ) + M ≤ ((t * q : ℕ) : ℤ) + n := by
      have h1 : (t : ℤ) ≤ ((t * q : ℕ) : ℤ) := by
        have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
        push_cast; nlinarith
      dsimp only [t] at h1 ⊢
      omega
    let j : ℤ := ((t * q : ℕ) : ℤ) + n - (k : ℤ)
    have hj_ge : j ≥ M := by dsimp [j]; omega
    have hj_N₁ : j ≥ N₁ := le_trans (le_max_left N₁ N₂) hj_ge
    have hj_N₂ : j ≥ N₂ := le_trans (le_max_right N₁ N₂) hj_ge
    have hp_eq : p.1 n = y.1 j := by
      have h1 := hN₂ j hj_N₂
      simp only [Subshift.coe_restrictShift, shift_apply] at h1
      have hkj : (k : ℤ) + j = ((t * q : ℕ) : ℤ) + n := by dsimp [j]; omega
      rw [hkj] at h1
      exact (periodic_add_mul hp t n).symm.trans h1
    rw [hp_eq]
    exact hy_ge j hj_N₁

private theorem lemma_30_09_25a_subset {V₁ : Type u} {E₁ : Type v} {A₁ : Type w}
    {V₂ : Type u'} {E₂ : Type v'} {A₂ : Type w'}
    [Finite V₁] [Finite E₁] [TopologicalSpace E₁] [DiscreteTopology E₁]
    [Finite V₂] [Finite E₂] [TopologicalSpace E₂] [DiscreteTopology E₂]
    {G : LabeledGraph V₁ E₁ A₁} {H : LabeledGraph V₂ E₂ A₂}
    (hG : G.IsEssential) (hH : H.IsEssential)
    {C : G.Component} (hC : G.IsTerminalComponent C)
    (hC_uniq : ∀ C₁ : G.Component, G.IsTerminalComponent C₁ → C₁ = C)
    {C' : H.Component} (hC' : H.IsTerminalComponent C')
    (hC'_uniq : ∀ C₁ : H.Component, H.IsTerminalComponent C₁ → C₁ = C')
    (χ : SubshiftEquiv G.edgeShift H.edgeShift)
    {x : G.edgeShift} (hx : x.1 ∈ G.componentShift C) :
    (χ x).1 ∈ H.componentShift C' := by
  have _ : CompactSpace E₁ := Finite.compactSpace
  have _ : CompactSpace E₂ := Finite.compactSpace
  let ι : (G.componentSubgraph C).edgeShift → G.edgeShift := fun z ↦
    ⟨(G.componentShiftEquiv C z).1,
      (LabeledGraph.mem_componentShift_iff.mp (G.componentShiftEquiv C z).2).1⟩
  have hι_cont : Continuous ι :=
    (continuous_subtype_val.comp (G.componentShiftEquiv C).continuous).subtype_mk _
  have hι_shift : ∀ (k : ℤ) (z : (G.componentSubgraph C).edgeShift),
      ι ((G.componentSubgraph C).edgeShift.restrictShift k z) =
        G.edgeShift.restrictShift k (ι z) := fun k z ↦ by
    refine Subtype.ext ?_
    change ((G.componentShiftEquiv C
      ((G.componentSubgraph C).edgeShift.restrictShift k z) : G.componentShift C) : ℤ → E₁) = _
    rw [(G.componentShiftEquiv C).map_restrictShift]
    rfl
  have hι_iter : ∀ (q : ℕ) (z : (G.componentSubgraph C).edgeShift),
      ι (((G.componentSubgraph C).edgeShift.restrictShift 1)^[q] z) =
        (G.edgeShift.restrictShift 1)^[q] (ι z) := fun q z ↦ by
    rw [restrictShift_one_iterate_eq, restrictShift_one_iterate_eq, hι_shift]
  have hχ_iter : ∀ (q : ℕ) (z : G.edgeShift),
      χ ((G.edgeShift.restrictShift 1)^[q] z) = (H.edgeShift.restrictShift 1)^[q] (χ z) :=
    fun q z ↦ by
      rw [restrictShift_one_iterate_eq, restrictShift_one_iterate_eq, χ.map_restrictShift]
  let P : Set (G.componentSubgraph C).edgeShift :=
    {z | ∃ q > 0, ((G.componentSubgraph C).edgeShift.restrictShift 1)^[q] z = z}
  let T : Set H.edgeShift := Subtype.val ⁻¹' (H.componentShift C' : Set (ℤ → E₂))
  have hT_closed : IsClosed T := (H.componentShift C').isClosed.preimage continuous_subtype_val
  have hP_sub : P ⊆ (χ ∘ ι) ⁻¹' T := by
    rintro z ⟨q, hq, hz⟩
    change (χ (ι z)).1 ∈ H.componentShift C'
    have hp_per : (G.edgeShift.restrictShift 1)^[q] (ι z) = ι z := by
      rw [← hι_iter q z, hz]
    have hχp_per : (H.edgeShift.restrictShift 1)^[q] (χ (ι z)) = χ (ι z) := by
      rw [← hχ_iter q (ι z), hp_per]
    have hp_char :=
      (periodic_mem_componentShift_iff hG hC hC_uniq hq hp_per).mp (G.componentShiftEquiv C z).2
    refine (periodic_mem_componentShift_iff hH hC' hC'_uniq hq hχp_per).mpr fun x' ↦ ?_
    obtain ⟨y, hy_bwd, k, hy_fwd⟩ := hp_char (χ.symm x')
    refine ⟨χ y, ?_, k, ?_⟩
    · have hb := χ.isBackwardAsymptotic_iff.mpr hy_bwd
      simpa using hb
    · have hf := χ.isForwardAsymptotic_iff.mpr hy_fwd
      simpa [χ.map_restrictShift] using hf
  have hP_dense : Dense P :=
    (G.componentSubgraph_isStronglyConnected C).dense_periodicPts_edgeShift
  have hall : (univ : Set (G.componentSubgraph C).edgeShift) ⊆ (χ ∘ ι) ⁻¹' T := by
    rw [← hP_dense.closure_eq]
    exact closure_minimal hP_sub (hT_closed.preimage (χ.continuous.comp hι_cont))
  let z₀ : (G.componentSubgraph C).edgeShift := (G.componentShiftEquiv C).symm ⟨x.1, hx⟩
  have hιz₀ : ι z₀ = x := Subtype.ext <| by
    change ((G.componentShiftEquiv C ((G.componentShiftEquiv C).symm ⟨x.1, hx⟩) :
      G.componentShift C) : ℤ → E₁) = x.1
    rw [(G.componentShiftEquiv C).apply_symm_apply]
  have hz₀_mem : z₀ ∈ (χ ∘ ι) ⁻¹' T := hall (mem_univ z₀)
  simpa [Function.comp_apply, T, hιz₀] using hz₀_mem

/-- **Lemma 2.23, pointwise form**: a topological conjugacy between edge
shifts of finite essential graphs with unique terminal components preserves membership in the
terminal component subshifts. -/
theorem lemma_30_09_25a_iff {V₁ : Type u} {E₁ : Type v} {A₁ : Type w}
    {V₂ : Type u'} {E₂ : Type v'} {A₂ : Type w'}
    [Finite V₁] [Finite E₁] [TopologicalSpace E₁] [DiscreteTopology E₁]
    [Finite V₂] [Finite E₂] [TopologicalSpace E₂] [DiscreteTopology E₂]
    {G : LabeledGraph V₁ E₁ A₁} {H : LabeledGraph V₂ E₂ A₂}
    (hG : G.IsEssential) (hH : H.IsEssential)
    {C : G.Component} (hC : G.IsTerminalComponent C)
    (hC_uniq : ∀ C₁ : G.Component, G.IsTerminalComponent C₁ → C₁ = C)
    {C' : H.Component} (hC' : H.IsTerminalComponent C')
    (hC'_uniq : ∀ C₁ : H.Component, H.IsTerminalComponent C₁ → C₁ = C')
    (χ : SubshiftEquiv G.edgeShift H.edgeShift) (x : G.edgeShift) :
    x.1 ∈ G.componentShift C ↔ (χ x).1 ∈ H.componentShift C' :=
  ⟨lemma_30_09_25a_subset hG hH hC hC_uniq hC' hC'_uniq χ, fun hx' ↦ by
    simpa using lemma_30_09_25a_subset hH hG hC' hC'_uniq hC hC_uniq χ.symm hx'⟩

/-- **Lemma 2.23**: for finite essential directed graphs `G` and `H` with
unique terminal components `C` and `C'`, any topological conjugacy `χ : X_G ≃ X_H` satisfies
`χ(X_C) = X_{C'}`. -/
theorem lemma_30_09_25a {V₁ : Type u} {E₁ : Type v} {A₁ : Type w}
    {V₂ : Type u'} {E₂ : Type v'} {A₂ : Type w'}
    [Finite V₁] [Finite E₁] [TopologicalSpace E₁] [DiscreteTopology E₁]
    [Finite V₂] [Finite E₂] [TopologicalSpace E₂] [DiscreteTopology E₂]
    {G : LabeledGraph V₁ E₁ A₁} {H : LabeledGraph V₂ E₂ A₂}
    (hG : G.IsEssential) (hH : H.IsEssential)
    {C : G.Component} (hC : G.IsTerminalComponent C)
    (hC_uniq : ∀ C₁ : G.Component, G.IsTerminalComponent C₁ → C₁ = C)
    {C' : H.Component} (hC' : H.IsTerminalComponent C')
    (hC'_uniq : ∀ C₁ : H.Component, H.IsTerminalComponent C₁ → C₁ = C')
    (χ : SubshiftEquiv G.edgeShift H.edgeShift) :
    χ '' (Subtype.val ⁻¹' (G.componentShift C : Set (ℤ → E₁))) =
      Subtype.val ⁻¹' (H.componentShift C' : Set (ℤ → E₂)) := by
  ext y
  simp only [mem_image, mem_preimage, SetLike.mem_coe]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸
      (lemma_30_09_25a_iff hG hH hC hC_uniq hC' hC'_uniq χ x).mp hx,
    fun hy ↦ ⟨χ.symm y, ?_, χ.apply_symm_apply y⟩⟩
  have hiff := lemma_30_09_25a_iff hG hH hC hC_uniq hC' hC'_uniq χ (χ.symm y)
  rw [χ.apply_symm_apply] at hiff
  exact hiff.mpr hy

/-- **Corollary 2.24**: for a conjugacy `ψ : Y ≃ Z` of irreducible sofic
shifts, Krieger's canonical lift `\psi_{\mathbb{K}} : X_{\mathbb{K}(Y)} ≃ X_{\mathbb{K}(Z)}` maps
the terminal component `X_C` onto `X_{C'}`. -/
theorem cor_30_09_25x {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    (hZ : Z.IsSofic) (hZ_irr : Z.IsIrreducible)
    (ψ : SubshiftEquiv Y Z)
    {C : (futureCoverGraph (Y : Set (ℤ → A))).Component}
    (hC : (futureCoverGraph (Y : Set (ℤ → A))).IsTerminalComponent C)
    {C' : (futureCoverGraph (Z : Set (ℤ → B))).Component}
    (hC' : (futureCoverGraph (Z : Set (ℤ → B))).IsTerminalComponent C') :
    futureCoverConjugacy hY hZ ψ ''
        (Subtype.val ⁻¹' ((futureCoverGraph (Y : Set (ℤ → A))).componentShift C : Set _)) =
      Subtype.val ⁻¹' ((futureCoverGraph (Z : Set (ℤ → B))).componentShift C' : Set _) := by
  have _ := finite_futureCoverVertex hY
  have _ := finite_futureCoverVertex hZ
  obtain ⟨C₀, _, hC₀_uniq⟩ := (prop_29_09_25bx.{u, 0, 0} hY hY_irr).1
  obtain ⟨C'₀, _, hC'₀_uniq⟩ := (prop_29_09_25bx.{v, 0, 0} hZ hZ_irr).1
  have hC_uniq : ∀ C₁, (futureCoverGraph (Y : Set (ℤ → A))).IsTerminalComponent C₁ → C₁ = C :=
    fun C₁ h₁ ↦ (hC₀_uniq C₁ h₁).trans (hC₀_uniq C hC).symm
  have hC'_uniq : ∀ C₁, (futureCoverGraph (Z : Set (ℤ → B))).IsTerminalComponent C₁ → C₁ = C' :=
    fun C₁ h₁ ↦ (hC'₀_uniq C₁ h₁).trans (hC'₀_uniq C' hC').symm
  exact lemma_30_09_25a
    (futureCoverGraph_isEssential (fun k _ hx ↦ SetLike.mem_coe.mpr (Y.mapsTo k hx)))
    (futureCoverGraph_isEssential (fun k _ hx ↦ SetLike.mem_coe.mpr (Z.mapsTo k hx)))
    hC hC_uniq hC' hC'_uniq (futureCoverConjugacy hY hZ ψ)

/-- **Corollary 2.25 (`\label{30-09-25b}`, `\eqref{30-09-25c}`, Krieger 1984 Corollary 2.16)**:
for any topological conjugacy `ψ : Y ≃ Z` between irreducible sofic shifts with minimal
right-resolving presentations `(G, L_G)` and `(H, L_H)`, there is a unique topological conjugacy
`φ : X_G ≃ X_H` making `L_H ∘ φ = ψ ∘ L_G` commute. -/
theorem cor_30_09_25b {V₁ : Type u} {E₁ : Type v} {A : Type w}
    {V₂ : Type u'} {E₂ : Type v'} {B : Type w'}
    [Finite V₁] [Finite E₁] [TopologicalSpace E₁] [DiscreteTopology E₁]
    [Finite V₂] [Finite E₂] [TopologicalSpace E₂] [DiscreteTopology E₂]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    {G : LabeledGraph V₁ E₁ A} {H : LabeledGraph V₂ E₂ B}
    (hG : IsMinimalRightResolvingPresentation G Y)
    (hH : IsMinimalRightResolvingPresentation H Z)
    (ψ : SubshiftEquiv Y Z) :
    ∃! φ : SubshiftEquiv G.edgeShift H.edgeShift,
      ∀ x : G.edgeShift,
        (⟨(H.labelMap (φ x)).1,
            (isMinimalRightResolvingPresentation_iff.mp hH).2.2.2 ▸ (H.labelMap (φ x)).2⟩ : Z) =
          ψ ⟨(G.labelMap x).1,
            (isMinimalRightResolvingPresentation_iff.mp hG).2.2.2 ▸ (G.labelMap x).2⟩ := by
  obtain ⟨hG_sc, _, _, hG_eq⟩ := isMinimalRightResolvingPresentation_iff.mp hG
  obtain ⟨hH_sc, _, _, hH_eq⟩ := isMinimalRightResolvingPresentation_iff.mp hH
  have hY : Y.IsSofic := hG_eq ▸ G.presentedShift_isSofic
  have hY_irr : Y.IsIrreducible := hG_eq ▸ hG_sc.isIrreducible_presentedShift
  have hZ : Z.IsSofic := hH_eq ▸ H.presentedShift_isSofic
  have hZ_irr : Z.IsIrreducible := hH_eq ▸ hH_sc.isIrreducible_presentedShift
  have _ := finite_futureCoverVertex hY
  have _ := finite_futureCoverVertex hZ
  let KY := futureCoverGraph (Y : Set (ℤ → A))
  let KZ := futureCoverGraph (Z : Set (ℤ → B))
  obtain ⟨⟨C, hC, hC_uniq⟩, hKY_all⟩ := prop_29_09_25bx hY hY_irr
  obtain ⟨⟨C', hC', hC'_uniq⟩, hKZ_all⟩ := prop_29_09_25bx hZ hZ_irr
  obtain ⟨eY⟩ := (hKY_all C hC).2.2 G hG
  obtain ⟨eZ⟩ := (hKZ_all C' hC').2.2 H hH
  let ψK := futureCoverConjugacy hY hZ ψ
  have hψK_iff : ∀ x : KY.edgeShift, x.1 ∈ KY.componentShift C ↔ (ψK x).1 ∈ KZ.componentShift C' :=
    lemma_30_09_25a_iff
      (futureCoverGraph_isEssential (fun k _ hx ↦ SetLike.mem_coe.mpr (Y.mapsTo k hx)))
      (futureCoverGraph_isEssential (fun k _ hx ↦ SetLike.mem_coe.mpr (Z.mapsTo k hx)))
      hC hC_uniq hC' hC'_uniq ψK
  let ψC_to : KY.componentShift C → KZ.componentShift C' := fun x ↦
    ⟨(ψK ⟨x.1, (LabeledGraph.mem_componentShift_iff.mp x.2).1⟩).1,
      (hψK_iff ⟨x.1, (LabeledGraph.mem_componentShift_iff.mp x.2).1⟩).mp x.2⟩
  let ψC_inv : KZ.componentShift C' → KY.componentShift C := fun z ↦
    ⟨(ψK.symm ⟨z.1, (LabeledGraph.mem_componentShift_iff.mp z.2).1⟩).1,
      (hψK_iff (ψK.symm ⟨z.1, (LabeledGraph.mem_componentShift_iff.mp z.2).1⟩)).mpr
        (by simp [ψK.apply_symm_apply])⟩
  let ψC : SubshiftEquiv (KY.componentShift C) (KZ.componentShift C') :=
    SubshiftEquiv.ofEquiv
      ⟨ψC_to, ψC_inv,
        fun x ↦ Subtype.ext <| by
          change (ψK.symm (ψK ⟨x.1, (LabeledGraph.mem_componentShift_iff.mp x.2).1⟩)).1 = x.1
          rw [ψK.symm_apply_apply],
        fun z ↦ Subtype.ext <| by
          change (ψK (ψK.symm ⟨z.1, (LabeledGraph.mem_componentShift_iff.mp z.2).1⟩)).1 = z.1
          rw [ψK.apply_symm_apply]⟩
      ((continuous_subtype_val.comp
        (ψK.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _)
      ((continuous_subtype_val.comp
        (ψK.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _)
      fun k x ↦ Subtype.ext <| by
        change (ψK (KY.edgeShift.restrictShift k
          ⟨x.1, (LabeledGraph.mem_componentShift_iff.mp x.2).1⟩)).1 =
          (KZ.edgeShift.restrictShift k
            (ψK ⟨x.1, (LabeledGraph.mem_componentShift_iff.mp x.2).1⟩)).1
        rw [ψK.map_restrictShift]
  let φ : SubshiftEquiv G.edgeShift H.edgeShift :=
    eY.symm.edgeShiftEquiv.trans
      ((KY.componentShiftEquiv C).trans
        (ψC.trans ((KZ.componentShiftEquiv C').symm.trans eZ.edgeShiftEquiv)))
  have hφ_comm : ∀ x : G.edgeShift,
      (⟨(H.labelMap (φ x)).1, hH_eq ▸ (H.labelMap (φ x)).2⟩ : Z) =
        ψ ⟨(G.labelMap x).1, hG_eq ▸ (G.labelMap x).2⟩ := by
    intro x
    let y₁ : (KY.componentSubgraph C).edgeShift := eY.symm.edgeShiftEquiv x
    let y₂ : KY.componentShift C := KY.componentShiftEquiv C y₁
    let z₂ : KZ.componentShift C' := ψC y₂
    let z₁ : (KZ.componentSubgraph C').edgeShift := (KZ.componentShiftEquiv C').symm z₂
    have hφx : φ x = eZ.edgeShiftEquiv z₁ := rfl
    have hy₂_lbl : futureCoverLabelMap Y
        ⟨y₂.1, (LabeledGraph.mem_componentShift_iff.mp y₂.2).1⟩ =
        ⟨(G.labelMap x).1, hG_eq ▸ (G.labelMap x).2⟩ := by
      refine Subtype.ext ?_
      rw [coe_futureCoverLabelMap, LabeledGraph.coe_labelMap]
      have h1 : oneBlockCode KY.label y₂.1 = oneBlockCode (KY.componentSubgraph C).label y₁.1 :=
        funext fun n ↦ by
          simp only [oneBlockCode_apply, y₂, LabeledGraph.coe_componentShiftEquiv_apply,
            LabeledGraph.componentSubgraph_label]
      exact h1.trans (eY.symm.oneBlockCode_label_edgeShiftEquiv x)
    have hz₁_lbl : oneBlockCode (KZ.componentSubgraph C').label z₁.1 =
        (futureCoverLabelMap Z ⟨z₂.1, (LabeledGraph.mem_componentShift_iff.mp z₂.2).1⟩).1 :=
      funext fun n ↦ by
        have hz_eq : (z₁.1 n).1 = z₂.1 n := by
          rw [← LabeledGraph.coe_componentShiftEquiv_apply KZ C' z₁ n]
          simp [z₁]
        rw [oneBlockCode_apply, LabeledGraph.componentSubgraph_label, coe_futureCoverLabelMap,
          oneBlockCode_apply]
        exact congrArg (futureCoverGraph (Z : Set (ℤ → B))).label hz_eq
    refine Subtype.ext ?_
    rw [LabeledGraph.coe_labelMap, hφx, eZ.oneBlockCode_label_edgeShiftEquiv z₁, hz₁_lbl]
    have hz₂_eq : (⟨z₂.1, (LabeledGraph.mem_componentShift_iff.mp z₂.2).1⟩ : KZ.edgeShift) =
        ψK ⟨y₂.1, (LabeledGraph.mem_componentShift_iff.mp y₂.2).1⟩ := rfl
    rw [hz₂_eq, futureCoverLabelMap_futureCoverConjugacy hY hZ ψ, hy₂_lbl]
  refine ⟨φ, hφ_comm, fun φ' hφ' ↦ ?_⟩
  have hG_irr : G.edgeShift.IsIrreducible :=
    (hG_sc.isEssential.isIrreducible_edgeShift_iff_isStronglyConnected).mpr hG_sc
  have hφ'_fac : G.edgeShift.IsFactorMap H.edgeShift φ' :=
    ⟨φ'.isMorphism, EquivLike.surjective φ'⟩
  have heq_on : EqOn φ' φ {x : G.edgeShift | G.edgeShift.IsDoublyTransitivePoint x} := by
    intro x hx
    have hdt : H.edgeShift.IsDoublyTransitivePoint (φ' x) := hφ'_fac.isDoublyTransitivePoint hx
    have hsing := hH.preimage_labelMap_eq_singleton_of_isDoublyTransitive hdt
    have hlbl : H.labelMap (φ x) = H.labelMap (φ' x) := by
      refine Subtype.ext ?_
      have h1 := congrArg Subtype.val (hφ_comm x)
      have h2 := congrArg Subtype.val (hφ' x)
      exact h1.trans h2.symm
    have hmem : φ x ∈ ({φ' x} : Set H.edgeShift) := by
      rw [← hsing]
      exact hlbl
    exact (mem_singleton_iff.mp hmem).symm
  have heq_fun : (φ' : G.edgeShift → H.edgeShift) = φ :=
    Continuous.ext_on hG_irr.dense_setOf_isDoublyTransitivePoint φ'.continuous φ.continuous heq_on
  exact SubshiftEquiv.ext fun x ↦ congrFun heq_fun x

/-- **Corollary 2.25 (Fischer-cover form, `\eqref{30-09-25c}`,
Krieger 1984 Corollary 2.16)**: for any topological conjugacy `ψ : Y ≃ Z` between irreducible
sofic shifts with unique terminal components `C` in `\mathbb{K}(Y)` and `C'` in `\mathbb{K}(Z)`
(so that `\mathbb{F}(Y) = \mathbb{K}(Y)_C` and `\mathbb{F}(Z) = \mathbb{K}(Z)_{C'}` are the
Fischer covers), there is a unique topological conjugacy `\psi_{\mathbb{F}} : X_{\mathbb{F}(Y)}
≃ X_{\mathbb{F}(Z)}` making `L_{\mathbb{F}(Z)} \circ \psi_{\mathbb{F}} = \psi \circ
L_{\mathbb{F}(Y)}` commute. -/
theorem cor_30_09_25bx {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    (hZ : Z.IsSofic) (hZ_irr : Z.IsIrreducible)
    (ψ : SubshiftEquiv Y Z)
    {C : (futureCoverGraph (Y : Set (ℤ → A))).Component}
    (hC : (futureCoverGraph (Y : Set (ℤ → A))).IsTerminalComponent C)
    {C' : (futureCoverGraph (Z : Set (ℤ → B))).Component}
    (hC' : (futureCoverGraph (Z : Set (ℤ → B))).IsTerminalComponent C') :
    let _ := finite_futureCoverVertex hY
    let _ := finite_futureCoverVertex hZ
    ∃! ψF : SubshiftEquiv
        ((futureCoverGraph (Y : Set (ℤ → A))).componentSubgraph C).edgeShift
        ((futureCoverGraph (Z : Set (ℤ → B))).componentSubgraph C').edgeShift,
      ∀ x : ((futureCoverGraph (Y : Set (ℤ → A))).componentSubgraph C).edgeShift,
        (⟨(((futureCoverGraph (Z : Set (ℤ → B))).componentSubgraph C').labelMap (ψF x)).1,
            Eq.mp (congrArg (fun S : Subshift B ℤ ↦
                (((futureCoverGraph (Z : Set (ℤ → B))).componentSubgraph C').labelMap
                  (ψF x)).1 ∈ S)
              ((prop_29_09_25bx.{v, 0, 0} hZ hZ_irr).2 C' hC').1)
              (((futureCoverGraph (Z : Set (ℤ → B))).componentSubgraph C').labelMap
                (ψF x)).2⟩ : Z) =
          ψ ⟨(((futureCoverGraph (Y : Set (ℤ → A))).componentSubgraph C).labelMap x).1,
            Eq.mp (congrArg (fun S : Subshift A ℤ ↦
                (((futureCoverGraph (Y : Set (ℤ → A))).componentSubgraph C).labelMap x).1 ∈ S)
              ((prop_29_09_25bx.{u, 0, 0} hY hY_irr).2 C hC).1)
              (((futureCoverGraph (Y : Set (ℤ → A))).componentSubgraph C).labelMap x).2⟩ := by
  intro _ _
  exact cor_30_09_25b
    ((prop_29_09_25bx.{u, 0, 0} hY hY_irr).2 C hC).2.1
    ((prop_29_09_25bx.{v, 0, 0} hZ hZ_irr).2 C' hC').2.1
    ψ

end TerminalConjugacy

end Papers.arxiv_2512_01368
