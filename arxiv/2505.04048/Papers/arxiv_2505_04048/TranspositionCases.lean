module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04048.Transposition

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push

/-!
# Adjacent Transposition Cases C, D, and E for 0-Dimensional Persistence

Completes the 5-case adjacent-transposition classification for `dgm0AllVertexPairs G ord` across
an `AdjacentSwap ord₁ ord₂ k` (`u = ord₁[k]`, `v = ord₁[k + 1]`) when at least one of
`S_u = adjPrevComps G ord₁ k`, `S_v = adjV G h` is nonempty.

## Main results

* `transposition_case_C`, `transposition_case_C'`: identity when one of `S_u, S_v` is empty and
  `¬G.Adj u v`.
* `transposition_case_D`, `transposition_case_D'`: death of `(u, v)` to / birth of `(v, u)`
  from the diagonal when one of `S_u, S_v` is empty and `G.Adj u v`.
* `transposition_case_E1`: identity when `S_u, S_v` are disjoint nonempty and `¬G.Adj u v`.
* `transposition_case_E2`: exact characterization of all pairs at `{u, v}` when `S_u, S_v` are
  nonempty and `(S_u ∩ S_v).Nonempty ∨ G.Adj u v`.
-/

namespace Papers.arxiv_2505_04048

public section

/-! ## Component Structure of `prefixGraph G ord (k + 1)` -/

/-- Inclusion of `prefixGraph G ord k` into `prefixGraph G ord (k + 1)`. -/
def prefixStepHom {V : Type*} (G : SimpleGraph V) (ord : List V) (k : ℕ) :
    prefixGraph G ord k →g prefixGraph G ord (k + 1) where
  toFun x := ⟨x.1, by
    obtain ⟨j, hjk, hjeq⟩ := (mem_prefixVerts_iff ord k x.1).mp x.2
    exact (mem_prefixVerts_iff ord (k + 1) x.1).mpr ⟨j, Nat.lt_succ_of_lt hjk, hjeq⟩⟩
  map_rel' hadj :=
    (prefixGraph_adj_iff G ord (k + 1) _ _).mpr ((prefixGraph_adj_iff G ord k _ _).mp hadj)

theorem prefixStepHom_apply_val {V : Type*} (G : SimpleGraph V) (ord : List V) (k : ℕ)
    (x : {v : V // v ∈ prefixVerts ord k}) :
    ((prefixStepHom G ord k x).1 : V) = x.1 := by rfl

theorem prefixStepHom_mk {V : Type*} (G : SimpleGraph V) (ord : List V) (k : ℕ)
    {v : V} (hvk : v ∈ prefixVerts ord k) (hv1 : v ∈ prefixVerts ord (k + 1)) :
    SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k)
        ((prefixGraph G ord k).connectedComponentMk ⟨v, hvk⟩) =
      (prefixGraph G ord (k + 1)).connectedComponentMk ⟨v, hv1⟩ := by
  rw [SimpleGraph.ConnectedComponent.map_mk]; rfl

/-- Two components of `prefixGraph G ord k` merge in `prefixGraph G ord (k + 1)` iff they are
equal or both lie in `adjPrevComps G ord k`. -/
theorem prefixStep_merge_iff {V : Type*} (G : SimpleGraph V) {ord : List V}
    (hnodup : ord.Nodup) (k : Fin ord.length)
    (c₁ c₂ : (prefixGraph G ord k.1).ConnectedComponent) :
    SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k.1) c₁ =
      SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k.1) c₂ ↔
    c₁ = c₂ ∨ (c₁ ∈ adjPrevComps G ord k ∧ c₂ ∈ adjPrevComps G ord k) := by
  constructor
  · intro heq
    by_cases h12 : c₁ = c₂
    · exact Or.inl h12
    · right
      induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ u₁ =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ u₂ =>
      have hreach : (prefixGraph G ord (k.1 + 1)).Reachable
          (prefixStepHom G ord k.1 u₁) (prefixStepHom G ord k.1 u₂) :=
        SimpleGraph.ConnectedComponent.exact heq
      obtain ⟨w⟩ := hreach
      have hfirst : ∀ {a b : {x : V // x ∈ prefixVerts ord (k.1 + 1)}}
          (p : (prefixGraph G ord (k.1 + 1)).Walk a b) (ha : a.1 ∈ prefixVerts ord k.1),
          (∀ x ∈ p.support, x.1 ≠ ord[k]) ∨
            (prefixGraph G ord k.1).connectedComponentMk ⟨a.1, ha⟩ ∈ adjPrevComps G ord k := by
        intro a b p
        induction p with
        | nil =>
          intro ha; left; intro x hx
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          subst hx
          obtain ⟨j, hjk, hjeq⟩ := (mem_prefixVerts_iff ord k.1 _).mp ha
          intro hEq
          have : j = k := (List.nodup_iff_injective_getElem.mp hnodup) (hjeq.trans hEq)
          have : j.1 = k.1 := congrArg Fin.val this
          omega
        | @cons a m b hadj rest ih =>
          intro ha
          have hadjG : G.Adj a.1 m.1 := (prefixGraph_adj_iff G ord (k.1 + 1) a m).mp hadj
          by_cases hm : m.1 = ord[k]
          · right
            exact (mem_adjPrevComps_iff G ord k _).mpr ⟨⟨a.1, ha⟩, rfl, hm ▸ hadjG⟩
          · have hm_pref : m.1 ∈ prefixVerts ord k.1 := by
              obtain ⟨j, hj, hjeq⟩ := (mem_prefixVerts_iff ord (k.1 + 1) m.1).mp m.2
              have hjne : j.1 ≠ k.1 := fun hEq => hm (hjeq ▸ (Fin.ext hEq : j = k) ▸ rfl)
              exact (mem_prefixVerts_iff ord k.1 m.1).mpr ⟨j, by omega, hjeq⟩
            have hcm : (prefixGraph G ord k.1).connectedComponentMk ⟨a.1, ha⟩ =
                (prefixGraph G ord k.1).connectedComponentMk ⟨m.1, hm_pref⟩ :=
              SimpleGraph.ConnectedComponent.sound
                (SimpleGraph.Adj.reachable ((prefixGraph_adj_iff G ord k.1 _ _).mpr hadjG))
            rcases ih hm_pref with hno | hmem
            · left; intro x hx
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
              rcases hx with rfl | hmem'
              · obtain ⟨j, hjk, hjeq⟩ := (mem_prefixVerts_iff ord k.1 _).mp ha
                intro hEq
                have : j.1 = k.1 := congrArg Fin.val
                  ((List.nodup_iff_injective_getElem.mp hnodup) (hjeq.trans hEq))
                omega
              · exact hno x hmem'
            · right; rwa [hcm]
      have hlift : ∀ {a b : {x : V // x ∈ prefixVerts ord (k.1 + 1)}}
          (p : (prefixGraph G ord (k.1 + 1)).Walk a b)
          (ha : a.1 ∈ prefixVerts ord k.1) (hb : b.1 ∈ prefixVerts ord k.1),
          (∀ x ∈ p.support, x.1 ≠ ord[k]) →
          (prefixGraph G ord k.1).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
        intro a b p
        induction p with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons a m b hadj rest ih =>
          intro ha hb hno
          have hadjG : G.Adj a.1 m.1 := (prefixGraph_adj_iff G ord (k.1 + 1) a m).mp hadj
          have hm_ne : m.1 ≠ ord[k] := hno m (by simp)
          have hm_pref : m.1 ∈ prefixVerts ord k.1 := by
            obtain ⟨j, hj, hjeq⟩ := (mem_prefixVerts_iff ord (k.1 + 1) m.1).mp m.2
            have hjne : j.1 ≠ k.1 := fun hEq => hm_ne (hjeq ▸ (Fin.ext hEq : j = k) ▸ rfl)
            exact (mem_prefixVerts_iff ord k.1 m.1).mpr ⟨j, by omega, hjeq⟩
          exact (SimpleGraph.Adj.reachable ((prefixGraph_adj_iff G ord k.1 _ _).mpr hadjG)).trans
            (ih hm_pref hb fun x hx => hno x (by simp [hx]))
      have hleft : (prefixGraph G ord k.1).connectedComponentMk u₁ ∈ adjPrevComps G ord k := by
        rcases hfirst w u₁.2 with hno | hmem
        · exact absurd (SimpleGraph.ConnectedComponent.sound (hlift w u₁.2 u₂.2 hno)) h12
        · exact hmem
      have hright : (prefixGraph G ord k.1).connectedComponentMk u₂ ∈ adjPrevComps G ord k := by
        rcases hfirst w.reverse u₂.2 with hno | hmem
        · exact absurd (SimpleGraph.ConnectedComponent.sound
            (hlift w.reverse u₂.2 u₁.2 hno)).symm h12
        · exact hmem
      exact ⟨hleft, hright⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · obtain ⟨u₁, hc₁, hadj₁⟩ := (mem_adjPrevComps_iff G ord k c₁).mp h1
      obtain ⟨u₂, hc₂, hadj₂⟩ := (mem_adjPrevComps_iff G ord k c₂).mp h2
      rw [← hc₁, ← hc₂]
      let vk : {x : V // x ∈ prefixVerts ord (k.1 + 1)} :=
        ⟨ord[k], (mem_prefixVerts_iff ord (k.1 + 1) _).mpr ⟨k, Nat.lt_succ_self k.1, rfl⟩⟩
      have h1k : (prefixGraph G ord (k.1 + 1)).Adj (prefixStepHom G ord k.1 u₁) vk :=
        (prefixGraph_adj_iff G ord (k.1 + 1) _ _).mpr hadj₁
      have h2k : (prefixGraph G ord (k.1 + 1)).Adj vk (prefixStepHom G ord k.1 u₂) :=
        (prefixGraph_adj_iff G ord (k.1 + 1) _ _).mpr hadj₂.symm
      exact SimpleGraph.ConnectedComponent.sound
        ((SimpleGraph.Adj.reachable h1k).trans (SimpleGraph.Adj.reachable h2k))

/-- Helper: transport birth-index upper bound across `prefixStepHom`. -/
private theorem compBirthIdx_le_step {V : Type*} {G : SimpleGraph V} {ord : List V}
    {k : ℕ} {c : (prefixGraph G ord k).ConnectedComponent} {j : ℕ}
    (hj : j < ord.length) (hjk : j < k)
    (hc : (prefixGraph G ord k).connectedComponentMk
      ⟨ord[j]'hj, (mem_prefixVerts_iff ord k _).mpr ⟨⟨j, hj⟩, hjk, rfl⟩⟩ = c) :
    compBirthIdx (SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k) c) ≤ j := by
  refine compBirthIdx_le (j := ⟨j, hj⟩) (Nat.lt_succ_of_lt hjk) ?_
  rw [← hc]; rfl

/-- Birth index and vertex of `step c` when `c ∉ adjPrevComps G ord k`. -/
theorem compBirthIdx_step_notMem {V : Type*} (G : SimpleGraph V) {ord : List V}
    (hnodup : ord.Nodup) (k : Fin ord.length)
    (c : (prefixGraph G ord k.1).ConnectedComponent) (hnc : c ∉ adjPrevComps G ord k) :
    compBirthIdx (SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k.1) c) =
      compBirthIdx c ∧
    compBirthVert (SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k.1) c) =
      compBirthVert c := by
  let d := SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k.1) c
  obtain ⟨hj, hjk, hc⟩ := compBirthIdx_spec c
  obtain ⟨hj', hjk', hd⟩ := compBirthIdx_spec d
  have hle1 : compBirthIdx d ≤ compBirthIdx c := compBirthIdx_le_step hj hjk hc
  have hlt_k : compBirthIdx d < k.1 := by omega
  let c' := (prefixGraph G ord k.1).connectedComponentMk
    ⟨ord[compBirthIdx d], (mem_prefixVerts_iff ord k.1 _).mpr ⟨⟨_, hj'⟩, hlt_k, rfl⟩⟩
  have heq : SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k.1) c' = d := hd
  rcases (prefixStep_merge_iff G hnodup k c' c).mp heq with hcc | ⟨_, hcS⟩
  · have hle2 : compBirthIdx c ≤ compBirthIdx d := by
      rw [← hcc]; exact compBirthIdx_le (j := ⟨compBirthIdx d, hj'⟩) hlt_k rfl
    have hi : compBirthIdx d = compBirthIdx c := le_antisymm hle1 hle2
    refine ⟨hi, ?_⟩
    rw [compBirthVert_eq, compBirthVert_eq]
    change ord[compBirthIdx d]'hj' = ord[compBirthIdx c]'hj
    simp only [hi]
  · exact absurd hcS hnc

/-- Birth index and vertex of `step c` when `c ∈ adjPrevComps G ord k`. -/
theorem compBirthIdx_step_mem {V : Type*} (G : SimpleGraph V) {ord : List V}
    (hnodup : ord.Nodup) (k : Fin ord.length)
    {c c_min : (prefixGraph G ord k.1).ConnectedComponent}
    (hc : c ∈ adjPrevComps G ord k) (hcmin : c_min ∈ adjPrevComps G ord k)
    (hmin : ∀ c' ∈ adjPrevComps G ord k, compBirthIdx c_min ≤ compBirthIdx c') :
    compBirthIdx (SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k.1) c) =
      compBirthIdx c_min ∧
    compBirthVert (SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k.1) c) =
      compBirthVert c_min := by
  let d := SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k.1) c
  have hd_eq : d = SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k.1) c_min :=
    (prefixStep_merge_iff G hnodup k c c_min).mpr (Or.inr ⟨hc, hcmin⟩)
  obtain ⟨hj_m, hjk_m, hcm⟩ := compBirthIdx_spec c_min
  obtain ⟨hj', hjk', hd⟩ := compBirthIdx_spec d
  have hle1 : compBirthIdx d ≤ compBirthIdx c_min := by
    rw [hd_eq]; exact compBirthIdx_le_step hj_m hjk_m hcm
  have hlt_k : compBirthIdx d < k.1 := by omega
  let c' := (prefixGraph G ord k.1).connectedComponentMk
    ⟨ord[compBirthIdx d], (mem_prefixVerts_iff ord k.1 _).mpr ⟨⟨_, hj'⟩, hlt_k, rfl⟩⟩
  have heq : SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k.1) c' = d := hd
  have hc'_S : c' ∈ adjPrevComps G ord k := by
    rcases (prefixStep_merge_iff G hnodup k c' c).mp heq with hcc | ⟨h1, _⟩
    · rw [hcc]; exact hc
    · exact h1
  have hle2 : compBirthIdx c_min ≤ compBirthIdx d :=
    (hmin c' hc'_S).trans (compBirthIdx_le (j := ⟨compBirthIdx d, hj'⟩) hlt_k rfl)
  have hi : compBirthIdx d = compBirthIdx c_min := le_antisymm hle1 hle2
  refine ⟨hi, ?_⟩
  rw [compBirthVert_eq, compBirthVert_eq]
  change ord[compBirthIdx d]'hj' = ord[compBirthIdx c_min]'hj_m
  simp only [hi]

theorem step_eq_mk_k_of_adj {V : Type*} (G : SimpleGraph V) (ord : List V)
    (k : Fin ord.length) {c : (prefixGraph G ord k.1).ConnectedComponent}
    (hc : c ∈ adjPrevComps G ord k) :
    SimpleGraph.ConnectedComponent.map (prefixStepHom G ord k.1) c =
      (prefixGraph G ord (k.1 + 1)).connectedComponentMk
        ⟨ord[k], (mem_prefixVerts_iff ord (k.1 + 1) _).mpr ⟨k, Nat.lt_succ_self k.1, rfl⟩⟩ := by
  obtain ⟨u, hu, hadj⟩ := (mem_adjPrevComps_iff G ord k c).mp hc
  rw [← hu]
  exact SimpleGraph.ConnectedComponent.sound
    (SimpleGraph.Adj.reachable ((prefixGraph_adj_iff G ord (k.1 + 1) _ _).mpr hadj))

theorem exists_min_compBirthIdx {V : Type*} [Finite V] (G : SimpleGraph V) (ord : List V)
    (m : ℕ) {S : Set (prefixGraph G ord m).ConnectedComponent} (hS : S.Nonempty) :
    ∃ c₀ ∈ S, ∀ c ∈ S, compBirthIdx c₀ ≤ compBirthIdx c := by
  classical
  have := Fintype.ofFinite (prefixGraph G ord m).ConnectedComponent
  let fs : Finset (prefixGraph G ord m).ConnectedComponent := Finset.univ.filter (· ∈ S)
  obtain ⟨c_init, hc_init⟩ := hS
  have hfs : fs.Nonempty := ⟨c_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_init⟩⟩
  obtain ⟨c₀, hc₀, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hfs.image compBirthIdx))
  refine ⟨c₀, (Finset.mem_filter.mp hc₀).2, fun c hc => ?_⟩
  rw [hmin]
  exact Finset.min'_le _ _
    (Finset.mem_image_of_mem compBirthIdx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))

theorem mem_adjPrevComps_k1_iff {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (d : (prefixGraph G ord₁ (k + 1)).ConnectedComponent) :
    d ∈ adjPrevComps G ord₁ ⟨k + 1, h.hk⟩ ↔
      (G.Adj h.u h.v ∧ d = (prefixGraph G ord₁ (k + 1)).connectedComponentMk
        ⟨h.u, (mem_prefixVerts_iff ord₁ (k + 1) _).mpr
          ⟨⟨k, by have := h.hk; omega⟩, Nat.lt_succ_self k, h.u_eq.symm⟩⟩) ∨
      ∃ c ∈ adjV G h, d = SimpleGraph.ConnectedComponent.map (prefixStepHom G ord₁ k) c := by
  rw [mem_adjPrevComps_iff]
  constructor
  · rintro ⟨x, hx, hadj⟩
    obtain ⟨j, hjk1, hjeq⟩ := (mem_prefixVerts_iff ord₁ (k + 1) x.1).mp x.2
    by_cases hjk : j.1 < k
    · right
      let c := (prefixGraph G ord₁ k).connectedComponentMk
        ⟨x.1, (mem_prefixVerts_iff ord₁ k _).mpr ⟨j, hjk, hjeq⟩⟩
      exact ⟨c, (mem_adjV_iff G h c).mpr ⟨_, rfl, by simpa [AdjacentSwap.v_eq] using hadj⟩,
        hx.symm⟩
    · left
      have hjk_eq : j.1 = k := by omega
      have hxu : x.1 = h.u := by
        rw [← hjeq, h.u_eq]; change ord₁[j.1]'j.2 = ord₁[k]'(by have := h.hk; omega)
        simp only [hjk_eq]
      refine ⟨by simpa [hxu, AdjacentSwap.v_eq] using hadj, ?_⟩
      rw [← hx]; congr 1; exact Subtype.ext hxu
  · rintro (⟨hadj, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact ⟨⟨h.u, (mem_prefixVerts_iff ord₁ (k + 1) _).mpr
        ⟨⟨k, by have := h.hk; omega⟩, Nat.lt_succ_self k, h.u_eq.symm⟩⟩, rfl,
        by simpa [AdjacentSwap.v_eq] using hadj⟩
    · obtain ⟨x, hx, hadj⟩ := (mem_adjV_iff G h c).mp hc
      exact ⟨prefixStepHom G ord₁ k x, by rw [← hx]; rfl, by
        change G.Adj x.1 (ord₁[k + 1]'h.hk); rw [← h.v_eq]; exact hadj⟩

/-! ## Cases C, C', D, D' -/

theorem adjPrevComps_ord2_k_iff {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (c : (prefixGraph G ord₁ k).ConnectedComponent) :
    SimpleGraph.ConnectedComponent.map (prefixIsoLe G h le_rfl).toHom c ∈
      adjPrevComps G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩ ↔
    c ∈ adjV G h := by
  let e := prefixIsoLe G h le_rfl
  have hvk : ord₂[k]'(by have := h.len_eq; have := h.hk; omega) = h.v :=
    h.swap_k.trans h.v_eq.symm
  rw [mem_adjPrevComps_iff, mem_adjV_iff]
  constructor
  · rintro ⟨x, hx, hadj⟩
    refine ⟨e.symm x, ?_, by rw [prefixIsoLe_symm_apply_val, ← hvk]; exact hadj⟩
    rw [← map_prefixIsoLe_symm_apply G h le_rfl c, ← hx]; rfl
  · rintro ⟨x, hx, hadj⟩
    exact ⟨e x, by rw [← hx]; rfl, by rw [prefixIsoLe_apply_val]; exact hvk.symm ▸ hadj⟩

theorem mem_elderStepPairs_ord2_k_iff {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) (p : V × V) :
    p ∈ elderStepPairs G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩ ↔
      ∃ c ∈ adjV G h, (∃ c' ∈ adjV G h, compBirthIdx c' < compBirthIdx c) ∧
        p = (compBirthVert c, h.v) := by
  let e := prefixIsoLe G h le_rfl
  rw [mem_elderStepPairs_iff]
  constructor
  · rintro ⟨c', hc', ⟨c₁', hc₁', hlt'⟩, rfl⟩
    let c := SimpleGraph.ConnectedComponent.map e.symm.toHom c'
    let c₁ := SimpleGraph.ConnectedComponent.map e.symm.toHom c₁'
    have hce := map_prefixIsoLe_apply_symm G h le_rfl c'
    have hc₁e := map_prefixIsoLe_apply_symm G h le_rfl c₁'
    rw [← hce, adjPrevComps_ord2_k_iff] at hc'
    rw [← hc₁e, adjPrevComps_ord2_k_iff] at hc₁'
    rw [← hce, ← hc₁e, compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe] at hlt'
    refine ⟨c, hc', ⟨c₁, hc₁', hlt'⟩, ?_⟩
    rw [← hce, compBirthVert_prefixIsoLe]
    exact Prod.ext rfl (h.swap_k.trans h.v_eq.symm)
  · rintro ⟨c, hc, ⟨c₁, hc₁, hlt⟩, rfl⟩
    refine ⟨SimpleGraph.ConnectedComponent.map e.toHom c,
      (adjPrevComps_ord2_k_iff G h c).mpr hc,
      ⟨SimpleGraph.ConnectedComponent.map e.toHom c₁,
        (adjPrevComps_ord2_k_iff G h c₁).mpr hc₁,
        by rw [compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]; exact hlt⟩, ?_⟩
    rw [compBirthVert_prefixIsoLe]
    exact Prod.ext rfl (h.v_eq.trans h.swap_k.symm)

private theorem mem_elderStepPairs_k1_of_adjV_disj {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    {c c' : (prefixGraph G ord₁ k).ConnectedComponent}
    (hc : c ∈ adjV G h) (hc' : c' ∈ adjV G h)
    (hnc : c ∉ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩)
    (hnc' : c' ∉ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩)
    (hlt : compBirthIdx c' < compBirthIdx c) :
    (compBirthVert c, h.v) ∈ elderStepPairs G ord₁ ⟨k + 1, h.hk⟩ := by
  have h1 := compBirthIdx_step_notMem G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c hnc
  have h2 := compBirthIdx_step_notMem G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c' hnc'
  exact (mem_elderStepPairs_iff G ord₁ ⟨k + 1, h.hk⟩ _).mpr
    ⟨SimpleGraph.ConnectedComponent.map (prefixStepHom G ord₁ k) c,
      (mem_adjPrevComps_k1_iff G h _).mpr (Or.inr ⟨c, hc, rfl⟩),
      ⟨SimpleGraph.ConnectedComponent.map (prefixStepHom G ord₁ k) c',
        (mem_adjPrevComps_k1_iff G h _).mpr (Or.inr ⟨c', hc', rfl⟩),
        by rw [h1.1, h2.1]; exact hlt⟩, Prod.ext h1.2.symm h.v_eq⟩

private theorem elderStepPairs_k1_iff_ord2_k_of_disj {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (hdisj : ∀ c ∈ adjV G h, c ∉ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩)
    (hnadj : ¬G.Adj h.u h.v) (q : V × V) :
    q ∈ elderStepPairs G ord₁ ⟨k + 1, h.hk⟩ ↔
      q ∈ elderStepPairs G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩ := by
  constructor
  · intro hq
    rw [mem_elderStepPairs_iff] at hq
    rw [mem_elderStepPairs_ord2_k_iff G h]
    rcases hq with ⟨d, hd, ⟨d', hd', hlt⟩, rfl⟩
    rcases (mem_adjPrevComps_k1_iff G h d).mp hd with ⟨hadj, _⟩ | ⟨c, hc, rfl⟩
    · exact absurd hadj hnadj
    rcases (mem_adjPrevComps_k1_iff G h d').mp hd' with ⟨hadj, _⟩ | ⟨c', hc', rfl⟩
    · exact absurd hadj hnadj
    have h1 := compBirthIdx_step_notMem G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c (hdisj c hc)
    have h2 := compBirthIdx_step_notMem G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c' (hdisj c' hc')
    rw [h1.1, h2.1] at hlt
    exact ⟨c, hc, ⟨c', hc', hlt⟩, Prod.ext h1.2 h.v_eq.symm⟩
  · intro hq
    rw [mem_elderStepPairs_ord2_k_iff G h] at hq
    rcases hq with ⟨c, hc, ⟨c', hc', hlt⟩, rfl⟩
    exact mem_elderStepPairs_k1_of_adjV_disj G h hc hc' (hdisj c hc) (hdisj c' hc') hlt

/-- **Case C (`S_u = ∅, S_v ≠ ∅, ¬G.Adj u v`)**: `dgm0AllVertexPairs` is unchanged. -/
theorem transposition_case_C {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (hSu : adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ = ∅)
    (hSv : (adjV G h).Nonempty) (hnadj : ¬G.Adj h.u h.v) (p : V × V) :
    p ∈ dgm0AllVertexPairs G ord₁ ↔ p ∈ dgm0AllVertexPairs G ord₂ := by
  have hk_nil₁ : elderStepPairs G ord₁ ⟨k, by have := h.hk; omega⟩ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro q hq
    obtain ⟨c, hc, _⟩ := (mem_elderStepPairs_iff G ord₁ _ q).mp hq
    rw [hSu] at hc; exact hc
  have hk1_nil₂ : elderStepPairs G ord₂ ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro q hq
    obtain ⟨d, hd, _⟩ := (mem_elderStepPairs_iff G ord₂ _ q).mp hq
    rcases (mem_adjPrevComps_k1_iff G h.symm d).mp hd with ⟨hadj, _⟩ | ⟨c, hc, _⟩
    · exact hnadj (by rw [h.symm_u, h.symm_v] at hadj; exact hadj.symm)
    · obtain ⟨x, _, hadj⟩ := (mem_adjV_iff G h.symm c).mp hc
      have hx₁ : x.1 ∈ prefixVerts ord₁ k := (prefixVerts_eq_of_le h le_rfl).symm ▸ x.2
      have hmem : (prefixGraph G ord₁ k).connectedComponentMk ⟨x.1, hx₁⟩ ∈
          adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ :=
        (mem_adjPrevComps_iff G ord₁ _ _).mpr ⟨⟨x.1, hx₁⟩, rfl, by
          rw [h.symm_v, h.u_eq] at hadj; exact hadj⟩
      rw [hSu] at hmem; exact hmem
  have hstep_eq : ∀ q, q ∈ elderStepPairs G ord₁ ⟨k + 1, h.hk⟩ ↔
      q ∈ elderStepPairs G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩ :=
    elderStepPairs_k1_iff_ord2_k_of_disj G h (fun _ _ => by rw [hSu]; exact id) hnadj
  simp only [mem_dgm0AllVertexPairs_iff]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hlt : i.1 < k
    · exact ⟨⟨i.1, by have := h.len_eq; omega⟩, (elderStepPairs_eq_of_lt G h hlt p).mpr hi⟩
    · by_cases hik : i.1 = k
      · have : i = ⟨k, by have := h.hk; omega⟩ := Fin.ext hik
        rw [this, hk_nil₁] at hi; cases hi
      · by_cases hik1 : i.1 = k + 1
        · have : i = ⟨k + 1, h.hk⟩ := Fin.ext hik1
          rw [this] at hi
          exact ⟨⟨k, by have := h.len_eq; have := h.hk; omega⟩, (hstep_eq p).mp hi⟩
        · exact ⟨⟨i.1, by have := h.len_eq; omega⟩,
            (elderStepPairs_ge_eq_of_not_both_empty G h (Or.inr hSv) (by omega) i.2 p).mpr hi⟩
  · rintro ⟨i, hi⟩
    by_cases hlt : i.1 < k
    · exact ⟨⟨i.1, by have := h.len_eq; omega⟩, (elderStepPairs_eq_of_lt G h hlt p).mp hi⟩
    · by_cases hik : i.1 = k
      · have : i = ⟨k, by have := h.len_eq; have := h.hk; omega⟩ := Fin.ext hik
        rw [this] at hi
        exact ⟨⟨k + 1, h.hk⟩, (hstep_eq p).mpr hi⟩
      · by_cases hik1 : i.1 = k + 1
        · have : i = ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ := Fin.ext hik1
          rw [this, hk1_nil₂] at hi; cases hi
        · exact ⟨⟨i.1, by have := h.len_eq; omega⟩,
            (elderStepPairs_ge_eq_of_not_both_empty G h (Or.inr hSv) (by omega)
              (by have := h.len_eq; omega) p).mp hi⟩

/-- **Case C' (`S_u ≠ ∅, S_v = ∅, ¬G.Adj u v`)**: `dgm0AllVertexPairs` is unchanged. -/
theorem transposition_case_C' {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (hSu : (adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩).Nonempty)
    (hSv : adjV G h = ∅) (hnadj : ¬G.Adj h.u h.v) (p : V × V) :
    p ∈ dgm0AllVertexPairs G ord₁ ↔ p ∈ dgm0AllVertexPairs G ord₂ := by
  have hSu₂ : adjPrevComps G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩ = ∅ := by
    ext c'; simp only [Set.mem_empty_iff_false, iff_false]
    intro hc'
    let c := SimpleGraph.ConnectedComponent.map (prefixIsoLe G h le_rfl).symm.toHom c'
    have hce := map_prefixIsoLe_apply_symm G h le_rfl c'
    rw [← hce, adjPrevComps_ord2_k_iff, hSv] at hc'; exact hc'
  have hSv₂ : (adjV G h.symm).Nonempty := by
    obtain ⟨c, hc⟩ := hSu
    obtain ⟨x, _, hadj⟩ := (mem_adjPrevComps_iff G ord₁ _ c).mp hc
    have hx₂ : x.1 ∈ prefixVerts ord₂ k := (prefixVerts_eq_of_le h le_rfl) ▸ x.2
    exact ⟨(prefixGraph G ord₂ k).connectedComponentMk ⟨x.1, hx₂⟩,
      (mem_adjV_iff G h.symm _).mpr ⟨⟨x.1, hx₂⟩, rfl, by rw [h.symm_v, h.u_eq]; exact hadj⟩⟩
  exact (transposition_case_C G h.symm hSu₂ hSv₂
    (fun hadj => hnadj (by rw [h.symm_u, h.symm_v] at hadj; exact hadj.symm)) p).symm

/-- **Case D (`S_u = ∅, S_v ≠ ∅, G.Adj u v`)**: `(u, v)` dies to the diagonal across the swap,
and every other pair is unchanged. -/
theorem transposition_case_D {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (hSu : adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ = ∅)
    (hSv : (adjV G h).Nonempty) (hadj : G.Adj h.u h.v) :
    (h.u, h.v) ∈ dgm0AllVertexPairs G ord₁ ∧
    (h.u, h.v) ∉ dgm0AllVertexPairs G ord₂ ∧
    ∀ p, p ≠ (h.u, h.v) → (p ∈ dgm0AllVertexPairs G ord₁ ↔ p ∈ dgm0AllVertexPairs G ord₂) := by
  let du := (prefixGraph G ord₁ (k + 1)).connectedComponentMk
    ⟨h.u, (mem_prefixVerts_iff ord₁ (k + 1) _).mpr
      ⟨⟨k, by have := h.hk; omega⟩, Nat.lt_succ_self k, h.u_eq.symm⟩⟩
  have hdu_idx : compBirthIdx du = k ∧ compBirthVert du = h.u := by
    have hle : compBirthIdx du ≤ k := by
      refine compBirthIdx_le (j := ⟨k, by have := h.hk; omega⟩) (Nat.lt_succ_self k) ?_
      congr 1; exact Subtype.ext h.u_eq.symm
    obtain ⟨hj, hjk1, hdu⟩ := compBirthIdx_spec du
    have hge : k ≤ compBirthIdx du := by
      by_contra hlt; push Not at hlt
      have hreach : (prefixGraph G ord₁ (k + 1)).Reachable
          ⟨ord₁[compBirthIdx du], (mem_prefixVerts_iff ord₁ (k + 1) _).mpr
            ⟨⟨_, hj⟩, hjk1, rfl⟩⟩
          ⟨h.u, (mem_prefixVerts_iff ord₁ (k + 1) _).mpr
            ⟨⟨k, by have := h.hk; omega⟩, Nat.lt_succ_self k, h.u_eq.symm⟩⟩ :=
        SimpleGraph.ConnectedComponent.exact hdu
      obtain ⟨w⟩ := hreach
      have hhas : ∀ {a b : {x : V // x ∈ prefixVerts ord₁ (k + 1)}}
          (p : (prefixGraph G ord₁ (k + 1)).Walk a b),
          a.1 ∈ prefixVerts ord₁ k → b.1 = h.u →
          (adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩).Nonempty := by
        intro a b p
        induction p with
        | nil =>
          intro ha hb
          obtain ⟨j, hjk, hjeq⟩ := (mem_prefixVerts_iff ord₁ k _).mp ha
          let ik : Fin ord₁.length := ⟨k, by have := h.hk; omega⟩
          have h12 : ord₁[j] = ord₁[ik] := hjeq.trans (hb.trans h.u_eq)
          have : j.1 = k := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁) h12)
          omega
        | @cons a m b hadj' rest ih =>
          intro ha hb
          have hadjG : G.Adj a.1 m.1 := (prefixGraph_adj_iff G ord₁ (k + 1) a m).mp hadj'
          by_cases hm : m.1 = h.u
          · exact ⟨_, (mem_adjPrevComps_iff G ord₁ _ _).mpr ⟨⟨a.1, ha⟩, rfl, by
              change G.Adj a.1 (ord₁[k]'(by have := h.hk; omega))
              rw [← h.u_eq, ← hm]; exact hadjG⟩⟩
          · obtain ⟨j, hjk1', hjeq⟩ := (mem_prefixVerts_iff ord₁ (k + 1) m.1).mp m.2
            have hjne : j.1 ≠ k := fun hEq => hm (by
              rw [← hjeq, h.u_eq]; change ord₁[j.1]'j.2 = ord₁[k]'(by have := h.hk; omega)
              simp only [hEq])
            exact ih ((mem_prefixVerts_iff ord₁ k m.1).mpr ⟨j, by omega, hjeq⟩) hb
      obtain ⟨c₀, hc₀⟩ := hhas w ((mem_prefixVerts_iff ord₁ k _).mpr ⟨⟨_, hj⟩, hlt, rfl⟩) rfl
      rw [hSu] at hc₀; exact hc₀
    have hi : compBirthIdx du = k := le_antisymm hle hge
    refine ⟨hi, ?_⟩
    rw [compBirthVert_eq, h.u_eq]
    change ord₁[compBirthIdx du]'hj = ord₁[k]'(by have := h.hk; omega)
    simp only [hi]
  have hk_nil₁ : elderStepPairs G ord₁ ⟨k, by have := h.hk; omega⟩ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro q hq
    obtain ⟨c, hc, _⟩ := (mem_elderStepPairs_iff G ord₁ _ q).mp hq
    rw [hSu] at hc; exact hc
  have hk1_nil₂ : elderStepPairs G ord₂ ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro q hq
    obtain ⟨d, hd, ⟨d', hd', hlt⟩, _⟩ := (mem_elderStepPairs_iff G ord₂ _ q).mp hq
    have honly : ∀ (x : (prefixGraph G ord₂ (k + 1)).ConnectedComponent),
        x ∈ adjPrevComps G ord₂ ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ →
        x = (prefixGraph G ord₂ (k + 1)).connectedComponentMk
          ⟨h.v, (mem_prefixVerts_iff ord₂ (k + 1) _).mpr
            ⟨⟨k, by have := h.len_eq; have := h.hk; omega⟩, Nat.lt_succ_self k,
              h.swap_k.trans h.v_eq.symm⟩⟩ := by
      intro x hx
      rcases (mem_adjPrevComps_k1_iff G h.symm x).mp hx with ⟨_, rfl⟩ | ⟨c, hc, _⟩
      · congr 1; exact Subtype.ext h.symm_u
      · obtain ⟨y, _, hadj_y⟩ := (mem_adjV_iff G h.symm c).mp hc
        have hy₁ : y.1 ∈ prefixVerts ord₁ k := (prefixVerts_eq_of_le h le_rfl).symm ▸ y.2
        have hmem : (prefixGraph G ord₁ k).connectedComponentMk ⟨y.1, hy₁⟩ ∈
            adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ :=
          (mem_adjPrevComps_iff G ord₁ _ _).mpr ⟨⟨y.1, hy₁⟩, rfl, by
            rw [h.symm_v, h.u_eq] at hadj_y; exact hadj_y⟩
        rw [hSu] at hmem; cases hmem
    rw [honly d hd, honly d' hd'] at hlt
    exact lt_irrefl _ hlt
  have huv_in₁ : (h.u, h.v) ∈ elderStepPairs G ord₁ ⟨k + 1, h.hk⟩ := by
    obtain ⟨c₀, hc₀⟩ := hSv
    have hnc₀ : c₀ ∉ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ := by rw [hSu]; exact id
    have h1 := compBirthIdx_step_notMem G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c₀ hnc₀
    obtain ⟨_, hlt_k, _⟩ := compBirthIdx_spec c₀
    exact (mem_elderStepPairs_iff G ord₁ _ _).mpr
      ⟨du, (mem_adjPrevComps_k1_iff G h du).mpr (Or.inl ⟨hadj, rfl⟩),
        ⟨SimpleGraph.ConnectedComponent.map (prefixStepHom G ord₁ k) c₀,
          (mem_adjPrevComps_k1_iff G h _).mpr (Or.inr ⟨c₀, hc₀, rfl⟩),
          by rw [h1.1, hdu_idx.1]; exact hlt_k⟩,
        Prod.ext hdu_idx.2.symm h.v_eq⟩
  have huv_nin₂ : (h.u, h.v) ∉ dgm0AllVertexPairs G ord₂ := by
    intro hmem
    obtain ⟨i, j, hij, hi, hj⟩ := dgm0AllVertexPairs_idx_lt G ord₂ hmem
    let ik1 : Fin ord₂.length := ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩
    let ik : Fin ord₂.length := ⟨k, by have := h.len_eq; have := h.hk; omega⟩
    have hi1 : ord₂[i] = ord₂[ik1] := hi.trans (h.u_eq.trans h.swap_k1.symm)
    have hj1 : ord₂[j] = ord₂[ik] := hj.trans (h.v_eq.trans h.swap_k.symm)
    have hi_eq : i.1 = k + 1 :=
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂) hi1)
    have hj_eq : j.1 = k :=
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂) hj1)
    omega
  have hstep_other : ∀ q, q ≠ (h.u, h.v) →
      (q ∈ elderStepPairs G ord₁ ⟨k + 1, h.hk⟩ ↔
        q ∈ elderStepPairs G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩) := by
    intro q hnq
    rw [mem_elderStepPairs_iff, mem_elderStepPairs_ord2_k_iff G h]
    constructor
    · rintro ⟨d, hd, ⟨d', hd', hlt⟩, rfl⟩
      rcases (mem_adjPrevComps_k1_iff G h d).mp hd with ⟨_, rfl⟩ | ⟨c, hc, rfl⟩
      · exact absurd (Prod.ext hdu_idx.2 h.v_eq.symm) hnq
      have hnc : c ∉ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ := by rw [hSu]; exact id
      have h1 := compBirthIdx_step_notMem G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c hnc
      obtain ⟨_, hck, _⟩ := compBirthIdx_spec c
      rcases (mem_adjPrevComps_k1_iff G h d').mp hd' with ⟨_, rfl⟩ | ⟨c', hc', rfl⟩
      · rw [hdu_idx.1, h1.1] at hlt; omega
      have hnc' : c' ∉ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ := by rw [hSu]; exact id
      have h2 := compBirthIdx_step_notMem G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c' hnc'
      rw [h1.1, h2.1] at hlt
      exact ⟨c, hc, ⟨c', hc', hlt⟩, Prod.ext h1.2 h.v_eq.symm⟩
    · rintro ⟨c, hc, ⟨c', hc', hlt⟩, rfl⟩
      exact (mem_elderStepPairs_iff G ord₁ _ _).mp
        (mem_elderStepPairs_k1_of_adjV_disj G h hc hc'
          (by rw [hSu]; exact id) (by rw [hSu]; exact id) hlt)
  refine ⟨(mem_dgm0AllVertexPairs_iff G ord₁ _).mpr ⟨⟨k + 1, h.hk⟩, huv_in₁⟩, huv_nin₂, ?_⟩
  intro p hnp
  simp only [mem_dgm0AllVertexPairs_iff]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hlt : i.1 < k
    · exact ⟨⟨i.1, by have := h.len_eq; omega⟩, (elderStepPairs_eq_of_lt G h hlt p).mpr hi⟩
    · by_cases hik : i.1 = k
      · have : i = ⟨k, by have := h.hk; omega⟩ := Fin.ext hik
        rw [this, hk_nil₁] at hi; cases hi
      · by_cases hik1 : i.1 = k + 1
        · have : i = ⟨k + 1, h.hk⟩ := Fin.ext hik1
          rw [this] at hi
          exact ⟨⟨k, by have := h.len_eq; have := h.hk; omega⟩, (hstep_other p hnp).mp hi⟩
        · exact ⟨⟨i.1, by have := h.len_eq; omega⟩,
            (elderStepPairs_ge_eq_of_not_both_empty G h (Or.inr hSv) (by omega) i.2 p).mpr hi⟩
  · rintro ⟨i, hi⟩
    by_cases hlt : i.1 < k
    · exact ⟨⟨i.1, by have := h.len_eq; omega⟩, (elderStepPairs_eq_of_lt G h hlt p).mp hi⟩
    · by_cases hik : i.1 = k
      · have : i = ⟨k, by have := h.len_eq; have := h.hk; omega⟩ := Fin.ext hik
        rw [this] at hi
        exact ⟨⟨k + 1, h.hk⟩, (hstep_other p hnp).mpr hi⟩
      · by_cases hik1 : i.1 = k + 1
        · have : i = ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ := Fin.ext hik1
          rw [this, hk1_nil₂] at hi; cases hi
        · exact ⟨⟨i.1, by have := h.len_eq; omega⟩,
            (elderStepPairs_ge_eq_of_not_both_empty G h (Or.inr hSv) (by omega)
              (by have := h.len_eq; omega) p).mp hi⟩

/-- **Case D' (`S_u ≠ ∅, S_v = ∅, G.Adj u v`)**: `(v, u)` is born from the diagonal across the
swap, and every other pair is unchanged. -/
theorem transposition_case_D' {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (hSu : (adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩).Nonempty)
    (hSv : adjV G h = ∅) (hadj : G.Adj h.u h.v) :
    (h.v, h.u) ∈ dgm0AllVertexPairs G ord₂ ∧
    (h.v, h.u) ∉ dgm0AllVertexPairs G ord₁ ∧
    ∀ p, p ≠ (h.v, h.u) → (p ∈ dgm0AllVertexPairs G ord₁ ↔ p ∈ dgm0AllVertexPairs G ord₂) := by
  have hSu₂ : adjPrevComps G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩ = ∅ := by
    ext c'; simp only [Set.mem_empty_iff_false, iff_false]
    intro hc'
    let c := SimpleGraph.ConnectedComponent.map (prefixIsoLe G h le_rfl).symm.toHom c'
    have hce := map_prefixIsoLe_apply_symm G h le_rfl c'
    rw [← hce, adjPrevComps_ord2_k_iff, hSv] at hc'; exact hc'
  have hSv₂ : (adjV G h.symm).Nonempty := by
    obtain ⟨c, hc⟩ := hSu
    obtain ⟨x, _, hadj_x⟩ := (mem_adjPrevComps_iff G ord₁ _ c).mp hc
    have hx₂ : x.1 ∈ prefixVerts ord₂ k := (prefixVerts_eq_of_le h le_rfl) ▸ x.2
    exact ⟨(prefixGraph G ord₂ k).connectedComponentMk ⟨x.1, hx₂⟩,
      (mem_adjV_iff G h.symm _).mpr ⟨⟨x.1, hx₂⟩, rfl, by rw [h.symm_v, h.u_eq]; exact hadj_x⟩⟩
  obtain ⟨h1, h2, h3⟩ := transposition_case_D G h.symm hSu₂ hSv₂
    (by rw [h.symm_u, h.symm_v]; exact hadj.symm)
  rw [h.symm_u, h.symm_v] at h1 h2 h3
  exact ⟨h1, h2, fun p hp => (h3 p hp).symm⟩

/-! ## Cases E1 & E2 (`S_u ≠ ∅ ∧ S_v ≠ ∅`) -/

/-- **Case E1 (`S_u ≠ ∅, S_v ≠ ∅, S_u ∩ S_v = ∅, ¬G.Adj u v`)**: `dgm0AllVertexPairs` is
unchanged. -/
theorem transposition_case_E1 {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (hSu : (adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩).Nonempty)
    (hdisj : Disjoint (adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩) (adjV G h))
    (hnadj : ¬G.Adj h.u h.v) (p : V × V) :
    p ∈ dgm0AllVertexPairs G ord₁ ↔ p ∈ dgm0AllVertexPairs G ord₂ := by
  have hk1_eq₁ : ∀ q, q ∈ elderStepPairs G ord₁ ⟨k + 1, h.hk⟩ ↔
      q ∈ elderStepPairs G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩ :=
    elderStepPairs_k1_iff_ord2_k_of_disj G h (fun _ hc => Set.disjoint_right.mp hdisj hc) hnadj
  have hdisj₂ : Disjoint (adjPrevComps G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩)
      (adjV G h.symm) := by
    rw [Set.disjoint_left]
    intro c' hc1' hc2'
    let e := prefixIsoLe G h le_rfl
    let c := SimpleGraph.ConnectedComponent.map e.symm.toHom c'
    have hce := map_prefixIsoLe_apply_symm G h le_rfl c'
    have hc_v : c ∈ adjV G h := (adjPrevComps_ord2_k_iff G h c).mp (hce ▸ hc1')
    obtain ⟨x, hx, hadj⟩ := (mem_adjV_iff G h.symm c').mp hc2'
    have hx₁ : x.1 ∈ prefixVerts ord₁ k := (prefixVerts_eq_of_le h le_rfl).symm ▸ x.2
    have hc_u : c ∈ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ :=
      (mem_adjPrevComps_iff G ord₁ ⟨k, by have := h.hk; omega⟩ c).mpr
        ⟨e.symm x, by
          change (prefixGraph G ord₁ k).connectedComponentMk (e.symm x) =
            SimpleGraph.ConnectedComponent.map e.symm.toHom c'
          rw [← hx]; rfl,
          by
            rw [prefixIsoLe_symm_apply_val]
            rw [h.symm_v, h.u_eq] at hadj
            exact hadj⟩
    exact Set.disjoint_left.mp hdisj hc_u hc_v
  have hk1_eq₂ : ∀ q, q ∈ elderStepPairs G ord₂ ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ ↔
      q ∈ elderStepPairs G ord₁ ⟨k, by have := h.hk; omega⟩ :=
    elderStepPairs_k1_iff_ord2_k_of_disj G h.symm (fun _ hc => Set.disjoint_right.mp hdisj₂ hc)
      (fun hadj => hnadj (by rw [h.symm_u, h.symm_v] at hadj; exact hadj.symm))
  simp only [mem_dgm0AllVertexPairs_iff]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hlt : i.1 < k
    · exact ⟨⟨i.1, by have := h.len_eq; omega⟩, (elderStepPairs_eq_of_lt G h hlt p).mpr hi⟩
    · by_cases hik : i.1 = k
      · have : i = ⟨k, by have := h.hk; omega⟩ := Fin.ext hik
        rw [this] at hi
        exact ⟨⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩, (hk1_eq₂ p).mpr hi⟩
      · by_cases hik1 : i.1 = k + 1
        · have : i = ⟨k + 1, h.hk⟩ := Fin.ext hik1
          rw [this] at hi
          exact ⟨⟨k, by have := h.len_eq; have := h.hk; omega⟩, (hk1_eq₁ p).mp hi⟩
        · exact ⟨⟨i.1, by have := h.len_eq; omega⟩,
            (elderStepPairs_ge_eq_of_not_both_empty G h (Or.inl hSu) (by omega) i.2 p).mpr hi⟩
  · rintro ⟨i, hi⟩
    by_cases hlt : i.1 < k
    · exact ⟨⟨i.1, by have := h.len_eq; omega⟩, (elderStepPairs_eq_of_lt G h hlt p).mp hi⟩
    · by_cases hik : i.1 = k
      · have : i = ⟨k, by have := h.len_eq; have := h.hk; omega⟩ := Fin.ext hik
        rw [this] at hi
        exact ⟨⟨k + 1, h.hk⟩, (hk1_eq₁ p).mpr hi⟩
      · by_cases hik1 : i.1 = k + 1
        · have : i = ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ := Fin.ext hik1
          rw [this] at hi
          exact ⟨⟨k, by have := h.hk; omega⟩, (hk1_eq₂ p).mp hi⟩
        · exact ⟨⟨i.1, by have := h.len_eq; omega⟩,
            (elderStepPairs_ge_eq_of_not_both_empty G h (Or.inl hSu) (by omega)
              (by have := h.len_eq; omega) p).mp hi⟩

private theorem case_E2_one_side {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    {c_u c_v : (prefixGraph G ord₁ k).ConnectedComponent}
    (hcu : c_u ∈ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩)
    (hcu_min : ∀ (c : (prefixGraph G ord₁ k).ConnectedComponent),
      c ∈ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ → compBirthIdx c_u ≤ compBirthIdx c)
    (hcv : c_v ∈ adjV G h)
    (hcv_min : ∀ c ∈ adjV G h, compBirthIdx c_v ≤ compBirthIdx c)
    (hconn : (adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ ∩ adjV G h).Nonempty ∨
      G.Adj h.u h.v)
    (p : V × V) :
    (p ∈ elderStepPairs G ord₁ ⟨k, by have := h.hk; omega⟩ ∨
      p ∈ elderStepPairs G ord₁ ⟨k + 1, h.hk⟩) ↔
    ∃ (c : (prefixGraph G ord₁ k).ConnectedComponent),
      c ∈ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ ∪ adjV G h ∧
      (compBirthIdx c_u < compBirthIdx c ∨ compBirthIdx c_v < compBirthIdx c) ∧
      ((c ∈ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ ∧ c ≠ c_u ∧
        p = (compBirthVert c, h.u)) ∨
       ((c ∉ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ ∨ c = c_u) ∧
        p = (compBirthVert c, h.v))) := by
  let S_u := adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩
  let S_v := adjV G h
  let step := SimpleGraph.ConnectedComponent.map (prefixStepHom G ord₁ k)
  let M_u := step c_u
  have hMu_mk : M_u = (prefixGraph G ord₁ (k + 1)).connectedComponentMk
      ⟨h.u, (mem_prefixVerts_iff ord₁ (k + 1) _).mpr
        ⟨⟨k, by have := h.hk; omega⟩, Nat.lt_succ_self k, h.u_eq.symm⟩⟩ := by
    have h1 := step_eq_mk_k_of_adj G ord₁ ⟨k, by have := h.hk; omega⟩ hcu
    rw [show M_u = SimpleGraph.ConnectedComponent.map (prefixStepHom G ord₁ k) c_u from rfl, h1]
    congr 1; exact Subtype.ext h.u_eq.symm
  have hMu_mem : M_u ∈ adjPrevComps G ord₁ ⟨k + 1, h.hk⟩ := by
    rcases hconn with ⟨c₀, hc₀u, hc₀v⟩ | hadj
    · have hEq : M_u = step c₀ :=
        (prefixStep_merge_iff G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c_u c₀).mpr
          (Or.inr ⟨hcu, hc₀u⟩)
      rw [hEq]
      exact (mem_adjPrevComps_k1_iff G h _).mpr (Or.inr ⟨c₀, hc₀v, rfl⟩)
    · exact (mem_adjPrevComps_k1_iff G h _).mpr (Or.inl ⟨hadj, hMu_mk⟩)
  have hMu_birth : compBirthIdx M_u = compBirthIdx c_u ∧ compBirthVert M_u = compBirthVert c_u :=
    compBirthIdx_step_mem G h.nodup₁ ⟨k, by have := h.hk; omega⟩ hcu hcu hcu_min
  have hd_cases : ∀ d ∈ adjPrevComps G ord₁ ⟨k + 1, h.hk⟩,
      d = M_u ∨ ∃ c ∈ S_v, c ∉ S_u ∧ d = step c := by
    intro d hd
    rcases (mem_adjPrevComps_k1_iff G h d).mp hd with ⟨_, rfl⟩ | ⟨c, hc, rfl⟩
    · exact Or.inl hMu_mk.symm
    · by_cases hcu' : c ∈ S_u
      · exact Or.inl ((prefixStep_merge_iff G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c c_u).mpr
          (Or.inr ⟨hcu', hcu⟩))
      · exact Or.inr ⟨c, hc, hcu', rfl⟩
  have hstep_cv : ∃ d_v ∈ adjPrevComps G ord₁ ⟨k + 1, h.hk⟩,
      compBirthIdx d_v ≤ compBirthIdx c_v := by
    by_cases hcvu : c_v ∈ S_u
    · exact ⟨M_u, hMu_mem, by rw [hMu_birth.1]; exact hcu_min c_v hcvu⟩
    · refine ⟨step c_v, (mem_adjPrevComps_k1_iff G h _).mpr (Or.inr ⟨c_v, hcv, rfl⟩), ?_⟩
      rw [(compBirthIdx_step_notMem G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c_v hcvu).1]
  constructor
  · rintro (hp1 | hp2)
    · obtain ⟨c, hc, ⟨c', hc', hlt⟩, rfl⟩ := (mem_elderStepPairs_iff G ord₁ _ p).mp hp1
      have hne : c ≠ c_u := fun h1 => by have := hcu_min c' hc'; rw [h1] at hlt; omega
      have hlt_u : compBirthIdx c_u < compBirthIdx c :=
        lt_of_le_of_lt (hcu_min c' hc') hlt
      exact ⟨c, Or.inl hc, Or.inl hlt_u, Or.inl ⟨hc, hne, Prod.ext rfl h.u_eq.symm⟩⟩
    · obtain ⟨d, hd, ⟨d', hd', hlt⟩, rfl⟩ := (mem_elderStepPairs_iff G ord₁ _ p).mp hp2
      have hd'_ge : min (compBirthIdx c_u) (compBirthIdx c_v) ≤ compBirthIdx d' := by
        rcases hd_cases d' hd' with rfl | ⟨c', hc'v, hc'nu, rfl⟩
        · rw [hMu_birth.1]; exact min_le_left _ _
        · rw [(compBirthIdx_step_notMem G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c' hc'nu).1]
          exact (min_le_right _ _).trans (hcv_min c' hc'v)
      rcases hd_cases d hd with rfl | ⟨c, hcv', hcnu, rfl⟩
      · rw [hMu_birth.1] at hlt
        have hlt_v : compBirthIdx c_v < compBirthIdx c_u := by omega
        exact ⟨c_u, Or.inl hcu, Or.inr hlt_v,
          Or.inr ⟨Or.inr rfl, Prod.ext hMu_birth.2 h.v_eq.symm⟩⟩
      · have hb := compBirthIdx_step_notMem G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c hcnu
        rw [hb.1] at hlt
        have hlt_min : compBirthIdx c_u < compBirthIdx c ∨ compBirthIdx c_v < compBirthIdx c := by
          rcases min_cases (compBirthIdx c_u) (compBirthIdx c_v) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        exact ⟨c, Or.inr hcv', hlt_min, Or.inr ⟨Or.inl hcnu, Prod.ext hb.2 h.v_eq.symm⟩⟩
  · rintro ⟨c, hc_uv, hlt_star, ⟨hcu', hne, rfl⟩ | ⟨hcase, rfl⟩⟩
    · left
      have hlt_u : compBirthIdx c_u < compBirthIdx c :=
        lt_of_le_of_ne (hcu_min c hcu') (fun h1 => hne (compBirthIdx_injective h1.symm))
      exact (mem_elderStepPairs_iff G ord₁ _ _).mpr
        ⟨c, hcu', ⟨c_u, hcu, hlt_u⟩, Prod.ext rfl h.u_eq⟩
    · right
      rcases hcase with hcnu | hceq
      · have hcv' : c ∈ S_v := hc_uv.resolve_left hcnu
        have hb := compBirthIdx_step_notMem G h.nodup₁ ⟨k, by have := h.hk; omega⟩ c hcnu
        obtain ⟨d_v, hdv_mem, hdv_le⟩ := hstep_cv
        have hex : ∃ d' ∈ adjPrevComps G ord₁ ⟨k + 1, h.hk⟩,
            compBirthIdx d' < compBirthIdx (step c) := by
          rcases hlt_star with hlt_u | hlt_v
          · exact ⟨M_u, hMu_mem, by rw [hMu_birth.1, hb.1]; exact hlt_u⟩
          · exact ⟨d_v, hdv_mem, by rw [hb.1]; exact lt_of_le_of_lt hdv_le hlt_v⟩
        exact (mem_elderStepPairs_iff G ord₁ _ _).mpr
          ⟨step c, (mem_adjPrevComps_k1_iff G h _).mpr (Or.inr ⟨c, hcv', rfl⟩), hex,
            Prod.ext hb.2.symm h.v_eq⟩
      · rw [hceq] at hlt_star ⊢
        have hlt_v : compBirthIdx c_v < compBirthIdx c_u :=
          hlt_star.resolve_left (lt_irrefl _)
        obtain ⟨d_v, hdv_mem, hdv_le⟩ := hstep_cv
        exact (mem_elderStepPairs_iff G ord₁ _ _).mpr
          ⟨M_u, hMu_mem, ⟨d_v, hdv_mem, by rw [hMu_birth.1]; exact lt_of_le_of_lt hdv_le hlt_v⟩,
            Prod.ext hMu_birth.2.symm h.v_eq⟩

/-- **Case E2 (`S_u ≠ ∅, S_v ≠ ∅, (S_u ∩ S_v).Nonempty ∨ G.Adj u v`)**: exact characterization of
all pairs in `dgm0AllVertexPairs G ord₁` and `dgm0AllVertexPairs G ord₂`. -/
theorem transposition_case_E2 {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (hSu : (adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩).Nonempty)
    (hSv : (adjV G h).Nonempty)
    (hconn : (adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ ∩ adjV G h).Nonempty ∨
      G.Adj h.u h.v) :
    ∃ (c_u : (prefixGraph G ord₁ k).ConnectedComponent),
      c_u ∈ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ ∧
    ∃ (c_v : (prefixGraph G ord₁ k).ConnectedComponent),
      c_v ∈ adjV G h ∧
      (∀ (c : (prefixGraph G ord₁ k).ConnectedComponent),
        c ∈ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ → compBirthIdx c_u ≤ compBirthIdx c) ∧
      (∀ c ∈ adjV G h, compBirthIdx c_v ≤ compBirthIdx c) ∧
      (∀ p, p.2 ≠ h.u → p.2 ≠ h.v →
        (p ∈ dgm0AllVertexPairs G ord₁ ↔ p ∈ dgm0AllVertexPairs G ord₂)) ∧
      (∀ p, p.2 = h.u ∨ p.2 = h.v →
        (p ∈ dgm0AllVertexPairs G ord₁ ↔
          ∃ (c : (prefixGraph G ord₁ k).ConnectedComponent),
            c ∈ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ ∪ adjV G h ∧
            (compBirthIdx c_u < compBirthIdx c ∨ compBirthIdx c_v < compBirthIdx c) ∧
            ((c ∈ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ ∧ c ≠ c_u ∧
              p = (compBirthVert c, h.u)) ∨
             ((c ∉ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ ∨ c = c_u) ∧
              p = (compBirthVert c, h.v))))) ∧
      (∀ p, p.2 = h.u ∨ p.2 = h.v →
        (p ∈ dgm0AllVertexPairs G ord₂ ↔
          ∃ (c : (prefixGraph G ord₁ k).ConnectedComponent),
            c ∈ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ ∪ adjV G h ∧
            (compBirthIdx c_u < compBirthIdx c ∨ compBirthIdx c_v < compBirthIdx c) ∧
            ((c ∈ adjV G h ∧ c ≠ c_v ∧ p = (compBirthVert c, h.v)) ∨
             ((c ∉ adjV G h ∨ c = c_v) ∧ p = (compBirthVert c, h.u))))) := by
  obtain ⟨c_u, hcu, hcu_min⟩ := exists_min_compBirthIdx G ord₁ k hSu
  obtain ⟨c_v, hcv, hcv_min⟩ := exists_min_compBirthIdx G ord₁ k hSv
  refine ⟨c_u, hcu, c_v, hcv, hcu_min, hcv_min, ?_, ?_, ?_⟩
  · intro p hnu hnv
    simp only [mem_dgm0AllVertexPairs_iff]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff G ord₁ i p).mp hi
      have hp2 : p.2 = ord₁[i] := congrArg Prod.snd hpeq
      have hik : i.1 ≠ k := fun h1 => hnu (by
        rw [hp2, h.u_eq]; change ord₁[i.1]'i.2 = ord₁[k]'(by have := h.hk; omega); simp only [h1])
      have hik1 : i.1 ≠ k + 1 := fun h1 => hnv (by
        rw [hp2, h.v_eq]; change ord₁[i.1]'i.2 = ord₁[k + 1]'h.hk; simp only [h1])
      by_cases hlt : i.1 < k
      · exact ⟨⟨i.1, by have := h.len_eq; omega⟩, (elderStepPairs_eq_of_lt G h hlt p).mpr hi⟩
      · exact ⟨⟨i.1, by have := h.len_eq; omega⟩,
          (elderStepPairs_ge_eq_of_not_both_empty G h (Or.inl hSu) (by omega) i.2 p).mpr hi⟩
    · rintro ⟨i, hi⟩
      obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff G ord₂ i p).mp hi
      have hp2 : p.2 = ord₂[i] := congrArg Prod.snd hpeq
      have hik : i.1 ≠ k := fun h1 => hnv (by
        rw [hp2, h.v_eq, ← h.swap_k]
        change ord₂[i.1]'i.2 = ord₂[k]'(by have := h.len_eq; have := h.hk; omega); simp only [h1])
      have hik1 : i.1 ≠ k + 1 := fun h1 => hnu (by
        rw [hp2, h.u_eq, ← h.swap_k1]
        change ord₂[i.1]'i.2 = ord₂[k + 1]'(by have := h.len_eq; have := h.hk; omega)
        simp only [h1])
      by_cases hlt : i.1 < k
      · exact ⟨⟨i.1, by have := h.len_eq; omega⟩, (elderStepPairs_eq_of_lt G h hlt p).mp hi⟩
      · exact ⟨⟨i.1, by have := h.len_eq; omega⟩,
          (elderStepPairs_ge_eq_of_not_both_empty G h (Or.inl hSu) (by omega)
            (by have := h.len_eq; omega) p).mp hi⟩
  · intro p hp2
    have hkk1 : p ∈ dgm0AllVertexPairs G ord₁ ↔
        p ∈ elderStepPairs G ord₁ ⟨k, by have := h.hk; omega⟩ ∨
        p ∈ elderStepPairs G ord₁ ⟨k + 1, h.hk⟩ := by
      rw [mem_dgm0AllVertexPairs_iff]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff G ord₁ i p).mp hi
        have hsnd : p.2 = ord₁[i] := congrArg Prod.snd hpeq
        rcases hp2 with hpu | hpv
        · let ik : Fin ord₁.length := ⟨k, by have := h.hk; omega⟩
          have hget : ord₁[i] = ord₁[ik] := hsnd.symm.trans (hpu.trans h.u_eq)
          have heq : i = ik := (List.nodup_iff_injective_getElem.mp h.nodup₁) hget
          rw [heq] at hi; exact Or.inl hi
        · let ik1 : Fin ord₁.length := ⟨k + 1, h.hk⟩
          have hget : ord₁[i] = ord₁[ik1] := hsnd.symm.trans (hpv.trans h.v_eq)
          have heq : i = ik1 := (List.nodup_iff_injective_getElem.mp h.nodup₁) hget
          rw [heq] at hi; exact Or.inr hi
      · rintro (h1 | h2)
        · exact ⟨⟨k, by have := h.hk; omega⟩, h1⟩
        · exact ⟨⟨k + 1, h.hk⟩, h2⟩
    rw [hkk1]
    exact case_E2_one_side G h hcu hcu_min hcv hcv_min hconn p
  · intro p hp2
    let e := prefixIsoLe G h le_rfl
    let φ := SimpleGraph.ConnectedComponent.map e.toHom
    let ψ := SimpleGraph.ConnectedComponent.map e.symm.toHom
    have hφψ : ∀ c', φ (ψ c') = c' := map_prefixIsoLe_apply_symm G h le_rfl
    have hψφ : ∀ c, ψ (φ c) = c := map_prefixIsoLe_symm_apply G h le_rfl
    have hadj_u2 : ∀ c, φ c ∈ adjV G h.symm ↔
        c ∈ adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ := by
      intro c
      rw [mem_adjV_iff, mem_adjPrevComps_iff, h.symm_v, h.u_eq]
      constructor
      · rintro ⟨x, hx, hadj⟩
        exact ⟨e.symm x, by rw [← hψφ c, ← hx]; rfl,
          by rw [prefixIsoLe_symm_apply_val]; exact hadj⟩
      · rintro ⟨x, hx, hadj⟩
        exact ⟨e x, by rw [← hx]; rfl,
          by rw [prefixIsoLe_apply_val]; exact hadj⟩
    have hconn₂ : (adjPrevComps G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩ ∩
        adjV G h.symm).Nonempty ∨ G.Adj h.symm.u h.symm.v := by
      rcases hconn with ⟨c₀, hc₀u, hc₀v⟩ | hadj
      · exact Or.inl ⟨φ c₀, (adjPrevComps_ord2_k_iff G h c₀).mpr hc₀v, (hadj_u2 c₀).mpr hc₀u⟩
      · exact Or.inr (by rw [h.symm_u, h.symm_v]; exact hadj.symm)
    have hkk2 : p ∈ dgm0AllVertexPairs G ord₂ ↔
        p ∈ elderStepPairs G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩ ∨
        p ∈ elderStepPairs G ord₂ ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ := by
      rw [mem_dgm0AllVertexPairs_iff]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff G ord₂ i p).mp hi
        have hsnd : p.2 = ord₂[i] := congrArg Prod.snd hpeq
        rcases hp2 with hpu | hpv
        · let ik1 : Fin ord₂.length := ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩
          have hget : ord₂[i] = ord₂[ik1] :=
            hsnd.symm.trans (hpu.trans (h.u_eq.trans h.swap_k1.symm))
          have heq : i = ik1 := (List.nodup_iff_injective_getElem.mp h.nodup₂) hget
          rw [heq] at hi; exact Or.inr hi
        · let ik : Fin ord₂.length := ⟨k, by have := h.len_eq; have := h.hk; omega⟩
          have hget : ord₂[i] = ord₂[ik] :=
            hsnd.symm.trans (hpv.trans (h.v_eq.trans h.swap_k.symm))
          have heq : i = ik := (List.nodup_iff_injective_getElem.mp h.nodup₂) hget
          rw [heq] at hi; exact Or.inl hi
      · rintro (h1 | h2)
        · exact ⟨⟨k, by have := h.len_eq; have := h.hk; omega⟩, h1⟩
        · exact ⟨⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩, h2⟩
    rw [hkk2]
    have hside2 := case_E2_one_side G h.symm
      (c_u := φ c_v) (c_v := φ c_u)
      ((adjPrevComps_ord2_k_iff G h c_v).mpr hcv)
      (fun c' hc' => by
        have hc'1 : φ (ψ c') ∈ adjPrevComps G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩ :=
          by rw [hφψ c']; exact hc'
        rw [← hφψ c', compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]
        exact hcv_min (ψ c') ((adjPrevComps_ord2_k_iff G h (ψ c')).mp hc'1))
      ((hadj_u2 c_u).mpr hcu)
      (fun c' hc' => by
        have hc'1 : φ (ψ c') ∈ adjV G h.symm := by rw [hφψ c']; exact hc'
        rw [← hφψ c', compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]
        exact hcu_min (ψ c') ((hadj_u2 (ψ c')).mp hc'1))
      hconn₂ p
    rw [hside2, h.symm_u, h.symm_v]
    constructor
    · rintro ⟨c', hc'uv, hlt, hbody⟩
      let c := ψ c'
      have hce : φ c = c' := hφψ c'
      rw [← hce] at hc'uv hlt hbody
      rw [compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe] at hlt
      refine ⟨c, ?_, hlt.symm, ?_⟩
      · rcases hc'uv with hv' | hu'
        · exact Or.inr ((adjPrevComps_ord2_k_iff G h c).mp hv')
        · exact Or.inl ((hadj_u2 c).mp hu')
      · rcases hbody with ⟨hv', hne, rfl⟩ | ⟨hcase, rfl⟩
        · exact Or.inl ⟨(adjPrevComps_ord2_k_iff G h c).mp hv',
            fun hEq => hne (congrArg φ hEq), by rw [compBirthVert_prefixIsoLe]⟩
        · refine Or.inr ⟨?_, by rw [compBirthVert_prefixIsoLe]⟩
          rcases hcase with hnv | hEq
          · exact Or.inl (fun hv' => hnv ((adjPrevComps_ord2_k_iff G h c).mpr hv'))
          · exact Or.inr (map_prefixIsoLe_injective G h le_rfl hEq)
    · rintro ⟨c, hcuv, hlt, hbody⟩
      refine ⟨φ c, ?_, ?_, ?_⟩
      · rcases hcuv with hu' | hv'
        · exact Or.inr ((hadj_u2 c).mpr hu')
        · exact Or.inl ((adjPrevComps_ord2_k_iff G h c).mpr hv')
      · rw [compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]
        exact hlt.symm
      · rcases hbody with ⟨hv', hne, rfl⟩ | ⟨hcase, rfl⟩
        · exact Or.inl ⟨(adjPrevComps_ord2_k_iff G h c).mpr hv',
            fun hEq => hne (map_prefixIsoLe_injective G h le_rfl hEq),
            by rw [compBirthVert_prefixIsoLe]⟩
        · refine Or.inr ⟨?_, by rw [compBirthVert_prefixIsoLe]⟩
          rcases hcase with hnv | rfl
          · exact Or.inl (fun hv' => hnv ((adjPrevComps_ord2_k_iff G h c).mp hv'))
          · exact Or.inr rfl

end

end Papers.arxiv_2505_04048
