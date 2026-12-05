module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans U. Simon, "RTD-Conjecture and Concept
   Classes Induced by Graphs", arXiv:2502.09453, https://arxiv.org/abs/2502.09453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09453.ConnectedMaxOpen
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# The RTD-vs-VCD Theorem for Connected-Set Concept Classes

Formalizes the sharp repair of Theorem `th:con-rtd-vcd` in Section 3.2 of `arXiv:2502.09453`:
- Sharp repair for all connected graphs: for every finite connected graph $G$,
  $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G)) \le
  \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G))$ (together with the connected chain
  $\ell(G) \le \mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G)) \le
  \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) \le \ell(G) + 1$),
- Sharp general bound for arbitrary finite graphs $G$:
  $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G)) \le \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) + 1$
  (attained with equality on $K_{3,3} \sqcup K_{3,3}$, formalized in `ConnectedExamples.lean`).
-/

public section

namespace Papers.arxiv_2502_09453

section ConnectedRTDProof

/-- Sharp repair of Theorem `th:con-rtd-vcd` (`main.tex:1093-1095`) for all finite connected
graphs: for every finite connected graph `G`,
$\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G)) \le \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G))$.
(The literal statement for disconnected graphs is refuted on $K_{3,3} \sqcup K_{3,3}$ in
`ConnectedExamples.lean`.) -/
theorem rtd_conConcepts_le_vcDim_conConcepts_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) :
    rtd (conConcepts G) ≤ (conConcepts G).vcDim := by
  classical
  suffices hind : ∀ (n : ℕ) {W : Type _} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      Fintype.card W = n → H.Connected →
      rtd (conConcepts H) ≤ (conConcepts H).vcDim from
    hind (Fintype.card V) G rfl hG
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H hcard hH
    let ell := maxLeafConnected H
    have hlow := maxLeafConnected_le_vcDim_conConcepts hH
    have hhigh := vcDim_conConcepts_le_maxLeafConnected_add_one hH
    by_cases hvcd_top : (conConcepts H).vcDim = ell + 1
    · rw [hvcd_top]
      dsimp only [ell]
      rw [← maxLeafParam_eq_maxLeafConnected_of_connected hH]
      exact rtd_conConcepts_le_maxLeafParam_add_one H
    · have hvcd : (conConcepts H).vcDim = ell := by omega
      rw [hvcd]
      -- Case 1a: `H` is a tree.
      by_cases hacyc : H.IsAcyclic
      · have htree : H.IsTree := ⟨hH, hacyc⟩
        dsimp only [ell]
        rw [rtd_conConcepts_of_isTree htree, maxLeafConnected_of_isTree htree]
      -- Case 1b: `H` has a cycle, hence `3 ≤ ell` (since `vcDim = ell ≥ 3`).
      · have hell3 : 3 ≤ ell := by
          have := three_le_vcDim_of_not_isAcyclic_of_connected hH hacyc
          omega
        -- Case 2: `H` has a degree-1 vertex `v`.
        by_cases hdeg1 : ∃ v : W, (openNeighborhood H v).card = 1
        · obtain ⟨v, hvdeg⟩ := hdeg1
          obtain ⟨w, hNv⟩ := Finset.card_eq_one.1 hvdeg
          have hvw : H.Adj v w := mem_openNeighborhood.1 (hNv.symm ▸ Finset.mem_singleton_self w)
          have hvw_ne : v ≠ w := hvw.ne
          let W' := {x : W // x ≠ v}
          let _ : Fintype W' := Fintype.ofFinite _
          let H' : SimpleGraph W' := H.induce {x : W | x ≠ v}
          let emb : W' ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
          have hH'_conn : H'.Connected := by
            let _ : Nonempty W' := ⟨⟨w, hvw_ne.symm⟩⟩
            refine ⟨fun a b ↦ ?_⟩
            rcases a with ⟨a, ha⟩
            rcases b with ⟨b, hb⟩
            obtain ⟨p⟩ := hH a b
            let q := p.toPath
            have hv_not : v ∉ q.1.support := by
              intro hvq
              let q₁ := q.1.takeUntil v hvq
              let q₂ := q.1.dropUntil v hvq
              have hq₁_ne : ¬ q₁.Nil := fun hn ↦ ha.symm (SimpleGraph.Walk.Nil.eq hn).symm
              have hq₂_ne : ¬ q₂.Nil := fun hn ↦ hb.symm (SimpleGraph.Walk.Nil.eq hn)
              cases hr1 : q₁.reverse with
              | nil =>
                exfalso
                have : q₁.length = 0 := by
                  have := SimpleGraph.Walk.length_reverse q₁
                  rw [hr1] at this; simpa using this.symm
                exact hq₁_ne (SimpleGraph.Walk.length_eq_zero_iff.1 this)
              | @cons _ x₁ _ hvx₁ _ =>
                cases hq2 : q₂ with
                | nil => exact (hq₂_ne (hq2 ▸ SimpleGraph.Walk.Nil.nil)).elim
                | @cons _ x₂ _ hvx₂ _ =>
                  have hx₁w : x₁ = w :=
                    Finset.mem_singleton.1 (hNv ▸ mem_openNeighborhood.2 hvx₁)
                  have hx₂w : x₂ = w :=
                    Finset.mem_singleton.1 (hNv ▸ mem_openNeighborhood.2 hvx₂)
                  have hx₁_in_q1 : x₁ ∈ q₁.support := by
                    have hm : x₁ ∈ q₁.reverse.support := by
                      rw [hr1]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
                    simpa [SimpleGraph.Walk.support_reverse] using hm
                  have hx₂_in_q2 : x₂ ∈ q₂.support.tail := by
                    rw [hq2]; exact SimpleGraph.Walk.start_mem_support _
                  have hcat := SimpleGraph.Walk.take_spec q.1 hvq
                  have hnodup := q.2.support_nodup
                  rw [← hcat, SimpleGraph.Walk.support_append, List.nodup_append] at hnodup
                  exact hnodup.2.2 x₁ hx₁_in_q1 x₂ hx₂_in_q2 (hx₁w.trans hx₂w.symm)
            have hlift : ∀ {x y : W} (r : H.Walk x y), (∀ z ∈ r.support, z ≠ v) →
                ∃ (hx : x ≠ v) (hy : y ≠ v), H'.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
              intro x y r
              induction r with
              | @nil x =>
                intro hne
                have hx := hne x (SimpleGraph.Walk.start_mem_support _)
                exact ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
              | @cons x y z hxy _ ih =>
                intro hne
                have hx := hne x (SimpleGraph.Walk.start_mem_support _)
                obtain ⟨hy, hz, hreach⟩ := ih fun t ht ↦ hne t (List.mem_cons_of_mem _ ht)
                exact ⟨hx, hz, (SimpleGraph.Adj.reachable
                  (show H'.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)).trans hreach⟩
            obtain ⟨_, _, hr⟩ := hlift q.1 (fun z hz hzv ↦ hv_not (hzv ▸ hz))
            exact hr
          have hcard' : Fintype.card W' < n := by
            have h1 : Fintype.card W' = Fintype.card W - 1 := by
              have hEq : Fintype.card W' = (Finset.univ.erase v).card := by
                rw [← Finset.card_univ]
                refine Finset.card_bij (fun x _ ↦ x.1)
                  (fun x _ ↦ Finset.mem_erase.2 ⟨x.2, Finset.mem_univ _⟩)
                  (fun _ _ _ _ h ↦ Subtype.ext h)
                  (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.1 hy).1⟩, Finset.mem_univ _, rfl⟩)
              rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
            have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.2 ⟨v⟩
            omega
          have hmap_sub : (conConcepts H').image (Finset.map emb) ⊆ conConcepts H := by
            intro C hC
            rcases Finset.mem_image.1 hC with ⟨Y, hY, rfl⟩
            rw [mem_conConcepts]
            intro a b
            rcases Finset.mem_map.1 (Finset.mem_coe.1 a.2) with ⟨a', ha', haEq⟩
            rcases Finset.mem_map.1 (Finset.mem_coe.1 b.2) with ⟨b', hb', hbEq⟩
            obtain ⟨p⟩ := (mem_conConcepts.1 hY) ⟨a', ha'⟩ ⟨b', hb'⟩
            have hlift : ∀ {x y : (Y : Set W')}, (H'.induce (Y : Set W')).Walk x y →
                (H.induce ((Y.map emb : Finset W) : Set W)).Walk
                  ⟨x.1.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨x.1, Finset.mem_coe.1 x.2, rfl⟩)⟩
                  ⟨y.1.1,
                    Finset.mem_coe.2 (Finset.mem_map.2 ⟨y.1, Finset.mem_coe.1 y.2, rfl⟩)⟩ := by
              intro x y q
              induction q with
              | nil => exact SimpleGraph.Walk.nil
              | @cons x y z hxy _ ih =>
                exact SimpleGraph.Walk.cons
                  (show (H.induce ((Y.map emb : Finset W) : Set W)).Adj
                    ⟨x.1.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨x.1, Finset.mem_coe.1 x.2, rfl⟩)⟩
                    ⟨y.1.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨y.1, Finset.mem_coe.1 y.2, rfl⟩)⟩
                    from hxy) ih
            have haSub : a = ⟨a'.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨a', ha', rfl⟩)⟩ :=
              Subtype.ext haEq.symm
            have hbSub : b = ⟨b'.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨b', hb', rfl⟩)⟩ :=
              Subtype.ext hbEq.symm
            rw [haSub, hbSub]
            exact ⟨hlift p⟩
          have hvcd' : (conConcepts H').vcDim ≤ ell := by
            rw [← hvcd, ← vcDim_image_map emb (conConcepts H')]
            exact Finset.vcDim_mono hmap_sub
          have hrtd' : rtd (conConcepts H') ≤ ell :=
            (ih (Fintype.card W') hcard' H' rfl hH'_conn).trans hvcd'
          -- Extract a PB-teacher `(T', r')` for `conConcepts H'` with size `≤ ell`.
          obtain ⟨r', hr', htd'⟩ := exists_isPreferenceRel_tdPref_eq_pbtd (conConcepts H')
          rw [← rtd_eq_pbtd] at htd'
          have hD' : ∀ c ∈ conConcepts H',
              ∃ D : Finset W', IsPrefTeachingSet (conConcepts H') r' c D ∧ D.card ≤ ell := by
            intro c hc
            obtain ⟨D, hD, hDcard⟩ :=
              exists_isPrefTeachingSet_card_eq_tdPrefConcept (conConcepts H') r' c
            have hle : tdPrefConcept (conConcepts H') r' c ≤ rtd (conConcepts H') :=
              htd' ▸ le_tdPref hc
            exact ⟨D, hD, hDcard.le.trans (hle.trans hrtd')⟩
          let T' : Finset W' → Finset W' := fun c ↦
            if h : c ∈ conConcepts H' then (hD' c h).choose else ∅
          have hpb' : IsPBTeacher (conConcepts H') T' r' :=
            ⟨hr', fun c hc ↦ by simp only [T', hc, ↓reduceDIte]; exact (hD' c hc).choose_spec.1⟩
          have hT'le : ∀ c ∈ conConcepts H', (T' c).card ≤ ell := fun c hc ↦ by
            simp only [T', hc, ↓reduceDIte]; exact (hD' c hc).choose_spec.2
          let pull : Finset W → Finset W' := fun X ↦ Finset.univ.filter fun u ↦ u.1 ∈ X
          have hpull_map : ∀ {X : Finset W}, v ∉ X → (pull X).map emb = X := by
            intro X hvX
            ext x
            rw [Finset.mem_map]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact (Finset.mem_filter.1 hu).2
            · intro hxX
              have hxv : x ≠ v := fun h ↦ hvX (h ▸ hxX)
              exact ⟨⟨x, hxv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxX⟩, rfl⟩
          have hpull_con : ∀ {X : Finset W}, X ∈ conConcepts H → v ∉ X →
              pull X ∈ conConcepts H' := by
            intro X hX hvX
            rw [mem_conConcepts]
            intro a b
            have haX : a.1.1 ∈ X := (Finset.mem_filter.1 (Finset.mem_coe.1 a.2)).2
            have hbX : b.1.1 ∈ X := (Finset.mem_filter.1 (Finset.mem_coe.1 b.2)).2
            obtain ⟨p⟩ := (mem_conConcepts.1 hX) ⟨a.1.1, haX⟩ ⟨b.1.1, hbX⟩
            have hlift : ∀ {x y : (X : Set W)}, (H.induce (X : Set W)).Walk x y →
                (H'.induce (pull X : Set W')).Walk
                  ⟨⟨x.1, fun h ↦ hvX (h ▸ x.2)⟩, Finset.mem_coe.2
                    (Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩)⟩
                  ⟨⟨y.1, fun h ↦ hvX (h ▸ y.2)⟩, Finset.mem_coe.2
                    (Finset.mem_filter.2 ⟨Finset.mem_univ _, y.2⟩)⟩ := by
              intro x y q
              induction q with
              | nil => exact SimpleGraph.Walk.nil
              | @cons x y z hxy _ ih =>
                exact SimpleGraph.Walk.cons
                  (show (H'.induce (pull X : Set W')).Adj
                    ⟨⟨x.1, _⟩, _⟩ ⟨⟨y.1, _⟩, _⟩ from hxy) ih
            exact ⟨hlift p⟩
          have hv_supset : ∀ {X : Finset W}, X ∈ conConcepts H → v ∈ X → X ≠ {v} →
              w ∈ X ∧ (setOpenNeighborhood H X).card ≤ ell - 1 := by
            intro X hX hvX hXne
            obtain ⟨x₀, hx₀X, hx₀v⟩ : ∃ x₀ ∈ X, x₀ ≠ v := by
              by_contra hall; push Not at hall
              apply hXne
              ext y
              simp only [Finset.mem_singleton]
              exact ⟨fun hy ↦ hall y hy, fun hy ↦ hy ▸ hvX⟩
            obtain ⟨p⟩ := (mem_conConcepts.1 hX) ⟨v, hvX⟩ ⟨x₀, hx₀X⟩
            have hwX : w ∈ X := by
              cases p with
              | nil => exact (hx₀v rfl).elim
              | @cons _ b _ hvb _ =>
                have hbw : b.1 = w := Finset.mem_singleton.1 (hNv ▸ mem_openNeighborhood.2 hvb)
                exact hbw ▸ Finset.mem_coe.1 b.2
            have her_con : X.erase v ∈ conConcepts H := by
              rw [mem_conConcepts]
              intro a b
              have haX : a.1 ∈ X := Finset.mem_of_mem_erase (Finset.mem_coe.1 a.2)
              have hbX : b.1 ∈ X := Finset.mem_of_mem_erase (Finset.mem_coe.1 b.2)
              let av : (X : Set W) := ⟨a.1, haX⟩
              let bv : (X : Set W) := ⟨b.1, hbX⟩
              let vv : (X : Set W) := ⟨v, hvX⟩
              have hva : vv ≠ av := fun h ↦
                (Finset.ne_of_mem_erase (Finset.mem_coe.1 a.2)) (congrArg Subtype.val h).symm
              have hvb' : vv ≠ bv := fun h ↦
                (Finset.ne_of_mem_erase (Finset.mem_coe.1 b.2)) (congrArg Subtype.val h).symm
              obtain ⟨q⟩ := (mem_conConcepts.1 hX) av bv
              let qp := q.toPath
              have hnot_deg1 : ∀ {u₁ u₂ : (X : Set W)} (qp : (H.induce (X : Set W)).Path u₁ u₂),
                  u₁ ≠ ⟨v, hvX⟩ → u₂ ≠ ⟨v, hvX⟩ → (⟨v, hvX⟩ : (X : Set W)) ∉ qp.1.support := by
                intro u₁ u₂ qp hu₁ hu₂ hvq
                let q₁ := qp.1.takeUntil ⟨v, hvX⟩ hvq
                let q₂ := qp.1.dropUntil ⟨v, hvX⟩ hvq
                have hq₁_ne : ¬ q₁.Nil := fun hn ↦ hu₁ (SimpleGraph.Walk.Nil.eq hn)
                have hq₂_ne : ¬ q₂.Nil := fun hn ↦ hu₂ (SimpleGraph.Walk.Nil.eq hn).symm
                cases hr1 : q₁.reverse with
                | nil =>
                  exfalso
                  have : q₁.length = 0 := by
                    have := SimpleGraph.Walk.length_reverse q₁
                    rw [hr1] at this; simpa using this.symm
                  exact hq₁_ne (SimpleGraph.Walk.length_eq_zero_iff.1 this)
                | @cons _ x₁ _ hvx₁ _ =>
                  cases hq2 : q₂ with
                  | nil => exact (hq₂_ne (hq2 ▸ SimpleGraph.Walk.Nil.nil)).elim
                  | @cons _ x₂ _ hvx₂ _ =>
                    have hx₁w : x₁.1 = w :=
                      Finset.mem_singleton.1 (hNv ▸ mem_openNeighborhood.2 hvx₁)
                    have hx₂w : x₂.1 = w :=
                      Finset.mem_singleton.1 (hNv ▸ mem_openNeighborhood.2 hvx₂)
                    have hx₁_q1 : x₁ ∈ q₁.support := by
                      have hm : x₁ ∈ q₁.reverse.support := by
                        rw [hr1]
                        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
                      simpa [SimpleGraph.Walk.support_reverse] using hm
                    have hx₂_q2 : x₂ ∈ q₂.support.tail := by
                      rw [hq2]; exact SimpleGraph.Walk.start_mem_support _
                    have hcat := SimpleGraph.Walk.take_spec qp.1 hvq
                    have hnodup := qp.2.support_nodup
                    rw [← hcat, SimpleGraph.Walk.support_append, List.nodup_append] at hnodup
                    exact hnodup.2.2 x₁ hx₁_q1 x₂ hx₂_q2 (Subtype.ext (hx₁w.trans hx₂w.symm))
              have hv_not : (⟨v, hvX⟩ : (X : Set W)) ∉ qp.1.support :=
                hnot_deg1 qp hva.symm hvb'.symm
              have hlift : ∀ {x y : (X : Set W)} (r : (H.induce (X : Set W)).Walk x y),
                  (∀ z ∈ r.support, z.1 ≠ v) →
                  ∃ (hx : x.1 ∈ ((X.erase v : Finset W) : Set W))
                    (hy : y.1 ∈ ((X.erase v : Finset W) : Set W)),
                    (H.induce ((X.erase v : Finset W) : Set W)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
                intro x y r
                induction r with
                | @nil x =>
                  intro hne
                  have hx : x.1 ∈ ((X.erase v : Finset W) : Set W) :=
                    Finset.mem_coe.2 (Finset.mem_erase.2
                      ⟨hne x (SimpleGraph.Walk.start_mem_support _), Finset.mem_coe.1 x.2⟩)
                  exact ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
                | @cons x y z hxy _ ih =>
                  intro hne
                  have hx : x.1 ∈ ((X.erase v : Finset W) : Set W) :=
                    Finset.mem_coe.2 (Finset.mem_erase.2
                      ⟨hne x (SimpleGraph.Walk.start_mem_support _), Finset.mem_coe.1 x.2⟩)
                  obtain ⟨hy, hz, hreach⟩ := ih fun t ht ↦ hne t (List.mem_cons_of_mem _ ht)
                  exact ⟨hx, hz, (SimpleGraph.Adj.reachable
                    (show (H.induce ((X.erase v : Finset W) : Set W)).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from
                      hxy)).trans hreach⟩
              obtain ⟨_, _, hreach⟩ :=
                hlift qp.1 (fun z hz hzv ↦ hv_not ((Subtype.ext hzv : z = ⟨v, hvX⟩) ▸ hz))
              exact hreach
            have hopen_er : setOpenNeighborhood H (X.erase v) =
                insert v (setOpenNeighborhood H X) := by
              ext z
              rw [mem_setOpenNeighborhood, Finset.mem_insert, mem_setOpenNeighborhood]
              constructor
              · rintro ⟨hzEr, x, hxEr, hxz⟩
                by_cases hzv : z = v
                · exact Or.inl hzv
                · refine Or.inr ⟨fun hzX ↦ hzEr (Finset.mem_erase.2 ⟨hzv, hzX⟩),
                    x, Finset.mem_of_mem_erase hxEr, hxz⟩
              · rintro (hzv | ⟨hzX, x, hxX, hxz⟩)
                · rw [hzv]
                  exact ⟨Finset.notMem_erase v X, w, Finset.mem_erase.2 ⟨hvw_ne.symm, hwX⟩,
                    hvw.symm⟩
                · have hxv : x ≠ v := fun h ↦ by
                    have hzw : z = w := Finset.mem_singleton.1
                      (hNv ▸ mem_openNeighborhood.2 (h ▸ hxz))
                    exact hzX (hzw ▸ hwX)
                  exact ⟨fun h ↦ hzX (Finset.mem_of_mem_erase h), x,
                    Finset.mem_erase.2 ⟨hxv, hxX⟩, hxz⟩
            have hv_not_open : v ∉ setOpenNeighborhood H X := fun h ↦
              (mem_setOpenNeighborhood.1 h).1 hvX
            have hle := card_setOpenNeighborhood_le_maxLeafConnected hH her_con
            rw [hopen_er, Finset.card_insert_of_notMem hv_not_open] at hle
            exact ⟨hwX, by omega⟩
          let r : Finset W → Finset W → Prop := fun a b ↦
            (v ∈ a ∧ v ∉ b) ∨
            (v ∉ a ∧ v ∉ b ∧ r' (pull a) (pull b)) ∨
            (v ∈ a ∧ v ∈ b ∧ a ⊂ b)
          have hr : IsPreferenceRel (conConcepts H) r := by
            refine ⟨fun c hc hrc ↦ ?_, fun a ha b hb c hc hab hbc ↦ ?_⟩
            · rcases hrc with ⟨h1, h2⟩ | ⟨h1, _, h3⟩ | ⟨_, _, h3⟩
              · exact h2 h1
              · exact hpb'.1.1 (pull c) (hpull_con hc h1) h3
              · exact h3.ne rfl
            · rcases hab with ⟨ha1, hb2⟩ | ⟨ha2, hb2, hab'⟩ | ⟨ha1, hb1, hab'⟩
              · rcases hbc with ⟨hb1, _⟩ | ⟨_, hc2, _⟩ | ⟨hb1, _, _⟩
                · exact (hb2 hb1).elim
                · exact Or.inl ⟨ha1, hc2⟩
                · exact (hb2 hb1).elim
              · rcases hbc with ⟨hb1, _⟩ | ⟨_, hc2, hbc'⟩ | ⟨hb1, _, _⟩
                · exact (hb2 hb1).elim
                · exact Or.inr (Or.inl ⟨ha2, hc2, hpb'.1.2 (pull a) (hpull_con ha ha2)
                    (pull b) (hpull_con hb hb2) (pull c) (hpull_con hc hc2) hab' hbc'⟩)
                · exact (hb2 hb1).elim
              · rcases hbc with ⟨_, hc2⟩ | ⟨hb2, _, _⟩ | ⟨_, hc1, hbc'⟩
                · exact Or.inl ⟨ha1, hc2⟩
                · exact (hb2 hb1).elim
                · exact Or.inr (Or.inr ⟨ha1, hc1, hab'.trans hbc'⟩)
          let T : Finset W → Finset W := fun X ↦
            if v ∉ X then (T' (pull X)).map emb
            else if X = {v} then {v, w}
            else insert v (setOpenNeighborhood H X)
          have hpb : IsPBTeacher (conConcepts H) T r := by
            refine ⟨hr, fun X hX C hC hne hnr ↦ ?_⟩
            by_cases hvX : v ∉ X
            · have hTX : T X = (T' (pull X)).map emb := by simp [T, hvX]
              rw [hTX]
              have hvC : v ∉ C := fun hvC ↦ hnr (Or.inl ⟨hvC, hvX⟩)
              have hpne : pull C ≠ pull X := fun hEq ↦
                hne ((hpull_map hvC).symm.trans ((congrArg (Finset.map emb) hEq).trans
                  (hpull_map hvX)))
              have hpnr : ¬ r' (pull C) (pull X) := fun h ↦ hnr (Or.inr (Or.inl ⟨hvC, hvX, h⟩))
              obtain ⟨y, hyT', hySep⟩ := hpb'.2 (pull X) (hpull_con hX hvX)
                (pull C) (hpull_con hC hvC) hpne hpnr
              refine ⟨y.1, Finset.mem_map.2 ⟨y, hyT', rfl⟩, ?_⟩
              simpa [pull] using hySep
            · push Not at hvX
              by_cases hXsing : X = {v}
              · have hTX : T X = {v, w} := by simp [T, hXsing]
                rw [hTX]
                by_cases hvC : v ∈ C
                · have hwC : w ∈ C := (hv_supset hC hvC (fun h ↦ hne (h.trans hXsing.symm))).1
                  refine ⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self w), ?_⟩
                  have hwX : w ∉ X := by rw [hXsing]; simp [hvw_ne.symm]
                  simp [hwX, hwC]
                · exact ⟨v, Finset.mem_insert_self v {w}, by simp [hvX, hvC]⟩
              · have hTX : T X = insert v (setOpenNeighborhood H X) := by
                  simp [T, hvX, hXsing]
                rw [hTX]
                by_contra hno
                push Not at hno
                have hvC : v ∈ C := (hno v (Finset.mem_insert_self v _)).to_iff.mp hvX
                have hdisj : Disjoint C (setOpenNeighborhood H X) := by
                  rw [Finset.disjoint_left]
                  intro z hzC hzN
                  have hzX : z ∈ X := (hno z (Finset.mem_insert_of_mem hzN)).to_iff.mpr hzC
                  exact (mem_setOpenNeighborhood.1 hzN).1 hzX
                have hsub : C ⊆ X :=
                  subset_of_isConnectedSet_of_disjoint_setOpenNeighborhood (mem_conConcepts.1 hC)
                    hvX hvC hdisj
                exact hnr (Or.inr (Or.inr ⟨hvC, hvX, Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩⟩))
          refine rtd_le_of_isPBTeacher hpb fun X hX ↦ ?_
          by_cases hvX : v ∉ X
          · have hTX : T X = (T' (pull X)).map emb := by simp [T, hvX]
            rw [hTX, Finset.card_map]
            exact hT'le (pull X) (hpull_con hX hvX)
          · push Not at hvX
            by_cases hXsing : X = {v}
            · have hTX : T X = {v, w} := by simp [T, hXsing]
              rw [hTX]
              exact Finset.card_le_two.trans (by omega)
            · have hTX : T X = insert v (setOpenNeighborhood H X) := by
                simp [T, hvX, hXsing]
              rw [hTX]
              have hle := (hv_supset hX hvX hXsing).2
              exact (Finset.card_insert_le _ _).trans (by omega)
        -- Case 3: `3 ≤ ell` and `∀ v, 2 ≤ (openNeighborhood H v).card`.
        · have hmin_deg : ∀ v : W, 2 ≤ (openNeighborhood H v).card := by
            intro v
            push Not at hdeg1
            have hne1 := hdeg1 v
            have hpos : 1 ≤ (openNeighborhood H v).card := by
              have h2 : 2 ≤ Fintype.card W := by
                obtain ⟨T₀, _, hT₀, hL⟩ := exists_spanningTree_numTreeLeaves_eq hH
                rw [numTreeLeaves_eq_card] at hL
                have := Finset.card_le_univ (treeLeaves T₀)
                omega
              obtain ⟨z, hzv⟩ : ∃ z : W, z ≠ v := by
                by_contra hall; push Not at hall
                have hsub : (Finset.univ : Finset W) ⊆ {v} := fun z _ ↦
                  Finset.mem_singleton.2 (hall z)
                have hle := (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton v))
                rw [Finset.card_univ] at hle
                omega
              obtain ⟨p⟩ := hH v z
              cases p with
              | nil => exact (hzv rfl).elim
              | @cons _ u _ hvu _ => exact Finset.card_pos.2 ⟨u, mem_openNeighborhood.2 hvu⟩
            omega
          obtain ⟨D₀, hD₀card, hD₀hit⟩ := exists_hittingSet_maxOpen hH hell3 hmin_deg hvcd
          let Tier3 : Finset W → Prop := fun X ↦
            ∃ X₀ ∈ conConcepts H, X₀.Nonempty ∧ (setOpenNeighborhood H X₀).card = ell ∧ X₀ ⊆ X
          let tier : Finset W → ℕ := fun X ↦ if Tier3 X then 2 else if X = ∅ then 1 else 0
          let r : Finset W → Finset W → Prop := fun a b ↦
            tier a < tier b ∨ (tier a = tier b ∧ a ⊂ b)
          have hr : IsPreferenceRel (conConcepts H) r := by
            refine ⟨fun c _ hrc ↦ ?_, fun a _ b _ c _ hab hbc ↦ ?_⟩
            · rcases hrc with hlt | ⟨_, hss⟩
              · omega
              · exact hss.ne rfl
            · rcases hab with h1 | ⟨he1, hs1⟩ <;> rcases hbc with h2 | ⟨he2, hs2⟩
              · exact Or.inl (lt_trans h1 h2)
              · exact Or.inl (he2 ▸ h1)
              · exact Or.inl (he1.symm ▸ h2)
              · exact Or.inr ⟨he1.trans he2, hs1.trans hs2⟩
          let T : Finset W → Finset W := fun X ↦
            if hne : X.Nonempty then
              if (setOpenNeighborhood H X).card = ell then setOpenNeighborhood H X
              else insert hne.choose (setOpenNeighborhood H X)
            else D₀
          have hpb : IsPBTeacher (conConcepts H) T r := by
            refine ⟨hr, fun X hX C hC hne hnr ↦ ?_⟩
            by_contra hno
            push Not at hno
            rcases X.eq_empty_or_nonempty with rfl | hXne
            · have hTX : T ∅ = D₀ := by simp [T]
              rw [hTX] at hno
              have hnotT3_empty : ¬ Tier3 ∅ := fun ⟨X₀, _, hX₀ne, _, hsub⟩ ↦
                Finset.not_nonempty_empty (hX₀ne.mono hsub)
              have htierX : tier ∅ = 1 := by simp [tier, hnotT3_empty]
              have hnotT3_C : ¬ Tier3 C := by
                rintro ⟨X₀, hX₀con, hX₀ne, hX₀card, hX₀C⟩
                obtain ⟨d, hd⟩ := hD₀hit X₀ hX₀con hX₀ne hX₀card
                rcases Finset.mem_inter.1 hd with ⟨hdX₀, hdD₀⟩
                have hdC : d ∈ C := hX₀C hdX₀
                have hEq := hno d hdD₀
                simp [hdC] at hEq
              have htierC : tier C = 0 := by simp [tier, hnotT3_C, hne]
              exact hnr (Or.inl (by omega))
            · by_cases hXell : (setOpenNeighborhood H X).card = ell
              · have hTX : T X = setOpenNeighborhood H X := by simp [T, hXne, hXell]
                rw [hTX] at hno
                have htierX : tier X = 2 := by
                  have hT3X : Tier3 X := ⟨X, hX, hXne, hXell, Finset.Subset.refl X⟩
                  simp [tier, hT3X]
                have hdisj : Disjoint C (setOpenNeighborhood H X) := by
                  rw [Finset.disjoint_left]
                  intro z hzC hzN
                  have hzX : z ∈ X := (hno z hzN).to_iff.mpr hzC
                  exact (mem_setOpenNeighborhood.1 hzN).1 hzX
                rcases C.eq_empty_or_nonempty with rfl | hCne
                · have hnotT3_empty : ¬ Tier3 ∅ := fun ⟨X₀, _, hX₀ne, _, hsub⟩ ↦
                    Finset.not_nonempty_empty (hX₀ne.mono hsub)
                  have htierC : tier ∅ = 1 := by simp [tier, hnotT3_empty]
                  exact hnr (Or.inl (by omega))
                · by_cases hinter : (C ∩ X).Nonempty
                  · obtain ⟨u, hu⟩ := hinter
                    rcases Finset.mem_inter.1 hu with ⟨huC, huX⟩
                    have hsub : C ⊆ X :=
                      subset_of_isConnectedSet_of_disjoint_setOpenNeighborhood
                        (mem_conConcepts.1 hC) huX huC hdisj
                    have htierC_le : tier C ≤ 2 := by
                      dsimp only [tier]; split_ifs <;> omega
                    by_cases hlt : tier C < 2
                    · exact hnr (Or.inl (by omega))
                    · exact hnr (Or.inr ⟨by omega, Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩⟩)
                  · have hdisjX : Disjoint C X :=
                      Finset.disjoint_iff_inter_eq_empty.2
                        (Finset.not_nonempty_iff_eq_empty.1 hinter)
                    have hdisjN : Disjoint C (setClosedNeighborhood H X) := by
                      rw [Finset.disjoint_left]
                      intro z hzC hzN
                      rcases mem_setClosedNeighborhood.1 hzN with hzX | ⟨x, hxX, hxz⟩
                      · exact Finset.disjoint_left.1 hdisjX hzC hzX
                      · by_cases hzX : z ∈ X
                        · exact Finset.disjoint_left.1 hdisjX hzC hzX
                        · exact Finset.disjoint_left.1 hdisj hzC
                            (mem_setOpenNeighborhood.2 ⟨hzX, x, hxX, hxz⟩)
                    have hnotT3_C : ¬ Tier3 C := by
                      rintro ⟨X₀, hX₀con, hX₀ne, hX₀card, hX₀C⟩
                      exact not_disjoint_closedNeighborhood_of_maxOpen hH hell3 hmin_deg hvcd
                        hX hXne hXell hX₀con hX₀ne hX₀card (hdisjN.mono_left hX₀C)
                    have htierC : tier C = 0 := by
                      simp [tier, hnotT3_C, Finset.nonempty_iff_ne_empty.1 hCne]
                    exact hnr (Or.inl (by omega))
              · have hTX : T X = insert hXne.choose (setOpenNeighborhood H X) := by
                  simp [T, hXne, hXell]
                rw [hTX] at hno
                have huX : hXne.choose ∈ X := hXne.choose_spec
                have huC : hXne.choose ∈ C := (hno _ (Finset.mem_insert_self _ _)).to_iff.mp huX
                have hCne : C.Nonempty := ⟨hXne.choose, huC⟩
                have hdisj : Disjoint C (setOpenNeighborhood H X) := by
                  rw [Finset.disjoint_left]
                  intro z hzC hzN
                  have hzX : z ∈ X := (hno z (Finset.mem_insert_of_mem hzN)).to_iff.mpr hzC
                  exact (mem_setOpenNeighborhood.1 hzN).1 hzX
                have hsub : C ⊆ X :=
                  subset_of_isConnectedSet_of_disjoint_setOpenNeighborhood (mem_conConcepts.1 hC)
                    huX huC hdisj
                have hT3_mono : Tier3 C → Tier3 X := fun ⟨X₀, h1, h2, h3, h4⟩ ↦
                  ⟨X₀, h1, h2, h3, h4.trans hsub⟩
                have htier_le : tier C ≤ tier X := by
                  dsimp only [tier]
                  by_cases hC3 : Tier3 C
                  · have hX3 := hT3_mono hC3; simp [hC3, hX3]
                  · simp [hC3, Finset.nonempty_iff_ne_empty.1 hCne,
                      Finset.nonempty_iff_ne_empty.1 hXne]
                by_cases hlt : tier C < tier X
                · exact hnr (Or.inl hlt)
                · exact hnr (Or.inr ⟨by omega, Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩⟩)
          refine rtd_le_of_isPBTeacher hpb fun X hX ↦ ?_
          rcases X.eq_empty_or_nonempty with rfl | hXne
          · simpa [T] using hD₀card
          · by_cases hXell : (setOpenNeighborhood H X).card = ell
            · simp [T, hXne, hXell]
            · simp only [T, hXne, ↓reduceDIte, hXell, ↓reduceIte]
              have hle := card_setOpenNeighborhood_le_maxLeafConnected hH hX
              exact (Finset.card_insert_le _ _).trans (by omega)

/-- Connected inequality chain (`main.tex:1164-1166`): for every finite connected graph `G`,
$\ell(G) \le \mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G)) \le
\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) \le \ell(G) + 1$. -/
theorem conConcepts_chain_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) :
    maxLeafConnected G ≤ rtd (conConcepts G) ∧
    rtd (conConcepts G) ≤ (conConcepts G).vcDim ∧
    (conConcepts G).vcDim ≤ maxLeafConnected G + 1 :=
  ⟨maxLeafConnected_le_rtd_conConcepts hG,
    rtd_conConcepts_le_vcDim_conConcepts_of_connected hG,
    vcDim_conConcepts_le_maxLeafConnected_add_one hG⟩

/-- Sharp general bound for arbitrary (possibly disconnected) finite graphs `G`:
$\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G)) \le \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) + 1$
(attained with equality on $K_{3,3} \sqcup K_{3,3}$, where $\ell = 4, \mathrm{VCD} = 4,
\mathrm{RTD} = 5$). -/
theorem rtd_conConcepts_le_vcDim_conConcepts_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    rtd (conConcepts G) ≤ (conConcepts G).vcDim + 1 :=
  (rtd_conConcepts_le_maxLeafParam_add_one G).trans
    (Nat.add_le_add_right (maxLeafParam_le_vcDim_conConcepts G) 1)

end ConnectedRTDProof

end Papers.arxiv_2502_09453
