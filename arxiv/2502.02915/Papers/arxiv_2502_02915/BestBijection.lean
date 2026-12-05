module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02915.DirectedEulerian

/-!
# The BEST Theorem via Greedy-Walk Bijection

Proof of the BEST theorem of de Bruijn, van Aardenne-Ehrenfest, Smith, and Tutte for finite
connected balanced directed multigraphs: explicit bijection `bestEquiv` between directed Eulerian
circuits starting at a fixed edge and pairs consisting of a rooted in-arborescence and orderings
of remaining outgoing edges, counting formula `best_formula` (`T:best`), root-independence
`inArborescenceCount_eq_of_connected`, and determinantal formula `best_formula_det`.

## Main declarations

* `chosenOfArb`, `chosenOfArb_self`, `chosenOfArb_of_ne`, `chosenOfArb_mem_outEdges`,
  `card_erase_chosenOfArb`: outgoing edge selection from a rooted in-arborescence and base edge.
* `bestEquiv`: explicit equivalence between directed Eulerian circuits starting with `e₀` and
  in-arborescence / permutation-list pairs.
* `best_formula`, `inArborescenceCount_eq_of_connected`, `best_formula_det`: BEST theorem,
  root-independence of in-arborescence count, and determinantal out-Laplacian formula.

## Source correspondence

Source file: `CountingEuerian.tex`:
* Section 2.3: `bestEquiv`, `best_formula`,
  `inArborescenceCount_eq_of_connected`, `best_formula_det`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2502_02915

private theorem list_getElem_congr {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i = j) : l[i]'hi = l[j]'hj := by
  subst hij; rfl

private theorem sigma_ext_eqRec {α : Type*} {β : α → Type*} {a₁ a₂ : α}
    {b₁ : β a₁} {b₂ : β a₂} (ha : a₁ = a₂) (hb : (ha ▸ b₁ : β a₂) = b₂) :
    (⟨a₁, b₁⟩ : Sigma β) = ⟨a₂, b₂⟩ := by
  subst ha; exact congrArg (Sigma.mk a₁) hb

/-! ### The BEST Bijection and Counting Formula -/

section BestBijection

variable {V E : Type*}

/-- Given a `w`-rooted in-arborescence `T` and an initial edge `e₀` leaving `w`, choose `e₀` at `w`
and the unique edge of `T` leaving `v` at every `v ≠ w`. -/
@[expose] noncomputable def chosenOfArb [Fintype V] [DecidableEq V] (D : DirectedMultigraph V E)
    (w : V) (e₀ : E) (T : {T : Finset E // D.IsInArborescence w T}) (v : V) : E :=
  if hv : v = w then e₀ else (D.inArborescenceEquivAcyclicChoice w T).1 ⟨v, hv⟩

theorem chosenOfArb_self [Fintype V] [DecidableEq V] (D : DirectedMultigraph V E) (w : V)
    (e₀ : E) (T : {T : Finset E // D.IsInArborescence w T}) :
    chosenOfArb D w e₀ T w = e₀ := dite_eq_left rfl

theorem chosenOfArb_of_ne [Fintype V] [DecidableEq V] (D : DirectedMultigraph V E) (w : V)
    (e₀ : E) (T : {T : Finset E // D.IsInArborescence w T}) {v : V} (hv : v ≠ w) :
    chosenOfArb D w e₀ T v = (D.inArborescenceEquivAcyclicChoice w T).1 ⟨v, hv⟩ := dite_eq_right hv

theorem chosenOfArb_mem_outEdges [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (w : V) {e₀ : E} (he₀ : D.src e₀ = w)
    (T : {T : Finset E // D.IsInArborescence w T}) (v : V) :
    chosenOfArb D w e₀ T v ∈ D.outEdges v := by
  rw [D.mem_outEdges]
  by_cases hv : v = w
  · subst hv; rw [chosenOfArb_self]; exact he₀
  · rw [chosenOfArb_of_ne D w e₀ T hv, D.inArborescenceEquivAcyclicChoice_apply_src]

theorem card_erase_chosenOfArb [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : DirectedMultigraph V E) (w : V) {e₀ : E} (he₀ : D.src e₀ = w)
    (T : {T : Finset E // D.IsInArborescence w T}) (v : V) :
    ((D.outEdges v).erase (chosenOfArb D w e₀ T v)).card = D.outdeg v - 1 := by
  rw [Finset.card_erase_of_mem (chosenOfArb_mem_outEdges D w he₀ T v), D.outdeg_def]

/-! #### Forward map helpers: last outgoing edge per vertex and arborescence witness -/

private def outList [DecidableEq V] (D : DirectedMultigraph V E) (cs : List E) (v : V) :
    List E :=
  cs.filter (fun e ↦ decide (D.src e = v))

private theorem mem_outList_iff [DecidableEq V] (D : DirectedMultigraph V E) (cs : List E)
    (v : V) (e : E) :
    e ∈ outList D cs v ↔ e ∈ cs ∧ D.src e = v := by simp [outList]

private theorem outList_ne_nil [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E)
    {c : DirEulerianCircuit D} (hout : ∀ v : V, 1 ≤ D.outdeg v) (v : V) :
    outList D c.edges v ≠ [] := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (hout v)
  exact List.ne_nil_of_mem ((mem_outList_iff D c.edges v e).mpr
    ⟨c.mem_all e, (D.mem_outEdges v e).mp he⟩)

private theorem idxOf_le_idxOf_getLast_filter {α : Type*} [DecidableEq α]
    (p : α → Bool) : ∀ {l : List α} (_ : l.Nodup) {a : α} (hne : l.filter p ≠ []),
    a ∈ l.filter p → l.idxOf a ≤ l.idxOf ((l.filter p).getLast hne)
  | [], _, _, hne, _ => by simp at hne
  | b :: rest, hnd, a, hne, ha => by
    have hnd_rest := hnd.of_cons
    by_cases hpb : p b = true
    · have hfilt : (b :: rest).filter p = b :: rest.filter p := by simp [hpb]
      by_cases hrest : rest.filter p = []
      · obtain rfl : a = b := by simpa [hfilt, hrest] using ha
        simp [hfilt, hrest]
      · have hgl_ne : (rest.filter p).getLast hrest ≠ b := fun heq ↦
          (List.nodup_cons.mp hnd).1 (heq ▸ (List.mem_filter.mp (List.getLast_mem hrest)).1)
        rw [show ((b :: rest).filter p).getLast hne = (rest.filter p).getLast hrest by
          simp [hfilt, List.getLast_cons hrest], List.idxOf_cons_ne _ hgl_ne.symm]
        by_cases hab : a = b
        · subst hab; simp
        · rw [List.idxOf_cons_ne _ (Ne.symm hab)]
          exact Nat.succ_le_succ (idxOf_le_idxOf_getLast_filter p hnd_rest hrest
            (by simpa [hfilt, hab] using ha))
    · have hfilt : (b :: rest).filter p = rest.filter p := by simp [Bool.eq_false_iff.mpr hpb]
      have hrest : rest.filter p ≠ [] := by simpa [hfilt] using hne
      have ha_rest : a ∈ rest.filter p := by simpa [hfilt] using ha
      have ha_ne : a ≠ b := fun heq ↦
        (List.nodup_cons.mp hnd).1 (heq ▸ (List.mem_filter.mp ha_rest).1)
      have hgl_ne : (rest.filter p).getLast hrest ≠ b := fun heq ↦
        (List.nodup_cons.mp hnd).1 (heq ▸ (List.mem_filter.mp (List.getLast_mem hrest)).1)
      rw [show ((b :: rest).filter p).getLast hne = (rest.filter p).getLast hrest by simp [hfilt],
        List.idxOf_cons_ne _ ha_ne.symm, List.idxOf_cons_ne _ hgl_ne.symm]
      exact Nat.succ_le_succ (idxOf_le_idxOf_getLast_filter p hnd_rest hrest ha_rest)

private noncomputable def lastOutChoice [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (w : V) (hout : ∀ v : V, 1 ≤ D.outdeg v)
    (c : DirEulerianCircuit D) (v : {v : V // v ≠ w}) : E :=
  (outList D c.edges v.1).getLast (outList_ne_nil D hout v.1)

private theorem lastOutChoice_src [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E) (w : V)
    (hout : ∀ v : V, 1 ≤ D.outdeg v) (c : DirEulerianCircuit D) (v : {v : V // v ≠ w}) :
    D.src (lastOutChoice D w hout c v) = v.1 :=
  ((mem_outList_iff D c.edges v.1 _).mp
    (List.getLast_mem (outList_ne_nil D hout v.1))).2

private theorem lastOutChoice_idx_lt [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : DirectedMultigraph V E) (w : V) {e₀ : E} (he₀ : D.src e₀ = w)
    (hout : ∀ v : V, 1 ≤ D.outdeg v) (c : {c : DirEulerianCircuit D // c.edges.head? = some e₀})
    {v u : {v : V // v ≠ w}} (htgt : D.tgt (lastOutChoice D w hout c.1 v) = u.1) :
    c.1.edges.idxOf (lastOutChoice D w hout c.1 v) <
      c.1.edges.idxOf (lastOutChoice D w hout c.1 u) := by
  let ev := lastOutChoice D w hout c.1 v
  have hev_mem : ev ∈ c.1.edges := ((mem_outList_iff D c.1.edges v.1 ev).mp
    (List.getLast_mem (outList_ne_nil D hout v.1))).1
  have hiv := List.idxOf_lt_length_of_mem hev_mem; have hne := List.ne_nil_of_mem hev_mem
  have hiv_ne_last : c.1.edges.idxOf ev + 1 < c.1.edges.length := by
    by_contra hle
    have hev_last : ev = c.1.edges.getLast hne := by
      rw [List.getLast_eq_getElem]
      exact (List.getElem_idxOf hiv).symm.trans (list_getElem_congr _ _ (by omega))
    have hclosed := ((isClosedEdgeWalk_iff_getElem hne).mp c.1.isClosed).2
    have hhead : c.1.edges.head hne = e₀ := by
      rw [← Option.some_inj, ← List.head?_eq_some_head hne, c.2]
    rw [← hev_last, hhead, he₀] at hclosed; exact u.2 (htgt.symm.trans hclosed)
  let e_next := c.1.edges[c.1.edges.idxOf ev + 1]
  have hconsec := ((isClosedEdgeWalk_iff_getElem hne).mp c.1.isClosed).1
    (c.1.edges.idxOf ev) hiv_ne_last
  rw [List.getElem_idxOf hiv] at hconsec
  have he_next_mem : e_next ∈ outList D c.1.edges u.1 :=
    (mem_outList_iff D c.1.edges u.1 e_next).mpr
      ⟨List.getElem_mem hiv_ne_last, hconsec.symm.trans htgt⟩
  have hidx_next := c.1.nodup.idxOf_getElem (c.1.edges.idxOf ev + 1) hiv_ne_last
  have hle := idxOf_le_idxOf_getLast_filter (fun e ↦ decide (D.src e = u.1)) c.1.nodup
    (outList_ne_nil D hout u.1) he_next_mem
  change c.1.edges.idxOf e_next ≤ c.1.edges.idxOf (lastOutChoice D w hout c.1 u) at hle
  rw [hidx_next] at hle; exact Nat.lt_of_succ_le hle

private theorem outList_head_eq [DecidableEq V] (D : DirectedMultigraph V E) (w : V) {e₀ : E}
    (he₀ : D.src e₀ = w) (c : {c : DirEulerianCircuit D // c.edges.head? = some e₀}) :
    outList D c.1.edges w = e₀ :: (outList D c.1.edges w).tail := by
  rcases c with ⟨c, hc⟩
  cases he : c.edges with
  | nil => simp [he] at hc
  | cons hd tl => obtain rfl : hd = e₀ := (by simpa [he] using hc); simp [outList, he₀]

section BestHelpers

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private noncomputable def lastOutArb (D : DirectedMultigraph V E) (w : V) {e₀ : E}
    (he₀ : D.src e₀ = w) (hout : ∀ v : V, 1 ≤ D.outdeg v)
    (c : {c : DirEulerianCircuit D // c.edges.head? = some e₀}) :
    {T : Finset E // D.IsInArborescence w T} :=
  let φ := lastOutChoice D w hout c.1; let T : Finset E := Finset.univ.image φ
  have h1 : ∀ e ∈ T, D.src e ≠ w := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨v, -, rfl⟩; rw [lastOutChoice_src]; exact v.2
  have h2 : ∀ v, v ≠ w → ∃! e ∈ T, D.src e = v := fun v hv ↦ by
    refine ⟨φ ⟨v, hv⟩, ⟨Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩,
      lastOutChoice_src D w hout c.1 ⟨v, hv⟩⟩, fun e' ⟨he', hs'⟩ ↦ ?_⟩
    rcases Finset.mem_image.mp he' with ⟨u, -, rfl⟩
    have hu : u = ⟨v, hv⟩ := Subtype.ext ((lastOutChoice_src D w hout c.1 u).symm.trans hs')
    rw [hu]
  have h3 : ∀ v : V, ¬ Relation.TransGen
      (fun x y ↦ ∃ e ∈ T, D.src e = x ∧ D.tgt e = y) v v := fun v hcyc ↦ by
    have step_lt : ∀ {x y : V}, (∃ e ∈ T, D.src e = x ∧ D.tgt e = y) →
        ∀ (hy : y ≠ w), ∃ hx : x ≠ w,
          c.1.edges.idxOf (φ ⟨x, hx⟩) < c.1.edges.idxOf (φ ⟨y, hy⟩) := by
      rintro x y ⟨e, heT, hs, ht⟩ hy; rcases Finset.mem_image.mp heT with ⟨u, -, rfl⟩
      have hx : x ≠ w := hs ▸ (by rw [lastOutChoice_src]; exact u.2)
      have hux : u = ⟨x, hx⟩ := Subtype.ext ((lastOutChoice_src D w hout c.1 u).symm.trans hs)
      subst hux; exact ⟨hx, lastOutChoice_idx_lt D w he₀ hout c ht⟩
    have hidx : ∀ {a b : V}, Relation.TransGen
        (fun x y ↦ ∃ e ∈ T, D.src e = x ∧ D.tgt e = y) a b →
        ∀ (hb : b ≠ w), ∃ ha : a ≠ w,
          c.1.edges.idxOf (φ ⟨a, ha⟩) < c.1.edges.idxOf (φ ⟨b, hb⟩) := fun hab ↦ by
      induction hab with
      | single hstep => exact step_lt hstep
      | @tail b c' _ hbc ih =>
        intro hc'; obtain ⟨hb, hlt2⟩ := step_lt hbc hc'; obtain ⟨ha, hlt1⟩ := ih hb
        exact ⟨ha, hlt1.trans hlt2⟩
    obtain ⟨_, ⟨e, heT, hs, _⟩, _⟩ := Relation.TransGen.head'_iff.mp hcyc
    exact lt_irrefl _ (hidx hcyc (hs ▸ h1 e heT)).choose_spec
  ⟨T, (D.isInArborescence_iff_no_cycle w T).mpr ⟨h1, h2, h3⟩⟩

private theorem lastOutArb_coe (D : DirectedMultigraph V E) (w : V) {e₀ : E} (he₀ : D.src e₀ = w)
    (hout : ∀ v : V, 1 ≤ D.outdeg v) (c : {c : DirEulerianCircuit D // c.edges.head? = some e₀}) :
    (lastOutArb D w he₀ hout c).1 = Finset.univ.image (lastOutChoice D w hout c.1) := rfl

private theorem chosenOfArb_lastOutArb (D : DirectedMultigraph V E) (w : V) {e₀ : E}
    (he₀ : D.src e₀ = w) (hout : ∀ v : V, 1 ≤ D.outdeg v)
    (c : {c : DirEulerianCircuit D // c.edges.head? = some e₀}) (v : V) :
    chosenOfArb D w e₀ (lastOutArb D w he₀ hout c) v =
      if hv : v = w then e₀ else lastOutChoice D w hout c.1 ⟨v, hv⟩ := by
  by_cases hv : v = w
  · subst hv; simp [chosenOfArb_self]
  · simp only [hv, ↓reduceDIte, chosenOfArb_of_ne D w e₀ _ hv]
    have hmem := D.inArborescenceEquivAcyclicChoice_apply_mem w (lastOutArb D w he₀ hout c) ⟨v, hv⟩
    have hsrc := D.inArborescenceEquivAcyclicChoice_apply_src w (lastOutArb D w he₀ hout c) ⟨v, hv⟩
    rw [lastOutArb_coe] at hmem; rcases Finset.mem_image.mp hmem with ⟨u, -, heq⟩
    have hu : u = ⟨v, hv⟩ :=
      Subtype.ext ((lastOutChoice_src D w hout c.1 u).symm.trans (heq.symm ▸ hsrc))
    rw [← heq, hu]

private noncomputable def remOfCircuit (D : DirectedMultigraph V E) (w : V) {e₀ : E}
    (he₀ : D.src e₀ = w) (hout : ∀ v : V, 1 ≤ D.outdeg v)
    (c : {c : DirEulerianCircuit D // c.edges.head? = some e₀}) (v : V) :
    PermList ((D.outEdges v).erase (chosenOfArb D w e₀ (lastOutArb D w he₀ hout c) v)) :=
  let ch := chosenOfArb D w e₀ (lastOutArb D w he₀ hout c) v
  have hnd_all : (outList D c.1.edges v).Nodup := c.1.nodup.filter _
  ⟨(outList D c.1.edges v).erase ch, hnd_all.erase ch, fun e ↦ by
    rw [hnd_all.mem_erase_iff, mem_outList_iff, Finset.mem_erase, D.mem_outEdges]
    exact ⟨fun ⟨hne, _, hs⟩ ↦ ⟨hne, hs⟩, fun ⟨hne, hs⟩ ↦ ⟨hne, c.1.mem_all e, hs⟩⟩⟩

private noncomputable def bestToFun (D : DirectedMultigraph V E) (w : V) {e₀ : E}
    (he₀ : D.src e₀ = w) (hout : ∀ v : V, 1 ≤ D.outdeg v)
    (c : {c : DirEulerianCircuit D // c.edges.head? = some e₀}) :
    Σ T : {T : Finset E // D.IsInArborescence w T},
      ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T v)) :=
  ⟨lastOutArb D w he₀ hout c, remOfCircuit D w he₀ hout c⟩

private theorem queues_bestToFun (D : DirectedMultigraph V E) (w : V) {e₀ : E}
    (he₀ : D.src e₀ = w) (hout : ∀ v : V, 1 ≤ D.outdeg v)
    (c : {c : DirEulerianCircuit D // c.edges.head? = some e₀}) (v : V) :
    (if v = w then e₀ :: (remOfCircuit D w he₀ hout c w).1
     else (remOfCircuit D w he₀ hout c v).1 ++
       [chosenOfArb D w e₀ (lastOutArb D w he₀ hout c) v]) =
      outList D c.1.edges v := by
  by_cases hv : v = w
  · subst hv; rw [ite_eq_left rfl]; dsimp only [remOfCircuit]; rw [chosenOfArb_self]
    have hhead := outList_head_eq D v he₀ c
    conv_lhs => rw [hhead, List.erase_cons_head]
    exact hhead.symm
  · rw [ite_eq_right hv]; dsimp only [remOfCircuit]
    rw [chosenOfArb_lastOutArb D w he₀ hout c v, dite_eq_right hv]
    have hsplit : (outList D c.1.edges v).dropLast ++ [lastOutChoice D w hout c.1 ⟨v, hv⟩] =
        outList D c.1.edges v := List.dropLast_append_getLast (outList_ne_nil D hout v)
    have hnd : ((outList D c.1.edges v).dropLast ++
        [lastOutChoice D w hout c.1 ⟨v, hv⟩]).Nodup := by
      rw [hsplit]; exact c.1.nodup.filter _
    have hnot : lastOutChoice D w hout c.1 ⟨v, hv⟩ ∉ (outList D c.1.edges v).dropLast :=
      fun hm ↦ (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_singleton_self _) rfl
    conv_lhs => rw [← hsplit, List.erase_append_right _ hnot, List.erase_cons_head, List.append_nil]
    exact hsplit

/-! #### Backward map helpers: deterministic greedy walk from `(T, rem)` -/

private noncomputable def queuesOfPair (D : DirectedMultigraph V E) (w : V) (e₀ : E)
    (T : {T : Finset E // D.IsInArborescence w T})
    (rem : ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T v))) (v : V) :
    List E :=
  if v = w then e₀ :: (rem w).1 else (rem v).1 ++ [chosenOfArb D w e₀ T v]

private theorem queuesOfPair_nodup (D : DirectedMultigraph V E) (w : V) (e₀ : E)
    (T : {T : Finset E // D.IsInArborescence w T})
    (rem : ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T v))) (v : V) :
    (queuesOfPair D w e₀ T rem v).Nodup := by
  by_cases hv : v = w
  · subst hv; simp only [queuesOfPair, ite_eq_left, List.nodup_cons]
    exact ⟨fun hm ↦ ((Finset.mem_erase.mp (chosenOfArb_self D v e₀ T ▸
      ((rem v).2.2 e₀).mp hm)).1) rfl, (rem v).2.1⟩
  · simp only [queuesOfPair, ite_eq_right hv, List.nodup_append]
    refine ⟨(rem v).2.1, List.nodup_singleton _, fun a ha b hb heq ↦ ?_⟩
    simp only [List.mem_singleton] at hb; subst hb heq
    exact ((Finset.mem_erase.mp (((rem v).2.2 _).mp ha)).1) rfl

private theorem mem_queuesOfPair_iff (D : DirectedMultigraph V E) (w : V) {e₀ : E}
    (he₀ : D.src e₀ = w) (T : {T : Finset E // D.IsInArborescence w T})
    (rem : ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T v))) (v : V) (e : E) :
    e ∈ queuesOfPair D w e₀ T rem v ↔ D.src e = v := by
  by_cases hv : v = w
  · subst hv; simp only [queuesOfPair, ite_eq_left, List.mem_cons, (rem v).2.2, chosenOfArb_self,
      Finset.mem_erase, D.mem_outEdges]
    exact ⟨by rintro (rfl | ⟨_, hs⟩) <;> assumption,
      fun hs ↦ if he : e = e₀ then Or.inl he else Or.inr ⟨he, hs⟩⟩
  · simp only [queuesOfPair, ite_eq_right hv, List.mem_append, List.mem_singleton, (rem v).2.2,
      Finset.mem_erase, D.mem_outEdges]
    refine ⟨?_, fun hs ↦ if he : e = chosenOfArb D w e₀ T v then Or.inr he else Or.inl ⟨he, hs⟩⟩
    rintro (⟨_, hs⟩ | rfl)
    · exact hs
    · exact (D.mem_outEdges v _).mp (chosenOfArb_mem_outEdges D w he₀ T v)

private theorem queuesOfPair_length (D : DirectedMultigraph V E) (w : V) {e₀ : E}
    (he₀ : D.src e₀ = w) (T : {T : Finset E // D.IsInArborescence w T})
    (rem : ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T v))) (v : V) :
    (queuesOfPair D w e₀ T rem v).length = D.outdeg v := by
  have hfin : (queuesOfPair D w e₀ T rem v).toFinset = D.outEdges v :=
    Finset.ext fun e ↦ by simp [mem_queuesOfPair_iff D w he₀ T rem v e, D.mem_outEdges]
  rw [← List.toFinset_card_of_nodup (queuesOfPair_nodup D w e₀ T rem v), hfin, D.outdeg_def]

end BestHelpers

private structure WalkState (V E : Type*) where
  cur : V
  queues : V → List E
  acc : List E

private def greedyStep [DecidableEq V] (D : DirectedMultigraph V E)
    (s : WalkState V E) : WalkState V E :=
  match s.queues s.cur with
  | [] => s
  | e :: rest => ⟨D.tgt e, Function.update s.queues s.cur rest, s.acc ++ [e]⟩

private structure StateInv [DecidableEq V] (D : DirectedMultigraph V E) (w : V) (Q : V → List E)
    (s : WalkState V E) : Prop where
  suffix : ∀ v : V, outList D s.acc v ++ s.queues v = Q v
  telescoping : ∀ v : V,
    (outList D s.acc v).length + (if v = s.cur then 1 else 0) =
      (s.acc.filter (fun e ↦ decide (D.tgt e = v))).length + (if v = w then 1 else 0)
  walk_start : s.acc = [] → s.cur = w
  walk_head : ∀ hne : s.acc ≠ [], D.src (s.acc.head hne) = w
  walk_last : ∀ hne : s.acc ≠ [], D.tgt (s.acc.getLast hne) = s.cur
  walk_consec : ∀ (i : ℕ) (hi : i + 1 < s.acc.length),
    D.tgt (s.acc[i]'(Nat.lt_of_succ_lt hi)) = D.src s.acc[i + 1]

private theorem nodup_of_forall_outList_nodup [DecidableEq V] (D : DirectedMultigraph V E) :
    ∀ {l : List E}, (∀ v : V, (outList D l v).Nodup) → l.Nodup
  | [], _ => List.nodup_nil
  | e :: rest, hnd => by
    rw [List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, nodup_of_forall_outList_nodup D fun v ↦ ?_⟩
    · have hnd_e := hnd (D.src e)
      rw [show outList D (e :: rest) (D.src e) = e :: outList D rest (D.src e) by simp [outList],
        List.nodup_cons] at hnd_e
      exact hnd_e.1 ((mem_outList_iff D rest (D.src e) e).mpr ⟨hmem, rfl⟩)
    · have hnd_v := hnd v
      by_cases hv : D.src e = v
      · rw [show outList D (e :: rest) v = e :: outList D rest v by simp [outList, hv],
          List.nodup_cons] at hnd_v; exact hnd_v.2
      · rwa [show outList D (e :: rest) v = outList D rest v by simp [outList, hv]] at hnd_v

private theorem sum_length_outList [Fintype V] [DecidableEq V] (D : DirectedMultigraph V E) :
    ∀ (l : List E), ∑ v : V, (outList D l v).length = l.length
  | [] => by simp [outList]
  | e :: rest => by
    have hterm : ∀ v : V, (outList D (e :: rest) v).length =
        (outList D rest v).length + (if v = D.src e then 1 else 0) := fun v ↦ by
      by_cases hv : D.src e = v
      · simp only [outList, List.filter_cons, hv, decide_true, ite_true, List.length_cons]
      · simp only [outList, List.filter_cons, hv, decide_false, Bool.false_eq_true, ↓reduceIte,
          ite_eq_right (Ne.symm hv), Nat.add_zero]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      sum_length_outList D rest, List.length_cons]

private theorem stateInv_acc_nodup [DecidableEq V] (D : DirectedMultigraph V E) {w : V}
    {Q : V → List E} {s : WalkState V E} (hQ_nd : ∀ v, (Q v).Nodup)
    (hinv : StateInv D w Q s) : s.acc.Nodup :=
  nodup_of_forall_outList_nodup D fun v ↦
    ((List.nodup_append.mp (by rw [hinv.suffix v]; exact hQ_nd v))).1

private theorem stateInv_mem_acc_iff [DecidableEq V] (D : DirectedMultigraph V E) {w : V}
    {Q : V → List E} {s : WalkState V E} (hQ_nd : ∀ v, (Q v).Nodup)
    (hQ_mem : ∀ v e, e ∈ Q v ↔ D.src e = v) (hinv : StateInv D w Q s) (e : E) :
    e ∈ s.acc ↔ e ∉ s.queues (D.src e) := by
  have heQ : e ∈ Q (D.src e) := (hQ_mem (D.src e) e).mpr rfl
  have hnd := hQ_nd (D.src e)
  rw [← hinv.suffix (D.src e)] at heQ hnd
  rw [List.mem_append, mem_outList_iff] at heQ; rw [List.nodup_append] at hnd
  exact ⟨fun he_acc he_q ↦ hnd.2.2 _ ((mem_outList_iff D s.acc (D.src e) e).mpr ⟨he_acc, rfl⟩)
    _ he_q rfl, fun he_nq ↦ heQ.elim And.left (fun h ↦ absurd h he_nq)⟩

private theorem filter_tgt_length_le_indeg [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) {l : List E} (hnd : l.Nodup) (v : V) :
    (l.filter (fun e ↦ decide (D.tgt e = v))).length ≤ D.indeg v := by
  classical
  rw [← List.toFinset_card_of_nodup (hnd.filter _), D.indeg_def]
  exact Finset.card_le_card fun e he ↦ (D.mem_inEdges v e).mpr (by
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he; exact he.2)

private theorem stateInv_step [DecidableEq V] (D : DirectedMultigraph V E) {w : V} {Q : V → List E}
    (hQ_mem : ∀ v e, e ∈ Q v ↔ D.src e = v) {s : WalkState V E}
    (hinv : StateInv D w Q s) (hne : s.queues s.cur ≠ []) :
    StateInv D w Q (greedyStep D s) ∧ (greedyStep D s).acc.length = s.acc.length + 1 := by
  obtain ⟨e, rest, hq⟩ := List.exists_cons_of_ne_nil hne
  have hg : greedyStep D s = ⟨D.tgt e, Function.update s.queues s.cur rest, s.acc ++ [e]⟩ := by
    simp [greedyStep, hq]
  have he_src : D.src e = s.cur := (hQ_mem s.cur e).mp
    (by rw [← hinv.suffix s.cur, hq]; exact List.mem_append_right _ List.mem_cons_self)
  rw [hg]
  refine ⟨⟨?_, ?_, fun h ↦ by simp at h, ?_, fun _ ↦ by simp, ?_⟩, by simp⟩
  · intro v; dsimp only
    by_cases hv : v = s.cur
    · subst hv; rw [Function.update_self]
      have hfilt : outList D (s.acc ++ [e]) s.cur = outList D s.acc s.cur ++ [e] := by
        simp [outList, he_src]
      rw [hfilt, List.append_assoc, List.singleton_append, ← hq]; exact hinv.suffix s.cur
    · rw [Function.update_of_ne hv]
      have hfilt : outList D (s.acc ++ [e]) v = outList D s.acc v := by
        simp [outList, he_src ▸ Ne.symm hv]
      rw [hfilt]; exact hinv.suffix v
  · intro v; dsimp only
    have htele := hinv.telescoping v
    have hsrc_len : (outList D (s.acc ++ [e]) v).length =
        (outList D s.acc v).length + (if v = s.cur then 1 else 0) := by
      by_cases hv : v = s.cur <;> simp [outList, he_src, hv, eq_comm]
    have htgt_len : ((s.acc ++ [e]).filter (fun e' ↦ decide (D.tgt e' = v))).length =
        (s.acc.filter (fun e' ↦ decide (D.tgt e' = v))).length +
          (if v = D.tgt e then 1 else 0) := by
      by_cases hv : v = D.tgt e <;> simp [List.filter_append, hv, eq_comm]
    rw [hsrc_len, htgt_len]; omega
  · intro hne'; by_cases hacc : s.acc = []
    · simp only [hacc, List.nil_append, List.head_singleton]
      exact he_src.trans (hinv.walk_start hacc)
    · rw [List.head_append_of_ne_nil hacc]; exact hinv.walk_head hacc
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    have hi' : i + 1 < (s.acc ++ [e]).length := by simpa using hi
    by_cases hilt : i + 1 < s.acc.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hilt), List.getElem_append_left hilt]
      exact hinv.walk_consec i hilt
    · have hieq : i = s.acc.length - 1 := by omega
      have hacc_ne : s.acc ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h1 : (s.acc ++ [e])[i]'(by simp; omega) = s.acc.getLast hacc_ne := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
        exact list_getElem_congr _ _ (by simp [hieq])
      have h2 : (s.acc ++ [e])[i + 1]'hi' = e := by
        rw [List.getElem_append_right (by omega)]
        simp [show i + 1 - s.acc.length = 0 by omega]
      rw [h1, h2, hinv.walk_last hacc_ne, he_src]

section WalkProofs

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private theorem stateInv_queues_ne_nil (D : DirectedMultigraph V E) (w : V) {e₀ : E}
    (he₀ : D.src e₀ = w) (hbal : ∀ v : V, D.outdeg v = D.indeg v)
    (T : {T : Finset E // D.IsInArborescence w T})
    (rem : ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T v)))
    {s : WalkState V E} (hinv : StateInv D w (queuesOfPair D w e₀ T rem) s)
    (hlt : s.acc.length < Fintype.card E) : s.queues s.cur ≠ [] := by
  let Q := queuesOfPair D w e₀ T rem
  have hQ_nd := queuesOfPair_nodup D w e₀ T rem
  have hQ_mem := mem_queuesOfPair_iff D w he₀ T rem
  have hQ_len := queuesOfPair_length D w he₀ T rem
  intro hcur_empty
  have hnd_acc := stateInv_acc_nodup D hQ_nd hinv
  have hout_cur : (outList D s.acc s.cur).length = D.outdeg s.cur := by
    have hlen := congrArg List.length (hinv.suffix s.cur)
    rw [hcur_empty, List.append_nil, hQ_len] at hlen; exact hlen
  have htele_cur := hinv.telescoping s.cur
  have hw_eq : s.cur = w := by
    by_contra hne
    have hin_cur := filter_tgt_length_le_indeg D hnd_acc s.cur
    rw [hout_cur, hbal s.cur, ite_eq_left rfl, ite_eq_right hne] at htele_cur; omega
  have hq_w : s.queues w = [] := hw_eq ▸ hcur_empty
  have htele_all : ∀ v : V,
      (outList D s.acc v).length = (s.acc.filter (fun e ↦ decide (D.tgt e = v))).length :=
    fun v ↦ by have h := hinv.telescoping v; rw [hw_eq] at h; omega
  have hwalk_empty : ∀ {a b : V}, D.DirectedWalk T.1 a b → s.queues b = [] → s.queues a = [] := by
    intro a b p
    induction p with
    | nil _ => exact id
    | @cons a b _ e he hs ht _ ih =>
      intro hq_last
      have hqb := ih hq_last
      have hout_b : (outList D s.acc b).length = D.outdeg b := by
        have hlen := congrArg List.length (hinv.suffix b)
        rw [hqb, List.append_nil, hQ_len] at hlen; exact hlen
      have hin_b : (s.acc.filter (fun e' ↦ decide (D.tgt e' = b))).length = D.indeg b := by
        rw [← htele_all b, hout_b, hbal b]
      rw [← List.toFinset_card_of_nodup (hnd_acc.filter _), D.indeg_def] at hin_b
      have hsub : (s.acc.filter (fun e' ↦ decide (D.tgt e' = b))).toFinset ⊆ D.inEdges b :=
        fun e' he' ↦ (D.mem_inEdges b e').mpr (by
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he'; exact he'.2)
      have he_in : e ∈ (s.acc.filter (fun e' ↦ decide (D.tgt e' = b))).toFinset := by
        rw [Finset.eq_of_subset_of_card_le hsub (by omega)]; exact (D.mem_inEdges b e).mpr ht
      have he_acc : e ∈ s.acc := by
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he_in; exact he_in.1
      have he_nq := hs ▸ (stateInv_mem_acc_iff D hQ_nd hQ_mem hinv e).mp he_acc
      have ha : a ≠ w := hs ▸ T.2.1 e he
      have he_chosen : e = chosenOfArb D w e₀ T a := by
        rw [chosenOfArb_of_ne D w e₀ T ha]
        exact (T.2.2.1 a ha).unique ⟨he, hs⟩
          ⟨D.inArborescenceEquivAcyclicChoice_apply_mem w T ⟨a, ha⟩,
            D.inArborescenceEquivAcyclicChoice_apply_src w T ⟨a, ha⟩⟩
      have hsuf := hinv.suffix a
      dsimp only [Q, queuesOfPair] at hsuf
      rw [ite_eq_right ha] at hsuf
      by_contra hqa_ne
      have hlast : (s.queues a).getLast hqa_ne = chosenOfArb D w e₀ T a := by
        rw [← List.getLast_append_of_right_ne_nil (outList D s.acc a) _ hqa_ne]
        simp [hsuf]
      exact he_nq (he_chosen ▸ hlast ▸ List.getLast_mem hqa_ne)
  have hq_all : ∀ a : V, s.queues a = [] := fun a ↦
    hwalk_empty ((D.reachesIn_iff_nonempty_directedWalk T.1 a w).mp (T.2.2.2 a)).some hq_w
  have hsum_out : ∑ v : V, (outList D s.acc v).length = ∑ v : V, D.outdeg v :=
    Finset.sum_congr rfl fun v _ ↦ by
      have hlen := congrArg List.length (hinv.suffix v)
      rw [hq_all v, List.append_nil, hQ_len] at hlen; exact hlen
  rw [sum_length_outList, D.sum_outdeg_eq_card] at hsum_out; omega

private noncomputable def greedyWalk (D : DirectedMultigraph V E) (w : V) (e₀ : E)
    (T : {T : Finset E // D.IsInArborescence w T})
    (rem : ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T v))) :
    WalkState V E :=
  (greedyStep D)^[Fintype.card E] ⟨w, queuesOfPair D w e₀ T rem, []⟩

private theorem greedyWalk_spec (D : DirectedMultigraph V E) (w : V) {e₀ : E}
    (he₀ : D.src e₀ = w) (hbal : ∀ v : V, D.outdeg v = D.indeg v)
    (T : {T : Finset E // D.IsInArborescence w T})
    (rem : ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T v))) :
    ∀ k ≤ Fintype.card E,
      let s := (greedyStep D)^[k] ⟨w, queuesOfPair D w e₀ T rem, []⟩
      StateInv D w (queuesOfPair D w e₀ T rem) s ∧ s.acc.length = k := by
  have hQ_mem := mem_queuesOfPair_iff D w he₀ T rem
  intro k hk
  induction k with
  | zero =>
    refine ⟨⟨fun _ ↦ rfl, fun v ↦ by simp [outList]; congr 1, fun _ ↦ rfl,
      fun h ↦ absurd rfl h, fun h ↦ absurd rfl h, fun i hi ↦ by simp at hi⟩, rfl⟩
  | succ k ih =>
    obtain ⟨hinv, hlen⟩ := ih (Nat.le_of_succ_le hk)
    have hne := stateInv_queues_ne_nil D w he₀ hbal T rem hinv (by omega)
    rw [Function.iterate_succ_apply']
    have hstep := stateInv_step D hQ_mem hinv hne
    rw [hlen] at hstep; exact hstep

private theorem greedyWalk_final (D : DirectedMultigraph V E) (w : V) {e₀ : E}
    (he₀ : D.src e₀ = w) (hbal : ∀ v : V, D.outdeg v = D.indeg v)
    (T : {T : Finset E // D.IsInArborescence w T})
    (rem : ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T v))) :
    StateInv D w (queuesOfPair D w e₀ T rem) (greedyWalk D w e₀ T rem) ∧
      (greedyWalk D w e₀ T rem).acc.length = Fintype.card E ∧
      (greedyWalk D w e₀ T rem).acc.Nodup ∧
      (∀ v : V, (greedyWalk D w e₀ T rem).queues v = []) ∧
      (∀ v : V, outList D (greedyWalk D w e₀ T rem).acc v = queuesOfPair D w e₀ T rem v) ∧
      ∀ e : E, e ∈ (greedyWalk D w e₀ T rem).acc := by
  have hQ_nd := queuesOfPair_nodup D w e₀ T rem
  have hQ_mem := mem_queuesOfPair_iff D w he₀ T rem
  have hQ_len := queuesOfPair_length D w he₀ T rem
  obtain ⟨hinv, hlen⟩ := greedyWalk_spec D w he₀ hbal T rem (Fintype.card E) le_rfl
  change StateInv D w (queuesOfPair D w e₀ T rem) (greedyWalk D w e₀ T rem) at hinv
  change (greedyWalk D w e₀ T rem).acc.length = Fintype.card E at hlen
  have hnd := stateInv_acc_nodup D hQ_nd hinv
  have hsum_q : ∑ v : V, ((greedyWalk D w e₀ T rem).queues v).length = 0 := by
    have hsum_out : ∑ v : V, (outList D (greedyWalk D w e₀ T rem).acc v).length +
        ∑ v : V, ((greedyWalk D w e₀ T rem).queues v).length =
        ∑ v : V, (queuesOfPair D w e₀ T rem v).length := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by
        have h := congrArg List.length (hinv.suffix v); simpa using h
    have hsum_Q : ∑ v : V, (queuesOfPair D w e₀ T rem v).length = Fintype.card E := by
      simp_rw [hQ_len]; exact D.sum_outdeg_eq_card
    rw [sum_length_outList, hlen, hsum_Q] at hsum_out; omega
  have hq_empty : ∀ v : V, (greedyWalk D w e₀ T rem).queues v = [] := fun v ↦
    List.eq_nil_of_length_eq_zero <| by
      have hle := Finset.single_le_sum
        (f := fun u : V ↦ ((greedyWalk D w e₀ T rem).queues u).length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      omega
  have hout_eq : ∀ v : V, outList D (greedyWalk D w e₀ T rem).acc v =
      queuesOfPair D w e₀ T rem v := fun v ↦ by
    have h := hinv.suffix v; rw [hq_empty v, List.append_nil] at h; exact h
  have hmem_all : ∀ e : E, e ∈ (greedyWalk D w e₀ T rem).acc := fun e ↦ by
    rw [stateInv_mem_acc_iff D hQ_nd hQ_mem hinv e, hq_empty (D.src e)]; simp
  exact ⟨hinv, hlen, hnd, hq_empty, hout_eq, hmem_all⟩

private noncomputable def bestInvFun (D : DirectedMultigraph V E) (w : V) {e₀ : E}
    (he₀ : D.src e₀ = w) (hbal : ∀ v : V, D.outdeg v = D.indeg v)
    (p : Σ T : {T : Finset E // D.IsInArborescence w T},
      ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T v))) :
    {c : DirEulerianCircuit D // c.edges.head? = some e₀} :=
  let T := p.1; let rem := p.2; let s := greedyWalk D w e₀ T rem
  have hf := greedyWalk_final D w he₀ hbal T rem
  have hinv := hf.1; have hlen := hf.2.1; have hnd := hf.2.2.1
  have hout_eq := hf.2.2.2.2.1; have hmem_all := hf.2.2.2.2.2
  have hm_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
  have hne : s.acc ≠ [] := List.ne_nil_of_length_pos
    (by change 0 < (greedyWalk D w e₀ T rem).acc.length; omega)
  have hcur_w : s.cur = w := by
    have htele := hinv.telescoping s.cur
    have hin_eq : (s.acc.filter (fun e ↦ decide (D.tgt e = s.cur))).length = D.indeg s.cur := by
      have hfilt_eq : (s.acc.filter (fun e ↦ decide (D.tgt e = s.cur))).toFinset =
          D.inEdges s.cur := Finset.ext fun e ↦ by
        simp only [List.toFinset_filter, decide_eq_true_eq, Finset.mem_filter, List.mem_toFinset,
          DirectedMultigraph.mem_inEdges, and_iff_right_iff_imp]
        exact fun _ ↦ hmem_all e
      rw [← List.toFinset_card_of_nodup (hnd.filter _), hfilt_eq, D.indeg_def]
    have hout_cur : (outList D s.acc s.cur).length = D.outdeg s.cur := by
      rw [show outList D s.acc s.cur = queuesOfPair D w e₀ T rem s.cur from hout_eq s.cur,
        queuesOfPair_length D w he₀ T rem]
    change (outList D s.acc s.cur).length + (if s.cur = s.cur then 1 else 0) = _ at htele
    rw [hout_cur, hin_eq, hbal s.cur] at htele
    by_contra hne_w; rw [ite_eq_left rfl, ite_eq_right hne_w] at htele; omega
  have hclosed : IsClosedEdgeWalk D s.acc :=
    (isClosedEdgeWalk_iff_getElem hne).mpr ⟨hinv.walk_consec, by
      rw [hinv.walk_last hne, hinv.walk_head hne, hcur_w]⟩
  have hhead : s.acc.head? = some e₀ := by
    have hstep1 : ((greedyStep D)^[1] ⟨w, queuesOfPair D w e₀ T rem, []⟩).acc = [e₀] := by
      simp [greedyStep, queuesOfPair]
    have hs_eq : s = (greedyStep D)^[Fintype.card E - 1]
        ((greedyStep D)^[1] ⟨w, queuesOfPair D w e₀ T rem, []⟩) := by
      dsimp only [s, greedyWalk]; rw [← Function.iterate_add_apply]; congr 1; omega
    have hpref : ∀ m : ℕ, ∀ st : WalkState V E,
        st.acc = [e₀] → ((greedyStep D)^[m] st).acc.head? = some e₀ := fun m ↦ by
      induction m with
      | zero => intro st hst; simp [hst]
      | succ m ihm =>
        intro st hst; rw [Function.iterate_succ_apply']
        have hstep_head : ∀ st' : WalkState V E,
            st'.acc.head? = some e₀ → (greedyStep D st').acc.head? = some e₀ := fun st' hst' ↦ by
          dsimp only [greedyStep]
          cases st'.queues st'.cur with
          | nil => exact hst'
          | cons e rest =>
            cases ha : st'.acc with
            | nil => simp [ha] at hst'
            | cons x xs => simp only [ha, List.cons_append, List.head?_cons] at hst' ⊢; exact hst'
        exact hstep_head _ (ihm st hst)
    rw [hs_eq]; exact hpref (Fintype.card E - 1) _ hstep1
  ⟨⟨s.acc, hclosed, hnd, hmem_all⟩, hhead⟩

end WalkProofs

private theorem greedyWalk_circuit_trace [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (w : V) {e₀ : E} (he₀ : D.src e₀ = w)
    (c : {c : DirEulerianCircuit D // c.edges.head? = some e₀}) :
    ∀ (k : ℕ) (hk : k ≤ Fintype.card E),
      let s := (greedyStep D)^[k] ⟨w, outList D c.1.edges, []⟩
      s.acc = c.1.edges.take k ∧
        (∀ v : V, s.queues v = outList D (c.1.edges.drop k) v) ∧
        s.cur = if hk0 : k = 0 then w
          else D.tgt (c.1.edges[k - 1]'(by have := c.1.length_eq; omega)) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hacc, hq, hcur⟩ := ih (Nat.le_of_succ_le hk)
    have hlen : c.1.edges.length = Fintype.card E := c.1.length_eq
    have hk_lt : k < c.1.edges.length := by omega
    let e := c.1.edges[k]'hk_lt
    have hsrc_e : D.src e = ((greedyStep D)^[k] ⟨w, outList D c.1.edges, []⟩).cur := by
      rw [hcur]
      split_ifs with hk0
      · subst hk0
        have hhd : c.1.edges[0]'hk_lt = e₀ := by
          rw [← Option.some_inj, ← List.getElem?_eq_getElem hk_lt, ← List.head?_eq_getElem?, c.2]
        exact (congrArg D.src hhd).trans he₀
      · have hne : c.1.edges ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hconsec := ((isClosedEdgeWalk_iff_getElem hne).mp c.1.isClosed).1 (k - 1) (by omega)
        exact ((congrArg D.tgt (list_getElem_congr (by omega) (by omega) rfl)).trans
          (hconsec.trans (congrArg D.src (list_getElem_congr (by omega) hk_lt (by omega))))).symm
    have hdrop : c.1.edges.drop k = e :: c.1.edges.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    have hq_cur : ((greedyStep D)^[k] ⟨w, outList D c.1.edges, []⟩).queues
        ((greedyStep D)^[k] ⟨w, outList D c.1.edges, []⟩).cur =
        e :: outList D (c.1.edges.drop (k + 1))
          ((greedyStep D)^[k] ⟨w, outList D c.1.edges, []⟩).cur := by
      rw [hq, hdrop]; simp [outList, hsrc_e]
    rw [Function.iterate_succ_apply']; dsimp only [greedyStep]; rw [hq_cur]
    refine ⟨?_, ?_, by simp [e]⟩
    · rw [hacc, List.take_add_one, List.getElem?_eq_getElem hk_lt]; simp [e]
    · intro v
      by_cases hv : v = ((greedyStep D)^[k] ⟨w, outList D c.1.edges, []⟩).cur
      · subst hv; simp [Function.update_self]
      · simp [Function.update_of_ne hv, hq, hdrop, outList, hsrc_e ▸ Ne.symm hv]

private theorem eqRec_permList_val [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : DirectedMultigraph V E) (w : V) (e₀ : E)
    {T₁ T₂ : {T : Finset E // D.IsInArborescence w T}} (h : T₁ = T₂)
    (f : ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T₁ v))) (v : V) :
    ((h ▸ f : ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T₂ v))) v).1 =
      (f v).1 := by
  subst h; rfl

/-- **BEST Bijection**: for any balanced directed multigraph `D` with positive out-degrees and a
fixed root vertex `w` with outgoing edge `e₀`, directed Eulerian circuits starting with `e₀` are in
explicit bijection with pairs consisting of a `w`-rooted in-arborescence `T` and orderings of the
remaining outgoing edges at each vertex. -/
noncomputable def bestEquiv [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : DirectedMultigraph V E) (w : V) {e₀ : E} (he₀ : D.src e₀ = w)
    (hbal : ∀ v : V, D.outdeg v = D.indeg v) (hout : ∀ v : V, 1 ≤ D.outdeg v) :
    {c : DirEulerianCircuit D // c.edges.head? = some e₀} ≃
      Σ T : {T : Finset E // D.IsInArborescence w T},
        ∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T v)) where
  toFun := bestToFun D w he₀ hout
  invFun := bestInvFun D w he₀ hbal
  left_inv c := by
    apply Subtype.ext; apply DirEulerianCircuit.ext
    dsimp only [bestInvFun, bestToFun, greedyWalk]
    have hq_eq : queuesOfPair D w e₀ (lastOutArb D w he₀ hout c) (remOfCircuit D w he₀ hout c) =
        outList D c.1.edges := funext fun v ↦ by
      simpa [queuesOfPair] using queues_bestToFun D w he₀ hout c v
    rw [hq_eq, (greedyWalk_circuit_trace D w he₀ c (Fintype.card E) le_rfl).1,
      ← c.1.length_eq, List.take_length]
  right_inv p := by
    rcases p with ⟨T, rem⟩
    let c := bestInvFun D w he₀ hbal ⟨T, rem⟩
    have hout_eq : ∀ v : V, outList D c.1.edges v = queuesOfPair D w e₀ T rem v :=
      (greedyWalk_final D w he₀ hbal T rem).2.2.2.2.1
    have hlast : ∀ v : {v : V // v ≠ w},
        lastOutChoice D w hout c.1 v = chosenOfArb D w e₀ T v.1 := fun v ↦ by
      dsimp only [lastOutChoice]
      have h1 : outList D c.1.edges v.1 = (rem v.1).1 ++ [chosenOfArb D w e₀ T v.1] := by
        rw [hout_eq v.1]; simp [queuesOfPair, v.2]
      simp_rw [h1]; exact List.getLast_concat
    have hT_eq : lastOutArb D w he₀ hout c = T := by
      apply Subtype.ext; rw [lastOutArb_coe]; ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, rfl⟩; rw [hlast v, chosenOfArb_of_ne D w e₀ T v.2]
        exact D.inArborescenceEquivAcyclicChoice_apply_mem w T v
      · intro heT
        have hv : D.src e ≠ w := T.2.1 e heT
        refine ⟨⟨D.src e, hv⟩, ?_⟩
        rw [hlast ⟨D.src e, hv⟩, chosenOfArb_of_ne D w e₀ T hv]
        exact (T.2.2.1 (D.src e) hv).unique
          ⟨D.inArborescenceEquivAcyclicChoice_apply_mem w T ⟨D.src e, hv⟩,
            D.inArborescenceEquivAcyclicChoice_apply_src w T ⟨D.src e, hv⟩⟩ ⟨heT, rfl⟩
    refine sigma_ext_eqRec hT_eq ?_
    funext v; apply Subtype.ext
    have hrem_eq : ∀ v : V, (remOfCircuit D w he₀ hout c v).1 = (rem v).1 := fun v ↦ by
      dsimp only [remOfCircuit]
      by_cases hv : v = w
      · subst hv; rw [chosenOfArb_self, hout_eq v]; simp [queuesOfPair]
      · rw [chosenOfArb_lastOutArb D w he₀ hout c v, dite_eq_right hv, hlast ⟨v, hv⟩, hout_eq v]
        simp only [queuesOfPair, ite_eq_right hv]
        have hnot : chosenOfArb D w e₀ T v ∉ (rem v).1 := fun hm ↦
          ((Finset.mem_erase.mp (((rem v).2.2 _).mp hm)).1) rfl
        rw [List.erase_append_right _ hnot, List.erase_cons_head, List.append_nil]
    exact (eqRec_permList_val D w e₀ hT_eq (remOfCircuit D w he₀ hout c) v).trans (hrem_eq v)

/-- **BEST Theorem** (de Bruijn–van Aardenne-Ehrenfest–Smith–Tutte): in a connected balanced
finite directed multigraph `D` with at least one edge, for any root vertex `w`,
`dirEc D = inArborescenceCount D w * ∏ v : V, (D.outdeg v - 1)!`. -/
theorem best_formula [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : DirectedMultigraph V E) (hconn : (D.toGraph).Connected)
    (hm : 1 ≤ Fintype.card E) (hbal : ∀ v : V, D.outdeg v = D.indeg v) (w : V) :
    dirEc D = inArborescenceCount D w * ∏ v : V, (D.outdeg v - 1)! := by
  classical
  have hout : ∀ v : V, 1 ≤ D.outdeg v := outdeg_pos_of_connected D hconn hm hbal
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (hout w)
  have hsrc : D.src e₀ = w := (D.mem_outEdges w e₀).mp he₀
  rw [dirEc_eq_card_startWith D e₀, Fintype.card_congr (bestEquiv D w hsrc hbal hout),
    Fintype.card_sigma]
  have hterm : ∀ T : {T : Finset E // D.IsInArborescence w T},
      Fintype.card (∀ v : V, PermList ((D.outEdges v).erase (chosenOfArb D w e₀ T v))) =
        ∏ v : V, (D.outdeg v - 1)! := fun T ↦ by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [card_permList, card_erase_chosenOfArb D w hsrc T v]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    inArborescenceCount_eq_card_subtype D w]

/-- Root-independence of the in-arborescence count in a connected balanced finite directed
multigraph. -/
theorem inArborescenceCount_eq_of_connected [Finite V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (hconn : (D.toGraph).Connected)
    (hbal : ∀ v : V, D.outdeg v = D.indeg v) (w₁ w₂ : V) :
    inArborescenceCount D w₁ = inArborescenceCount D w₂ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hm : 1 ≤ Fintype.card E
  · have hpos : 0 < ∏ v : V, (D.outdeg v - 1)! :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _)
    exact Nat.eq_of_mul_eq_mul_right hpos
      ((best_formula D hconn hm hbal w₁).symm.trans (best_formula D hconn hm hbal w₂))
  · have : IsEmpty E := Fintype.card_eq_zero_iff.mp (by omega)
    have hreach := hconn.reachable (Set.mem_univ w₁) (Set.mem_univ w₂)
    rw [Graph.reachable_def] at hreach; obtain ⟨_, ⟨p⟩⟩ := hreach
    cases p with
    | nil => rfl
    | cons e _ _ => exact IsEmpty.elim ‹IsEmpty E› e

/-- Determinantal BEST formula: over `ℤ`, `dirEc D` equals the `(w, w)` principal minor of
`D.outLaplacianMatrix (fun _ ↦ 1)` times `∏ v : V, (D.outdeg v - 1)!`. -/
theorem best_formula_det [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : DirectedMultigraph V E) (hconn : (D.toGraph).Connected)
    (hm : 1 ≤ Fintype.card E) (hbal : ∀ v : V, D.outdeg v = D.indeg v) (w : V) :
    (dirEc D : ℤ) =
      ((D.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : V // v ≠ w} ↦ x.1) (fun x : {v : V // v ≠ w} ↦ x.1)).det *
        ∏ v : V, ((D.outdeg v - 1)! : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (best_formula D hconn hm hbal w)
  push_cast at h; rw [h, inArborescenceCount_eq_det_outLaplacianMatrix D w]

end BestBijection

end Papers.arxiv_2502_02915
