module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux, "Bounds on the propagation radius
in power domination", arXiv:2510.02211v2 (2026-01-21), https://arxiv.org/abs/2510.02211.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2510_02211.Preliminaries

/-!
# Zero Forcing Reversals, Twin Fort Lemma, and Figure 1 Benchmark

Forcing chains, zero forcing reversals (Barioli et al. 2010), the twin/fort neighborhood
intersection lemma (Hogben, Lin, and Shader 2022), and the 6-vertex benchmark graph of Figure 1
for Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux, *Bounds on the propagation
radius in power domination* (`arXiv:2510.02211v2`).

## Main declarations

- **Forcing chains & zero forcing reversals**: `Papers.arxiv_2510_02211.IsCompleteForcingSeq`,
  `Papers.arxiv_2510_02211.IsForcingChain`, `Papers.arxiv_2510_02211.IsMaximalForcingChain`,
  `Papers.arxiv_2510_02211.IsZeroForcingReversal`,
  `Papers.arxiv_2510_02211.IsCompleteForcingSeq.reverse_swap`,
  `Papers.arxiv_2510_02211.IsZeroForcingReversal.isZeroForcingSet`,
  `Papers.arxiv_2510_02211.IsZeroForcingReversal.symm`,
  `Papers.arxiv_2510_02211.IsZeroForcingReversal.ncard_eq`.
- **Twin / fort intersection**:
  `Papers.arxiv_2510_02211.IsZeroForcingSet.inter_pair_nonempty_of_neighborSet_sdiff_eq`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.setClosedNeighborSet_inter_pair_nonempty`.
- **Example benchmark**: `Papers.arxiv_2510_02211.figOneGraph`.

## Source correspondence

- **Lemma 2.4** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:117–123`):
  `Papers.arxiv_2510_02211.IsCompleteForcingSeq`,
  `Papers.arxiv_2510_02211.IsForcingChain`, `Papers.arxiv_2510_02211.IsMaximalForcingChain`,
  `Papers.arxiv_2510_02211.IsZeroForcingReversal`,
  `Papers.arxiv_2510_02211.IsCompleteForcingSeq.reverse_swap`,
  `Papers.arxiv_2510_02211.IsZeroForcingReversal.isZeroForcingSet`,
  `Papers.arxiv_2510_02211.IsZeroForcingReversal.symm`,
  `Papers.arxiv_2510_02211.IsZeroForcingReversal.ncard_eq`.
- **Lemma 3.4** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:217–223`):
  `Papers.arxiv_2510_02211.IsZeroForcingSet.inter_pair_nonempty_of_neighborSet_sdiff_eq`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.setClosedNeighborSet_inter_pair_nonempty`.
- **Figure 1** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:127–151`):
  `Papers.arxiv_2510_02211.figOneGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02211

open SimpleGraph

/-! ### 4. Forcing Chains, Reversals, and Reversal Symmetry -/

section Reversals
variable {V : Type*}

/-- A forcing sequence `L` from `B` in `G` is a **complete forcing sequence** if `B` together with
all forced targets covers `Set.univ`. -/
@[expose] def IsCompleteForcingSeq (G : SimpleGraph V) (B : Set V) (L : List (V × V)) : Prop :=
  G.IsForcingSeq B L ∧ B ∪ {v | v ∈ L.map Prod.snd} = Set.univ

lemma isCompleteForcingSeq_def (G : SimpleGraph V) (B : Set V) (L : List (V × V)) :
    IsCompleteForcingSeq G B L =
      (G.IsForcingSeq B L ∧ B ∪ {v | v ∈ L.map Prod.snd} = Set.univ) := by rfl

@[simp, grind =]
lemma isCompleteForcingSeq_iff (G : SimpleGraph V) (B : Set V) (L : List (V × V)) :
    IsCompleteForcingSeq G B L ↔
      G.IsForcingSeq B L ∧ B ∪ {v | v ∈ L.map Prod.snd} = Set.univ := Iff.rfl

lemma IsCompleteForcingSeq.isZeroForcingSet {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : IsCompleteForcingSeq G B L) : G.IsZeroForcingSet B :=
  isZeroForcingSet_of_isForcingSeq hL.1 hL.2

/-- Every zero forcing set on a finite graph admits a complete forcing sequence. -/
theorem IsZeroForcingSet.exists_isCompleteForcingSeq [Finite V] {G : SimpleGraph V} {B : Set V}
    (hB : G.IsZeroForcingSet B) : ∃ L : List (V × V), IsCompleteForcingSeq G B L := by
  obtain ⟨L, hseq, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
  exact ⟨L, hseq, huniv⟩

lemma IsForcingSeq.nodup_map_fst {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) : (L.map Prod.fst).Nodup := hL.isZGrundySeq_map_fst.nodup
lemma IsCompleteForcingSeq.nodup_map_fst {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : IsCompleteForcingSeq G B L) : (L.map Prod.fst).Nodup := IsForcingSeq.nodup_map_fst hL.1
lemma IsCompleteForcingSeq.nodup_map_snd {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : IsCompleteForcingSeq G B L) : (L.map Prod.snd).Nodup := hL.1.nodup_map_snd
lemma IsCompleteForcingSeq.disjoint_targets {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : IsCompleteForcingSeq G B L) : Disjoint B {v | v ∈ L.map Prod.snd} :=
  hL.1.disjoint_targets

private lemma IsForcingSeq.indexOf_fst_lt_of_mem {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L) {u v : V} (hp : (u, v) ∈ L) :
    ∃ i : Fin L.length, L[i] = (u, v) ∧ ∀ j : Fin L.length, L[j].2 = u → j.1 < i.1 := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hp
  refine ⟨⟨i, hi⟩, heq, fun j hju ↦ ?_⟩
  have hzf := hL ⟨i, hi⟩; simp only [Fin.getElem_fin, heq] at hzf
  rcases hzf.1 with huB | hutake
  · exact absurd (hju ▸ List.mem_map_of_mem (f := Prod.snd) (List.getElem_mem j.2))
      (Set.disjoint_left.mp hL.disjoint_targets huB)
  · simp only [List.mem_map, List.mem_take_iff_getElem] at hutake
    obtain ⟨_, ⟨k, hk, rfl⟩, hqsnd⟩ := hutake
    have hki : k < i := (lt_min_iff.mp hk).1; have hkL : k < L.length := (lt_min_iff.mp hk).2
    have hjk : j.1 = k := Fin.val_eq_of_eq <|
      (List.nodup_iff_injective_getElem.mp hL.nodup_map_snd)
        (a₁ := ⟨j.1, by simp⟩) (a₂ := ⟨k, by simp [hkL]⟩)
        (by simp only [List.getElem_map]; exact hju.trans hqsnd.symm)
    exact hjk ▸ hki

private lemma IsForcingSeq.eq_of_fst_eq {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) {u v₁ v₂ : V} (h₁ : (u, v₁) ∈ L) (h₂ : (u, v₂) ∈ L) : v₁ = v₂ := by
  obtain ⟨i₁, hi₁, heq₁⟩ := List.getElem_of_mem h₁
  obtain ⟨i₂, hi₂, heq₂⟩ := List.getElem_of_mem h₂
  have hij : i₁ = i₂ := Fin.val_eq_of_eq <|
    (List.nodup_iff_injective_getElem.mp (IsForcingSeq.nodup_map_fst hL))
      (a₁ := ⟨i₁, by simp [hi₁]⟩) (a₂ := ⟨i₂, by simp [hi₂]⟩)
      (by simp [List.getElem_map, heq₁, heq₂])
  subst hij; exact (Prod.mk.inj (heq₁.symm.trans heq₂)).2

/-- A nonempty vertex list `c` is a **forcing chain** with respect to initial set `B` and forcing
sequence `L` if its head lies in `B ∪ L.map Prod.snd` and every consecutive pair `(u, v)` in `c`
appears in `L`. -/
def IsForcingChain (B : Set V) (L : List (V × V)) (c : List V) : Prop :=
  ∃ h : c ≠ [], (c.head h ∈ B ∨ c.head h ∈ L.map Prod.snd) ∧ c.IsChain (fun u v ↦ (u, v) ∈ L)

lemma isForcingChain_def (B : Set V) (L : List (V × V)) (c : List V) :
    IsForcingChain B L c = (∃ h : c ≠ [], (c.head h ∈ B ∨ c.head h ∈ L.map Prod.snd) ∧
      c.IsChain (fun u v ↦ (u, v) ∈ L)) := by rfl

@[simp, grind =] lemma isForcingChain_iff (B : Set V) (L : List (V × V)) (c : List V) :
    IsForcingChain B L c ↔ ∃ h : c ≠ [], (c.head h ∈ B ∨ c.head h ∈ L.map Prod.snd) ∧
      c.IsChain (fun u v ↦ (u, v) ∈ L) := Iff.rfl

/-- A forcing chain `c` is a **maximal forcing chain** with respect to `(B, L)` if it is not a
proper sublist of any other forcing chain with respect to `(B, L)`. -/
def IsMaximalForcingChain (B : Set V) (L : List (V × V)) (c : List V) : Prop :=
  IsForcingChain B L c ∧ ∀ c', IsForcingChain B L c' → c.Sublist c' → c = c'

lemma isMaximalForcingChain_def (B : Set V) (L : List (V × V)) (c : List V) :
    IsMaximalForcingChain B L c =
      (IsForcingChain B L c ∧ ∀ c', IsForcingChain B L c' → c.Sublist c' → c = c') := by rfl

@[simp, grind =] lemma isMaximalForcingChain_iff (B : Set V) (L : List (V × V)) (c : List V) :
    IsMaximalForcingChain B L c ↔
      IsForcingChain B L c ∧ ∀ c', IsForcingChain B L c' → c.Sublist c' → c = c' := Iff.rfl

private lemma chain_pairwise_ne {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) :
    ∀ {c : List V}, c.IsChain (fun u v ↦ (u, v) ∈ L) → c.Pairwise (fun x y ↦ x ≠ y) := by
  have hstep : ∀ {c : List V}, c.IsChain (fun u v ↦ (u, v) ∈ L) →
      ∀ i : Fin L.length, ∀ u, c = u :: c.tail → L[i].2 = u →
        ∀ w ∈ c.tail, ∃ j : Fin L.length, i.1 < j.1 ∧ L[j].2 = w := by
    intro c hc; induction c with
    | nil => intro i u hnil; simp at hnil
    | cons a t ih =>
      intro i u hcu hiu w hw; have hau : a = u := (List.cons.inj hcu).1
      cases t with
      | nil => simp at hw
      | cons b t' =>
        obtain ⟨k, hk, hlt⟩ :=
          IsForcingSeq.indexOf_fst_lt_of_mem hL (List.isChain_cons_cons.mp hc).1
        have hkb : L[k].2 = b := by simp [hk]
        rcases List.mem_cons.mp hw with rfl | hwt'
        · exact ⟨k, hlt i (hiu.trans hau.symm), hkb⟩
        · obtain ⟨j, hkj, hjb⟩ := ih (List.isChain_cons_cons.mp hc).2 k b rfl hkb w hwt'
          exact ⟨j, (hlt i (hiu.trans hau.symm)).trans hkj, hjb⟩
  intro c hc; induction c with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    refine List.pairwise_cons.mpr ⟨fun w hw heq ↦ ?_, ih hc.tail⟩
    cases t with
    | nil => simp at hw
    | cons b t' =>
      obtain ⟨k, hk, hlt⟩ :=
          IsForcingSeq.indexOf_fst_lt_of_mem hL (List.isChain_cons_cons.mp hc).1
      rcases List.mem_cons.mp hw with rfl | hwt'
      · exact (G.ne_of_adj (by have hzf := hL k; simp only [hk] at hzf; exact hzf.2.2.1)) heq
      · obtain ⟨j, hkj, hjw⟩ := hstep (List.isChain_cons_cons.mp hc).2 k b rfl (by simp [hk]) w hwt'
        have hjk : j.1 < k.1 := hlt j (hjw.trans heq.symm)
        omega

/-- Characterization of maximal forcing chains for a complete forcing sequence: a chain is maximal
if and only if it is nonempty, starts in `B`, follows `L`, and ends outside `L.map Prod.fst`. -/
theorem IsCompleteForcingSeq.isMaximalForcingChain_iff {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : IsCompleteForcingSeq G B L) (c : List V) :
    IsMaximalForcingChain B L c ↔
      ∃ h : c ≠ [], c.head h ∈ B ∧ c.IsChain (fun u v ↦ (u, v) ∈ L) ∧
        c.getLast h ∉ L.map Prod.fst := by
  constructor
  · rintro ⟨⟨hc, hhead_or, hchain⟩, hmax⟩
    have hheadB : c.head hc ∈ B := by
      refine hhead_or.elim id fun hsnd ↦ False.elim ?_
      obtain ⟨⟨u, w⟩, hp, hw⟩ := List.mem_map.mp hsnd
      have hu_mem : u ∈ B ∨ u ∈ L.map Prod.snd := by
        have hmem : u ∈ B ∪ {v | v ∈ L.map Prod.snd} := hL.2.symm ▸ Set.mem_univ u; exact hmem
      have hc' : IsForcingChain B L (u :: c) := ⟨List.cons_ne_nil _ _, hu_mem, by
        cases c with
        | nil => exact absurd rfl hc
        | cons w' t => exact List.isChain_cons_cons.mpr ⟨(by simpa using hw : w = w') ▸ hp, hchain⟩⟩
      have hlen := congrArg List.length (hmax (u :: c) hc' (List.sublist_cons_self u c))
      simp at hlen
    have hlast : c.getLast hc ∉ L.map Prod.fst := fun hmem ↦ by
      obtain ⟨⟨z, w⟩, hp, hz⟩ := List.mem_map.mp hmem
      have hc' : IsForcingChain B L (c ++ [w]) := ⟨List.append_ne_nil_of_left_ne_nil hc [w],
        by rw [List.head_append_of_ne_nil hc]; exact Or.inl hheadB,
        hchain.append (List.isChain_singleton w) fun x hx y hy ↦ by
          rw [List.getLast?_eq_some_getLast hc, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hx; subst hy; exact (by simpa using hz : z = c.getLast hc) ▸ hp⟩
      have hlen := congrArg List.length (hmax (c ++ [w]) hc' (List.sublist_append_left c [w]))
      simp at hlen
    exact ⟨hc, hheadB, hchain, hlast⟩
  · rintro ⟨hc, hheadB, hchain, hlast⟩
    refine ⟨⟨hc, Or.inl hheadB, hchain⟩, fun c' ⟨hc', _, hchain'⟩ hsub ↦ ?_⟩
    have htail_snd : ∀ {d' : List V}, d'.IsChain (fun u v ↦ (u, v) ∈ L) →
        ∀ x ∈ d'.tail, x ∈ L.map Prod.snd := by
      intro d' hc' x hx; induction d' with
      | nil => simp at hx
      | cons a t ih =>
        cases t with
        | nil => simp at hx
        | cons b t' =>
          rcases List.mem_cons.mp hx with rfl | hxt'
          · exact List.mem_map_of_mem (f := Prod.snd) (List.isChain_cons_cons.mp hc').1
          · exact ih (List.isChain_cons_cons.mp hc').2 hxt'
    have hhead_eq : c.head hc = c'.head hc' := by
      have hmem : c.head hc ∈ c' := hsub.subset (List.head_mem hc)
      rw [← List.cons_head_tail hc'] at hmem
      exact (List.mem_cons.mp hmem).elim id fun ht ↦
        absurd (htail_snd hchain' _ ht) (Set.disjoint_left.mp hL.disjoint_targets hheadB)
    have hnodup' : c'.Nodup := chain_pairwise_ne hL.1 hchain'
    clear hheadB htail_snd
    suffices h_sub : ∀ {d d' : List V} (hd : d ≠ []) (hd' : d' ≠ []),
        d.IsChain (fun u v ↦ (u, v) ∈ L) → d'.IsChain (fun u v ↦ (u, v) ∈ L) →
        d.getLast hd ∉ L.map Prod.fst → d.head hd = d'.head hd' →
        d.Sublist d' → d'.Nodup → d = d' from
      h_sub hc hc' hchain hchain' hlast hhead_eq hsub hnodup'
    intro d; induction d with
    | nil => intro d' hd; exact absurd rfl hd
    | cons a t ih =>
      intro d' _ hd' hc_d hc_d' hlast_nf hhead_eq hsub_dd' hnodup_d'
      cases d' with
      | nil => exact absurd rfl hd'
      | cons a' t' =>
        simp only [List.head_cons] at hhead_eq; subst hhead_eq
        have hsub_tail : t.Sublist t' := by
          rcases hsub_dd' with _ | ⟨_, hsub_rest⟩ | ⟨_, hsub_eq⟩
          · exact absurd (hsub_rest.subset List.mem_cons_self) (List.nodup_cons.mp hnodup_d').1
          · exact hsub_eq
        cases t with
        | nil =>
          cases t' with
          | nil => rfl
          | cons b' t'' =>
            exact absurd (List.mem_map_of_mem (f := Prod.fst)
              (List.isChain_cons_cons.mp hc_d').1) (by simpa using hlast_nf)
        | cons b t₁ =>
          cases t' with
          | nil => simp at hsub_tail
          | cons b' t₁' =>
            have hbb' : b = b' := IsForcingSeq.eq_of_fst_eq hL.1
              (List.isChain_cons_cons.mp hc_d).1 (List.isChain_cons_cons.mp hc_d').1
            subst hbb'; congr 1
            exact ih (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
              (List.isChain_cons_cons.mp hc_d).2 (List.isChain_cons_cons.mp hc_d').2
              (by simpa using hlast_nf) rfl hsub_tail (List.nodup_cons.mp hnodup_d').2

private lemma exists_chain_from_initial {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : IsCompleteForcingSeq G B L) (z : V) :
    ∃ (c : List V) (hc : c ≠ []),
      c.head hc ∈ B ∧ c.IsChain (fun u v ↦ (u, v) ∈ L) ∧ c.getLast hc = z := by
  classical
  suffices h : ∀ n (y : V), (∀ i : Fin L.length, L[i].2 = y → i.1 < n) →
      ∃ (c : List V) (hc : c ≠ []),
        c.head hc ∈ B ∧ c.IsChain (fun u v ↦ (u, v) ∈ L) ∧ c.getLast hc = y from
    h L.length z fun i _ ↦ i.2
  intro n; induction n with
  | zero =>
    intro y hy
    have hyB : y ∈ B := by
      rcases hL.2.symm ▸ Set.mem_univ y with hB | hsnd
      · exact hB
      · obtain ⟨⟨u, v⟩, hp, rfl⟩ := List.mem_map.mp hsnd
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hp
        exact absurd (hy ⟨i, hi⟩ (by simp [heq])) (Nat.not_lt_zero _)
    exact ⟨[y], List.cons_ne_nil _ _, hyB, List.isChain_singleton y, rfl⟩
  | succ n ih =>
    intro y hy; by_cases hyB : y ∈ B
    · exact ⟨[y], List.cons_ne_nil _ _, hyB, List.isChain_singleton y, rfl⟩
    · have hsnd : y ∈ L.map Prod.snd := (hL.2.symm ▸ Set.mem_univ y).resolve_left hyB
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := List.mem_map.mp hsnd; dsimp only at hp ⊢
      obtain ⟨i, hi_eq, hlt⟩ := IsForcingSeq.indexOf_fst_lt_of_mem hL.1 hp
      obtain ⟨c, hc, hheadB, hchain, hlast⟩ := ih u fun j hju ↦
        Nat.lt_of_lt_of_le (hlt j hju) (Nat.le_of_lt_succ (hy i (by simp [hi_eq])))
      refine ⟨c ++ [v], List.append_ne_nil_of_left_ne_nil hc [v],
        by rwa [List.head_append_of_ne_nil hc], ?_, List.getLast_concat⟩
      refine hchain.append (List.isChain_singleton v) fun a ha b hb ↦ ?_
      rw [List.getLast?_eq_some_getLast hc, Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst ha; subst hb; rw [hlast]; exact hp

/-- For a complete forcing sequence `L` from `B`, the set of terminal vertices of all maximal
forcing chains equals `Set.univ \ {u | u ∈ L.map Prod.fst}`. -/
theorem IsCompleteForcingSeq.terminalVertices_eq_compl_map_fst {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : IsCompleteForcingSeq G B L) :
    {z : V | ∃ (c : List V) (hc : c ≠ []), IsMaximalForcingChain B L c ∧ c.getLast hc = z} =
      Set.univ \ {u | u ∈ L.map Prod.fst} := by
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, hmax, rfl⟩
    obtain ⟨_, _, _, hlast⟩ := (hL.isMaximalForcingChain_iff c).mp hmax; exact hlast
  · intro hz; obtain ⟨c, hc, hheadB, hchain, hlast⟩ := exists_chain_from_initial hL z
    exact ⟨c, hc, (hL.isMaximalForcingChain_iff c).mpr ⟨hc, hheadB, hchain, hlast ▸ hz⟩, hlast⟩

/-- `Z` is a **zero forcing reversal** of `B` in `G` if `B` is a zero forcing set and `Z` is the
set of terminal vertices of all maximal forcing chains of some complete forcing sequence from `B`.
-/
def IsZeroForcingReversal (G : SimpleGraph V) (B Z : Set V) : Prop :=
  G.IsZeroForcingSet B ∧ ∃ L : List (V × V), IsCompleteForcingSeq G B L ∧
    Z = {z : V | ∃ (c : List V) (hc : c ≠ []), IsMaximalForcingChain B L c ∧ c.getLast hc = z}

lemma isZeroForcingReversal_def (G : SimpleGraph V) (B Z : Set V) :
    IsZeroForcingReversal G B Z =
      (G.IsZeroForcingSet B ∧ ∃ L : List (V × V), IsCompleteForcingSeq G B L ∧
        Z = {z : V | ∃ (c : List V) (hc : c ≠ []),
          IsMaximalForcingChain B L c ∧ c.getLast hc = z}) := by rfl

@[simp, grind =]
lemma isZeroForcingReversal_iff (G : SimpleGraph V) (B Z : Set V) :
    IsZeroForcingReversal G B Z ↔
      G.IsZeroForcingSet B ∧ ∃ L : List (V × V), IsCompleteForcingSeq G B L ∧
        Z = {z : V | ∃ (c : List V) (hc : c ≠ []),
          IsMaximalForcingChain B L c ∧ c.getLast hc = z} := Iff.rfl

/-- Characterization of `Papers.arxiv_2510_02211.IsZeroForcingReversal` via the complement of
    forcing vertices
in a complete forcing sequence. -/
theorem isZeroForcingReversal_iff_exists_compl_map_fst (G : SimpleGraph V) (B Z : Set V) :
    IsZeroForcingReversal G B Z ↔
      ∃ L : List (V × V), IsCompleteForcingSeq G B L ∧
        Z = Set.univ \ {u | u ∈ L.map Prod.fst} := by
  rw [isZeroForcingReversal_iff]
  constructor
  · rintro ⟨_, L, hL, hZ⟩; exact ⟨L, hL, hZ.trans hL.terminalVertices_eq_compl_map_fst⟩
  · rintro ⟨L, hL, hZ⟩
    exact ⟨hL.isZeroForcingSet, L, hL, hZ.trans hL.terminalVertices_eq_compl_map_fst.symm⟩

/-- Every zero forcing set on a finite graph admits a zero forcing reversal. -/
theorem IsZeroForcingSet.exists_isZeroForcingReversal [Finite V] {G : SimpleGraph V} {B : Set V}
    (hB : G.IsZeroForcingSet B) : ∃ Z : Set V, IsZeroForcingReversal G B Z := by
  obtain ⟨L, hL⟩ := IsZeroForcingSet.exists_isCompleteForcingSeq hB
  exact ⟨Set.univ \ {u | u ∈ L.map Prod.fst},
    (isZeroForcingReversal_iff_exists_compl_map_fst G B _).mpr ⟨L, hL, rfl⟩⟩

/-- **Reversal of a Complete Forcing Sequence** (`L.reverse.map Prod.swap`):
if `L` is a complete forcing sequence from `B` in `G` and `Z = Set.univ \ {u | u ∈ L.map Prod.fst}`,
then `L.reverse.map Prod.swap` is a complete forcing sequence from `Z`, its forcing vertices are
`(L.map Prod.snd).reverse` (all lying in `Set.univ \ B`), and the complement of its forcing
vertices is `B`. -/
theorem IsCompleteForcingSeq.reverse_swap {G : SimpleGraph V} {B Z : Set V} {L : List (V × V)}
    (hL : IsCompleteForcingSeq G B L) (hZ : Z = Set.univ \ {u | u ∈ L.map Prod.fst}) :
    IsCompleteForcingSeq G Z (L.reverse.map Prod.swap) ∧
      (L.reverse.map Prod.swap).map Prod.fst = (L.map Prod.snd).reverse ∧
      {u | u ∈ (L.reverse.map Prod.swap).map Prod.fst} ⊆ Set.univ \ B ∧
      Set.univ \ {u | u ∈ (L.reverse.map Prod.swap).map Prod.fst} = B := by
  have hmap_fst : (L.reverse.map Prod.swap).map Prod.fst = (L.map Prod.snd).reverse := by
    rw [List.map_map, ← List.map_reverse]; rfl
  have hmap_snd : (L.reverse.map Prod.swap).map Prod.snd = (L.map Prod.fst).reverse := by
    rw [List.map_map, ← List.map_reverse]; rfl
  have hsub_compl : {u | u ∈ (L.reverse.map Prod.swap).map Prod.fst} ⊆ Set.univ \ B := by
    rw [hmap_fst]; intro u hu; simp only [Set.mem_ofPred_eq, List.mem_reverse] at hu
    exact ⟨Set.mem_univ u, fun huB ↦ Set.disjoint_left.mp hL.disjoint_targets huB hu⟩
  have hcompl_eq : Set.univ \ {u | u ∈ (L.reverse.map Prod.swap).map Prod.fst} = B := by
    rw [hmap_fst]; ext x
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, List.mem_reverse]
    exact ⟨fun hx ↦ (hL.2.symm ▸ Set.mem_univ x).resolve_right hx,
      fun hxB hxsnd ↦ Set.disjoint_left.mp hL.disjoint_targets hxB hxsnd⟩
  have huniv_Z : Z ∪ {v | v ∈ (L.reverse.map Prod.swap).map Prod.snd} = Set.univ := by
    rw [hZ, hmap_snd]; ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq,
      List.mem_reverse]
    tauto
  let L' := L.reverse.map Prod.swap
  have hlen : L'.length = L.length := by simp [L']
  have hpref : ∀ k ≤ L.length,
      forcingPrefix Z L' k = Set.univ \ {u | u ∈ (L.take (L.length - k)).map Prod.fst} := by
    intro k hk; ext x
    simp only [mem_forcingPrefix, hZ, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, L',
      List.map_take, hmap_snd]
    have hrev_take : ((L.map Prod.fst).reverse).take k =
        ((L.map Prod.fst).drop (L.length - k)).reverse := by rw [List.take_reverse, List.length_map]
    rw [hrev_take, List.mem_reverse, ← List.map_drop, ← List.map_take]
    refine ⟨?_, fun hnot_take ↦ ?_⟩
    · rintro (hnot_all | hdrop) htake
      · exact hnot_all ((List.mem_map.mp htake).elim fun p ⟨hp, hp_eq⟩ ↦
          List.mem_map.mpr ⟨p, List.take_subset _ _ hp, hp_eq⟩)
      · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp htake
        obtain ⟨p₂, hp₂, heq⟩ := List.mem_map.mp hdrop
        obtain ⟨j₁, hj₁, rfl⟩ := List.mem_take_iff_getElem.mp hp₁
        obtain ⟨j₂, hj₂, rfl⟩ := List.mem_drop_iff_getElem.mp hp₂
        have hj₁_lt : j₁ < L.length - k := (lt_min_iff.mp hj₁).1
        have hj₂_lt : L.length - k + j₂ < L.length := by omega
        have heq_idx : j₁ = L.length - k + j₂ := Fin.val_eq_of_eq <|
          (List.nodup_iff_injective_getElem.mp (IsForcingSeq.nodup_map_fst hL.1))
            (a₁ := ⟨j₁, by simp; omega⟩) (a₂ := ⟨L.length - k + j₂, by simp; omega⟩)
            (by simpa [List.getElem_map] using heq.symm)
        omega
    · by_cases hmem : x ∈ L.map Prod.fst
      · refine Or.inr ?_
        rw [← List.take_append_drop (L.length - k) L, List.map_append, List.mem_append] at hmem
        exact hmem.resolve_left hnot_take
      · exact Or.inl hmem
  have hseq : G.IsForcingSeq Z L' := by
    intro k; have hklt : k.1 < L.length := hlen ▸ k.2
    let m : ℕ := L.length - 1 - k.1
    have hm_lt : m < L.length := by omega
    have hmk : L.length - k.1 = m + 1 := by omega
    have hget : L'[k.1] = (L[m].2, L[m].1) := by
      simp [L', List.getElem_map, List.getElem_reverse, Prod.swap,
        show L.length - 1 - k.1 = m from rfl]
    rw [Fin.getElem_fin, hget, hpref k.1 hklt.le, hmk]
    have hzf_m := hL.1 ⟨m, hm_lt⟩
    refine ⟨?_, ?_, hzf_m.2.2.1.symm, fun w hadj hw_not ↦ ?_⟩
    · refine ⟨Set.mem_univ _, fun hmem ↦ ?_⟩
      obtain ⟨_, hp, heq⟩ := List.mem_map.mp hmem
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hp
      have hj_le : j ≤ m := by have := (lt_min_iff.mp hj).1; omega
      rcases eq_or_lt_of_le hj_le with rfl | hj_lt
      · exact G.ne_of_adj hzf_m.2.2.1 heq
      · have hin : L[j].1 ∈ forcingPrefix B L m := forcingPrefix_mono B L hj_lt.le
          (hL.1 ⟨j, by have := (lt_min_iff.mp hj).2; omega⟩).1
        have hEq : L[m].2 = L[j].1 := heq.symm
        exact hzf_m.2.1 (hEq ▸ hin)
    · simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, not_not]
      exact List.mem_map.mpr ⟨L[m], List.mem_take_iff_getElem.mpr ⟨m, by omega, rfl⟩, rfl⟩
    · simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, not_not] at hw_not
      obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hw_not
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hp
      have hj_le : j ≤ m := by have := (lt_min_iff.mp hj).1; omega
      rcases eq_or_lt_of_le hj_le with rfl | hj_lt
      · rfl
      · exfalso
        have hj_ltL : j < L.length := (lt_min_iff.mp hj).2
        have hj_lt_m : j < m := hj_lt
        have heq_snd : L[m].2 = L[j].2 := (hL.1 ⟨j, hj_ltL⟩).2.2.2 L[m].2 hadj.symm
          fun hmem ↦ hzf_m.2.1 (forcingPrefix_mono B L hj_lt_m.le hmem)
        exact hzf_m.2.1 (Or.inr <| List.mem_map.mpr
          ⟨L[j], List.mem_take_iff_getElem.mpr ⟨j, lt_min hj_lt_m hj_ltL, rfl⟩, heq_snd.symm⟩)
  exact ⟨⟨hseq, huniv_Z⟩, hmap_fst, hsub_compl, hcompl_eq⟩

/-- **Reversal Theorem (Barioli et al. 2010), Part 1**: every zero forcing reversal `Z` of a zero
forcing set `B` is itself a zero forcing set of `G`. -/
theorem IsZeroForcingReversal.isZeroForcingSet {G : SimpleGraph V} {B Z : Set V}
    (h : IsZeroForcingReversal G B Z) : G.IsZeroForcingSet Z := by
  obtain ⟨L, hL, hZ⟩ := (isZeroForcingReversal_iff_exists_compl_map_fst G B Z).mp h
  exact (hL.reverse_swap hZ).1.isZeroForcingSet

/-- **Reversal Theorem (Barioli et al. 2010), Part 2**: symmetry of zero forcing reversals —
if `Z` is a reversal of `B`, then `B` is a reversal of `Z`. -/
theorem IsZeroForcingReversal.symm {G : SimpleGraph V} {B Z : Set V}
    (h : IsZeroForcingReversal G B Z) : IsZeroForcingReversal G Z B := by
  obtain ⟨L, hL, hZ⟩ := (isZeroForcingReversal_iff_exists_compl_map_fst G B Z).mp h
  obtain ⟨hL', _, _, hB⟩ := hL.reverse_swap hZ
  exact (isZeroForcingReversal_iff_exists_compl_map_fst G Z B).mpr ⟨_, hL', hB.symm⟩

/-- Every zero forcing reversal of `B` on a finite graph has the same cardinality as `B`. -/
theorem IsZeroForcingReversal.ncard_eq [Finite V] {G : SimpleGraph V} {B Z : Set V}
    (h : IsZeroForcingReversal G B Z) : Z.ncard = B.ncard := by
  classical
  obtain ⟨L, hL, hZ⟩ := (isZeroForcingReversal_iff_exists_compl_map_fst G B Z).mp h
  have hcard_fst : ({u | u ∈ L.map Prod.fst} : Set V).ncard = L.length := by
    rw [show ({u | u ∈ L.map Prod.fst} : Set V) = ((L.map Prod.fst).toFinset : Set V) by ext; simp,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup
    (IsForcingSeq.nodup_map_fst hL.1), List.length_map]
  have hcard_snd : ({v | v ∈ L.map Prod.snd} : Set V).ncard = L.length := by
    rw [show ({v | v ∈ L.map Prod.snd} : Set V) = ((L.map Prod.snd).toFinset : Set V) by ext; simp,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hL.nodup_map_snd, List.length_map]
  have hB_add : B.ncard + L.length = Nat.card V := by
    rw [← hcard_snd, ← Set.ncard_union_eq hL.disjoint_targets (Set.toFinite _) (Set.toFinite _),
      hL.2, Set.ncard_univ]
  have hZ_add : Z.ncard + L.length = Nat.card V := by
    rw [hZ, ← hcard_fst,
      Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ]
  omega
end Reversals

/-! ### 5. Twin / Fort Intersection Lemma -/

section TwinFort
variable {V : Type*}

/-- If `B` is a zero forcing set of a finite graph `G` and two distinct vertices `u ≠ v` have the
same neighbors outside `{u, v}` (`N(u) \ {v} = N(v) \ {u}`), then `B` intersects `{u, v}`. -/
theorem IsZeroForcingSet.inter_pair_nonempty_of_neighborSet_sdiff_eq [Finite V]
    {G : SimpleGraph V} {B : Set V} (hB : G.IsZeroForcingSet B) {u v : V} (hne : u ≠ v)
    (hN : G.neighborSet u \ {v} = G.neighborSet v \ {u}) : (B ∩ {u, v}).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : B ⊆ Set.univ \ {u, v} := fun x hxB ↦
    ⟨Set.mem_univ x, fun hxuv ↦ Set.notMem_empty x (hemp ▸ ⟨hxB, hxuv⟩)⟩
  obtain ⟨L, hseq, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet (hB.mono hsub)
  have hu_mem : u ∈ L.map Prod.snd := (huniv.symm ▸ Set.mem_univ u).resolve_left (by simp)
  have hv_mem : v ∈ L.map Prod.snd := (huniv.symm ▸ Set.mem_univ v).resolve_left (by simp)
  obtain ⟨p_u, hpu, hequ⟩ := List.mem_map.mp hu_mem
  obtain ⟨p_v, hpv, heqv⟩ := List.mem_map.mp hv_mem
  obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hpu
  obtain ⟨iv, hiv, rfl⟩ := List.getElem_of_mem hpv
  have hij_ne : iu ≠ iv := fun heq ↦ hne (hequ.symm.trans (heq ▸ heqv))
  have h_contra : ∀ (a b : V) (ia ib : ℕ) (hia : ia < L.length) (hib : ib < L.length),
      a ≠ b → G.neighborSet a \ {b} = G.neighborSet b \ {a} →
      L[ia].2 = a → L[ib].2 = b → ia < ib → False := by
    intro a b ia ib hia hib hab hNab ha hb hlt
    have hzf := hseq ⟨ia, hia⟩; simp only [Fin.getElem_fin, ha] at hzf
    have hb_not : b ∉ forcingPrefix (Set.univ \ {u, v}) L ia := by
      have hzf_b := hseq ⟨ib, hib⟩; simp only [Fin.getElem_fin, hb] at hzf_b
      exact fun hmem ↦ hzf_b.2.1 (forcingPrefix_mono _ L hlt.le hmem)
    have hw_mem_b : L[ia].1 ∈ G.neighborSet b \ {a} :=
      hNab ▸ ⟨hzf.2.2.1.symm, fun heq ↦ hb_not (heq ▸ hzf.1)⟩
    exact hab.symm (hzf.2.2.2 b hw_mem_b.1.symm hb_not)
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · exact h_contra u v iu iv hiu hiv hne hN hequ heqv hlt
  · exact h_contra v u iv iu hiv hiu hne.symm hN.symm heqv hequ hgt

/-- **Twin / Fort Lemma**: for any power dominating set `S` of a finite graph `G` and any two
distinct vertices `u ≠ v` satisfying $N(u) \setminus \{v\} = N(v) \setminus \{u\}$, the closed
neighborhood $N[S]$ intersects $\{u, v\}$. -/
theorem IsPowerDominatingSet.setClosedNeighborSet_inter_pair_nonempty [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) {u v : V} (hne : u ≠ v)
    (hN : G.neighborSet u \ {v} = G.neighborSet v \ {u}) :
    (G.setClosedNeighborSet S ∩ {u, v}).Nonempty :=
  IsZeroForcingSet.inter_pair_nonempty_of_neighborSet_sdiff_eq
    hS.isZeroForcingSet_setClosedNeighborSet hne hN
end TwinFort

/-! ### 6. Figure 1 Benchmark -/

section FigOneBenchmark
/-- The 6-vertex benchmark graph on `Fin 6` (`0 = a`, `1 = b`, `2 = c`, `3 = d`, `4 = e`, `5 = f`)
with edges `0–2`, `2–4`, `4–5`, `1–3`, and `3–4`, in which `{0, 1}` is both a power dominating set
and a zero forcing set. -/
def figOneGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y ↦
    (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 5) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 4)

lemma figOneGraph_def :
    figOneGraph = SimpleGraph.fromRel fun x y ↦
      (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 5) ∨
        (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 4) := by
  rfl

@[simp, grind =]
lemma figOneGraph_adj (u v : Fin 6) :
    figOneGraph.Adj u v ↔
      u ≠ v ∧ (((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨
          (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 4)) ∨
        ((v = 0 ∧ u = 2) ∨ (v = 2 ∧ u = 4) ∨ (v = 4 ∧ u = 5) ∨
          (v = 1 ∧ u = 3) ∨ (v = 3 ∧ u = 4))) := by simp [figOneGraph]

private lemma figOneGraph_adj_iff_mem (u v : Fin 6) :
    figOneGraph.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ [(0, 2), (2, 4), (4, 5), (1, 3), (3, 4)] ∨
      (v, u) ∈ [(0, 2), (2, 4), (4, 5), (1, 3), (3, 4)]) := by
  simp only [figOneGraph_adj, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]

/-- In `figOneGraph`, $P^1(\{0, 1\}) = \{0, 1, 2, 3\}$. -/
theorem figOneGraph_powerDomSeq_one :
    powerDomSeq figOneGraph ({0, 1} : Set (Fin 6)) 1 = {0, 1, 2, 3} := by
  ext v; simp only [powerDomSeq_one, mem_setClosedNeighborSet, Set.mem_insert_iff,
    Set.mem_singleton_iff, figOneGraph_adj_iff_mem]; fin_cases v <;> decide

/-- In `figOneGraph`, $P^2(\{0, 1\}) = \{0, 1, 2, 3, 4\}$. -/
theorem figOneGraph_powerDomSeq_two :
    powerDomSeq figOneGraph ({0, 1} : Set (Fin 6)) 2 = {0, 1, 2, 3, 4} := by
  rw [powerDomSeq_add_one_of_pos figOneGraph _ le_rfl, figOneGraph_powerDomSeq_one]
  ext v; simp only [mem_zeroForcingStep, zeroForces_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, figOneGraph_adj_iff_mem]; fin_cases v <;> simp +decide

/-- In `figOneGraph`, $P^3(\{0, 1\}) = V(G)$. -/
theorem figOneGraph_powerDomSeq_three :
    powerDomSeq figOneGraph ({0, 1} : Set (Fin 6)) 3 = Set.univ := by
  rw [powerDomSeq_add_one_of_pos figOneGraph _ (by omega : 1 ≤ 2), figOneGraph_powerDomSeq_two]
  ext v; simp only [mem_zeroForcingStep, zeroForces_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_univ, iff_true, figOneGraph_adj_iff_mem]
  fin_cases v <;> simp +decide

/-- In `figOneGraph`, `{0, 1}` is a power dominating set. -/
theorem figOneGraph_isPowerDominatingSet :
    IsPowerDominatingSet figOneGraph ({0, 1} : Set (Fin 6)) := by
  rw [isPowerDominatingSet_iff]; refine Set.eq_univ_of_univ_subset ?_
  rw [← figOneGraph_powerDomSeq_three]; exact powerDomSeq_subset_powerDomClosure figOneGraph _ 3

/-- In `figOneGraph`, $L^1(\{0, 1\}) = \{2, 3\}$. -/
theorem figOneGraph_liveSet_one : liveSet figOneGraph ({0, 1} : Set (Fin 6)) 1 = {2, 3} := by
  rw [liveSet_one_eq_powerDomSeq_one_sdiff figOneGraph, figOneGraph_powerDomSeq_one]
  ext v; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases v <;> decide

private lemma figOneGraph_propagatingVertices_one :
    propagatingVertices figOneGraph (powerDomSeq figOneGraph ({0, 1} : Set (Fin 6)) 1) =
      {2, 3} := by
  rw [figOneGraph_powerDomSeq_one]; ext u
  simp only [mem_propagatingVertices, zeroForces_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    figOneGraph_adj_iff_mem]
  fin_cases u <;> first
    | (simp +decide; done)
    | exact iff_of_true ⟨by simp, ⟨4, by simp +decide⟩⟩ (by simp)

/-- In `figOneGraph`, $L^2(\{0, 1\}) = \{4\}$. -/
theorem figOneGraph_liveSet_two : liveSet figOneGraph ({0, 1} : Set (Fin 6)) 2 = {4} := by
  rw [liveSet_succ_succ figOneGraph _ 0, figOneGraph_liveSet_one,
    figOneGraph_propagatingVertices_one, figOneGraph_powerDomSeq_two, figOneGraph_powerDomSeq_one]
  ext v; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases v <;> decide

private lemma figOneGraph_propagatingVertices_two :
    propagatingVertices figOneGraph (powerDomSeq figOneGraph ({0, 1} : Set (Fin 6)) 2) =
      {4} := by
  rw [figOneGraph_powerDomSeq_two]; ext u
  simp only [mem_propagatingVertices, zeroForces_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    figOneGraph_adj_iff_mem]
  fin_cases u <;> first
    | (simp +decide; done)
    | exact iff_of_true ⟨by simp, ⟨5, by simp +decide⟩⟩ (by simp)

/-- In `figOneGraph`, $L^3(\{0, 1\}) = \{5\}$. -/
theorem figOneGraph_liveSet_three : liveSet figOneGraph ({0, 1} : Set (Fin 6)) 3 = {5} := by
  rw [liveSet_succ_succ figOneGraph _ 1, figOneGraph_liveSet_two,
    figOneGraph_propagatingVertices_two, figOneGraph_powerDomSeq_three, figOneGraph_powerDomSeq_two]
  ext v; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
    Set.mem_singleton_iff]; fin_cases v <;> decide

private lemma figOneGraph_isCompleteForcingSeq_first :
    IsCompleteForcingSeq figOneGraph ({0, 1} : Set (Fin 6)) [(0, 2), (1, 3), (2, 4), (4, 5)] := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp +decide [Fin.getElem_fin, zeroForces_iff, mem_forcingPrefix,
      Set.mem_insert_iff, Set.mem_singleton_iff, List.take, List.map, List.mem_cons,
      List.not_mem_nil, or_false]
  · ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      List.map, List.mem_cons, List.not_mem_nil, or_false, Set.mem_univ, iff_true]
    fin_cases v <;> decide

private lemma figOneGraph_isCompleteForcingSeq_second :
    IsCompleteForcingSeq figOneGraph ({0, 1} : Set (Fin 6)) [(0, 2), (1, 3), (3, 4), (4, 5)] := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp +decide [Fin.getElem_fin, zeroForces_iff, mem_forcingPrefix,
      Set.mem_insert_iff, Set.mem_singleton_iff, List.take, List.map, List.mem_cons,
      List.not_mem_nil, or_false]
  · ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      List.map, List.mem_cons, List.not_mem_nil, or_false, Set.mem_univ, iff_true]
    fin_cases v <;> decide

/-- In `figOneGraph`, `{0, 1}` is also a zero forcing set. -/
theorem figOneGraph_isZeroForcingSet : figOneGraph.IsZeroForcingSet ({0, 1} : Set (Fin 6)) :=
  figOneGraph_isCompleteForcingSeq_first.isZeroForcingSet

/-- In `figOneGraph`, `{5, 3}` (`{f, d}`) is a zero forcing reversal of `{0, 1}` (`{a, b}`). -/
theorem figOneGraph_isZeroForcingReversal_five_three :
    IsZeroForcingReversal figOneGraph ({0, 1} : Set (Fin 6)) {5, 3} := by
  rw [isZeroForcingReversal_iff_exists_compl_map_fst figOneGraph]
  refine ⟨[(0, 2), (1, 3), (2, 4), (4, 5)], figOneGraph_isCompleteForcingSeq_first, ?_⟩
  ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_univ,
    true_and, Set.mem_ofPred_eq, List.map, List.mem_cons, List.not_mem_nil, or_false]
  fin_cases v <;> decide

/-- In `figOneGraph`, `{5, 2}` (`{f, c}`) is a zero forcing reversal of `{0, 1}` (`{a, b}`). -/
theorem figOneGraph_isZeroForcingReversal_five_two :
    IsZeroForcingReversal figOneGraph ({0, 1} : Set (Fin 6)) {5, 2} := by
  rw [isZeroForcingReversal_iff_exists_compl_map_fst figOneGraph]
  refine ⟨[(0, 2), (1, 3), (3, 4), (4, 5)], figOneGraph_isCompleteForcingSeq_second, ?_⟩
  ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_univ,
    true_and, Set.mem_ofPred_eq, List.map, List.mem_cons, List.not_mem_nil, or_false]
  fin_cases v <;> decide
end FigOneBenchmark
end Papers.arxiv_2510_02211
