module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.Resolutions
public import Papers.arxiv_2511_20771.TreeExtension

/-!
# Soft Pseudo-Embeddings: Path Utilities and Forward Direction of Lemma 1

Structural lemmas for `EventuallyArcDisjointList` and `DirPath`, together with the forward
direction of Lemma 1 (`lem:sdiffspe`): every soft display of `T*` by `N*` yields a soft
pseudo-embedding of `T` into `N` whose top arc `(ρ_T, root(T*))` starts with `(ρ_N, root(N*))`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-! ### `EventuallyArcDisjointList` and `DirPath` Structural Lemmas -/

/-- `EventuallyArcDisjointList` is symmetric. -/
theorem EventuallyArcDisjointList.symm {p q : List V} (h : EventuallyArcDisjointList p q) :
    EventuallyArcDisjointList q p := by
  induction h with
  | disjoint hp hq hne hdisj => exact .disjoint hq hp hne.symm hdisj.symm
  | cons _ ih => exact .cons ih

/-- Both lists in `EventuallyArcDisjointList` have length at least `2` and are distinct. -/
theorem EventuallyArcDisjointList.length_and_ne {p q : List V} (h : EventuallyArcDisjointList p q) :
    2 ≤ p.length ∧ 2 ≤ q.length ∧ p ≠ q := by
  induction h with
  | disjoint hp hq hne _ => exact ⟨hp, hq, hne⟩
  | cons _ ih =>
    obtain ⟨hp, hq, hne⟩ := ih
    exact ⟨by simp; omega, by simp; omega, fun heq => hne (List.cons.inj heq).2⟩

/-- If `EventuallyArcDisjointList p q` and `p.head? ≠ q.head?`, then `p` and `q` are
arc-disjoint. -/
theorem EventuallyArcDisjointList.disjoint_of_head_ne {p q : List V}
    (h : EventuallyArcDisjointList p q) (hne : p.head? ≠ q.head?) :
    Disjoint (p.zip p.tail).toFinset (q.zip q.tail).toFinset := by
  cases h with
  | disjoint _ _ _ hdisj => exact hdisj
  | cons _ => exact absurd rfl hne

/-- If `EventuallyArcDisjointList (v :: p) (v :: q)` and `p.length ≥ 2`, `q.length ≥ 2`, and
`p, q` are not arc-disjoint, or simply `v :: p` and `v :: q` share their first arc (meaning
`p.head? = q.head?` with `p, q` nonempty), then `EventuallyArcDisjointList p q`. -/
theorem EventuallyArcDisjointList.of_cons_same_firstArc {v : V} {p q : List V}
    (h : EventuallyArcDisjointList (v :: p) (v :: q)) (hp : 2 ≤ p.length) (hq : 2 ≤ q.length)
    (hhead : p.head? = q.head?) : EventuallyArcDisjointList p q := by
  cases h with
  | cons h' => exact h'
  | disjoint _ _ _ hdisj =>
    exfalso
    cases p with
    | nil => simp at hp
    | cons a p' =>
      cases q with
      | nil => simp at hq
      | cons b q' =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hmem1 : (v, a) ∈ ((v :: a :: p').zip (v :: a :: p').tail).toFinset := by simp
        have hmem2 : (v, a) ∈ ((v :: a :: q').zip (v :: a :: q').tail).toFinset := by simp
        exact Finset.disjoint_left.mp hdisj hmem1 hmem2

/-- Two eventually arc-disjoint nodup paths cannot share an arc `(v, w)` after entering `v` via
distinct arcs `(u₁, v)` and `(u₂, v)`. -/
theorem EventuallyArcDisjointList.not_mem_after_diff_pred {p q : List V}
    (h : EventuallyArcDisjointList p q) (hp : p.Nodup) (hq : q.Nodup)
    {u₁ u₂ v w : V} (h1 : (u₁, v) ∈ p.zip p.tail) (h2 : (u₂, v) ∈ q.zip q.tail)
    (hne : u₁ ≠ u₂) (hvw : (v, w) ∈ p.zip p.tail) :
    (v, w) ∉ q.zip q.tail := by
  induction h with
  | disjoint _ _ _ hdisj =>
    intro hvwq
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hvw) (List.mem_toFinset.mpr hvwq)
  | @cons x p' q' h' ih =>
    intro hvwq
    have hxnp : x ∉ p' := (List.nodup_cons.mp hp).1
    have hxnq : x ∉ q' := (List.nodup_cons.mp hq).1
    have hp' : p'.Nodup := (List.nodup_cons.mp hp).2
    have hq' : q'.Nodup := (List.nodup_cons.mp hq).2
    have hvx : v ≠ x := by
      rintro rfl
      exact hxnp (List.of_mem_zip h1).2
    cases p' with
    | nil => simp at h1
    | cons a ps =>
      cases q' with
      | nil => simp at h2
      | cons b qs =>
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
          at h1 h2 hvw hvwq
        have hvw_p : (v, w) ∈ (a :: ps).zip (a :: ps).tail :=
          hvw.resolve_left fun ⟨hv, _⟩ => hvx hv
        have hvw_q : (v, w) ∈ (b :: qs).zip (b :: qs).tail :=
          hvwq.resolve_left fun ⟨hv, _⟩ => hvx hv
        rcases h1 with ⟨rfl, hav⟩ | h1'
        · rcases h2 with ⟨hxu, _⟩ | h2'
          · exact hne hxu.symm
          · have hab : a ≠ b := by
              rintro rfl
              exact (List.nodup_cons.mp hq').1 (hav ▸ (List.of_mem_zip h2').2)
            have hdisj := h'.disjoint_of_head_ne (by simp [hab])
            exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hvw_p)
              (List.mem_toFinset.mpr hvw_q)
        · rcases h2 with ⟨rfl, hbv⟩ | h2'
          · have hab : a ≠ b := by
              rintro rfl
              exact (List.nodup_cons.mp hp').1 (hbv ▸ (List.of_mem_zip h1').2)
            have hdisj := h'.disjoint_of_head_ne (by simp [hab])
            exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hvw_p)
              (List.mem_toFinset.mpr hvw_q)
          · exact ih hp' hq' h1' h2' hvw_p hvw_q

/-- Two eventually arc-disjoint nodup paths cannot share the last arc `(u, v)` of one of them. -/
theorem EventuallyArcDisjointList.not_mem_last_arc {p q : List V}
    (h : EventuallyArcDisjointList p q) (hp : p.Nodup) (hq : q.Nodup)
    {u v : V} (hlast : q.getLast? = some v) (h1 : (u, v) ∈ p.zip p.tail)
    (h2 : (u, v) ∈ q.zip q.tail) : False := by
  induction h with
  | disjoint _ _ _ hdisj =>
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
  | @cons x p' q' h' ih =>
    have hxnp : x ∉ p' := (List.nodup_cons.mp hp).1
    have hxnq : x ∉ q' := (List.nodup_cons.mp hq).1
    have hp' : p'.Nodup := (List.nodup_cons.mp hp).2
    have hq' : q'.Nodup := (List.nodup_cons.mp hq).2
    obtain ⟨_, hq'len, _⟩ := h'.length_and_ne
    cases p' with
    | nil =>
      obtain ⟨hp'len, _, _⟩ := h'.length_and_ne
      simp at hp'len
    | cons a ps =>
      cases q' with
      | nil => simp at hq'len
      | cons b qs =>
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h1 h2
        have hq'last : (b :: qs).getLast? = some v := by
          simpa [List.getLast?_cons] using hlast
        rcases h2 with ⟨rfl, rfl⟩ | h2'
        · -- b = v is both the head and the last element of nodup `b :: qs`, so `qs = []`,
          -- contradicting `2 ≤ (b :: qs).length`.
          cases qs with
          | nil => simp at hq'len
          | cons c qs' =>
            have hvm : v ∈ c :: qs' := by
              have hmem := List.mem_of_getLast? (show (c :: qs').getLast? = some v by
                simpa [List.getLast?_cons] using hq'last)
              exact hmem
            exact (List.nodup_cons.mp hq').1 hvm
        · have hux : u ≠ x := by
            rintro rfl
            exact hxnq (List.of_mem_zip h2').1
          have h1' : (u, v) ∈ (a :: ps).zip (a :: ps).tail :=
            h1.resolve_left fun ⟨hu, _⟩ => hux hu
          exact ih hp' hq' hq'last h1' h2'

/-- Every vertex of `P` except `P.last` has an outgoing arc in `P.arcSet`. -/
theorem DirPath.exists_outArc_of_ne_last {D : FinDigraph V} (P : DirPath D) {v : V}
    (hv : v ∈ P.verts) (hne : v ≠ P.last) : ∃ w, (v, w) ∈ P.arcSet := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hv
  have hklt : k + 1 < P.verts.length := by
    by_contra hge
    have heq : k = P.verts.length - 1 := by omega
    exact hne (by rw [← hget]; simp [DirPath.last_eq_getElem, heq])
  refine ⟨P.verts[k + 1], List.mem_toFinset.mpr ?_⟩
  rw [DirPath.arcList_eq_zip_tail, List.mem_iff_getElem]
  refine ⟨k, by simp; omega, ?_⟩
  simp [hget]

/-- Every vertex of `P` except `P.first` has an incoming arc in `P.arcSet`. -/
theorem DirPath.exists_inArc_of_ne_first {D : FinDigraph V} (P : DirPath D) {v : V}
    (hv : v ∈ P.verts) (hne : v ≠ P.first) : ∃ u, (u, v) ∈ P.arcSet := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hv
  have hkpos : 0 < k := by
    by_contra h0
    have heq : k = 0 := by omega
    exact hne (by rw [← hget]; simp [DirPath.first_eq_getElem, heq])
  refine ⟨P.verts[k - 1]'(by omega), List.mem_toFinset.mpr ?_⟩
  rw [DirPath.arcList_eq_zip_tail, List.mem_iff_getElem]
  refine ⟨k - 1, by simp; omega, ?_⟩
  have hk1 : k - 1 + 1 = k := by omega
  simp [hk1, hget]

/-- The last arc of `P` ends at `P.last`. -/
theorem DirPath.exists_lastArc {D : FinDigraph V} (P : DirPath D) :
    ∃ u, (u, P.last) ∈ P.arcSet := by
  have h2 := P.two_le_length
  refine ⟨P.verts[P.verts.length - 2]'(by omega), List.mem_toFinset.mpr ?_⟩
  rw [DirPath.arcList_eq_zip_tail, List.mem_iff_getElem]
  refine ⟨P.verts.length - 2, by simp; omega, ?_⟩
  have hidx : P.verts.length - 2 + 1 = P.verts.length - 1 := by omega
  simp [DirPath.last_eq_getElem, hidx]

omit [DecidableEq V] in
/-- `P.verts.getLast? = some P.last`. -/
theorem DirPath.getLast?_eq_last {D : FinDigraph V} (P : DirPath D) :
    P.verts.getLast? = some P.last := by
  have hne : P.verts ≠ [] := by intro h; have := P.two_le_length; simp [h] at this
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  rfl

omit [DecidableEq V] in
/-- Every vertex of `P` is reached from `P.first` and reaches `P.last` in `D`. -/
theorem DirPath.reaches_of_mem_verts {D : FinDigraph V} (P : DirPath D) {v : V}
    (hv : v ∈ P.verts) : D.Reaches P.first v ∧ D.Reaches v P.last := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨P.reaches_of_idx_le (by have := P.two_le_length; omega) hk (Nat.zero_le _),
    P.reaches_of_idx_le hk (by have := P.two_le_length; omega) (by omega)⟩

omit [DecidableEq V] in
/-- Lift a `DirPath D₁` into `D₂` along a vertex map preserving arcs. -/
@[expose] def DirPath.map {D₁ D₂ : FinDigraph V} (P : DirPath D₁) (f : V → V)
    (hf : ∀ u v, (u, v) ∈ D₁.arcs → (f u, f v) ∈ D₂.arcs) : DirPath D₂ where
  verts := P.verts.map f
  two_le_length := by simp [P.two_le_length]
  chain_arcs := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.getElem_map] at hi ⊢
    exact hf _ _ (List.isChain_iff_getElem.mp P.chain_arcs i hi)

omit [DecidableEq V] in
theorem DirPath.first_map {D₁ D₂ : FinDigraph V} (P : DirPath D₁) (f : V → V)
    (hf : ∀ u v, (u, v) ∈ D₁.arcs → (f u, f v) ∈ D₂.arcs) :
    (P.map f hf).first = f P.first := by simp [DirPath.map, DirPath.first_eq_getElem]

omit [DecidableEq V] in
theorem DirPath.last_map {D₁ D₂ : FinDigraph V} (P : DirPath D₁) (f : V → V)
    (hf : ∀ u v, (u, v) ∈ D₁.arcs → (f u, f v) ∈ D₂.arcs) :
    (P.map f hf).last = f P.last := by simp [DirPath.map, DirPath.last_eq_getElem]

omit [DecidableEq V] in
private theorem zip_tail_map (f : V → V) :
    ∀ l : List V, (l.map f).zip (l.map f).tail = (l.zip l.tail).map fun e => (f e.1, f e.2)
  | [] => rfl
  | [_] => rfl
  | x :: y :: t => by
    simp only [List.map_cons, List.tail_cons, List.zip_cons_cons]
    congr 1
    simpa only [List.map_cons, List.tail_cons] using zip_tail_map f (y :: t)

theorem DirPath.arcSet_map {D₁ D₂ : FinDigraph V} (P : DirPath D₁) (f : V → V)
    (hf : ∀ u v, (u, v) ∈ D₁.arcs → (f u, f v) ∈ D₂.arcs) :
    (P.map f hf).arcSet = P.arcSet.image fun e => (f e.1, f e.2) := by
  ext ⟨a, b⟩
  simp only [DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail, DirPath.map,
    List.mem_toFinset, Finset.mem_image,
    Prod.mk.injEq]
  rw [zip_tail_map f P.verts, List.mem_map]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, Prod.ext_iff.mp h⟩,
    fun ⟨e, he, h⟩ => ⟨e, he, Prod.ext h.1 h.2⟩⟩

theorem EventuallyArcDisjointList.map_injOn {p q : List V} {f : V → V} {S : Set V}
    (h : EventuallyArcDisjointList p q) (hp : ∀ v ∈ p, v ∈ S) (hq : ∀ v ∈ q, v ∈ S)
    (hinj : Set.InjOn f S) : EventuallyArcDisjointList (p.map f) (q.map f) := by
  induction h with
  | @disjoint p q hp2 hq2 hne hdisj =>
    refine .disjoint (by simp [hp2]) (by simp [hq2]) ?_ ?_
    · intro heq
      apply hne
      have hlen : p.length = q.length := by
        have := congrArg List.length heq; simpa using this
      refine List.ext_getElem hlen fun i hi1 hi2 => ?_
      have hfi : f p[i] = f q[i] := by
        have := congrArg (fun l => l[i]?) heq
        simpa [hi1, hi2] using this
      exact hinj (hp _ (List.getElem_mem hi1)) (hq _ (List.getElem_mem hi2)) hfi
    · rw [Finset.disjoint_left]
      intro e he1 he2
      rw [List.mem_toFinset, zip_tail_map, List.mem_map] at he1 he2
      obtain ⟨e1, he1m, hfe1⟩ := he1
      obtain ⟨e2, he2m, hfe2⟩ := he2
      have h1s : e1.1 ∈ S ∧ e1.2 ∈ S :=
        ⟨hp _ (List.of_mem_zip he1m).1, hp _ (List.mem_of_mem_tail (List.of_mem_zip he1m).2)⟩
      have h2s : e2.1 ∈ S ∧ e2.2 ∈ S :=
        ⟨hq _ (List.of_mem_zip he2m).1, hq _ (List.mem_of_mem_tail (List.of_mem_zip he2m).2)⟩
      have heq1 : e1.1 = e2.1 := hinj h1s.1 h2s.1 (congrArg Prod.fst (hfe1.trans hfe2.symm))
      have heq2 : e1.2 = e2.2 := hinj h1s.2 h2s.2 (congrArg Prod.snd (hfe1.trans hfe2.symm))
      have heq : e1 = e2 := Prod.ext heq1 heq2
      exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr he1m)
        (List.mem_toFinset.mpr (heq ▸ he2m))
  | cons _ ih =>
    exact .cons (ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))
      (fun v hv => hq v (List.mem_cons_of_mem _ hv)))

/-! ### Forward Direction of Lemma 1 (`lem:sdiffspe`) -/

/-- Expand a vertex list across an out-split `(v, u), (v, w) ↦ (v, x), (x, u), (x, w)`. -/
private def expandOutSplitList (v u w x : V) : List V → List V
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    if a = v ∧ (b = u ∨ b = w) then
      a :: x :: expandOutSplitList v u w x (b :: rest)
    else
      a :: expandOutSplitList v u w x (b :: rest)

private theorem expandOutSplitList_length_ge (v u w x : V) :
    ∀ l : List V, l.length ≤ (expandOutSplitList v u w x l).length
  | [] => by simp [expandOutSplitList]
  | [_] => by simp [expandOutSplitList]
  | a :: b :: rest => by
    unfold expandOutSplitList
    have ih := expandOutSplitList_length_ge v u w x (b :: rest)
    split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

private theorem expandOutSplitList_head? (v u w x : V) :
    ∀ l : List V, (expandOutSplitList v u w x l).head? = l.head?
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by unfold expandOutSplitList; split_ifs <;> rfl

private theorem expandOutSplitList_getLast? (v u w x : V) :
    ∀ l : List V, (expandOutSplitList v u w x l).getLast? = l.getLast?
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    unfold expandOutSplitList
    have ih := expandOutSplitList_getLast? v u w x (b :: rest)
    obtain ⟨z, hz⟩ : ∃ z, (b :: rest).getLast? = some z :=
      ⟨(b :: rest).getLast (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast _⟩
    rw [hz] at ih
    split_ifs <;> simp [List.getLast?_cons, ih, hz]

private theorem expandOutSplitList_mem (v u w x : V) :
    ∀ {l : List V} {z : V}, z ∈ expandOutSplitList v u w x l → z = x ∨ z ∈ l
  | [], _, h => by simp only [expandOutSplitList, List.not_mem_nil] at h
  | [a], _, h => by
    simp only [expandOutSplitList, List.mem_singleton] at h
    exact Or.inr (List.mem_singleton.mpr h)
  | a :: b :: rest, z, h => by
    unfold expandOutSplitList at h
    split_ifs at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | rfl | h'
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl rfl
      · exact (expandOutSplitList_mem v u w x h').imp id (List.mem_cons_of_mem a)
    · simp only [List.mem_cons] at h
      rcases h with rfl | h'
      · exact Or.inr (List.mem_cons_self ..)
      · exact (expandOutSplitList_mem v u w x h').imp id (List.mem_cons_of_mem a)

private theorem expandOutSplitList_isChain {D D' : FinDigraph V} {v u w x : V}
    (ha' : D'.arcs = insert (v, x) (insert (x, u) (insert (x, w)
      ((D.arcs.erase (v, u)).erase (v, w))))) :
    ∀ {l : List V}, l.IsChain (fun a b => (a, b) ∈ D.arcs) →
      (expandOutSplitList v u w x l).IsChain (fun a b => (a, b) ∈ D'.arcs)
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := expandOutSplitList_isChain ha' hc.2
    have hhd := expandOutSplitList_head? v u w x (b :: rest)
    obtain ⟨t, ht⟩ : ∃ t, expandOutSplitList v u w x (b :: rest) = b :: t := by
      cases h : expandOutSplitList v u w x (b :: rest) with
      | nil => simp only [h, List.head?_nil, List.head?_cons, reduceCtorEq] at hhd
      | cons c cs =>
        simp only [h, List.head?_cons, Option.some.injEq] at hhd
        exact ⟨cs, hhd ▸ rfl⟩
    unfold expandOutSplitList
    rw [ht] at ih ⊢
    split_ifs with hcond
    · rcases hcond with ⟨rfl, rfl | rfl⟩
      · exact List.IsChain.cons_cons (by rw [ha']; simp)
          (List.IsChain.cons_cons (by rw [ha']; simp) ih)
      · exact List.IsChain.cons_cons (by rw [ha']; simp)
          (List.IsChain.cons_cons (by rw [ha']; simp) ih)
    · have hab' : (a, b) ∈ D'.arcs := by
        rw [ha']
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr
            ⟨fun h => hcond ⟨(Prod.ext_iff.mp h).1, Or.inr (Prod.ext_iff.mp h).2⟩,
            Finset.mem_erase.mpr
              ⟨fun h => hcond ⟨(Prod.ext_iff.mp h).1, Or.inl (Prod.ext_iff.mp h).2⟩, hc.1⟩⟩)))
      exact List.IsChain.cons_cons hab' ih

private theorem expandOutSplitList_arc_mem (v u w x : V) :
    ∀ {l : List V} {e : V × V},
      e ∈ (expandOutSplitList v u w x l).zip (expandOutSplitList v u w x l).tail →
      (e = (v, x) ∧ ((v, u) ∈ l.zip l.tail ∨ (v, w) ∈ l.zip l.tail)) ∨
      (e = (x, u) ∧ (v, u) ∈ l.zip l.tail) ∨
      (e = (x, w) ∧ (v, w) ∈ l.zip l.tail) ∨
      e ∈ l.zip l.tail
  | [], _, h => by
    simp only [expandOutSplitList, List.tail_nil, List.zip_nil_right, List.not_mem_nil] at h
  | [_], _, h => by
    simp only [expandOutSplitList, List.tail_cons, List.zip_nil_right, List.not_mem_nil] at h
  | a :: b :: rest, e, h => by
    have hhd := expandOutSplitList_head? v u w x (b :: rest)
    obtain ⟨t, ht⟩ : ∃ t, expandOutSplitList v u w x (b :: rest) = b :: t := by
      cases h0 : expandOutSplitList v u w x (b :: rest) with
      | nil => simp only [h0, List.head?_nil, List.head?_cons, reduceCtorEq] at hhd
      | cons c cs =>
        simp only [h0, List.head?_cons, Option.some.injEq] at hhd
        exact ⟨cs, hhd ▸ rfl⟩
    have ht_tail : t = (expandOutSplitList v u w x (b :: rest)).tail := by rw [ht]; rfl
    unfold expandOutSplitList at h
    rw [ht] at h
    split_ifs at h with hcond
    · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | rfl | h'
      · exact Or.inl ⟨by rw [hcond.1], by
          rcases hcond with ⟨rfl, rfl | rfl⟩ <;> simp⟩
      · rcases hcond with ⟨rfl, rfl | rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, by simp⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp⟩))
      · rw [← ht, ht_tail] at h'
        rcases expandOutSplitList_arc_mem v u w x h' with
          ⟨rfl, h1 | h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | h1
        · exact Or.inl ⟨rfl, Or.inl (List.mem_cons_of_mem _ h1)⟩
        · exact Or.inl ⟨rfl, Or.inr (List.mem_cons_of_mem _ h2)⟩
        · exact Or.inr (Or.inl ⟨rfl, List.mem_cons_of_mem _ h1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_cons_of_mem _ h1⟩))
        · exact Or.inr (Or.inr (Or.inr (List.mem_cons_of_mem _ h1)))
    · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h'
      · exact Or.inr (Or.inr (Or.inr (by simp)))
      · rw [← ht, ht_tail] at h'
        rcases expandOutSplitList_arc_mem v u w x h' with
          ⟨rfl, h1 | h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | h1
        · exact Or.inl ⟨rfl, Or.inl (List.mem_cons_of_mem _ h1)⟩
        · exact Or.inl ⟨rfl, Or.inr (List.mem_cons_of_mem _ h2)⟩
        · exact Or.inr (Or.inl ⟨rfl, List.mem_cons_of_mem _ h1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_cons_of_mem _ h1⟩))
        · exact Or.inr (Or.inr (Or.inr (List.mem_cons_of_mem _ h1)))

private theorem expandOutSplitList_inj {v u w x : V} {p q : List V}
    (hp : x ∉ p) (hq : x ∉ q) (heq : expandOutSplitList v u w x p = expandOutSplitList v u w x q) :
    p = q := by
  have hfilt : ∀ l : List V, x ∉ l → (expandOutSplitList v u w x l).filter (· != x) = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      cases t with
      | nil =>
        intro hx
        have hax : a ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
        simp [expandOutSplitList, hax]
      | cons b rest =>
        intro hx
        have hax : a ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
        have hxt : x ∉ b :: rest := fun h => hx (List.mem_cons_of_mem a h)
        unfold expandOutSplitList
        split_ifs <;> simp [hax, ih hxt]
  rw [← hfilt p hp, ← hfilt q hq, heq]

/-- Helper for the arc-disjoint case of `expandOutSplitList` preserving
`EventuallyArcDisjointList`. -/
private theorem expandOutSplitList_eventuallyArcDisjoint_of_disjoint {D : FinDigraph V}
    (hD : D.IsOutTree) {v u w x : V} (hvu : (v, u) ∈ D.arcs) (hvw : (v, w) ∈ D.arcs)
    (huw : u ≠ w) (hx : x ∉ D.verts) {p q : List V}
    (hp2 : 2 ≤ p.length) (hq2 : 2 ≤ q.length) (hne : p ≠ q)
    (hp : p.IsChain fun a b => (a, b) ∈ D.arcs) (hq : q.IsChain fun a b => (a, b) ∈ D.arcs)
    (hhead : p.head? = q.head?)
    (hdisj : Disjoint (p.zip p.tail).toFinset (q.zip q.tail).toFinset) :
    EventuallyArcDisjointList (expandOutSplitList v u w x p) (expandOutSplitList v u w x q) := by
  let Pp : DirPath D := ⟨p, hp2, hp⟩
  let Pq : DirPath D := ⟨q, hq2, hq⟩
  have hD_mem_of_chain : ∀ {l : List V}, 2 ≤ l.length →
      l.IsChain (fun a b => (a, b) ∈ D.arcs) → ∀ {z : V}, z ∈ l → z ∈ D.verts := by
    intro l hl hc z hz
    let P : DirPath D := ⟨l, hl, hc⟩
    exact (P.reaches_of_mem_verts hz).1.tgt_mem
  have hxnp : x ∉ p := fun hm => hx (hD_mem_of_chain hp2 hp hm)
  have hxnq : x ∉ q := fun hm => hx (hD_mem_of_chain hq2 hq hm)
  have hne' : expandOutSplitList v u w x p ≠ expandOutSplitList v u w x q :=
    fun h => hne (expandOutSplitList_inj hxnp hxnq h)
  have hlenp : 2 ≤ (expandOutSplitList v u w x p).length :=
    hp2.trans (expandOutSplitList_length_ge v u w x p)
  have hlenq : 2 ≤ (expandOutSplitList v u w x q).length :=
    hq2.trans (expandOutSplitList_length_ge v u w x q)
  have hno_share_nonvx :
      ∀ e ∈ (expandOutSplitList v u w x p).zip (expandOutSplitList v u w x p).tail,
      e ∈ (expandOutSplitList v u w x q).zip (expandOutSplitList v u w x q).tail → e = (v, x) := by
    intro e hep heq
    have hdisj' : ∀ a, a ∈ p.zip p.tail → a ∉ q.zip q.tail := fun a ha hq' =>
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hq')
    rcases expandOutSplitList_arc_mem v u w x hep with
      ⟨rfl, _⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | h1
    · rfl
    · rcases expandOutSplitList_arc_mem v u w x heq with
        ⟨he, _⟩ | ⟨_, h2⟩ | ⟨he, _⟩ | h2
      · have hxv : x = v := (Prod.ext_iff.mp he).1
        exact absurd (hxv ▸ D.fst_mem_verts hvu) hx
      · exact absurd h2 (hdisj' _ h1)
      · exact absurd (Prod.ext_iff.mp he).2 huw
      · exact absurd (D.fst_mem_verts (Pq.mem_arcs_of_mem_arcSet (List.mem_toFinset.mpr h2))) hx
    · rcases expandOutSplitList_arc_mem v u w x heq with
        ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, h2⟩ | h2
      · have hxv : x = v := (Prod.ext_iff.mp he).1
        exact absurd (hxv ▸ D.fst_mem_verts hvw) hx
      · exact absurd (Prod.ext_iff.mp he).2 huw.symm
      · exact absurd h2 (hdisj' _ h1)
      · exact absurd (D.fst_mem_verts (Pq.mem_arcs_of_mem_arcSet (List.mem_toFinset.mpr h2))) hx
    · rcases expandOutSplitList_arc_mem v u w x heq with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | h2
      · exact absurd (D.snd_mem_verts (Pp.mem_arcs_of_mem_arcSet (List.mem_toFinset.mpr h1))) hx
      · exact absurd (D.fst_mem_verts (Pp.mem_arcs_of_mem_arcSet (List.mem_toFinset.mpr h1))) hx
      · exact absurd (D.fst_mem_verts (Pp.mem_arcs_of_mem_arcSet (List.mem_toFinset.mpr h1))) hx
      · exact absurd h2 (hdisj' _ h1)
  by_cases hshare :
      Disjoint ((expandOutSplitList v u w x p).zip (expandOutSplitList v u w x p).tail).toFinset
        ((expandOutSplitList v u w x q).zip (expandOutSplitList v u w x q).tail).toFinset
  · exact .disjoint hlenp hlenq hne' hshare
  · rw [Finset.not_disjoint_iff] at hshare
    obtain ⟨e, hep, heq⟩ := hshare
    have hveq : e = (v, x) :=
      hno_share_nonvx e (List.mem_toFinset.mp hep) (List.mem_toFinset.mp heq)
    subst hveq
    have hp_vw : (v, u) ∈ p.zip p.tail ∨ (v, w) ∈ p.zip p.tail := by
      rcases expandOutSplitList_arc_mem v u w x (List.mem_toFinset.mp hep) with
        ⟨_, h⟩ | ⟨he, _⟩ | ⟨he, _⟩ | h
      · exact h
      · have hxv : v = x := (Prod.ext_iff.mp he).1
        exact absurd (hxv ▸ D.fst_mem_verts hvu) hx
      · have hxv : v = x := (Prod.ext_iff.mp he).1
        exact absurd (hxv ▸ D.fst_mem_verts hvw) hx
      · exact absurd (D.snd_mem_verts (Pp.mem_arcs_of_mem_arcSet (List.mem_toFinset.mpr h))) hx
    have hq_vw : (v, u) ∈ q.zip q.tail ∨ (v, w) ∈ q.zip q.tail := by
      rcases expandOutSplitList_arc_mem v u w x (List.mem_toFinset.mp heq) with
        ⟨_, h⟩ | ⟨he, _⟩ | ⟨he, _⟩ | h
      · exact h
      · have hxv : v = x := (Prod.ext_iff.mp he).1
        exact absurd (hxv ▸ D.fst_mem_verts hvu) hx
      · have hxv : v = x := (Prod.ext_iff.mp he).1
        exact absurd (hxv ▸ D.fst_mem_verts hvw) hx
      · exact absurd (D.snd_mem_verts (Pq.mem_arcs_of_mem_arcSet (List.mem_toFinset.mpr h))) hx
    -- Show `v` must be the first vertex of both `p` and `q`.
    have hv_mem_p : v ∈ p := by
      rcases hp_vw with h1 | h1 <;> exact (List.of_mem_zip h1).1
    have hv_mem_q : v ∈ q := by
      rcases hq_vw with h1 | h1 <;> exact (List.of_mem_zip h1).1
    have hv_first : v = Pp.first := by
      by_contra hne_f
      obtain ⟨p1, hp1⟩ := Pp.exists_inArc_of_ne_first hv_mem_p hne_f
      have hne_q : v ≠ Pq.first := by
        intro heq_f
        have hpf : Pp.first = Pq.first := by
          cases p with
          | nil => simp at hp2
          | cons a _ => cases q with
            | nil => simp at hq2
            | cons b _ => simpa [DirPath.first_eq_getElem, Pp, Pq] using hhead
        exact hne_f (heq_f.trans hpf.symm)
      obtain ⟨p2, hp2'⟩ := Pq.exists_inArc_of_ne_first hv_mem_q hne_q
      have hp1D : (p1, v) ∈ D.arcs := Pp.mem_arcs_of_mem_arcSet hp1
      have hp2D : (p2, v) ∈ D.arcs := Pq.mem_arcs_of_mem_arcSet hp2'
      have hv_ne_r : v ≠ D.root hD.isRooted := fun hr =>
        (inDeg_eq_zero_iff.mp (D.inDeg_root hD.isRooted)) p1 (hr ▸ hp1D)
      have hpeq : p1 = p2 :=
        (hD.eq_parent (D.fst_mem_verts hvu) hv_ne_r hp1D).trans
          (hD.eq_parent (D.fst_mem_verts hvu) hv_ne_r hp2D).symm
      exact Finset.disjoint_left.mp hdisj hp1 (hpeq ▸ hp2')
    cases p with
    | nil => simp at hp2
    | cons a ps =>
      cases ps with
      | nil => simp at hp2
      | cons b ps' =>
        cases q with
        | nil => simp at hq2
        | cons c qs =>
          cases qs with
          | nil => simp at hq2
          | cons d qs' =>
            have hav : a = v := hv_first.symm
            have hcv : c = v := by
              simp only [List.head?_cons, Option.some.injEq] at hhead
              exact hhead.symm.trans hav
            cases hav; cases hcv
            have hp_nd : (v :: b :: ps').Nodup := Pp.nodup_of_isDAG hD.isDAG
            have hq_nd : (v :: d :: qs').Nodup := Pq.nodup_of_isDAG hD.isDAG
            have hbuw : b = u ∨ b = w := by
              rcases hp_vw with h1 | h1
              · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons,
                  Prod.mk.injEq] at h1
                rcases h1 with ⟨_, rfl⟩ | h1'
                · exact Or.inl rfl
                · exact absurd (List.of_mem_zip h1').1 (List.nodup_cons.mp hp_nd).1
              · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons,
                  Prod.mk.injEq] at h1
                rcases h1 with ⟨_, rfl⟩ | h1'
                · exact Or.inr rfl
                · exact absurd (List.of_mem_zip h1').1 (List.nodup_cons.mp hp_nd).1
            have hduw : d = u ∨ d = w := by
              rcases hq_vw with h1 | h1
              · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons,
                  Prod.mk.injEq] at h1
                rcases h1 with ⟨_, rfl⟩ | h1'
                · exact Or.inl rfl
                · exact absurd (List.of_mem_zip h1').1 (List.nodup_cons.mp hq_nd).1
              · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons,
                  Prod.mk.injEq] at h1
                rcases h1 with ⟨_, rfl⟩ | h1'
                · exact Or.inr rfl
                · exact absurd (List.of_mem_zip h1').1 (List.nodup_cons.mp hq_nd).1
            have hbd : b ≠ d := by
              rintro rfl
              have hm1 : (v, b) ∈ ((v :: b :: ps').zip (v :: b :: ps').tail).toFinset := by simp
              have hm2 : (v, b) ∈ ((v :: b :: qs').zip (v :: b :: qs').tail).toFinset := by simp
              exact Finset.disjoint_left.mp hdisj hm1 hm2
            unfold expandOutSplitList
            simp only [hbuw, hduw, true_and, ↓reduceIte]
            refine .cons (.disjoint ?_ ?_ ?_ ?_)
            · have hle := expandOutSplitList_length_ge v u w x (b :: ps')
              simp only [List.length_cons] at hle ⊢; omega
            · have hle := expandOutSplitList_length_ge v u w x (d :: qs')
              simp only [List.length_cons] at hle ⊢; omega
            · intro heq'
              have htail := (List.cons.inj heq').2
              have hhd1 := expandOutSplitList_head? v u w x (b :: ps')
              have hhd2 := expandOutSplitList_head? v u w x (d :: qs')
              rw [htail] at hhd1
              have : some b = some d := hhd1.symm.trans hhd2
              exact hbd (Option.some.inj this)
            · rw [Finset.disjoint_left]
              intro e' he1 he2
              have he1_full : e' ∈ (v :: x :: expandOutSplitList v u w x (b :: ps')).zip
                  (v :: x :: expandOutSplitList v u w x (b :: ps')).tail :=
                List.mem_cons_of_mem _ (List.mem_toFinset.mp he1)
              have he2_full : e' ∈ (v :: x :: expandOutSplitList v u w x (d :: qs')).zip
                  (v :: x :: expandOutSplitList v u w x (d :: qs')).tail :=
                List.mem_cons_of_mem _ (List.mem_toFinset.mp he2)
              have he'_eq : e' = (v, x) := by
                have h1' : e' ∈ (expandOutSplitList v u w x (v :: b :: ps')).zip
                    (expandOutSplitList v u w x (v :: b :: ps')).tail := by
                  unfold expandOutSplitList; simp only [hbuw, true_and, ↓reduceIte]; exact he1_full
                have h2' : e' ∈ (expandOutSplitList v u w x (v :: d :: qs')).zip
                    (expandOutSplitList v u w x (v :: d :: qs')).tail := by
                  unfold expandOutSplitList; simp only [hduw, true_and, ↓reduceIte]; exact he2_full
                exact hno_share_nonvx e' h1' h2'
              subst he'_eq
              -- `(v, x)` cannot appear in `x :: expandOutSplitList (b :: ps')` since
              -- `v ∉ b :: ps'`.
              have hv_mem : v ∈ x :: expandOutSplitList v u w x (b :: ps') :=
                (List.of_mem_zip (List.mem_toFinset.mp he1)).1
              simp only [List.mem_cons] at hv_mem
              rcases hv_mem with hvx | hv_in
              · exact hx (hvx ▸ D.fst_mem_verts hvu)
              · rcases expandOutSplitList_mem v u w x hv_in with hvx | hv_in'
                · exact hx (hvx ▸ D.fst_mem_verts hvu)
                · exact (List.nodup_cons.mp hp_nd).1 hv_in'

private theorem expandOutSplitList_eventuallyArcDisjoint {D : FinDigraph V} (hD : D.IsOutTree)
    {v u w x : V} (hvu : (v, u) ∈ D.arcs) (hvw : (v, w) ∈ D.arcs) (huw : u ≠ w)
    (hx : x ∉ D.verts) {p q : List V} (h : EventuallyArcDisjointList p q)
    (hp : p.IsChain fun a b => (a, b) ∈ D.arcs) (hq : q.IsChain fun a b => (a, b) ∈ D.arcs)
    (hhead : p.head? = q.head?) :
    EventuallyArcDisjointList (expandOutSplitList v u w x p) (expandOutSplitList v u w x q) := by
  induction h with
  | disjoint hp2 hq2 hne hdisj =>
    exact expandOutSplitList_eventuallyArcDisjoint_of_disjoint hD hvu hvw huw hx hp2 hq2 hne hp hq
      hhead hdisj
  | @cons a p' q' h' ih =>
    obtain ⟨hp'2, hq'2, hne'⟩ := h'.length_and_ne
    have hp'_ch : p'.IsChain fun c d => (c, d) ∈ D.arcs := hp.tail
    have hq'_ch : q'.IsChain fun c d => (c, d) ∈ D.arcs := hq.tail
    by_cases hhd' : p'.head? = q'.head?
    · cases p' with
      | nil => simp at hp'2
      | cons b ps =>
        cases q' with
        | nil => simp at hq'2
        | cons c qs =>
          simp only [List.head?_cons, Option.some.injEq] at hhd'
          subst hhd'
          have ih' := ih hp'_ch hq'_ch rfl
          unfold expandOutSplitList
          split_ifs
          · exact .cons (.cons ih')
          · exact .cons ih'
    · have hdisj' := h'.disjoint_of_head_ne hhd'
      have hdisj_full :
          Disjoint ((a :: p').zip (a :: p').tail).toFinset
            ((a :: q').zip (a :: q').tail).toFinset := by
        cases p' with
        | nil => simp at hp'2
        | cons b ps =>
          cases q' with
          | nil => simp at hq'2
          | cons c qs =>
            have hbc : b ≠ c := by simpa using hhd'
            let Pp : DirPath D := ⟨a :: b :: ps, by simp, hp⟩
            let Pq : DirPath D := ⟨a :: c :: qs, by simp, hq⟩
            have hp_nd : (a :: b :: ps).Nodup := Pp.nodup_of_isDAG hD.isDAG
            have hq_nd : (a :: c :: qs).Nodup := Pq.nodup_of_isDAG hD.isDAG
            rw [Finset.disjoint_left]
            intro e he1 he2
            simp only [List.tail_cons, List.zip_cons_cons, List.toFinset_cons,
              Finset.mem_insert] at he1 he2
            rcases he1 with rfl | he1'
            · rcases he2 with hEq | he2'
              · exact hbc (Prod.ext_iff.mp hEq).2
              · exact (List.nodup_cons.mp hq_nd).1
                  (List.of_mem_zip (List.mem_toFinset.mp he2')).1
            · rcases he2 with rfl | he2'
              · exact (List.nodup_cons.mp hp_nd).1
                  (List.of_mem_zip (List.mem_toFinset.mp he1')).1
              · exact Finset.disjoint_left.mp hdisj' he1' he2'
      exact expandOutSplitList_eventuallyArcDisjoint_of_disjoint hD hvu hvw huw hx
        (by simp; omega) (by simp; omega) (fun heq => hne' (List.cons.inj heq).2)
        hp hq rfl hdisj_full

/-- Expand a vertex list across an arc subdivision `(u, v) ↦ (u, w), (w, v)`. -/
private def expandSubdivList (u v w : V) : List V → List V
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    if a = u ∧ b = v then
      a :: w :: expandSubdivList u v w (b :: rest)
    else
      a :: expandSubdivList u v w (b :: rest)

private theorem expandSubdivList_length_ge (u v w : V) :
    ∀ l : List V, l.length ≤ (expandSubdivList u v w l).length
  | [] => by simp [expandSubdivList]
  | [_] => by simp [expandSubdivList]
  | a :: b :: rest => by
    unfold expandSubdivList
    have ih := expandSubdivList_length_ge u v w (b :: rest)
    split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

private theorem expandSubdivList_head? (u v w : V) :
    ∀ l : List V, (expandSubdivList u v w l).head? = l.head?
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by unfold expandSubdivList; split_ifs <;> rfl

private theorem expandSubdivList_getLast? (u v w : V) :
    ∀ l : List V, (expandSubdivList u v w l).getLast? = l.getLast?
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    unfold expandSubdivList
    have ih := expandSubdivList_getLast? u v w (b :: rest)
    obtain ⟨z, hz⟩ : ∃ z, (b :: rest).getLast? = some z :=
      ⟨(b :: rest).getLast (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast _⟩
    rw [hz] at ih
    split_ifs <;> simp [List.getLast?_cons, ih, hz]

private theorem expandSubdivList_mem (u v w : V) :
    ∀ {l : List V} {z : V}, z ∈ expandSubdivList u v w l → z = w ∨ z ∈ l
  | [], _, h => by simp only [expandSubdivList, List.not_mem_nil] at h
  | [a], _, h => by
    simp only [expandSubdivList, List.mem_singleton] at h
    exact Or.inr (List.mem_singleton.mpr h)
  | a :: b :: rest, z, h => by
    unfold expandSubdivList at h
    split_ifs at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | rfl | h'
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl rfl
      · exact (expandSubdivList_mem u v w h').imp id (List.mem_cons_of_mem a)
    · simp only [List.mem_cons] at h
      rcases h with rfl | h'
      · exact Or.inr (List.mem_cons_self ..)
      · exact (expandSubdivList_mem u v w h').imp id (List.mem_cons_of_mem a)

private theorem expandSubdivList_isChain {D D' : FinDigraph V} {u v w : V}
    (ha' : D'.arcs = insert (u, w) (insert (w, v) (D.arcs.erase (u, v)))) :
    ∀ {l : List V}, l.IsChain (fun a b => (a, b) ∈ D.arcs) →
      (expandSubdivList u v w l).IsChain (fun a b => (a, b) ∈ D'.arcs)
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := expandSubdivList_isChain ha' hc.2
    have hhd := expandSubdivList_head? u v w (b :: rest)
    obtain ⟨t, ht⟩ : ∃ t, expandSubdivList u v w (b :: rest) = b :: t := by
      cases h : expandSubdivList u v w (b :: rest) with
      | nil => simp only [h, List.head?_nil, List.head?_cons, reduceCtorEq] at hhd
      | cons c cs =>
        simp only [h, List.head?_cons, Option.some.injEq] at hhd
        exact ⟨cs, hhd ▸ rfl⟩
    unfold expandSubdivList
    rw [ht] at ih ⊢
    split_ifs with hcond
    · rcases hcond with ⟨rfl, rfl⟩
      exact List.IsChain.cons_cons (by rw [ha']; simp)
        (List.IsChain.cons_cons (by rw [ha']; simp) ih)
    · have hab' : (a, b) ∈ D'.arcs := by
        rw [ha']
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun h => hcond (Prod.ext_iff.mp h), hc.1⟩))
      exact List.IsChain.cons_cons hab' ih

private theorem expandSubdivList_arc_mem (u v w : V) :
    ∀ {l : List V} {e : V × V},
      e ∈ (expandSubdivList u v w l).zip (expandSubdivList u v w l).tail →
      ((e = (u, w) ∨ e = (w, v)) ∧ (u, v) ∈ l.zip l.tail) ∨ e ∈ l.zip l.tail
  | [], _, h => by
    simp only [expandSubdivList, List.tail_nil, List.zip_nil_right, List.not_mem_nil] at h
  | [_], _, h => by
    simp only [expandSubdivList, List.tail_cons, List.zip_nil_right, List.not_mem_nil] at h
  | a :: b :: rest, e, h => by
    have hhd := expandSubdivList_head? u v w (b :: rest)
    obtain ⟨t, ht⟩ : ∃ t, expandSubdivList u v w (b :: rest) = b :: t := by
      cases h0 : expandSubdivList u v w (b :: rest) with
      | nil => simp only [h0, List.head?_nil, List.head?_cons, reduceCtorEq] at hhd
      | cons c cs =>
        simp only [h0, List.head?_cons, Option.some.injEq] at hhd
        exact ⟨cs, hhd ▸ rfl⟩
    have ht_tail : t = (expandSubdivList u v w (b :: rest)).tail := by rw [ht]; rfl
    unfold expandSubdivList at h
    rw [ht] at h
    split_ifs at h with hcond
    · rcases hcond with ⟨hau, hbv⟩
      cases hau; cases hbv
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | rfl | h'
      · exact Or.inl ⟨Or.inl rfl, by simp⟩
      · exact Or.inl ⟨Or.inr rfl, by simp⟩
      · rw [← ht, ht_tail] at h'
        rcases expandSubdivList_arc_mem u v w h' with ⟨h1, h2⟩ | h1
        · exact Or.inl ⟨h1, List.mem_cons_of_mem _ h2⟩
        · exact Or.inr (List.mem_cons_of_mem _ h1)
    · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h'
      · exact Or.inr (by simp)
      · rw [← ht, ht_tail] at h'
        rcases expandSubdivList_arc_mem u v w h' with ⟨h1, h2⟩ | h1
        · exact Or.inl ⟨h1, List.mem_cons_of_mem _ h2⟩
        · exact Or.inr (List.mem_cons_of_mem _ h1)

private theorem expandSubdivList_inj {u v w : V} {p q : List V}
    (hp : w ∉ p) (hq : w ∉ q) (heq : expandSubdivList u v w p = expandSubdivList u v w q) :
    p = q := by
  have hfilt : ∀ l : List V, w ∉ l → (expandSubdivList u v w l).filter (· != w) = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      cases t with
      | nil =>
        intro hw
        have haw : a ≠ w := fun h => hw (h ▸ List.mem_cons_self ..)
        simp [expandSubdivList, haw]
      | cons b rest =>
        intro hw
        have haw : a ≠ w := fun h => hw (h ▸ List.mem_cons_self ..)
        have hwt : w ∉ b :: rest := fun h => hw (List.mem_cons_of_mem a h)
        unfold expandSubdivList
        split_ifs <;> simp [haw, ih hwt]
  rw [← hfilt p hp, ← hfilt q hq, heq]

private theorem expandSubdivList_disjoint {D : FinDigraph V} {u v w : V} (hw : w ∉ D.verts)
    {p q : List V} (hp2 : 2 ≤ p.length) (hq2 : 2 ≤ q.length)
    (hp : p.IsChain fun a b => (a, b) ∈ D.arcs) (hq : q.IsChain fun a b => (a, b) ∈ D.arcs)
    (hdisj : Disjoint (p.zip p.tail).toFinset (q.zip q.tail).toFinset) :
    Disjoint ((expandSubdivList u v w p).zip (expandSubdivList u v w p).tail).toFinset
      ((expandSubdivList u v w q).zip (expandSubdivList u v w q).tail).toFinset := by
  let Pp : DirPath D := ⟨p, hp2, hp⟩
  let Pq : DirPath D := ⟨q, hq2, hq⟩
  rw [Finset.disjoint_left]
  intro e hep heq
  rcases expandSubdivList_arc_mem u v w (List.mem_toFinset.mp hep) with ⟨h1 | h1, h2⟩ | h1
  · subst h1
    rcases expandSubdivList_arc_mem u v w (List.mem_toFinset.mp heq) with ⟨_, h3⟩ | h3
    · exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr h2) (List.mem_toFinset.mpr h3)
    · exact hw (D.snd_mem_verts (Pq.mem_arcs_of_mem_arcSet (List.mem_toFinset.mpr h3)))
  · subst h1
    rcases expandSubdivList_arc_mem u v w (List.mem_toFinset.mp heq) with ⟨_, h3⟩ | h3
    · exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr h2) (List.mem_toFinset.mpr h3)
    · exact hw (D.fst_mem_verts (Pq.mem_arcs_of_mem_arcSet (List.mem_toFinset.mpr h3)))
  · rcases expandSubdivList_arc_mem u v w (List.mem_toFinset.mp heq) with ⟨h2 | h2, _⟩ | h2
    · subst h2; exact hw (D.snd_mem_verts (Pp.mem_arcs_of_mem_arcSet (List.mem_toFinset.mpr h1)))
    · subst h2; exact hw (D.fst_mem_verts (Pp.mem_arcs_of_mem_arcSet (List.mem_toFinset.mpr h1)))
    · exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)

private theorem expandSubdivList_eventuallyArcDisjoint {D : FinDigraph V} (hD : D.IsDAG)
    {u v w : V} (hw : w ∉ D.verts) {p q : List V} (h : EventuallyArcDisjointList p q)
    (hp : p.IsChain fun a b => (a, b) ∈ D.arcs) (hq : q.IsChain fun a b => (a, b) ∈ D.arcs) :
    EventuallyArcDisjointList (expandSubdivList u v w p) (expandSubdivList u v w q) := by
  induction h with
  | @disjoint p q hp2 hq2 hne hdisj =>
    let Pp : DirPath D := ⟨p, hp2, hp⟩
    let Pq : DirPath D := ⟨q, hq2, hq⟩
    have hwp : w ∉ p := fun hm => hw (Pp.reaches_of_mem_verts hm).1.tgt_mem
    have hwq : w ∉ q := fun hm => hw (Pq.reaches_of_mem_verts hm).1.tgt_mem
    exact .disjoint (hp2.trans (expandSubdivList_length_ge u v w p))
      (hq2.trans (expandSubdivList_length_ge u v w q))
      (fun heq => hne (expandSubdivList_inj hwp hwq heq))
      (expandSubdivList_disjoint hw hp2 hq2 hp hq hdisj)
  | @cons a p' q' h' ih =>
    obtain ⟨hp'2, hq'2, hne'⟩ := h'.length_and_ne
    have hp'_ch := hp.tail
    have hq'_ch := hq.tail
    by_cases hhd' : p'.head? = q'.head?
    · cases p' with
      | nil => simp at hp'2
      | cons b ps =>
        cases q' with
        | nil => simp at hq'2
        | cons c qs =>
          simp only [List.head?_cons, Option.some.injEq] at hhd'
          subst hhd'
          unfold expandSubdivList
          split_ifs
          · exact .cons (.cons (ih hp'_ch hq'_ch))
          · exact .cons (ih hp'_ch hq'_ch)
    · have hdisj' := h'.disjoint_of_head_ne hhd'
      cases p' with
      | nil => simp at hp'2
      | cons b ps =>
        cases q' with
        | nil => simp at hq'2
        | cons c qs =>
          have hbc : b ≠ c := by simpa using hhd'
          let Pp : DirPath D := ⟨a :: b :: ps, by simp, hp⟩
          let Pq : DirPath D := ⟨a :: c :: qs, by simp, hq⟩
          have hp_nd := Pp.nodup_of_isDAG hD
          have hq_nd := Pq.nodup_of_isDAG hD
          have hdisj_full :
              Disjoint ((a :: b :: ps).zip (a :: b :: ps).tail).toFinset
                ((a :: c :: qs).zip (a :: c :: qs).tail).toFinset := by
            rw [Finset.disjoint_left]
            intro e he1 he2
            simp only [List.tail_cons, List.zip_cons_cons, List.toFinset_cons,
              Finset.mem_insert] at he1 he2
            rcases he1 with rfl | he1'
            · rcases he2 with hEq | he2'
              · exact hbc (Prod.ext_iff.mp hEq).2
              · exact (List.nodup_cons.mp hq_nd).1
                  (List.of_mem_zip (List.mem_toFinset.mp he2')).1
            · rcases he2 with rfl | he2'
              · exact (List.nodup_cons.mp hp_nd).1
                  (List.of_mem_zip (List.mem_toFinset.mp he1')).1
              · exact Finset.disjoint_left.mp hdisj' he1' he2'
          have hwp : w ∉ a :: b :: ps := fun hm => hw (Pp.reaches_of_mem_verts hm).1.tgt_mem
          have hwq : w ∉ a :: c :: qs := fun hm => hw (Pq.reaches_of_mem_verts hm).1.tgt_mem
          exact .disjoint ((by simp : 2 ≤ (a :: b :: ps).length).trans
              (expandSubdivList_length_ge u v w _))
            ((by simp : 2 ≤ (a :: c :: qs).length).trans
              (expandSubdivList_length_ge u v w _))
            (fun heq => hne' (List.cons.inj (expandSubdivList_inj hwp hwq heq)).2)
            (expandSubdivList_disjoint hw (by simp) (by simp) hp hq hdisj_full)

/-- Forward invariant for transporting `T*`-arcs as paths into any out-split/subdivision `D`. -/
private structure ArcPathEmbedding (TStar D : FinDigraph V) where
  paths : TStar.arcs → DirPath D
  first_eq : ∀ a, (paths a).first = a.1.1
  last_eq : ∀ a, (paths a).last = a.1.2
  no_internal_old : ∀ a, ∀ z ∈ (paths a).verts, z ∈ TStar.verts → z = a.1.1 ∨ z = a.1.2
  arcDisjoint : ∀ a b, a.1.1 ≠ b.1.1 → ArcDisjoint (paths a) (paths b)
  eventuallyArcDisjoint : ∀ a b, a.1.1 = b.1.1 → a.1.2 ≠ b.1.2 →
    EventuallyArcDisjoint (paths a) (paths b)

private theorem exists_arcPathEmbedding_of_outSplits {TStar D : FinDigraph V}
    (hT : TStar.IsTree) (hsteps : Relation.ReflTransGen IsOutSplitStep TStar D) :
    Nonempty (ArcPathEmbedding TStar D) ∧ TStar.verts ⊆ D.verts ∧ D.IsTree := by
  induction hsteps with
  | refl =>
    refine ⟨⟨⟨fun a => DirPath.single a.2, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩⟩,
      Finset.Subset.refl _, hT⟩
    · intro a z hz _
      simpa [DirPath.single_verts] using hz
    · intro a b hne
      simp only [arcDisjoint_iff_disjoint, DirPath.arcSet_single, Finset.disjoint_singleton]
      exact fun heq => hne (congrArg Prod.fst heq)
    · intro a b h1 h2
      refine .disjoint (by simp [DirPath.single_verts]) (by simp [DirPath.single_verts]) ?_ ?_
      · intro heq; exact h2 (List.cons.inj (List.cons.inj heq).2).1
      · simp only [DirPath.single_verts, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
          List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.disjoint_singleton]
        exact fun heq => h2 (congrArg Prod.snd heq)
  | @tail D1 D2 _ hstep ih =>
    obtain ⟨⟨emb⟩, hsub, hD1⟩ := ih
    obtain ⟨hD2, _⟩ := hstep.isTree hD1
    obtain ⟨v, u, w, x, hv, hd, hvu, hvw, huw, hx, hv', ha'⟩ := hstep
    let liftP : DirPath D1 → DirPath D2 := fun P =>
      ⟨expandOutSplitList v u w x P.verts,
        P.two_le_length.trans (expandOutSplitList_length_ge v u w x P.verts),
        expandOutSplitList_isChain ha' P.chain_arcs⟩
    have hfirst : ∀ P : DirPath D1, (liftP P).first = P.first := fun P => by
      have hhd := expandOutSplitList_head? v u w x P.verts
      have h1 : (liftP P).verts.head? = some (liftP P).first := by
        cases h : (liftP P).verts with
        | nil => have := (liftP P).two_le_length; simp [h] at this
        | cons a t => simp [DirPath.first_eq_getElem, h]
      have h2 : P.verts.head? = some P.first := by
        cases h : P.verts with
        | nil => have := P.two_le_length; simp [h] at this
        | cons a t => simp [DirPath.first_eq_getElem, h]
      exact Option.some.inj (h1.symm.trans (hhd.trans h2))
    have hlast : ∀ P : DirPath D1, (liftP P).last = P.last := fun P => by
      have hl := expandOutSplitList_getLast? v u w x P.verts
      exact Option.some.inj ((liftP P).getLast?_eq_last.symm.trans (hl.trans P.getLast?_eq_last))
    refine ⟨⟨⟨fun a => liftP (emb.paths a),
      fun a => (hfirst _).trans (emb.first_eq a),
      fun a => (hlast _).trans (emb.last_eq a), ?_, ?_, ?_⟩⟩,
      hsub.trans (hv' ▸ Finset.subset_insert x D1.verts), hD2⟩
    · intro a z hz hzT
      rcases expandOutSplitList_mem v u w x hz with rfl | hz'
      · exact absurd (hsub hzT) hx
      · exact emb.no_internal_old a z hz' hzT
    · intro a b hne
      rw [arcDisjoint_iff_disjoint, Finset.disjoint_left]
      intro e hea heb
      have hdisj := emb.arcDisjoint a b hne
      have hdisj' : ∀ e', e' ∈ (emb.paths a).arcSet → e' ∉ (emb.paths b).arcSet :=
        fun e' h1 h2 => Finset.disjoint_left.mp hdisj h1 h2
      have hv_not_both : ¬ (((v, u) ∈ (emb.paths a).arcSet ∨ (v, w) ∈ (emb.paths a).arcSet) ∧
          ((v, u) ∈ (emb.paths b).arcSet ∨ (v, w) ∈ (emb.paths b).arcSet)) := by
        rintro ⟨ha_v, hb_v⟩
        have hva_mem : v ∈ (emb.paths a).verts := by
          rcases ha_v with h | h <;> exact (List.of_mem_zip (List.mem_toFinset.mp h)).1
        have hvb_mem : v ∈ (emb.paths b).verts := by
          rcases hb_v with h | h <;> exact (List.of_mem_zip (List.mem_toFinset.mp h)).1
        have hva_ne_last : v ≠ a.1.2 := by
          intro hveq
          rcases ha_v with h | h
          · have hr := ((emb.paths a).reaches_of_mem_arcSet h).2
            rw [emb.last_eq a, ← hveq] at hr
            exact hD1.isNetwork.isDAG.acyclic v (hD1.isNetwork.isDAG.strictReaches_iff_transGen.mp
              (hD1.isNetwork.isDAG.strictReaches_of_strict_reaches (strictReaches_of_arc hvu) hr))
          · have hr := ((emb.paths a).reaches_of_mem_arcSet h).2
            rw [emb.last_eq a, ← hveq] at hr
            exact hD1.isNetwork.isDAG.acyclic v (hD1.isNetwork.isDAG.strictReaches_iff_transGen.mp
              (hD1.isNetwork.isDAG.strictReaches_of_strict_reaches (strictReaches_of_arc hvw) hr))
        have hvb_ne_last : v ≠ b.1.2 := by
          intro hveq
          rcases hb_v with h | h
          · have hr := ((emb.paths b).reaches_of_mem_arcSet h).2
            rw [emb.last_eq b, ← hveq] at hr
            exact hD1.isNetwork.isDAG.acyclic v (hD1.isNetwork.isDAG.strictReaches_iff_transGen.mp
              (hD1.isNetwork.isDAG.strictReaches_of_strict_reaches (strictReaches_of_arc hvu) hr))
          · have hr := ((emb.paths b).reaches_of_mem_arcSet h).2
            rw [emb.last_eq b, ← hveq] at hr
            exact hD1.isNetwork.isDAG.acyclic v (hD1.isNetwork.isDAG.strictReaches_iff_transGen.mp
              (hD1.isNetwork.isDAG.strictReaches_of_strict_reaches (strictReaches_of_arc hvw) hr))
        by_cases hvT : v ∈ TStar.verts
        · have h1 := (emb.no_internal_old a v hva_mem hvT).resolve_right hva_ne_last
          have h2 := (emb.no_internal_old b v hvb_mem hvT).resolve_right hvb_ne_last
          exact hne (h1.symm.trans h2)
        · have hva_ne_f : v ≠ (emb.paths a).first := fun h =>
            hvT (h ▸ (emb.first_eq a).symm ▸ TStar.fst_mem_verts a.2)
          have hvb_ne_f : v ≠ (emb.paths b).first := fun h =>
            hvT (h ▸ (emb.first_eq b).symm ▸ TStar.fst_mem_verts b.2)
          obtain ⟨p1, hp1⟩ := (emb.paths a).exists_inArc_of_ne_first hva_mem hva_ne_f
          obtain ⟨p2, hp2⟩ := (emb.paths b).exists_inArc_of_ne_first hvb_mem hvb_ne_f
          have hp1D := (emb.paths a).mem_arcs_of_mem_arcSet hp1
          have hp2D := (emb.paths b).mem_arcs_of_mem_arcSet hp2
          have hv_ne_r : v ≠ D1.root hD1.isOutTree.isRooted := fun hr =>
            (inDeg_eq_zero_iff.mp (D1.inDeg_root hD1.isOutTree.isRooted)) p1 (hr ▸ hp1D)
          have hpeq : p1 = p2 :=
            (hD1.isOutTree.eq_parent hv hv_ne_r hp1D).trans
              (hD1.isOutTree.eq_parent hv hv_ne_r hp2D).symm
          exact hdisj' (p1, v) hp1 (hpeq ▸ hp2)
      rcases expandOutSplitList_arc_mem v u w x (List.mem_toFinset.mp hea) with
        ⟨rfl, ha1⟩ | ⟨rfl, ha1⟩ | ⟨rfl, ha1⟩ | ha1
      · rcases expandOutSplitList_arc_mem v u w x (List.mem_toFinset.mp heb) with
          ⟨_, hb1⟩ | ⟨he, _⟩ | ⟨he, _⟩ | hb1
        · exact hv_not_both ⟨ha1.imp List.mem_toFinset.mpr List.mem_toFinset.mpr,
            hb1.imp List.mem_toFinset.mpr List.mem_toFinset.mpr⟩
        · have hvx : v = x := (Prod.ext_iff.mp he).1; exact hx (hvx ▸ hv)
        · have hvx : v = x := (Prod.ext_iff.mp he).1; exact hx (hvx ▸ hv)
        · exact hx (D1.snd_mem_verts ((emb.paths b).mem_arcs_of_mem_arcSet
            (List.mem_toFinset.mpr hb1)))
      · rcases expandOutSplitList_arc_mem v u w x (List.mem_toFinset.mp heb) with
          ⟨he, _⟩ | ⟨_, hb1⟩ | ⟨he, _⟩ | hb1
        · have hxv : x = v := (Prod.ext_iff.mp he).1; exact hx (hxv ▸ hv)
        · exact hdisj' _ (List.mem_toFinset.mpr ha1) (List.mem_toFinset.mpr hb1)
        · exact huw (Prod.ext_iff.mp he).2
        · exact hx (D1.fst_mem_verts ((emb.paths b).mem_arcs_of_mem_arcSet
            (List.mem_toFinset.mpr hb1)))
      · rcases expandOutSplitList_arc_mem v u w x (List.mem_toFinset.mp heb) with
          ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, hb1⟩ | hb1
        · have hxv : x = v := (Prod.ext_iff.mp he).1; exact hx (hxv ▸ hv)
        · exact huw.symm (Prod.ext_iff.mp he).2
        · exact hdisj' _ (List.mem_toFinset.mpr ha1) (List.mem_toFinset.mpr hb1)
        · exact hx (D1.fst_mem_verts ((emb.paths b).mem_arcs_of_mem_arcSet
            (List.mem_toFinset.mpr hb1)))
      · rcases expandOutSplitList_arc_mem v u w x (List.mem_toFinset.mp heb) with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hb1
        · exact hx (D1.snd_mem_verts ((emb.paths a).mem_arcs_of_mem_arcSet
            (List.mem_toFinset.mpr ha1)))
        · exact hx (D1.fst_mem_verts ((emb.paths a).mem_arcs_of_mem_arcSet
            (List.mem_toFinset.mpr ha1)))
        · exact hx (D1.fst_mem_verts ((emb.paths a).mem_arcs_of_mem_arcSet
            (List.mem_toFinset.mpr ha1)))
        · exact hdisj' _ (List.mem_toFinset.mpr ha1) (List.mem_toFinset.mpr hb1)
    · intro a b h1 h2
      have hhead : (emb.paths a).verts.head? = (emb.paths b).verts.head? := by
        have hha : (emb.paths a).verts.head? = some (emb.paths a).first := by
          cases h : (emb.paths a).verts with
          | nil => have := (emb.paths a).two_le_length; simp [h] at this
          | cons _ _ => simp [DirPath.first_eq_getElem, h]
        have hhb : (emb.paths b).verts.head? = some (emb.paths b).first := by
          cases h : (emb.paths b).verts with
          | nil => have := (emb.paths b).two_le_length; simp [h] at this
          | cons _ _ => simp [DirPath.first_eq_getElem, h]
        rw [hha, hhb, emb.first_eq a, emb.first_eq b, h1]
      exact expandOutSplitList_eventuallyArcDisjoint hD1.isOutTree hvu hvw huw hx
        (emb.eventuallyArcDisjoint a b h1 h2) (emb.paths a).chain_arcs
        (emb.paths b).chain_arcs hhead

private theorem exists_arcPathEmbedding_of_subdivisions {TStar T' Tdag : FinDigraph V}
    (hT' : T'.IsOutTree) (hsub0 : TStar.verts ⊆ T'.verts)
    (emb0 : ArcPathEmbedding TStar T') (hsubdiv : IsSubdivisionOf Tdag T') :
    Nonempty (ArcPathEmbedding TStar Tdag) ∧ TStar.verts ⊆ Tdag.verts ∧ Tdag.IsOutTree := by
  induction hsubdiv with
  | refl => exact ⟨⟨emb0⟩, hsub0, hT'⟩
  | @tail D1 D2 _ hstep ih =>
    obtain ⟨⟨emb⟩, hsub, hD1⟩ := ih
    obtain ⟨hD2, _, _⟩ := hstep.isOutTree hD1
    obtain ⟨u, v, w, huv, hw, hv', ha'⟩ := hstep
    let liftP : DirPath D1 → DirPath D2 := fun P =>
      ⟨expandSubdivList u v w P.verts,
        P.two_le_length.trans (expandSubdivList_length_ge u v w P.verts),
        expandSubdivList_isChain ha' P.chain_arcs⟩
    have hfirst : ∀ P : DirPath D1, (liftP P).first = P.first := fun P => by
      have hhd := expandSubdivList_head? u v w P.verts
      have h1 : (liftP P).verts.head? = some (liftP P).first := by
        cases h : (liftP P).verts with
        | nil => have := (liftP P).two_le_length; simp [h] at this
        | cons _ _ => simp [DirPath.first_eq_getElem, h]
      have h2 : P.verts.head? = some P.first := by
        cases h : P.verts with
        | nil => have := P.two_le_length; simp [h] at this
        | cons _ _ => simp [DirPath.first_eq_getElem, h]
      exact Option.some.inj (h1.symm.trans (hhd.trans h2))
    have hlast : ∀ P : DirPath D1, (liftP P).last = P.last := fun P => by
      have hl := expandSubdivList_getLast? u v w P.verts
      exact Option.some.inj ((liftP P).getLast?_eq_last.symm.trans (hl.trans P.getLast?_eq_last))
    refine ⟨⟨⟨fun a => liftP (emb.paths a),
      fun a => (hfirst _).trans (emb.first_eq a),
      fun a => (hlast _).trans (emb.last_eq a), ?_, ?_, ?_⟩⟩,
      hsub.trans (hv' ▸ Finset.subset_insert w D1.verts), hD2⟩
    · intro a z hz hzT
      rcases expandSubdivList_mem u v w hz with rfl | hz'
      · exact absurd (hsub hzT) hw
      · exact emb.no_internal_old a z hz' hzT
    · intro a b hne
      exact expandSubdivList_disjoint hw (emb.paths a).two_le_length (emb.paths b).two_le_length
        (emb.paths a).chain_arcs (emb.paths b).chain_arcs (emb.arcDisjoint a b hne)
    · intro a b h1 h2
      exact expandSubdivList_eventuallyArcDisjoint hD1.isDAG hw
        (emb.eventuallyArcDisjoint a b h1 h2) (emb.paths a).chain_arcs (emb.paths b).chain_arcs

/-- Forward direction of Lemma 1 (`lem:sdiffspe`), additionally ensuring `φ(ρ_T, root(T*))` starts
with `(ρ_N, root(N*))` (used in Lemma 6, `lem:vsigtoparc`). -/
theorem exists_softPseudoEmbedding_from_rhoN_of_softlyDisplays (setup : BinNetSetup V)
    (hsd : SoftlyDisplays setup.NStar setup.TStar) :
    ∃ φ : setup.T.arcs → DirPath setup.N,
      IsSoftPseudoEmbedding setup.N setup.T setup.T φ ∧
      ∀ h : (setup.rhoT, setup.TStar.root setup.TStar_tree.isNetwork.isRooted) ∈ setup.T.arcs,
        (φ ⟨(setup.rhoT, setup.TStar.root setup.TStar_tree.isNetwork.isRooted), h⟩).firstArc =
          (setup.rhoN, setup.NStar.root setup.NStar_net.isRooted) := by
  classical
  obtain ⟨N', T', hNres, hTres, Tdag, Ndag, ι, hsubdiv, hNsub, hι⟩ := hsd
  have hN'eq : N' = setup.NStar := (isBinaryResolution_iff_eq_of_isBinary setup.NStar_bin).mp hNres
  subst hN'eq
  have hTout : IsBinaryOutResolution T' setup.TStar :=
    (isBinaryResolution_iff_outResolution_of_isTree setup.TStar_tree).mp hTres
  obtain ⟨⟨emb1⟩, hsub1, hT'⟩ := exists_arcPathEmbedding_of_outSplits setup.TStar_tree hTout.steps
  obtain ⟨⟨emb2⟩, hsub2, hTdag⟩ :=
    exists_arcPathEmbedding_of_subdivisions hT'.isOutTree hsub1 emb1 hsubdiv
  -- Map paths from Tdag to N via ι : Tdag ≃ Ndag ⊆ NStar ⊆ N.
  have hsubN : setup.NStar.IsSubdigraph setup.N :=
    ⟨by rw [BinNetSetup.N_eq_addRoot, addRoot_verts]; exact Finset.subset_insert _ _,
     by rw [BinNetSetup.N_eq_addRoot, addRoot_arcs]; exact Finset.subset_insert _ _⟩
  have hmap_arc : ∀ u v, (u, v) ∈ Tdag.arcs → (ι u, ι v) ∈ setup.N.arcs := fun u v huv =>
    hsubN.arcs_subset (hNsub.isSubdigraph.arcs_subset
      ((hι.map_arc_iff u (Tdag.fst_mem_verts huv) v (Tdag.snd_mem_verts huv)).mpr huv))
  let rT := setup.TStar.root setup.TStar_tree.isNetwork.isRooted
  let rN := setup.NStar.root setup.NStar_net.isRooted
  have hrT_Tdag : rT ∈ Tdag.verts := hsub2 (setup.TStar.root_mem_verts _)
  have hιrT_NStar : ι rT ∈ setup.NStar.verts :=
    hNsub.isSubdigraph.verts_subset (hι.mapsTo rT hrT_Tdag)
  -- Build a path in N from ρ_N to ι(rT) starting with (ρ_N, rN).
  have htop_arc : (setup.rhoN, rN) ∈ setup.N.arcs := by
    simp only [BinNetSetup.N_eq_addRoot, addRoot_arcs, Finset.mem_insert]; exact Or.inl rfl
  have hreach_rN : setup.NStar.Reaches rN (ι rT) :=
    setup.NStar_net.isDAG.root_reaches setup.NStar_net.isRooted hιrT_NStar
  obtain ⟨Ptop, hPtop_first, hPtop_last, hPtop_fa⟩ :
      ∃ P : DirPath setup.N, P.first = setup.rhoN ∧ P.last = ι rT ∧
        P.firstArc = (setup.rhoN, rN) := by
    by_cases heq : rN = ι rT
    · exact ⟨DirPath.single htop_arc, rfl, heq, rfl⟩
    · obtain ⟨Q, hQf, hQl⟩ :=
        setup.NStar_net.isDAG.exists_dirPath_of_strictReaches ⟨hreach_rN, heq⟩
      let QN : DirPath setup.N := Q.map id fun _ _ h => hsubN.arcs_subset h
      have hQNf : QN.first = rN := by rw [DirPath.first_map]; exact hQf
      have hQNl : QN.last = ι rT := by rw [DirPath.last_map]; exact hQl
      refine ⟨QN.cons setup.rhoN (hQNf.symm ▸ htop_arc), rfl, ?_, ?_⟩
      · rw [DirPath.last_cons, hQNl]
      · rw [DirPath.firstArc_cons, hQNf]
  -- Define φ on T.arcs.
  let φ : setup.T.arcs → DirPath setup.N := fun a =>
    if ha : a.1 ∈ setup.TStar.arcs then
      (emb2.paths ⟨a.1, ha⟩).map ι hmap_arc
    else Ptop
  have hT_arcs : ∀ e ∈ setup.T.arcs, e ∈ setup.TStar.arcs ∨ e = (setup.rhoT, rT) := by
    intro e he
    simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at he
    exact he.symm
  have htop_not_TStar : (setup.rhoT, rT) ∉ setup.TStar.arcs := fun h =>
    setup.rhoT_notMem (setup.TStar.fst_mem_verts h)
  have hφ_TStar : ∀ (a : setup.T.arcs) (ha : a.1 ∈ setup.TStar.arcs),
      φ a = (emb2.paths ⟨a.1, ha⟩).map ι hmap_arc := fun a ha => by simp [φ, ha]
  have hφ_top : ∀ (a : setup.T.arcs), a.1 = (setup.rhoT, rT) → φ a = Ptop := fun a ha => by
    simp [φ, ha, htop_not_TStar]
  -- Since `TStar` is rooted at `rT`, chaining `emb2.paths` along paths in `TStar` gives
  -- `Tdag.Reaches rT x` for every `x ∈ TStar.verts`.
  have hTdag_reach_rT : ∀ x ∈ setup.TStar.verts, Tdag.Reaches rT x := by
    intro x hx
    have hr := setup.TStar_tree.isNetwork.isDAG.root_reaches
      setup.TStar_tree.isNetwork.isRooted hx
    have hp := hr.path
    clear hx hr
    induction hp with
    | refl => exact reaches_refl hrT_Tdag
    | @tail y z _ hyz ih =>
      let hP := emb2.paths ⟨(y, z), hyz⟩
      have hre : Tdag.Reaches y z := by
        have := (hP.strictReaches_first_last hTdag.isDAG).reaches
        rwa [emb2.first_eq, emb2.last_eq] at this
      exact reaches_trans ih hre
  have hN_reach_ιrT : ∀ (a : setup.T.arcs) (ha : a.1 ∈ setup.TStar.arcs) {e : V × V},
      e ∈ (φ a).arcSet → setup.N.Reaches (ι rT) e.1 := by
    intro a ha e he
    rw [hφ_TStar a ha, DirPath.arcSet_map, Finset.mem_image] at he
    obtain ⟨e0, he0, rfl⟩ := he
    have hre1 : Tdag.Reaches rT a.1.1 := hTdag_reach_rT a.1.1 (setup.TStar.fst_mem_verts ha)
    have hre2 : Tdag.Reaches a.1.1 e0.1 := by
      have := ((emb2.paths ⟨a.1, ha⟩).reaches_of_mem_arcSet he0).1
      rwa [emb2.first_eq] at this
    have hre := reaches_trans hre1 hre2
    have hNre : ∀ {u v}, Tdag.Reaches u v → setup.N.Reaches (ι u) (ι v) := by
      intro u v huv
      refine ⟨hsubN.verts_subset (hNsub.isSubdigraph.verts_subset (hι.mapsTo u huv.src_mem)),
        hsubN.verts_subset (hNsub.isSubdigraph.verts_subset (hι.mapsTo v huv.tgt_mem)), ?_⟩
      exact @Relation.ReflTransGen.lift _ _ Tdag.toDigraph.Adj setup.N.toDigraph.Adj ι
        (fun _ _ h => hmap_arc _ _ h) u v huv.path
    exact hNre hre
  have hN_dag : setup.N.IsDAG :=
    setup.NStar.addRoot_isDAG setup.NStar_net.isDAG setup.rhoN setup.rhoN_notMem
      setup.NStar_net.isRooted
  refine ⟨φ, ⟨?_, ?_, ?_, ?_⟩, fun h => by rw [hφ_top ⟨_, h⟩ rfl]; exact hPtop_fa⟩
  · -- (SPE1)
    intro a b hab
    have hb_TStar : b.1 ∈ setup.TStar.arcs := by
      rcases hT_arcs b.1 b.2 with hbS | hbeq
      · exact hbS
      · exfalso
        have h1 : a.1.2 = setup.rhoT := hab.trans (congrArg Prod.fst hbeq)
        rcases hT_arcs a.1 a.2 with haS | haeq
        · exact setup.rhoT_notMem (h1 ▸ setup.TStar.snd_mem_verts haS)
        · have : rT = setup.rhoT := (congrArg Prod.snd haeq).symm.trans h1
          exact setup.rhoT_notMem (this ▸ setup.TStar.root_mem_verts _)
    rw [hφ_TStar b hb_TStar, DirPath.first_map, emb2.first_eq]
    rcases hT_arcs a.1 a.2 with haS | haeq
    · rw [hφ_TStar a haS, DirPath.last_map, emb2.last_eq, hab]
    · rw [hφ_top a haeq, hPtop_last, ← hab, congrArg Prod.snd haeq]
  · -- (SPE2)
    intro a b hne
    rcases hT_arcs a.1 a.2 with haS | haeq <;> rcases hT_arcs b.1 b.2 with hbS | hbeq
    · rw [arcDisjoint_iff_disjoint, hφ_TStar a haS, hφ_TStar b hbS, DirPath.arcSet_map,
        DirPath.arcSet_map,
        Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨e1, he1m, hfe1⟩ := Finset.mem_image.mp he1
      obtain ⟨e2, he2m, hfe2⟩ := Finset.mem_image.mp he2
      have he1T := (emb2.paths ⟨a.1, haS⟩).mem_arcs_of_mem_arcSet he1m
      have he2T := (emb2.paths ⟨b.1, hbS⟩).mem_arcs_of_mem_arcSet he2m
      have h1 : e1.1 = e2.1 := hι.injOn (Tdag.fst_mem_verts he1T) (Tdag.fst_mem_verts he2T)
        (congrArg Prod.fst (hfe1.trans hfe2.symm))
      have h2 : e1.2 = e2.2 := hι.injOn (Tdag.snd_mem_verts he1T) (Tdag.snd_mem_verts he2T)
        (congrArg Prod.snd (hfe1.trans hfe2.symm))
      exact Finset.disjoint_left.mp (emb2.arcDisjoint ⟨a.1, haS⟩ ⟨b.1, hbS⟩ hne) he1m
        ((Prod.ext h1 h2) ▸ he2m)
    · rw [arcDisjoint_iff_disjoint, hφ_top b hbeq, Finset.disjoint_left]
      intro e hea heb
      have h1 := hN_reach_ιrT a haS hea
      have h2 := (Ptop.reaches_of_mem_arcSet heb).2
      rw [hPtop_last] at h2
      have hstrict : setup.N.StrictReaches e.1 (ι rT) :=
        hN_dag.strictReaches_of_strict_reaches
          (strictReaches_of_arc (Ptop.mem_arcs_of_mem_arcSet heb)) h2
      exact hN_dag.acyclic e.1 (hN_dag.strictReaches_iff_transGen.mp
        (hN_dag.strictReaches_of_strict_reaches hstrict h1))
    · rw [arcDisjoint_iff_disjoint, hφ_top a haeq, Finset.disjoint_left]
      intro e hea heb
      have h1 := hN_reach_ιrT b hbS heb
      have h2 := (Ptop.reaches_of_mem_arcSet hea).2
      rw [hPtop_last] at h2
      have hstrict : setup.N.StrictReaches e.1 (ι rT) :=
        hN_dag.strictReaches_of_strict_reaches
          (strictReaches_of_arc (Ptop.mem_arcs_of_mem_arcSet hea)) h2
      exact hN_dag.acyclic e.1 (hN_dag.strictReaches_iff_transGen.mp
        (hN_dag.strictReaches_of_strict_reaches hstrict h1))
    · exact absurd ((congrArg Prod.fst haeq).trans (congrArg Prod.fst hbeq).symm) hne
  · -- (SPE3)
    intro a b h1 h2
    have haS : a.1 ∈ setup.TStar.arcs := by
      rcases hT_arcs a.1 a.2 with haS | haeq
      · exact haS
      · rcases hT_arcs b.1 b.2 with hbS | hbeq
        · exfalso
          have hbr : b.1.1 = setup.rhoT := h1.symm.trans (congrArg Prod.fst haeq)
          exact setup.rhoT_notMem (hbr ▸ setup.TStar.fst_mem_verts hbS)
        · exact absurd ((congrArg Prod.snd haeq).trans (congrArg Prod.snd hbeq).symm) h2
    have hbS : b.1 ∈ setup.TStar.arcs := by
      rcases hT_arcs b.1 b.2 with hbS | hbeq
      · exact hbS
      · exfalso
        have har : a.1.1 = setup.rhoT := h1.trans (congrArg Prod.fst hbeq)
        exact setup.rhoT_notMem (har ▸ setup.TStar.fst_mem_verts haS)
    rw [eventuallyArcDisjoint_iff_list, hφ_TStar a haS, hφ_TStar b hbS]
    exact (emb2.eventuallyArcDisjoint ⟨a.1, haS⟩ ⟨b.1, hbS⟩ h1 h2).map_injOn
      (fun v hv => ((emb2.paths ⟨a.1, haS⟩).reaches_of_mem_verts hv).1.tgt_mem)
      (fun v hv => ((emb2.paths ⟨b.1, hbS⟩).reaches_of_mem_verts hv).1.tgt_mem)
      hι.injOn
  · -- (SPE4)
    intro a hℓ
    have hT_leaves : setup.T.leaves = setup.TStar.leaves :=
      setup.TStar.addRoot_leaves setup.rhoT setup.rhoT_notMem
        setup.TStar_tree.isNetwork.isRooted
    have hℓStar : a.1.2 ∈ setup.TStar.leaves := hT_leaves ▸ hℓ
    have hℓ_ne_rT : a.1.2 ≠ rT := by
      intro heq
      have hout0 := (mem_leaves.mp hℓStar).2
      have hroot2 := setup.TStar_tree.isNetwork.root_outDeg
      dsimp only [rT] at heq
      rw [heq] at hout0; omega
    have haS : a.1 ∈ setup.TStar.arcs := by
      rcases hT_arcs a.1 a.2 with haS | haeq
      · exact haS
      · exact absurd (congrArg Prod.snd haeq) hℓ_ne_rT
    rw [hφ_TStar a haS, DirPath.last_map, emb2.last_eq]
    have hℓTdag : a.1.2 ∈ Tdag.leaves := by
      have hL1 := (hsubdiv.isOutTree hT'.isOutTree).2.1
      have hL2 := hTout.isTree setup.TStar_tree |>.2
      rwa [hL1, hL2]
    exact hι.leaf_id a.1.2 hℓTdag

end Papers.arxiv_2511_20771
