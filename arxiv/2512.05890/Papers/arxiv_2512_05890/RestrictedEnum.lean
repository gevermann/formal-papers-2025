module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron
   Geary, Robert P. Laudone, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_05890/README.md.
-/

public import Papers.arxiv_2512_05890.OddPartsIndex

/-!
# Fast Kernel Enumerators for Restricted Compositions and Meanders

Kernel-reducible enumerators for restricted compositions, partial-sum disjointness, BFS index
evaluation, and restricted meander counts (`arXiv:2512.05890v3`), proved equal to `Finset` counts
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Restricted composition list enumeration -/

/-- Fuel-bounded recursive enumerator of compositions of `n` with parts in `parts`. -/
@[expose] def compListsAux (parts : List ℕ) : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | fuel + 1, n + 1 => parts.flatMap fun p ↦
    if 0 < p ∧ p ≤ n + 1 then (compListsAux parts fuel (n + 1 - p)).map (p :: ·) else []

/-- Kernel-reducible list of all compositions of `n` whose parts belong to `parts`. -/
@[expose] def compLists (parts : List ℕ) (n : ℕ) : List (List ℕ) := compListsAux parts n n

@[simp] theorem compLists_zero (parts : List ℕ) : compLists parts 0 = [[]] := rfl

private lemma compListsAux_nodup {parts : List ℕ} (hnd : parts.Nodup) :
    ∀ fuel n : ℕ, (compListsAux parts fuel n).Nodup
  | _, 0 | 0, _ + 1 => by simp [compListsAux]
  | fuel + 1, n + 1 => List.nodup_flatMap.mpr ⟨fun p _ ↦ by
      split_ifs <;> [exact (compListsAux_nodup hnd fuel _).map fun _ _ h ↦
        (List.cons.inj h).2; exact .nil],
    hnd.imp fun {p₁ p₂} hne L h₁ h₂ ↦ by
      dsimp only at h₁ h₂; split_ifs at h₁ h₂ <;> try simp only [List.not_mem_nil] at h₁ h₂
      rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp h₂ with ⟨_, _, h⟩; exact hne (List.cons.inj h).1.symm⟩

/-- `compLists parts n` is duplicate-free when `parts.Nodup` and all parts are positive. -/
theorem compLists_nodup {parts : List ℕ} (hnd : parts.Nodup)
    (_hpos : ∀ p ∈ parts, 0 < p) (n : ℕ) : (compLists parts n).Nodup := compListsAux_nodup hnd n n

private lemma mem_compListsAux_iff {parts : List ℕ} (hpos : ∀ p ∈ parts, 0 < p) :
    ∀ {fuel n : ℕ}, n ≤ fuel → ∀ {L : List ℕ},
      L ∈ compListsAux parts fuel n ↔ L.sum = n ∧ ∀ x ∈ L, x ∈ parts
  | _, 0, _, L => by
    simp only [compListsAux, List.mem_singleton]
    refine ⟨fun h ↦ by subst h; simp, fun ⟨hs, hm⟩ ↦ ?_⟩
    rcases L with _ | ⟨a, _⟩; · rfl
    have := hpos a (hm a (by simp)); simp only [List.sum_cons] at hs; omega
  | 0, _ + 1, _, _ => by omega
  | fuel + 1, n + 1, hnf, L => by
    simp only [compListsAux, List.mem_flatMap]; refine ⟨fun ⟨p, hp, hL⟩ ↦ ?_, fun ⟨hs, hm⟩ ↦ ?_⟩
    · split_ifs at hL; swap; · exact absurd hL List.not_mem_nil
      rcases List.mem_map.mp hL with ⟨L', hL', rfl⟩
      have ih := (mem_compListsAux_iff hpos (by omega)).mp hL'
      exact ⟨by simp [ih.1]; omega, fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hp) (ih.2 x)⟩
    · rcases L with _ | ⟨p, L'⟩; · simp at hs
      have hp := hm p (by simp); have hp0 := hpos p hp; simp only [List.sum_cons] at hs
      exact ⟨p, hp, by simp only [hp0, show p ≤ n + 1 by omega, and_self, ↓reduceIte,
        List.mem_map]; exact ⟨L', (mem_compListsAux_iff hpos (by omega)).mpr
          ⟨by omega, fun x hx ↦ hm x (by simp [hx])⟩, rfl⟩⟩

/-- Exact membership characterization for `compLists parts n`. -/
theorem mem_compLists_iff {parts : List ℕ} (hpos : ∀ p ∈ parts, 0 < p) {n : ℕ} {L : List ℕ} :
    L ∈ compLists parts n ↔ L.sum = n ∧ ∀ x ∈ L, x ∈ parts := mem_compListsAux_iff hpos le_rfl

/-! ### Linear two-pointer partial-sum indecomposability check -/

/-- Two-pointer check testing if `L₁`, `L₂` share no proper nonempty partial sum. -/
@[expose] def listsDisjointPS : List ℕ → List ℕ → Bool
  | x :: xs, y :: ys =>
    Nat.rec (motive := fun _ ↦ ℕ → ℕ → List ℕ → List ℕ → Bool) (fun _ _ _ _ ↦ false)
      (fun _ ih s₁ s₂ as bs ↦ if s₁ == s₂ then as.isEmpty && bs.isEmpty
        else if s₁ < s₂ then as.casesOn false fun a as' ↦ ih (s₁ + a) s₂ as' bs
        else bs.casesOn false fun b bs' ↦ ih s₁ (s₂ + b) as bs')
      (xs.length + ys.length + 1) x y xs ys
  | _, _ => false
private def psGo : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → List ℕ → List ℕ → Bool) (fun _ _ _ _ ↦ false)
    (fun _ ih s₁ s₂ as bs ↦ if s₁ == s₂ then as.isEmpty && bs.isEmpty
      else if s₁ < s₂ then as.casesOn false fun a as' ↦ ih (s₁ + a) s₂ as' bs
      else bs.casesOn false fun b bs' ↦ ih s₁ (s₂ + b) as bs')
private lemma psShift {s₁ s₂ x : ℕ} {xs' ys : List ℕ} (hlt : s₁ < s₂) :
    (∀ i ≤ xs'.length, ∀ j ≤ ys.length,
      s₁ + x + (xs'.take i).sum = s₂ + (ys.take j).sum → i = xs'.length ∧ j = ys.length) ↔
    (∀ i ≤ (x :: xs').length, ∀ j ≤ ys.length,
      s₁ + ((x :: xs').take i).sum = s₂ + (ys.take j).sum →
        i = (x :: xs').length ∧ j = ys.length) := by
  refine ⟨fun h i hi j hj hij ↦ ?_, fun h i hi j hj hij ↦ ?_⟩
  · rcases i with _ | i; · simp only [List.take_zero, List.sum_nil, add_zero] at hij; omega
    have := h i (by simp at hi; omega) j hj
      (by simpa [List.take_succ_cons, List.sum_cons, add_assoc] using hij); simp; omega
  · have := h (i + 1) (by simp; omega) j hj
      (by simpa [List.take_succ_cons, List.sum_cons, add_assoc] using hij); simp at this ⊢; omega

private lemma psGo_eq_true_iff :
    ∀ (fuel s₁ s₂ : ℕ) (xs ys : List ℕ), xs.length + ys.length + 1 ≤ fuel →
      (∀ a ∈ xs, 0 < a) → (∀ b ∈ ys, 0 < b) → s₁ + xs.sum = s₂ + ys.sum →
      (psGo fuel s₁ s₂ xs ys = true ↔ ∀ i ≤ xs.length, ∀ j ≤ ys.length,
        s₁ + (xs.take i).sum = s₂ + (ys.take j).sum → i = xs.length ∧ j = ys.length)
  | 0, _, _, _, _, hfuel, _, _, _ => by omega
  | fuel + 1, s₁, s₂, xs, ys, hfuel, hxs, hys, hsum => by
    change (if s₁ == s₂ then xs.isEmpty && ys.isEmpty
      else if s₁ < s₂ then xs.casesOn false fun x xs' ↦ psGo fuel (s₁ + x) s₂ xs' ys
      else ys.casesOn false fun y ys' ↦ psGo fuel s₁ (s₂ + y) xs ys') = true ↔ _
    split_ifs with heq hlt
    · have hs := beq_iff_eq.mp heq; subst hs; simp only [Bool.and_eq_true, List.isEmpty_iff]
      exact ⟨fun ⟨h1, h2⟩ i hi j hj _ ↦ by
          subst h1; subst h2; simp only [List.length_nil] at hi hj ⊢; omega,
        fun h ↦ have h0 := h 0 (Nat.zero_le _) 0 (Nat.zero_le _) (by simp)
          ⟨List.eq_nil_of_length_eq_zero h0.1.symm, List.eq_nil_of_length_eq_zero h0.2.symm⟩⟩
    · rcases xs with _ | ⟨x, xs'⟩; · simp only [List.sum_nil, add_zero] at hsum; omega
      rw [psGo_eq_true_iff fuel (s₁ + x) s₂ xs' ys (by simp at hfuel; omega)
        (fun a ha ↦ hxs a (.tail x ha)) hys (by simpa [List.sum_cons, add_assoc] using hsum)]
      exact psShift hlt
    · have hne : s₁ ≠ s₂ := fun h ↦ heq (beq_iff_eq.mpr h)
      rcases ys with _ | ⟨y, ys'⟩; · simp only [List.sum_nil, add_zero] at hsum; omega
      rw [psGo_eq_true_iff fuel s₁ (s₂ + y) xs ys' (by simp at hfuel; omega) hxs
        (fun b hb ↦ hys b (.tail y hb)) (by simpa [List.sum_cons, add_assoc] using hsum)]
      have hs := psShift (s₁ := s₂) (s₂ := s₁) (x := y) (xs' := ys') (ys := xs) (by omega)
      exact ⟨fun h i hi j hj e ↦ (hs.mp (fun j hj i hi h' ↦ (h i hi j hj h'.symm).symm)
        j hj i hi e.symm).symm, fun h i hi j hj e ↦ (hs.mpr (fun j hj i hi h' ↦
        (h i hi j hj h'.symm).symm) j hj i hi e.symm).symm⟩
private lemma take_sum_lt_sum_of_lt :
    ∀ {xs : List ℕ}, (∀ a ∈ xs, 0 < a) → ∀ {i : ℕ}, i < xs.length → (xs.take i).sum < xs.sum
  | [], _, _, hi => by simp at hi
  | x :: _, hxs, 0, _ => by have := hxs x (by simp); simp; omega
  | x :: xs, hxs, i + 1, hi => by
    have := take_sum_lt_sum_of_lt (fun a ha ↦ hxs a (.tail x ha)) (by simp at hi; omega)
    simp only [List.take_succ_cons, List.sum_cons]; omega
private lemma mem_partialSums_cons {n x : ℕ} {xs : List ℕ} {c : Composition n}
    (hc : c.blocks = x :: xs) {m : ℕ} :
    m ∈ partialSums c ↔ ∃ i ≤ xs.length, x + (xs.take i).sum = m := by
  have hlen : c.length = xs.length + 1 := by simp [Composition.length, hc]
  rw [mem_partialSums_iff]; exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, by omega,
    by simpa [Composition.sizeUpTo, hc] using hi⟩,
    fun ⟨i, hi, he⟩ ↦ ⟨⟨i, by omega⟩, by simpa [Composition.sizeUpTo, hc] using he⟩⟩

/-- `listsDisjointPS M.upper.blocks M.lower.blocks = true` iff `M` is indecomposable. -/
theorem listsDisjointPS_eq_true_iff {n : ℕ} (M : Meander n) :
    listsDisjointPS M.upper.blocks M.lower.blocks = true ↔ M.IsIndecomposable := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(Composition.blocks_eq_nil M.upper).mpr rfl, listsDisjointPS]
  · rcases hu : M.upper.blocks with _ | ⟨x, xs⟩
    · exact absurd ((Composition.blocks_eq_nil M.upper).mp hu) hn.ne'
    rcases hl : M.lower.blocks with _ | ⟨y, ys⟩
    · exact absurd ((Composition.blocks_eq_nil M.lower).mp hl) hn.ne'
    have hxs : ∀ a ∈ xs, 0 < a := fun a ha ↦ M.upper.blocks_pos (hu ▸ .tail x ha)
    have hys : ∀ b ∈ ys, 0 < b := fun b hb ↦ M.lower.blocks_pos (hl ▸ .tail y hb)
    have hsumu : x + xs.sum = n := by simpa [hu] using M.upper.blocks_sum
    have hsuml : y + ys.sum = n := by simpa [hl] using M.lower.blocks_sum
    change psGo (xs.length + ys.length + 1) x y xs ys = true ↔ _
    rw [psGo_eq_true_iff _ _ _ _ _ le_rfl hxs hys (by omega),
      M.isIndecomposable_iff_inter_partialSums hn]
    refine ⟨fun h ↦ ?_, fun hI i hi j hj hij ↦ ?_⟩
    · ext a; simp only [Finset.mem_inter, mem_partialSums_cons hu, mem_partialSums_cons hl,
        Finset.mem_singleton]
      refine ⟨fun ⟨⟨i, hi, ha⟩, ⟨j, hj, he⟩⟩ ↦ ?_, fun ha ↦ ?_⟩
      · subst ha; simpa [(h i hi j hj he.symm).1] using hsumu
      · subst ha; rw [← mem_partialSums_cons hu, ← mem_partialSums_cons hl]
        exact ⟨self_mem_partialSums M.upper hn, self_mem_partialSums M.lower hn⟩
    · have hm : x + (xs.take i).sum ∈ partialSums M.upper ∩ partialSums M.lower :=
        Finset.mem_inter.mpr ⟨(mem_partialSums_cons hu).mpr ⟨i, hi, rfl⟩,
          (mem_partialSums_cons hl).mpr ⟨j, hj, hij.symm⟩⟩
      rw [hI, Finset.mem_singleton] at hm
      exact ⟨by by_contra e; have := take_sum_lt_sum_of_lt hxs (lt_of_le_of_ne hi e); omega,
             by by_contra e; have := take_sum_lt_sum_of_lt hys (lt_of_le_of_ne hj e); omega⟩

/-! ### Kernel-fast BFS meander index `listPairIndex` -/

/-- Kernel-fast combinatorial index `2c + p` of `(L₁, L₂)` on `n` nodes via `listArcVal` BFS. -/
@[expose] def listPairIndex (n : ℕ) (L₁ L₂ : List ℕ) : ℕ :=
  let push (x : ℕ) (st : List ℕ × List ℕ) := if st.2.elem x then st else (x :: st.1, x :: st.2)
  let bfs (u : ℕ) := (Nat.rec (motive := fun _ ↦ List ℕ → List ℕ → List ℕ) (fun _ vis ↦ vis)
    (fun _ ih q vis ↦ q.casesOn vis fun v q' ↦
      let st := push (listArcVal L₂ v) (push (listArcVal L₁ v) (q', vis)); ih st.1 st.2)
    n) [u] [u]
  (List.range n).foldl (fun acc u ↦ let comp := bfs u
    acc + if comp.all (u ≤ ·) then
      if comp.all fun w ↦ listArcVal L₁ w != w && listArcVal L₂ w != w then 2 else 1 else 0) 0

private def bfsPush (x : ℕ) (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if st.2.elem x then st else (x :: st.1, x :: st.2)
private def bfsStep (L₁ L₂ : List ℕ) (v : ℕ) (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  bfsPush (listArcVal L₂ v) (bfsPush (listArcVal L₁ v) st)
private def compBfs (L₁ L₂ : List ℕ) (fuel : ℕ) (q vis : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ ↦ List ℕ → List ℕ → List ℕ) (fun _ vis ↦ vis)
    (fun _ ih q vis ↦ q.casesOn vis fun v q' ↦
      let st := bfsStep L₁ L₂ v (q', vis); ih st.1 st.2) fuel q vis

private lemma nodup_length_le {l₁ l₂ : List ℕ} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  classical
  simpa [List.toFinset_card_of_nodup hnd] using (Finset.card_le_card fun x hx ↦
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))).trans (List.toFinset_card_le l₂)

private lemma bfsPush_inv {n : ℕ} (M : Meander n) (u : Fin n) (x : ℕ) (st : List ℕ × List ℕ)
    (hq : st.1.Nodup) (hvis : st.2.Nodup) (hsub : ∀ y ∈ st.1, y ∈ st.2)
    (hx : ∃ h : x < n, M.meanderGraph.Reachable u ⟨x, h⟩)
    (hreach : ∀ y ∈ st.2, ∃ h : y < n, M.meanderGraph.Reachable u ⟨y, h⟩) :
    let r := bfsPush x st
    r.1.Nodup ∧ r.2.Nodup ∧ (∀ y ∈ r.1, y ∈ r.2) ∧ (∀ y ∈ st.2, y ∈ r.2) ∧ x ∈ r.2 ∧
    (∀ y ∈ r.2, ∃ h : y < n, M.meanderGraph.Reachable u ⟨y, h⟩) ∧
    (∀ y ∈ r.2, y ∉ r.1 → y ∈ st.2 ∧ y ∉ st.1) ∧
    r.2.length - r.1.length = st.2.length - st.1.length := by
  dsimp only [bfsPush]; split_ifs with hm
  · exact ⟨hq, hvis, hsub, fun _ h ↦ h, List.elem_iff.mp hm, hreach, fun _ a b ↦ ⟨a, b⟩, rfl⟩
  · have hn : x ∉ st.2 := fun h ↦ hm (List.elem_iff.mpr h)
    exact ⟨List.nodup_cons.mpr ⟨fun h ↦ hn (hsub x h), hq⟩, List.nodup_cons.mpr ⟨hn, hvis⟩,
      fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ by simp [h]) (fun h ↦ .tail x (hsub y h)),
      fun _ ↦ .tail x, by simp, fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hx) (hreach y),
      fun y hy hyq ↦ (List.mem_cons.mp hy).elim (fun h ↦ absurd (by simp [h]) hyq)
        (fun h ↦ ⟨h, fun hq' ↦ hyq (.tail x hq')⟩), by simp⟩

private lemma compBfs_inv {n : ℕ} (M : Meander n) (u : Fin n) :
    ∀ (fuel : ℕ) (q vis : List ℕ), q.Nodup → vis.Nodup → (∀ x ∈ q, x ∈ vis) → u.val ∈ vis →
      (∀ x ∈ vis, ∃ hx : x < n, M.meanderGraph.Reachable u ⟨x, hx⟩) →
      (∀ x ∈ vis, x ∉ q → ∀ hx : x < n,
        (M.upperArc ⟨x, hx⟩).val ∈ vis ∧ (M.lowerArc ⟨x, hx⟩).val ∈ vis) →
      n ≤ vis.length - q.length + fuel →
      let res := compBfs M.upper.blocks M.lower.blocks fuel q vis
      u.val ∈ res ∧ (∀ x ∈ res, ∃ hx : x < n, M.meanderGraph.Reachable u ⟨x, hx⟩) ∧
      (∀ x ∈ res, ∀ hx : x < n, (M.upperArc ⟨x, hx⟩).val ∈ res ∧ (M.lowerArc ⟨x, hx⟩).val ∈ res)
  | 0, q, vis, hq, hvis, hsub, hu, hreach, hclosed, hfuel => by
    have hc := nodup_length_le hvis fun x hx ↦ List.mem_range.mpr (hreach x hx).1
    have := nodup_length_le hq hsub; simp only [List.length_range] at hc
    obtain rfl : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨hu, hreach, fun x hx ↦ hclosed x hx (by simp)⟩
  | _ + 1, [], _, _, _, _, hu, hr, hcl, _ => ⟨hu, hr, fun x hx ↦ hcl x hx (by simp)⟩
  | fuel + 1, v :: q', vis, hq, hvis, hsub, hu, hreach, hclosed, hfuel => by
    have hc_eq : compBfs M.upper.blocks M.lower.blocks (fuel + 1) (v :: q') vis =
        let st := bfsStep M.upper.blocks M.lower.blocks v (q', vis)
        compBfs M.upper.blocks M.lower.blocks fuel st.1 st.2 := rfl
    rw [hc_eq]; rcases List.nodup_cons.mp hq with ⟨_, hq'⟩
    rcases hreach v (hsub v (by simp)) with ⟨hv, hrv⟩
    rcases bfsPush_inv M u (listArcVal M.upper.blocks v) (q', vis) hq' hvis
      (fun x hx ↦ hsub x (.tail v hx)) ⟨_, hrv.trans (M.reachable_upperArc ⟨v, hv⟩)⟩ hreach with
      ⟨hq1, hv1, hs1, hvv1, ha1, hr1, hcl1, hd1⟩
    rcases bfsPush_inv M u (listArcVal M.lower.blocks v) _ hq1 hv1 hs1
      ⟨_, hrv.trans (M.reachable_lowerArc ⟨v, hv⟩)⟩ hr1 with
      ⟨hq2, hv2, hs2, hv12, hb2, hr2, hcl2, hd2⟩
    dsimp only [bfsStep] at hd1 ⊢
    have := nodup_length_le hq hsub; simp only [List.length_cons] at hfuel this
    refine compBfs_inv M u fuel _ _ hq2 hv2 hs2 (hv12 _ (hvv1 _ hu)) hr2 (fun x hx hxq hlt ↦ ?_)
      (by omega)
    rcases hcl2 x hx hxq with ⟨hx1, hxq1⟩
    by_cases hxv : x = v; · subst hxv; exact ⟨hv12 _ ha1, hb2⟩
    rcases hcl1 x hx1 hxq1 with ⟨hx0, hxq'⟩; have hc := hclosed x hx0 (by simp [hxv, hxq']) hlt
    exact ⟨hv12 _ (hvv1 _ hc.1), hv12 _ (hvv1 _ hc.2)⟩

private lemma compBfs_spec {n : ℕ} (M : Meander n) (u : Fin n) :
    let comp := compBfs M.upper.blocks M.lower.blocks n [u.val] [u.val]
    (∀ x ∈ comp, x < n) ∧ (∀ w : Fin n, w.val ∈ comp ↔ M.meanderGraph.Reachable u w) := by
  have ⟨hu, hreach, hclosed⟩ := compBfs_inv M u n [u.val] [u.val] (List.nodup_singleton _)
    (List.nodup_singleton _) (fun _ h ↦ h) (by simp) (fun _ hx ↦ by
      simp only [List.mem_singleton] at hx; subst hx; exact ⟨u.isLt, by rfl⟩)
    (fun _ hx hn ↦ absurd hx hn) (by simp)
  refine ⟨fun x hx ↦ (hreach x hx).1, fun w ↦ ⟨fun hw ↦ (hreach w.val hw).2, fun hr ↦ ?_⟩⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr; induction hr with
  | refl => exact hu
  | @tail b _ _ hadj ih => rcases (M.meanderGraph_adj b _).mp hadj with ⟨_, h | h⟩
    <;> [exact h ▸ (hclosed b.val ih b.isLt).1; exact h ▸ (hclosed b.val ih b.isLt).2]

private lemma compBfs_all_eq_finRange {n : ℕ} (M : Meander n) (u : Fin n)
    (p : ℕ → Bool) (q : Fin n → Bool) (hpq : ∀ w : Fin n, p w.val = true ↔ q w = true) :
    (compBfs M.upper.blocks M.lower.blocks n [u.val] [u.val]).all p =
      (List.finRange n).all fun w ↦ !(M.reachBool u w) || q w := by
  have ⟨hlt, hmem⟩ := compBfs_spec M u; refine Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨fun h w ↦ ?_, fun h x hx ↦ (h ⟨x, hlt x hx⟩).elim
    (fun hf ↦ by simp [(M.reachBool_eq_true_iff u ⟨x, hlt x hx⟩).mpr ((hmem _).mp hx)] at hf)
    (hpq ⟨x, hlt x hx⟩).mpr⟩
  cases hrb : M.reachBool u w
  · exact .inl rfl
  · exact .inr ((hpq w).mp (h w.val ((hmem w).mpr ((M.reachBool_eq_true_iff u w).mp hrb))))

private lemma foldl_add_eq_map_sum {α : Type*} (f : α → ℕ) (l : List α) :
    l.foldl (fun acc x ↦ acc + f x) 0 = (l.map f).sum := by
  suffices ∀ i, l.foldl (fun acc x ↦ acc + f x) i = i + (l.map f).sum by simpa using this 0
  intro i; induction l generalizing i with | nil => simp | cons _ _ ih => simp [ih, add_assoc]

/-- `listPairIndex n M.upper.blocks M.lower.blocks` equals `M.meanderIndex`. -/
theorem listPairIndex_eq_meanderIndex {n : ℕ} (M : Meander n) :
    listPairIndex n M.upper.blocks M.lower.blocks = M.meanderIndex := by
  have hsum : M.compIndex = ((List.finRange n).map fun u ↦
      if M.isMinInCompBool u then (if M.isCycleAtBool u then 2 else 1) else 0).sum := by
    rw [Meander.compIndex_def, Meander.compCycleCount_def, Meander.compPathCount_def]
    induction List.finRange n with | nil => simp | cons a _ _ =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      cases M.isMinInCompBool a <;> cases M.isCycleAtBool a <;> simp <;> omega
  rw [M.meanderIndex_eq_compIndex, hsum, listPairIndex, foldl_add_eq_map_sum,
    show List.range n = (List.finRange n).map Fin.val from
      (List.ext_getElem (by simp) fun _ _ _ ↦ by simp).symm, List.map_map]
  refine congr_arg List.sum (List.map_congr_left fun u _ ↦ ?_)
  change (if (compBfs _ _ n [u.val] [u.val]).all (u.val ≤ ·) then
    if (compBfs _ _ n [u.val] [u.val]).all _ then 2 else 1 else 0) = _
  rw [compBfs_all_eq_finRange M u _ (fun w ↦ decide (u ≤ w)) (fun _ ↦ by simp),
    compBfs_all_eq_finRange M u _ (fun w ↦ decide (M.upperArc w ≠ w) && decide (M.lowerArc w ≠ w))
      fun _ ↦ by simp [Fin.ext_iff]; rfl]; rfl

/-! ### Kernel-computable restricted meander enumerators -/

/-- Fast kernel-computable count `a_{n,k}^J` for `J = {x | x ∈ parts}`. -/
@[expose] def enumMeanderCount (parts : List ℕ) (n k : ℕ) : ℕ := let cs := compLists parts n
  cs.foldl (fun acc L₁ ↦ acc + cs.countP fun L₂ ↦ listPairIndex n L₁ L₂ == k) 0

/-- Fast kernel-computable cardinality `|\mathcal{M}_n^J|` for `J = {x | x ∈ parts}`. -/
@[expose] def enumRestrictedMeandersCard (parts : List ℕ) (n : ℕ) : ℕ :=
  let m := (compLists parts n).length; m * m

/-- Fast kernel-computable count in `\mathcal{I}_n^J` with filter `p` and index `k`. -/
@[expose] def enumIndecompFilterCount (parts : List ℕ) (p : List ℕ → List ℕ → Bool) (n k : ℕ) :
    ℕ := let cs := compLists parts n
  cs.foldl (fun acc L₁ ↦ acc + cs.countP fun L₂ ↦
    p L₁ L₂ && listsDisjointPS L₁ L₂ && (listPairIndex n L₁ L₂ == k)) 0

/-- Fast kernel-computable count in `\mathcal{I}_n^J` with filter `p`. -/
@[expose] def enumIndecompFilterTotalCount (parts : List ℕ) (p : List ℕ → List ℕ → Bool) (n : ℕ) :
    ℕ := let cs := compLists parts n
  cs.foldl (fun acc L₁ ↦ acc + cs.countP fun L₂ ↦ p L₁ L₂ && listsDisjointPS L₁ L₂) 0

/-- Fast kernel-computable count `i_{n,k}^J` for `J = {x | x ∈ parts}`. -/
@[expose] def enumIndecompCount (parts : List ℕ) (n k : ℕ) : ℕ :=
  enumIndecompFilterCount parts (fun _ _ ↦ true) n k

/-- Fast kernel-computable total indecomposable count `i_n^J` for `J = {x | x ∈ parts}`. -/
@[expose] def enumIndecompTotalCount (parts : List ℕ) (n : ℕ) : ℕ :=
  enumIndecompFilterTotalCount parts (fun _ _ ↦ true) n

private lemma sum_map_countP_product {α β : Type*} (f : α → β → Bool) (l₁ : List α)
    (l₂ : List β) :
    (l₁.map fun a ↦ l₂.countP (f a)).sum = (l₁ ×ˢ l₂).countP fun p ↦ f p.1 p.2 := by
  induction l₁ <;>
    simp [List.product_cons, List.countP_append, List.countP_map, Function.comp_def, *]

/-- Master count equivalence between filtered `restrictedMeanders` and `List.countP`. -/
theorem card_filter_restrictedMeanders_eq_countP {parts : List ℕ} (hnd : parts.Nodup)
    (hpos : ∀ x ∈ parts, 0 < x) {n : ℕ} (f : List ℕ → List ℕ → Bool) (P : Meander n → Prop)
    [DecidablePred P] (hPf : ∀ M : Meander n, P M ↔ f M.upper.blocks M.lower.blocks = true) :
    ((restrictedMeanders {x | x ∈ parts} n).filter P).card =
      ((compLists parts n).product (compLists parts n)).countP fun p ↦ f p.1 p.2 := by
  classical
  change _ = (compLists parts n ×ˢ compLists parts n).countP fun p ↦ f p.1 p.2
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    (((compLists_nodup hnd hpos n).product (compLists_nodup hnd hpos n)).filter _)]
  refine Finset.card_bij (fun M _ ↦ (M.upper.blocks, M.lower.blocks)) (fun M hM ↦ ?_)
    (fun _ _ _ _ h ↦ Meander.ext (Composition.ext (congr_arg Prod.fst h))
      (Composition.ext (congr_arg Prod.snd h))) fun ⟨L₁, L₂⟩ hp ↦ ?_
  · simp only [Finset.mem_filter, mem_restrictedMeanders_iff, Meander.hasPartsIn_iff,
      hasPartsIn_iff, List.mem_toFinset, List.mem_filter, List.mem_product,
      mem_compLists_iff hpos] at hM ⊢
    exact ⟨⟨⟨M.upper.blocks_sum, hM.1.1⟩, ⟨M.lower.blocks_sum, hM.1.2⟩⟩, (hPf M).mp hM.2⟩
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_product, mem_compLists_iff hpos] at hp
    let M : Meander n := ⟨(compOfList L₁ fun x hx ↦ hpos x (hp.1.1.2 x hx)).cast hp.1.1.1,
      (compOfList L₂ fun x hx ↦ hpos x (hp.1.2.2 x hx)).cast hp.1.2.1⟩
    exact ⟨M, Finset.mem_filter.mpr ⟨mem_restrictedMeanders_iff.mpr (Meander.hasPartsIn_iff.mpr
      ⟨hasPartsIn_iff.mpr hp.1.1.2, hasPartsIn_iff.mpr hp.1.2.2⟩), (hPf M).mpr hp.2⟩, rfl⟩

private lemma card_filter_restrictedIndecomp_eq_countP {parts : List ℕ} (hnd : parts.Nodup)
    (hpos : ∀ x ∈ parts, 0 < x) {n : ℕ} (f : List ℕ → List ℕ → Bool) (P : Meander n → Prop)
    [DecidablePred P]
    (hPf : ∀ M : Meander n, M.IsIndecomposable ∧ P M ↔ f M.upper.blocks M.lower.blocks = true) :
    ((restrictedIndecompMeanders {x | x ∈ parts} n).filter P).card =
      (compLists parts n).foldl (fun acc L₁ ↦ acc + (compLists parts n).countP (f L₁)) 0 := by
  classical
  rw [foldl_add_eq_map_sum, sum_map_countP_product]
  exact Eq.trans (congr_arg Finset.card (by ext M; simp only [Finset.mem_filter,
      mem_restrictedIndecompMeanders_iff, mem_restrictedMeanders_iff]; tauto))
    (card_filter_restrictedMeanders_eq_countP hnd hpos f (fun M ↦ M.IsIndecomposable ∧ P M) hPf)

/-- `(restrictedMeanders {x | x ∈ parts} n).card` equals `enumRestrictedMeandersCard parts n`. -/
theorem restrictedMeanders_card_eq {parts : List ℕ} (hnd : parts.Nodup)
    (hpos : ∀ x ∈ parts, 0 < x) (n : ℕ) :
    (restrictedMeanders {x | x ∈ parts} n).card = enumRestrictedMeandersCard parts n := by
  have h := card_filter_restrictedMeanders_eq_countP hnd hpos (n := n)
    (fun _ _ ↦ true) (fun _ ↦ True) (fun _ ↦ by simp)
  change _ = (compLists parts n ×ˢ compLists parts n).countP (fun _ ↦ true) at h
  simpa [enumRestrictedMeandersCard, List.countP_true, List.length_product] using h

/-- `meanderCount {x | x ∈ parts} n k` equals `enumMeanderCount parts n k`. -/
theorem meanderCount_eq_enumMeanderCount {parts : List ℕ} (hnd : parts.Nodup)
    (hpos : ∀ x ∈ parts, 0 < x) (n k : ℕ) :
    meanderCount {x | x ∈ parts} n k = enumMeanderCount parts n k := by
  rw [meanderCount_def, enumMeanderCount, foldl_add_eq_map_sum, sum_map_countP_product]
  exact card_filter_restrictedMeanders_eq_countP hnd hpos (fun L₁ L₂ ↦ listPairIndex n L₁ L₂ == k)
    (fun M ↦ M.meanderIndex = k) (fun M ↦ by simp [listPairIndex_eq_meanderIndex M])

/-- Filtered indexed equivalence for `restrictedIndecompMeanders {x | x ∈ parts} n`. -/
theorem card_filter_restrictedIndecompMeanders_index_eq {parts : List ℕ} (hnd : parts.Nodup)
    (hpos : ∀ x ∈ parts, 0 < x) (p : List ℕ → List ℕ → Bool) {n k : ℕ} (Q : Meander n → Prop)
    [DecidablePred Q] (hQp : ∀ M : Meander n, Q M ↔ p M.upper.blocks M.lower.blocks = true) :
    ((restrictedIndecompMeanders {x | x ∈ parts} n).filter
      fun M ↦ Q M ∧ M.meanderIndex = k).card = enumIndecompFilterCount parts p n k :=
  card_filter_restrictedIndecomp_eq_countP hnd hpos
    (fun L₁ L₂ ↦ p L₁ L₂ && listsDisjointPS L₁ L₂ && (listPairIndex n L₁ L₂ == k)) _
    (fun M ↦ by simp only [Bool.and_eq_true, beq_iff_eq, listsDisjointPS_eq_true_iff M,
      listPairIndex_eq_meanderIndex M, ← hQp M]; tauto)

/-- Filtered total equivalence for `restrictedIndecompMeanders {x | x ∈ parts} n`. -/
theorem card_filter_restrictedIndecompMeanders_eq {parts : List ℕ} (hnd : parts.Nodup)
    (hpos : ∀ x ∈ parts, 0 < x) (p : List ℕ → List ℕ → Bool) {n : ℕ} (Q : Meander n → Prop)
    [DecidablePred Q] (hQp : ∀ M : Meander n, Q M ↔ p M.upper.blocks M.lower.blocks = true) :
    ((restrictedIndecompMeanders {x | x ∈ parts} n).filter Q).card =
      enumIndecompFilterTotalCount parts p n :=
  card_filter_restrictedIndecomp_eq_countP hnd hpos
    (fun L₁ L₂ ↦ p L₁ L₂ && listsDisjointPS L₁ L₂) Q
    (fun M ↦ by simp only [Bool.and_eq_true, listsDisjointPS_eq_true_iff M, ← hQp M]; tauto)

/-- `indecompCount {x | x ∈ parts} n k` equals `enumIndecompCount parts n k`. -/
theorem indecompCount_eq_enumIndecompCount {parts : List ℕ} (hnd : parts.Nodup)
    (hpos : ∀ x ∈ parts, 0 < x) (n k : ℕ) :
    indecompCount {x | x ∈ parts} n k = enumIndecompCount parts n k := by
  simpa [indecompCount_def, enumIndecompCount] using
    card_filter_restrictedIndecompMeanders_index_eq hnd hpos (n := n) (k := k)
      (fun _ _ ↦ true) (fun _ ↦ True) (fun _ ↦ by simp)

/-- `indecompTotalCount {x | x ∈ parts} n` equals `enumIndecompTotalCount parts n`. -/
theorem indecompTotalCount_eq_enumIndecompTotalCount {parts : List ℕ} (hnd : parts.Nodup)
    (hpos : ∀ x ∈ parts, 0 < x) (n : ℕ) :
    indecompTotalCount {x | x ∈ parts} n = enumIndecompTotalCount parts n := by
  simpa [indecompTotalCount_def, enumIndecompTotalCount] using
    card_filter_restrictedIndecompMeanders_eq hnd hpos (n := n)
      (fun _ _ ↦ true) (fun _ ↦ True) (fun _ ↦ by simp)

private theorem enumIndecompCount_one_seven_sanity : enumIndecompCount [1, 7] 13 4 = 0 ∧
    enumIndecompCount [1, 7] 13 7 = 2 ∧ enumIndecompCount [1, 7] 15 6 = 10 := by decide

end Papers.arxiv_2512_05890
end
