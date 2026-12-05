module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Peruzzo, Giacomo Baggio, Francesco
   Ticozzi, "Obtaining Structural Network Controllability with Higher-Order Local Dynamics",
   arXiv:2504.17417 (v1), https://arxiv.org/abs/2504.17417. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17417.Defs
public import Mathlib.Basic.Complex.Basic

/-!
# Cactus Forest Decomposition and Cycle-Forcing Lemmas

This module constructs the cactus forest decomposition of a valid vertex-disjoint stem-cycle cover
in an input-accessible structured system, together with complex cycle-forcing and telescoping
recurrence lemmas used in the lower bound of Hosoe's theorem (`HosoeLower`).

## Main declarations

- `Papers.arxiv_2504_17417.stemSet`, `Papers.arxiv_2504_17417.cycSet`,
  `Papers.arxiv_2504_17417.mem_stemSet_iff`, `Papers.arxiv_2504_17417.mem_cycSet_iff`,
  `Papers.arxiv_2504_17417.disjoint_stemSet_cycSet`.
- `Papers.arxiv_2504_17417.exists_cactus_forest_map`.
- `Papers.arxiv_2504_17417.cycle_homog_pow`,
  `Papers.arxiv_2504_17417.cycle_single_forcing_ne_zero`,
  `Papers.arxiv_2504_17417.cycle_telescoping_eq`.

## Source correspondence

- Supporting graph-theoretic and algebraic infrastructure for Section III.A, Theorem 1
  (`\label{thm:gen_dim}`, lines 181–183).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_17417

section CactusDecomposition

private structure CactusStep (V U : Type*) (K : ℕ) where
  path : List (SystemNode V U)
  target : Fin K

/-- Finset of state vertices appearing in some stem of `C`. -/
noncomputable def stemSet {V U : Type*} [Fintype V] [DecidableEq V]
    (C : StemCycleCover V U) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ ∃ S ∈ C.stems, Sum.inl v ∈ S

/-- Finset of state vertices appearing in some elementary cycle of `C`. -/
noncomputable def cycSet {V U : Type*} [Fintype V] [DecidableEq V]
    (C : StemCycleCover V U) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ ∃ a : Fin C.cycles.length, Sum.inl v ∈ C.cycles[a]

private noncomputable def reachedStates {V U : Type*} [Fintype V] [DecidableEq V]
    (C : StemCycleCover V U) (steps : List (CactusStep V U C.cycles.length)) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    v ∈ stemSet C ∨
      (∃ st ∈ steps, Sum.inl v ∈ st.path.tail) ∨
      (∃ st ∈ steps, Sum.inl v ∈ C.cycles[st.target])

/-- Membership characterization for `stemSet C`. -/
theorem mem_stemSet_iff {V U : Type*} [Fintype V] [DecidableEq V]
    {C : StemCycleCover V U} {v : V} :
    v ∈ stemSet C ↔ ∃ S ∈ C.stems, Sum.inl v ∈ S := by
  classical simp [stemSet]

/-- Membership characterization for `cycSet C`. -/
theorem mem_cycSet_iff {V U : Type*} [Fintype V] [DecidableEq V]
    {C : StemCycleCover V U} {v : V} :
    v ∈ cycSet C ↔ ∃ a : Fin C.cycles.length, Sum.inl v ∈ C.cycles[a] := by
  classical simp [cycSet]

private lemma mem_reachedStates_iff {V U : Type*} [Fintype V] [DecidableEq V]
    {C : StemCycleCover V U} {steps : List (CactusStep V U C.cycles.length)} {v : V} :
    v ∈ reachedStates C steps ↔
      v ∈ stemSet C ∨ (∃ st ∈ steps, Sum.inl v ∈ st.path.tail) ∨
        (∃ st ∈ steps, Sum.inl v ∈ C.cycles[st.target]) := by
  classical simp [reachedStates]

private def CactusInv {V U P : Type*} [Fintype V] [DecidableEq V]
    (sys : StructuredSystem V U P) (C : StemCycleCover V U)
    (steps : List (CactusStep V U C.cycles.length)) : Prop :=
  (steps.map (·.target)).Nodup ∧
  ∀ idx : Fin steps.length,
    let st := steps[idx]
    let prev := reachedStates C (steps.take idx.1)
    sys.systemDigraph.IsDirectedPath st.path ∧
    2 ≤ st.path.length ∧
    (∀ w, st.path.head? = some w → match w with | .inr _ => True | .inl v => v ∈ prev) ∧
    (∀ k : ℕ, 1 ≤ k → k < st.path.length →
      ∃ x : V, st.path[k]? = some (.inl x) ∧ x ∉ prev) ∧
    (∀ k : ℕ, 1 ≤ k → k + 1 < st.path.length →
      ∃ x : V, st.path[k]? = some (.inl x) ∧ x ∉ cycSet C) ∧
    (∃ v : V, st.path.getLast? = some (.inl v) ∧ Sum.inl v ∈ C.cycles[st.target])

/-- In a vertex-disjoint stem-cycle cover, `stemSet C` and `cycSet C` are disjoint. -/
theorem disjoint_stemSet_cycSet {V U : Type*} [Fintype V] [DecidableEq V]
    {C : StemCycleCover V U} (hdisj : C.IsVertexDisjoint) :
    Disjoint (stemSet C) (cycSet C) := by
  rw [Finset.disjoint_left]; intro v hvS hvC
  obtain ⟨S, hS, hv1⟩ := mem_stemSet_iff.mp hvS
  obtain ⟨a, hv2⟩ := mem_cycSet_iff.mp hvC
  exact (List.pairwise_append.mp hdisj).2.2 S hS C.cycles[a] (List.getElem_mem a.isLt) hv1 hv2

private lemma cycles_disjoint_of_ne {V U : Type*} {C : StemCycleCover V U}
    (hdisj : C.IsVertexDisjoint) {a₁ a₂ : Fin C.cycles.length} (hne : a₁ ≠ a₂) :
    List.Disjoint C.cycles[a₁] C.cycles[a₂] := by
  have hpw := List.pairwise_iff_getElem.mp (List.pairwise_append.mp hdisj).2.1
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact hpw a₁.1 a₂.1 a₁.isLt a₂.isLt hlt
  · exact (hpw a₂.1 a₁.1 a₂.isLt a₁.isLt hlt).symm

private lemma mem_drop_getElem_eq {α : Type*} (l : List α) {i k : ℕ} (hik : i + k < l.length) :
    (l.drop i)[k]'(by rw [List.length_drop]; omega) = l[i + k]'hik :=
  List.getElem_drop

private lemma exists_cactus_steps {V U P : Type*} [Fintype V] [DecidableEq V]
    {sys : StructuredSystem V U P} (hacc : sys.IsInputAccessible)
    {C : StemCycleCover V U} (hval : C.IsValidIn sys.systemDigraph)
    (hdisj : C.IsVertexDisjoint) :
    ∃ steps : List (CactusStep V U C.cycles.length),
      CactusInv sys C steps ∧ steps.length = C.cycles.length := by
  classical
  have hbuild : ∀ m : ℕ, ∃ steps : List (CactusStep V U C.cycles.length),
      CactusInv sys C steps ∧
      (m ≤ C.cycles.length → (steps.map (·.target)).toFinset.card = m) := by
    intro m; induction m with
    | zero => refine ⟨[], ⟨List.nodup_nil, fun idx ↦ idx.elim0⟩, fun _ ↦ rfl⟩
    | succ m ih =>
      obtain ⟨steps, hinv, hcard_le⟩ := ih
      by_cases hm : m + 1 ≤ C.cycles.length
      · have hcard : (steps.map (·.target)).toFinset.card = m := hcard_le (Nat.le_of_succ_le hm)
        have hlt : (steps.map (·.target)).toFinset.card < Fintype.card (Fin C.cycles.length) := by
          rw [Fintype.card_fin]; omega
        obtain ⟨a₀, ha₀_not⟩ :
            ∃ a₀ : Fin C.cycles.length, a₀ ∉ (steps.map (·.target)).toFinset := by
          by_contra hall; push Not at hall
          have huniv : (steps.map (·.target)).toFinset = Finset.univ :=
            Finset.eq_univ_iff_forall.mpr hall
          rw [huniv, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
        obtain ⟨xs₀, hxs₀_ne, _, hxs₀_eq⟩ :=
          IsElemCycle.eq_map_inl (hval.2 C.cycles[a₀] (List.getElem_mem a₀.isLt))
        obtain ⟨q₀, hq₀⟩ : ∃ q₀ : V, Sum.inl q₀ ∈ C.cycles[a₀] := by
          cases xs₀ with
          | nil => exact absurd rfl hxs₀_ne
          | cons q _ => exact ⟨q, by rw [hxs₀_eq]; simp⟩
        have hq₀_not : q₀ ∉ reachedStates C steps := by
          intro hmem; rw [mem_reachedStates_iff] at hmem
          rcases hmem with hS | ⟨st, hst, htail⟩ | ⟨st, hst, hcyc⟩
          · exact Finset.disjoint_left.mp (disjoint_stemSet_cycSet hdisj) hS
              (mem_cycSet_iff.mpr ⟨a₀, hq₀⟩)
          · obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hst
            have hst_inv := hinv.2 ⟨idx, hidx_lt⟩
            obtain ⟨k, hk, hget⟩ := List.getElem_of_mem htail
            have hk1 : k + 1 < steps[idx].path.length := by rw [List.length_tail] at hk; omega
            have heq : steps[idx].path[k + 1]? = some (.inl q₀) := by
              rw [List.getElem?_eq_getElem hk1, ← List.getElem_tail (i := k) (h := hk)]
              exact congrArg some hget
            by_cases hlast : k + 2 < steps[idx].path.length
            · obtain ⟨x, hx, hx_ncyc⟩ := hst_inv.2.2.2.2.1 (k + 1) (by omega) hlast
              change steps[idx].path[k + 1]? = some (.inl x) at hx
              rw [heq, Option.some.injEq, Sum.inl.injEq] at hx; subst hx
              exact hx_ncyc (mem_cycSet_iff.mpr ⟨a₀, hq₀⟩)
            · obtain ⟨v, hv_last, hv_cyc⟩ := hst_inv.2.2.2.2.2
              have hne : steps[idx].path ≠ [] := hst_inv.1.ne_nil
              have hget_last : steps[idx].path[steps[idx].path.length - 1]? = some (.inl v) := by
                have hpos : 0 < steps[idx].path.length := List.length_pos_iff.mpr hne
                rw [List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.zero_lt_one),
                  ← List.getLast_eq_getElem hne, ← List.getLast?_eq_some_getLast hne]
                exact hv_last
              have hklast : k + 1 = steps[idx].path.length - 1 := by omega
              rw [← hklast, heq, Option.some.injEq, Sum.inl.injEq] at hget_last; subst hget_last
              exact cycles_disjoint_of_ne hdisj (fun heqa ↦ ha₀_not (List.mem_toFinset.mpr
                (List.mem_map.mpr ⟨steps[idx], List.getElem_mem hidx_lt, heqa⟩))) hv_cyc hq₀
          · exact cycles_disjoint_of_ne hdisj (fun heqa ↦ ha₀_not (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨st, hst, heqa⟩))) hcyc hq₀
        obtain ⟨P, hP_stem, hP_last⟩ := hacc q₀
        obtain ⟨u_P, _, _, _, hP_eq⟩ := IsStem.eq_inr_cons_map_inl hP_stem
        let inPrev : SystemNode V U → Bool := fun w ↦
          match w with | .inr _ => true | .inl v => decide (v ∈ reachedStates C steps)
        let I : Finset (Fin P.length) := Finset.univ.filter fun i ↦ inPrev P[i] = true
        have hP_pos : 0 < P.length := hP_stem.1.length_pos
        have hI_ne : I.Nonempty := ⟨⟨0, hP_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hP0 : P[0] = .inr u_P := by simp [hP_eq]
          simp [hP0, inPrev]⟩⟩
        let i₀ : Fin P.length := I.max' hI_ne
        have hi₀_mem : inPrev P[i₀] = true := (Finset.mem_filter.mp (I.max'_mem hI_ne)).2
        have hPlast_get : P[P.length - 1]'(Nat.sub_lt hP_pos Nat.zero_lt_one) = .inl q₀ := by
          rw [← List.getLast_eq_getElem hP_stem.1.ne_nil]
          have hlast_opt := (List.getLast?_eq_some_getLast hP_stem.1.ne_nil).symm.trans hP_last
          exact Option.some.inj hlast_opt
        have hi₀_lt : i₀.1 < P.length - 1 := by
          by_contra hge
          have heq_val : i₀.1 = P.length - 1 := by have := i₀.isLt; omega
          have hi₀_eq : i₀ = ⟨P.length - 1, Nat.sub_lt hP_pos Nat.zero_lt_one⟩ := Fin.ext heq_val
          have hPi₀ : P[i₀] = .inl q₀ :=
            (congrArg (fun j : Fin P.length ↦ P[j]) hi₀_eq).trans hPlast_get
          rw [hPi₀] at hi₀_mem; simp [inPrev, hq₀_not] at hi₀_mem
        have htail_not : ∀ j : Fin P.length, i₀.1 < j.1 →
            ∃ x : V, P[j] = .inl x ∧ x ∉ reachedStates C steps := by
          intro j hj
          have hfalse : inPrev P[j] = false := by
            simpa [I, Finset.mem_filter] using fun hjI ↦ Nat.not_lt.mpr (I.le_max' j hjI) hj
          cases hPj : P[j] with
          | inr u => simp [hPj, inPrev] at hfalse
          | inl x => rw [hPj] at hfalse; exact ⟨x, rfl, by simpa [inPrev] using hfalse⟩
        let P' : List (SystemNode V U) := P.drop i₀.1
        have hP'len_eq : P'.length = P.length - i₀.1 := List.length_drop
        let J : Finset (Fin P'.length) := Finset.univ.filter fun j ↦
          1 ≤ j.1 ∧ ∃ v : V, P'[j] = .inl v ∧ v ∈ cycSet C
        have hJ_ne : J.Nonempty := by
          let j_last : Fin P'.length := ⟨P'.length - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
          refine ⟨j_last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j_last]; omega,
            q₀, ?_, mem_cycSet_iff.mpr ⟨a₀, hq₀⟩⟩⟩
          have hik : i₀.1 + (P'.length - 1) < P.length := by omega
          have h1 : P'[j_last] = P[i₀.1 + (P'.length - 1)]'hik := mem_drop_getElem_eq P hik
          rw [h1]
          have h2 : (⟨i₀.1 + (P'.length - 1), hik⟩ : Fin P.length) =
              ⟨P.length - 1, Nat.sub_lt hP_pos Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
          exact (congrArg (fun j : Fin P.length ↦ P[j]) h2).trans hPlast_get
        let j₀ : Fin P'.length := J.min' hJ_ne
        have hj₀_spec := (Finset.mem_filter.mp (J.min'_mem hJ_ne)).2
        obtain ⟨v₀, hv₀_get, hv₀_cyc⟩ := hj₀_spec.2
        obtain ⟨a_targ, ha_targ⟩ := mem_cycSet_iff.mp hv₀_cyc
        have ha_targ_not : a_targ ∉ (steps.map (·.target)).toFinset := by
          intro hmem; obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
          have hlt_idx : i₀.1 + j₀.1 < P.length := by have := j₀.isLt; omega
          obtain ⟨x, hx_get, hx_not⟩ := htail_not ⟨i₀.1 + j₀.1, hlt_idx⟩ (by dsimp; omega)
          have hx_get' : P[i₀.1 + j₀.1]'hlt_idx = .inl x := hx_get
          have heq_v : P'[j₀] = P[i₀.1 + j₀.1]'hlt_idx := mem_drop_getElem_eq P hlt_idx
          rw [hv₀_get, hx_get'] at heq_v
          have hmem_x : x ∈ reachedStates C steps :=
            Sum.inl.inj heq_v ▸ mem_reachedStates_iff.mpr (.inr (.inr ⟨st, hst, ha_targ⟩))
          exact hx_not hmem_x
        let st_new : CactusStep V U C.cycles.length := ⟨P'.take (j₀.1 + 1), a_targ⟩
        have hst_len : st_new.path.length = j₀.1 + 1 := by simp [st_new, List.length_take]
        have hst_valid :
            sys.systemDigraph.IsDirectedPath st_new.path ∧ 2 ≤ st_new.path.length ∧
            (∀ w, st_new.path.head? = some w →
              match w with | .inr _ => True | .inl v => v ∈ reachedStates C steps) ∧
            (∀ k : ℕ, 1 ≤ k → k < st_new.path.length →
              ∃ x : V, st_new.path[k]? = some (.inl x) ∧ x ∉ reachedStates C steps) ∧
            (∀ k : ℕ, 1 ≤ k → k + 1 < st_new.path.length →
              ∃ x : V, st_new.path[k]? = some (.inl x) ∧ x ∉ cycSet C) ∧
            (∃ v : V, st_new.path.getLast? = some (.inl v) ∧
              Sum.inl v ∈ C.cycles[st_new.target]) := by
          have hj₀_ge : 1 ≤ j₀.1 := hj₀_spec.1
          refine ⟨(hP_stem.1.drop (by omega : i₀.1 < P.length)).take (by omega), by omega,
            ?_, ?_, ?_, ?_⟩
          · intro w hw
            have hne0 : st_new.path ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hw0 : st_new.path[0]'(by omega) = w := by
              rw [← List.head_eq_getElem_zero hne0]
              exact Option.some.inj ((List.head?_eq_some_head hne0).symm.trans hw)
            have hst0 : st_new.path[0]'(by omega) = P[i₀] := by
              simp only [st_new, List.getElem_take, P', List.getElem_drop, Nat.add_zero]; rfl
            rw [← hw0, hst0]
            cases hPi : P[i₀] with
            | inr _ => trivial
            | inl v => rw [hPi] at hi₀_mem; simpa [inPrev] using hi₀_mem
          · intro k hk1 hk_lt
            have hlt_idx : i₀.1 + k < P.length := by have := j₀.isLt; rw [hst_len] at hk_lt; omega
            obtain ⟨x, hx_get, hx_not⟩ := htail_not ⟨i₀.1 + k, hlt_idx⟩ (by dsimp; omega)
            have hx_get' : P[i₀.1 + k]'hlt_idx = .inl x := hx_get
            refine ⟨x, ?_, hx_not⟩
            rw [List.getElem?_eq_getElem hk_lt]; simp only [st_new, List.getElem_take]
            rw [mem_drop_getElem_eq P hlt_idx, hx_get']
          · intro k hk1 hk_lt; rw [hst_len] at hk_lt
            have hk_lt_P' : k < P'.length := by have := j₀.isLt; omega
            have hlt_idx : i₀.1 + k < P.length := by omega
            obtain ⟨x, hx_get, _⟩ := htail_not ⟨i₀.1 + k, hlt_idx⟩ (by dsimp; omega)
            have hx_get' : P[i₀.1 + k]'hlt_idx = .inl x := hx_get
            refine ⟨x, ?_, fun hx_cyc ↦ ?_⟩
            · rw [List.getElem?_eq_getElem (by omega : k < st_new.path.length)]
              simp only [st_new, List.getElem_take]; rw [mem_drop_getElem_eq P hlt_idx, hx_get']
            · have hkJ : ⟨k, hk_lt_P'⟩ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, x, by
                change P'[k]'hk_lt_P' = .inl x; rw [mem_drop_getElem_eq P hlt_idx, hx_get'], hx_cyc⟩
              have hle : j₀.1 ≤ k := J.min'_le ⟨k, hk_lt_P'⟩ hkJ; omega
          · refine ⟨v₀, ?_, ha_targ⟩
            have hne_st : st_new.path ≠ [] := List.ne_nil_of_length_pos (by omega)
            rw [List.getLast?_eq_some_getLast hne_st, List.getLast_eq_getElem]
            have hlast_idx : st_new.path.length - 1 = j₀.1 := by omega
            simp only [st_new, hlast_idx, List.getElem_take]
            exact congrArg some hv₀_get
        refine ⟨steps ++ [st_new], ⟨?_, ?_⟩, fun _ ↦ ?_⟩
        · rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hinv.1, List.nodup_singleton _, fun a ha b hb ↦ ?_⟩
          rw [List.mem_singleton] at hb; subst hb
          exact fun heq ↦ ha_targ_not (List.mem_toFinset.mpr (heq ▸ ha))
        · intro idx; by_cases hidx : idx.1 < steps.length
          · dsimp only
            rw [List.take_append_of_le_length (Nat.le_of_lt hidx)]
            have hstep_eq : ∀ s : CactusStep V U C.cycles.length, s = steps[idx.1]'hidx →
                sys.systemDigraph.IsDirectedPath s.path ∧ 2 ≤ s.path.length ∧
                (∀ w, s.path.head? = some w →
                  match w with
                  | .inr _ => True
                  | .inl v => v ∈ reachedStates C (steps.take idx.1)) ∧
                (∀ k : ℕ, 1 ≤ k → k < s.path.length →
                  ∃ x : V, s.path[k]? = some (.inl x) ∧
                    x ∉ reachedStates C (steps.take idx.1)) ∧
                (∀ k : ℕ, 1 ≤ k → k + 1 < s.path.length →
                  ∃ x : V, s.path[k]? = some (.inl x) ∧ x ∉ cycSet C) ∧
                (∃ v : V, s.path.getLast? = some (.inl v) ∧ Sum.inl v ∈ C.cycles[s.target]) := by
              rintro _ rfl; exact hinv.2 ⟨idx.1, hidx⟩
            exact hstep_eq _ (List.getElem_append_left hidx)
          · have hidx_eq : idx.1 = steps.length := by
              have hlt := idx.isLt
              have hlen : (steps ++ [st_new]).length = steps.length + 1 := by simp
              omega
            have hget : (steps ++ [st_new])[idx] = st_new := by
              change (steps ++ [st_new])[idx.1] = st_new
              rw [List.getElem_append_right (by omega)]; simp [hidx_eq]
            dsimp only
            rw [List.take_append_of_le_length (by omega), hidx_eq, List.take_length]
            have hstep_eq : ∀ s : CactusStep V U C.cycles.length, s = st_new →
                sys.systemDigraph.IsDirectedPath s.path ∧ 2 ≤ s.path.length ∧
                (∀ w, s.path.head? = some w →
                  match w with
                  | .inr _ => True
                  | .inl v => v ∈ reachedStates C steps) ∧
                (∀ k : ℕ, 1 ≤ k → k < s.path.length →
                  ∃ x : V, s.path[k]? = some (.inl x) ∧ x ∉ reachedStates C steps) ∧
                (∀ k : ℕ, 1 ≤ k → k + 1 < s.path.length →
                  ∃ x : V, s.path[k]? = some (.inl x) ∧ x ∉ cycSet C) ∧
                (∃ v : V, s.path.getLast? = some (.inl v) ∧ Sum.inl v ∈ C.cycles[s.target]) := by
              rintro _ rfl; exact hst_valid
            exact hstep_eq _ hget
        · have hset_eq : ((steps ++ [st_new]).map (·.target)).toFinset =
              insert a_targ (steps.map (·.target)).toFinset := by
            ext x; simp only [List.map_append, List.map_singleton, List.toFinset_append,
              List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_union,
              Finset.mem_singleton, Finset.mem_insert]; exact or_comm
          rw [hset_eq, Finset.card_insert_of_notMem ha_targ_not, hcard]
      · exact ⟨steps, hinv, fun hle ↦ (Nat.not_le.mpr (Nat.lt_of_not_ge hm) hle).elim⟩
  obtain ⟨steps, hinv, hcard⟩ := hbuild C.cycles.length
  have hcard_eq : (steps.map (·.target)).toFinset.card = C.cycles.length := hcard le_rfl
  rw [List.toFinset_card_of_nodup hinv.1, List.length_map] at hcard_eq
  exact ⟨steps, hinv, hcard_eq⟩

private structure CactusData {V U P : Type*} [Fintype V] [DecidableEq V]
    (sys : StructuredSystem V U P) (C : StemCycleCover V U) where
  hval : C.IsValidIn sys.systemDigraph
  hdisj : C.IsVertexDisjoint
  steps : List (CactusStep V U C.cycles.length)
  hinv : CactusInv sys C steps
  hsteps_len : steps.length = C.cycles.length
  stepOf : Fin C.cycles.length → Fin steps.length
  hstepOf : ∀ b : Fin C.cycles.length, steps[stepOf b].target = b
  cList : Fin C.cycles.length → List V
  hcList_ne : ∀ a : Fin C.cycles.length, cList a ≠ []
  hcList_nd : ∀ a : Fin C.cycles.length, (cList a).Nodup
  hcList_eq : ∀ a : Fin C.cycles.length, C.cycles[a] = (cList a).map .inl
  cRoot : ∀ a : Fin C.cycles.length, Fin (cList a).length
  hcRoot : ∀ a : Fin C.cycles.length,
    steps[stepOf a].path.getLast? = some (.inl (cList a)[cRoot a])

private noncomputable def mkCactusData {V U P : Type*} [Fintype V] [DecidableEq V]
    {sys : StructuredSystem V U P} (hacc : sys.IsInputAccessible)
    {C : StemCycleCover V U} (hval : C.IsValidIn sys.systemDigraph)
    (hdisj : C.IsVertexDisjoint) : CactusData sys C := by
  classical
  let hex := exists_cactus_steps hacc hval hdisj
  let steps := hex.choose
  have hspec := hex.choose_spec
  have hinv : CactusInv sys C steps := hspec.1
  have hsteps_len : steps.length = C.cycles.length := hspec.2
  have hstep_surj : Function.Surjective (fun idx : Fin steps.length ↦ steps[idx].target) := by
    have hinj : Function.Injective (fun idx : Fin steps.length ↦ steps[idx].target) := by
      intro i j hij
      have hnd := List.nodup_iff_injective_getElem.mp hinv.1
      have h' : (steps.map (·.target))[i.1]'(by simp [i.isLt]) =
          (steps.map (·.target))[j.1]'(by simp [j.isLt]) := by
        simp only [List.getElem_map]; exact hij
      have hfin := hnd (a₁ := ⟨i.1, by simp [i.isLt]⟩) (a₂ := ⟨j.1, by simp [j.isLt]⟩) h'
      have hv : i.1 = j.1 :=
        congrArg (Fin.val : Fin (steps.map (·.target)).length → ℕ) hfin
      exact Fin.ext hv
    exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hsteps_len]⟩).2
  let stepOf : Fin C.cycles.length → Fin steps.length := fun b ↦ (hstep_surj b).choose
  have hstepOf : ∀ b : Fin C.cycles.length, steps[stepOf b].target = b :=
    fun b ↦ (hstep_surj b).choose_spec
  have hcyc_xs : ∀ a : Fin C.cycles.length,
      ∃ xs : List V, xs ≠ [] ∧ xs.Nodup ∧ C.cycles[a] = xs.map .inl := fun a ↦
    IsElemCycle.eq_map_inl (hval.2 C.cycles[a] (List.getElem_mem a.isLt))
  let cList : Fin C.cycles.length → List V := fun a ↦ (hcyc_xs a).choose
  have hcList_ne : ∀ a : Fin C.cycles.length, cList a ≠ [] := fun a ↦ (hcyc_xs a).choose_spec.1
  have hcList_nd : ∀ a : Fin C.cycles.length, (cList a).Nodup :=
    fun a ↦ (hcyc_xs a).choose_spec.2.1
  have hcList_eq : ∀ a : Fin C.cycles.length, C.cycles[a] = (cList a).map .inl :=
    fun a ↦ (hcyc_xs a).choose_spec.2.2
  have hroot_ex : ∀ a : Fin C.cycles.length,
      ∃ r : Fin (cList a).length, steps[stepOf a].path.getLast? = some (.inl (cList a)[r]) := by
    intro a
    obtain ⟨v, hv_last, hv_cyc⟩ := (hinv.2 (stepOf a)).2.2.2.2.2
    have hst_targ : steps[stepOf a].target = a := hstepOf a
    have hv_cyc' : Sum.inl v ∈ C.cycles[a] :=
      (congrArg (fun b : Fin C.cycles.length ↦ Sum.inl v ∈ C.cycles[b]) hst_targ).mp hv_cyc
    rw [hcList_eq a] at hv_cyc'
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hv_cyc'
    have hxv : x = v := Sum.inl.inj heq; subst hxv
    obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hx
    exact ⟨⟨r, hr⟩, by simpa only [Fin.getElem_fin, hget] using hv_last⟩
  let cRoot : ∀ a : Fin C.cycles.length, Fin (cList a).length := fun a ↦ (hroot_ex a).choose
  have hcRoot : ∀ a : Fin C.cycles.length,
      steps[stepOf a].path.getLast? = some (.inl (cList a)[cRoot a]) :=
    fun a ↦ (hroot_ex a).choose_spec
  exact ⟨hval, hdisj, steps, hinv, hsteps_len, stepOf, hstepOf, cList, hcList_ne, hcList_nd,
    hcList_eq, cRoot, hcRoot⟩

namespace CactusData

private abbrev cactusB (V : Type*) [Fintype V] : ℕ := Fintype.card V + 3

variable {V U P : Type*} [Fintype V] [DecidableEq V]
  {sys : StructuredSystem V U P} {C : StemCycleCover V U}

private abbrev cLen (d : CactusData sys C) (a : Fin C.cycles.length) : ℕ := (d.cList a).length

private lemma cPos (d : CactusData sys C) (a : Fin C.cycles.length) : 0 < d.cLen a :=
  List.length_pos_iff.mpr (d.hcList_ne a)

private abbrev cVert (d : CactusData sys C) (a : Fin C.cycles.length) (j : Fin (d.cLen a)) : V :=
  (d.cList a)[j]

private lemma hcVert_inj (d : CactusData sys C) (a : Fin C.cycles.length) :
    Function.Injective (d.cVert a) :=
  List.nodup_iff_injective_getElem.mp (d.hcList_nd a)

private noncomputable def cIdx (_d : CactusData sys C) (v : V) :
    Option (Fin C.cycles.length) := by
  classical
  exact dite (∃ a : Fin C.cycles.length, Sum.inl v ∈ C.cycles[a]) (fun h ↦ some h.choose)
    (fun _ ↦ none)

private lemma hcIdx_vert (d : CactusData sys C) (a : Fin C.cycles.length) (j : Fin (d.cLen a)) :
    d.cIdx (d.cVert a j) = some a := by
  classical
  have hm : Sum.inl (d.cVert a j) ∈ C.cycles[a] := by
    rw [d.hcList_eq a]; exact List.mem_map.mpr ⟨d.cVert a j, List.getElem_mem j.isLt, rfl⟩
  have hex : ∃ b : Fin C.cycles.length, Sum.inl (d.cVert a j) ∈ C.cycles[b] := ⟨a, hm⟩
  dsimp only [cIdx]; rw [dite_eq_left hex]; congr 1
  by_contra hne; exact cycles_disjoint_of_ne d.hdisj hne hex.choose_spec hm

private lemma hcIdx_some (d : CactusData sys C) {v : V} {a : Fin C.cycles.length}
    (h : d.cIdx v = some a) : ∃ j : Fin (d.cLen a), d.cVert a j = v := by
  classical
  dsimp only [cIdx] at h
  by_cases hex : ∃ b : Fin C.cycles.length, Sum.inl v ∈ C.cycles[b]
  · rw [dite_eq_left hex] at h
    have hm : Sum.inl v ∈ C.cycles[a] := (Option.some.inj h) ▸ hex.choose_spec
    rw [d.hcList_eq a] at hm; obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨j, hj⟩, Sum.inl.inj heq⟩
  · rw [dite_eq_right hex] at h; cases h

private noncomputable def cNext (d : CactusData sys C) (v : V) : Option V :=
  match h : d.cIdx v with
  | none => none
  | some a =>
    let j := (d.hcIdx_some h).choose
    some (d.cVert a ⟨(j.1 + 1) % d.cLen a, Nat.mod_lt _ (d.cPos a)⟩)

private lemma hcNext_vert (d : CactusData sys C) (a : Fin C.cycles.length) (j : Fin (d.cLen a)) :
    d.cNext (d.cVert a j) =
      some (d.cVert a ⟨(j.1 + 1) % d.cLen a, Nat.mod_lt _ (d.cPos a)⟩) := by
  dsimp only [cNext]; split
  · next h => rw [d.hcIdx_vert a j] at h; cases h
  · next b h =>
    have hab : b = a := Option.some.inj ((d.hcIdx_vert a j).symm.trans h).symm
    subst hab
    have hj : (d.hcIdx_some h).choose = j := d.hcVert_inj b (d.hcIdx_some h).choose_spec
    simp [hj]

private lemma hcNext_adj (d : CactusData sys C) (u v : V) (h : d.cNext u = some v) :
    sys.systemDigraph.Adj (.inl u) (.inl v) := by
  cases hci : d.cIdx u with
  | none =>
    dsimp only [cNext] at h
    split at h
    · cases h
    · next h' => rw [hci] at h'; cases h'
  | some a =>
    obtain ⟨j, rfl⟩ := d.hcIdx_some hci
    rw [d.hcNext_vert a j] at h; obtain rfl := Option.some.inj h
    have hcyc := d.hval.2 C.cycles[a] (List.getElem_mem a.isLt); rw [d.hcList_eq a] at hcyc
    by_cases hlt : j.1 + 1 < d.cLen a
    · have hmod : (j.1 + 1) % d.cLen a = j.1 + 1 := Nat.mod_eq_of_lt hlt
      have hlen : j.1 + 1 < (List.map (Sum.inl : V → SystemNode V U) (d.cList a)).length := by
        simp [cLen, hlt]
      have hadj := List.isChain_iff_getElem.mp hcyc.isChain j.1 hlen
      simp only [cVert, hmod]
      convert hadj using 2 <;> simp [List.getElem_map]
    · have hlast : j.1 = d.cLen a - 1 := by have := j.isLt; omega
      have hmod : (j.1 + 1) % d.cLen a = 0 := by
        rw [hlast, Nat.sub_add_cancel (d.cPos a), Nat.mod_self]
      have hne_l : (d.cList a).map (Sum.inl : V → SystemNode V U) ≠ [] :=
        mt List.map_eq_nil_iff.mp (d.hcList_ne a)
      have hl := hcyc.adj_getLast_head
      rw [List.getLast_eq_getElem hne_l, List.head_eq_getElem_zero hne_l] at hl
      have hlast_eq : (List.map (Sum.inl : V → SystemNode V U) (d.cList a))[
          (List.map (Sum.inl : V → SystemNode V U) (d.cList a)).length - 1]'(by
          rw [List.length_map]; exact Nat.sub_lt (d.cPos a) Nat.zero_lt_one) =
          .inl (d.cVert a j) := by
        simp only [List.getElem_map, cVert, Fin.getElem_fin, List.length_map, hlast]
      have hhead_eq : (List.map (Sum.inl : V → SystemNode V U) (d.cList a))[0]'(by
          rw [List.length_map]; exact d.cPos a) = .inl (d.cVert a ⟨0, d.cPos a⟩) := by
        rw [List.getElem_map]; rfl
      rw [hlast_eq, hhead_eq] at hl
      have h0_eq : (⟨0, d.cPos a⟩ : Fin (d.cLen a)) =
          ⟨(j.1 + 1) % d.cLen a, Nat.mod_lt _ (d.cPos a)⟩ := Fin.ext hmod.symm
      simpa only [← h0_eq] using hl

private lemma hstem_uniq (d : CactusData sys C) (v : V) (hv : v ∈ stemSet C) :
    ∃ (s : Fin C.stems.length) (k : ℕ) (hk : 1 ≤ k ∧ k < C.stems[s].length),
      C.stems[s][k]'hk.2 = .inl v := by
  obtain ⟨S, hS, hvS⟩ := mem_stemSet_iff.mp hv
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hS
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hvS
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · obtain ⟨_, _, _, _, hSeq⟩ := IsStem.eq_inr_cons_map_inl (d.hval.1 _ hS); simp [hSeq] at hget
    · exact hpos
  exact ⟨⟨s, hs⟩, k, ⟨hk1, hk⟩, hget⟩

private lemma hstep_tail_uniq (d : CactusData sys C) (v : V) :
    ∀ (i₁ i₂ : Fin d.steps.length) (k₁ k₂ : ℕ)
      (hk₁ : 1 ≤ k₁ ∧ k₁ < d.steps[i₁].path.length)
      (hk₂ : 1 ≤ k₂ ∧ k₂ < d.steps[i₂].path.length),
      d.steps[i₁].path[k₁]'hk₁.2 = .inl v → d.steps[i₂].path[k₂]'hk₂.2 = .inl v →
      i₁ = i₂ ∧ k₁ = k₂ := by
  intro i₁ i₂ k₁ k₂ hk₁ hk₂ h₁ h₂
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    have hcontra (ia ib : Fin d.steps.length) (ka kb : ℕ)
        (hka : 1 ≤ ka ∧ ka < d.steps[ia].path.length)
        (hkb : 1 ≤ kb ∧ kb < d.steps[ib].path.length)
        (ha : d.steps[ia].path[ka]'hka.2 = .inl v)
        (hb : d.steps[ib].path[kb]'hkb.2 = .inl v)
        (hlt : ia.1 < ib.1) : False := by
      have htk : ka - 1 < d.steps[ia].path.tail.length := by rw [List.length_tail]; omega
      have hmem_tail : Sum.inl v ∈ d.steps[ia].path.tail := by
        have hg := List.getElem_tail (l := d.steps[ia].path) (i := ka - 1) htk
        have hsub : ka - 1 + 1 = ka := Nat.sub_add_cancel hka.1
        have htail_eq : d.steps[ia].path.tail[ka - 1]'htk = .inl v := by
          rw [hg]; simp only [hsub, ha]
        exact htail_eq ▸ List.getElem_mem htk
      have hmem_take : d.steps[ia] ∈ d.steps.take ib.1 := by
        have hia' : ia.1 < (d.steps.take ib.1).length := by rw [List.length_take]; omega
        have heq : (d.steps.take ib.1)[ia.1]'hia' = d.steps[ia] := List.getElem_take
        exact heq ▸ List.getElem_mem hia'
      obtain ⟨x, hx, hx_not⟩ := (d.hinv.2 ib).2.2.2.1 kb hkb.1 hkb.2
      rw [List.getElem?_eq_getElem hkb.2, hb, Option.some.injEq, Sum.inl.injEq] at hx
      exact hx_not (mem_reachedStates_iff.mpr
        (.inr (.inl ⟨d.steps[ia], hmem_take, hx ▸ hmem_tail⟩)))
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hcontra i₁ i₂ k₁ k₂ hk₁ hk₂ h₁ h₂ hlt
    · exact hcontra i₂ i₁ k₂ k₁ hk₂ hk₁ h₂ h₁ hlt
  subst hi_eq
  have hfin := List.nodup_iff_injective_getElem.mp (d.hinv.2 i₁).1.nodup (a₁ := ⟨k₁, hk₁.2⟩)
    (a₂ := ⟨k₂, hk₂.2⟩) (h₁.trans h₂.symm)
  exact ⟨rfl, Fin.val_eq_of_eq hfin⟩

private lemma hstem_not_tail (d : CactusData sys C) (v : V) (hv : v ∈ stemSet C)
    (idx : Fin d.steps.length) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < d.steps[idx].path.length) :
    d.steps[idx].path[k]'hk2 ≠ .inl v := by
  intro hget; obtain ⟨x, hx, hx_not⟩ := (d.hinv.2 idx).2.2.2.1 k hk1 hk2
  rw [List.getElem?_eq_getElem hk2, hget, Option.some.injEq, Sum.inl.injEq] at hx
  exact hx_not (mem_reachedStates_iff.mpr (.inl (hx ▸ hv)))

private lemma hcyc_tail_eq (d : CactusData sys C) (a : Fin C.cycles.length) (j : Fin (d.cLen a))
    (idx : Fin d.steps.length) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < d.steps[idx].path.length)
    (hget : d.steps[idx].path[k]'hk2 = .inl (d.cVert a j)) :
    idx = d.stepOf a ∧ k = d.steps[idx].path.length - 1 ∧ j = d.cRoot a := by
  have hk_last : k = d.steps[idx].path.length - 1 := by
    by_contra hne
    obtain ⟨x, hx, hx_ncyc⟩ := (d.hinv.2 idx).2.2.2.2.1 k hk1 (by omega)
    rw [List.getElem?_eq_getElem hk2, hget, Option.some.injEq, Sum.inl.injEq] at hx
    exact hx_ncyc (mem_cycSet_iff.mpr ⟨a, by
      rw [← hx, d.hcList_eq a]
      exact List.mem_map.mpr ⟨d.cVert a j, List.getElem_mem j.isLt, rfl⟩⟩)
  obtain ⟨v_last, hv_last, hv_cyc⟩ := (d.hinv.2 idx).2.2.2.2.2
  have hne_p := (d.hinv.2 idx).1.ne_nil
  have hgl : d.steps[idx].path[d.steps[idx].path.length - 1]'(by omega) = .inl v_last := by
    rw [← List.getLast_eq_getElem hne_p]
    exact Option.some.inj ((List.getLast?_eq_some_getLast hne_p).symm.trans hv_last)
  have hget_last : d.steps[idx].path[d.steps[idx].path.length - 1]'(by omega) =
      .inl (d.cVert a j) := by
    have hk_eq : (⟨d.steps[idx].path.length - 1, by omega⟩ : Fin d.steps[idx].path.length) =
        ⟨k, hk2⟩ := Fin.ext hk_last.symm
    exact (congrArg (fun m : Fin d.steps[idx].path.length ↦ d.steps[idx].path[m]) hk_eq).trans hget
  have hveq : v_last = d.cVert a j := Sum.inl.inj (hgl.symm.trans hget_last)
  subst hveq
  have ha_eq : d.steps[idx].target = a := by
    by_contra hne_a
    exact cycles_disjoint_of_ne d.hdisj hne_a hv_cyc (by
      rw [d.hcList_eq a]; exact List.mem_map.mpr ⟨d.cVert a j, List.getElem_mem j.isLt, rfl⟩)
  have hidx_eq : idx = d.stepOf a := by
    have hnd := List.nodup_iff_injective_getElem.mp d.hinv.1
    have h' : (d.steps.map (·.target))[idx.1]'(by simp [idx.isLt]) =
        (d.steps.map (·.target))[(d.stepOf a).1]'(by simp [(d.stepOf a).isLt]) := by
      simp only [List.getElem_map]; exact ha_eq.trans (d.hstepOf a).symm
    have hfin := hnd (a₁ := ⟨idx.1, by simp [idx.isLt]⟩)
      (a₂ := ⟨(d.stepOf a).1, by simp [(d.stepOf a).isLt]⟩) h'
    have hv : idx.1 = (d.stepOf a).1 :=
      congrArg (Fin.val : Fin (d.steps.map (·.target)).length → ℕ) hfin
    exact Fin.ext hv
  subst hidx_eq; have hcr := d.hcRoot a
  rw [hv_last, Option.some.injEq, Sum.inl.injEq] at hcr
  exact ⟨rfl, hk_last, d.hcVert_inj a hcr⟩

private def inTail (d : CactusData sys C) (v : V) : Prop :=
  ∃ (idx : Fin d.steps.length) (k : ℕ) (hk : 1 ≤ k ∧ k < d.steps[idx].path.length),
    d.steps[idx].path[k]'hk.2 = .inl v

private noncomputable def par (d : CactusData sys C) (v : V) : Option (SystemNode V U) := by
  classical
  exact if hS : v ∈ stemSet C then
    let s := (d.hstem_uniq v hS).choose
    let k := (d.hstem_uniq v hS).choose_spec.choose
    let hk := (d.hstem_uniq v hS).choose_spec.choose_spec.choose
    some (C.stems[s][k - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk.2))
  else if hT : d.inTail v then
    let idx := hT.choose
    let k := hT.choose_spec.choose
    let hk := hT.choose_spec.choose_spec.choose
    some (d.steps[idx].path[k - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk.2))
  else none

private noncomputable def rk (d : CactusData sys C) (v : V) : ℕ := by
  classical
  exact if hS : v ∈ stemSet C then (d.hstem_uniq v hS).choose_spec.choose
  else if hT : d.inTail v then (hT.choose.1 + 1) * cactusB V + hT.choose_spec.choose
  else match d.cIdx v with
    | some a => ((d.stepOf a).1 + 1) * cactusB V + d.steps[d.stepOf a].path.length
    | none => (d.steps.length + 2) * cactusB V

omit [DecidableEq V] in
private lemma hpath_len_lt (p : List (SystemNode V U)) (hp_nd : p.Nodup)
    (hp_tail : ∀ k : ℕ, 1 ≤ k → k < p.length → ∃ x : V, p[k]? = some (.inl x)) :
    p.length < cactusB V := by
  classical
  have hcard : p.tail.length ≤ Fintype.card V := by
    have hall : ∀ w ∈ p.tail, ∃ x : V, w = .inl x := by
      intro w hw; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hj1 : j + 1 < p.length := by rw [List.length_tail] at hj; omega
      obtain ⟨x, hx⟩ := hp_tail (j + 1) (by omega) hj1
      rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hx
      exact ⟨x, by rw [List.getElem_tail (h := hj)]; exact hx⟩
    choose f hf using hall
    let g : Fin p.tail.length → V := fun i ↦ f p.tail[i] (List.getElem_mem i.isLt)
    have hginj : Function.Injective g := fun i j hij ↦ by
      have hmem_eq : p.tail[i] = p.tail[j] :=
        (hf _ (List.getElem_mem i.isLt)).trans
          (by dsimp [g] at hij; rw [hij]; exact (hf _ (List.getElem_mem j.isLt)).symm)
      exact List.nodup_iff_injective_getElem.mp hp_nd.tail hmem_eq
    simpa using Fintype.card_le_of_injective g hginj
  have : p.length ≤ p.tail.length + 1 := by cases p <;> simp
  dsimp only [cactusB]; omega

private lemma hstem_rk_lt (d : CactusData sys C) (v : V) (hv : v ∈ stemSet C) :
    d.rk v < cactusB V := by
  dsimp only [rk]; rw [dite_eq_left hv]
  set s := (d.hstem_uniq v hv).choose; set k := (d.hstem_uniq v hv).choose_spec.choose
  set hk := (d.hstem_uniq v hv).choose_spec.choose_spec.choose
  have hS_val := d.hval.1 C.stems[s] (List.getElem_mem s.isLt)
  have hlen_lt : C.stems[s].length < cactusB V := by
    obtain ⟨_, xs, _, _, hSeq⟩ := IsStem.eq_inr_cons_map_inl hS_val
    refine hpath_len_lt _ hS_val.1.nodup fun j hj1 hj2 ↦ ?_
    rw [hSeq] at hj2 ⊢; have hj' : j - 1 < xs.length := by simp at hj2; omega
    refine ⟨xs[j - 1]'hj', ?_⟩
    cases j with
    | zero => omega
    | succ j' => simp
  have hk_lt : k < C.stems[s].length := hk.2
  omega

private lemma hstep_len_lt (d : CactusData sys C) (idx : Fin d.steps.length) :
    d.steps[idx].path.length < cactusB V :=
  hpath_len_lt _ (d.hinv.2 idx).1.nodup fun k hk1 hk2 ↦
    let ⟨x, hx, _⟩ := (d.hinv.2 idx).2.2.2.1 k hk1 hk2; ⟨x, hx⟩

private lemma hreached_rk_lt (d : CactusData sys C) (idx : Fin d.steps.length) (u : V)
    (hu : u ∈ reachedStates C (d.steps.take idx.1)) : d.rk u < (idx.1 + 1) * cactusB V := by
  rw [mem_reachedStates_iff] at hu
  rcases hu with hS | ⟨st, hst, htail⟩ | ⟨st, hst, hcyc⟩
  · calc d.rk u < cactusB V := d.hstem_rk_lt u hS
      _ = 1 * cactusB V := (one_mul _).symm
      _ ≤ (idx.1 + 1) * cactusB V := Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨i', hi', hget_st⟩ := List.getElem_of_mem hst
    have hi'_lt : i' < idx.1 := by rw [List.length_take] at hi'; omega
    have hi'_steps : i' < d.steps.length := lt_trans hi'_lt idx.isLt
    have hst_eq : st = d.steps[i']'hi'_steps := by rw [← hget_st, List.getElem_take]
    subst hst_eq
    obtain ⟨j, hj, hget_u⟩ := List.getElem_of_mem htail
    have hj1 : j + 1 < d.steps[i'].path.length := by rw [List.length_tail] at hj; omega
    have hgu : d.steps[i'].path[j + 1]'hj1 = .inl u := by
      rw [← List.getElem_tail (h := hj)]; exact hget_u
    have hu_nS : u ∉ stemSet C := fun hS ↦
      d.hstem_not_tail u hS ⟨i', hi'_steps⟩ (j + 1) (by omega) hj1 hgu
    have huT : d.inTail u := ⟨⟨i', hi'_steps⟩, j + 1, ⟨by omega, hj1⟩, hgu⟩
    have heq := d.hstep_tail_uniq u huT.choose ⟨i', hi'_steps⟩ huT.choose_spec.choose (j + 1)
      huT.choose_spec.choose_spec.choose ⟨by omega, hj1⟩
      huT.choose_spec.choose_spec.choose_spec hgu
    have hlt_len : d.steps[i'].path.length < cactusB V := d.hstep_len_lt ⟨i', hi'_steps⟩
    have h_rk_eq : d.rk u = (huT.choose.1 + 1) * cactusB V + huT.choose_spec.choose := by
      dsimp only [rk]; rw [dite_eq_right hu_nS, dite_eq_left huT]
    have heq_val : huT.choose.1 = i' := Fin.val_eq_of_eq heq.1
    rw [h_rk_eq, heq.2, heq_val]
    have hlt_j : j + 1 < cactusB V := lt_trans hj1 hlt_len
    have hmul : (i' + 2) * cactusB V ≤ (idx.1 + 1) * cactusB V :=
      Nat.mul_le_mul_right _ (by omega)
    calc (i' + 1) * cactusB V + (j + 1) < (i' + 1) * cactusB V + cactusB V :=
          Nat.add_lt_add_left hlt_j _
      _ = (i' + 2) * cactusB V := by ring
      _ ≤ (idx.1 + 1) * cactusB V := hmul
  · obtain ⟨i', hi', hget_st⟩ := List.getElem_of_mem hst
    have hi'_lt : i' < idx.1 := by rw [List.length_take] at hi'; omega
    have hi'_steps : i' < d.steps.length := lt_trans hi'_lt idx.isLt
    have hst_eq : st = d.steps[i']'hi'_steps := by rw [← hget_st, List.getElem_take]
    subst hst_eq; set a := d.steps[i'].target
    have hu_nS : u ∉ stemSet C := fun hS ↦
      Finset.disjoint_left.mp (disjoint_stemSet_cycSet d.hdisj) hS (mem_cycSet_iff.mpr ⟨a, hcyc⟩)
    have hidx_step : d.stepOf a = ⟨i', hi'_steps⟩ := by
      have hnd := List.nodup_iff_injective_getElem.mp d.hinv.1
      have h' : (d.steps.map (·.target))[(d.stepOf a).1]'(by simp [(d.stepOf a).isLt]) =
          (d.steps.map (·.target))[i']'(by simp [hi'_steps]) := by
        simp only [List.getElem_map]; exact d.hstepOf a
      have hfin := hnd (a₁ := ⟨(d.stepOf a).1, by simp [(d.stepOf a).isLt]⟩)
        (a₂ := ⟨i', by simp [hi'_steps]⟩) h'
      have hv : (d.stepOf a).1 = i' := congrArg Fin.val hfin
      exact Fin.ext hv
    have hu_cidx : d.cIdx u = some a := by
      rw [d.hcList_eq a] at hcyc; obtain ⟨x, hx, heq⟩ := List.mem_map.mp hcyc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [← Sum.inl.inj heq]; exact d.hcIdx_vert a ⟨j, hj⟩
    have hlt_len : d.steps[i'].path.length < cactusB V := d.hstep_len_lt ⟨i', hi'_steps⟩
    have hmul : (i' + 2) * cactusB V ≤ (idx.1 + 1) * cactusB V :=
      Nat.mul_le_mul_right _ (by omega)
    by_cases huT : d.inTail u
    · have h_rk_eq : d.rk u = (huT.choose.1 + 1) * cactusB V + huT.choose_spec.choose := by
        dsimp only [rk]; rw [dite_eq_right hu_nS, dite_eq_left huT]
      obtain ⟨j, rfl⟩ := d.hcIdx_some hu_cidx
      have heq := d.hcyc_tail_eq a j huT.choose huT.choose_spec.choose
        huT.choose_spec.choose_spec.choose.1 huT.choose_spec.choose_spec.choose.2
        huT.choose_spec.choose_spec.choose_spec
      have hch_idx : huT.choose = ⟨i', hi'_steps⟩ := heq.1.trans hidx_step
      have hch_idx_val : huT.choose.1 = i' := Fin.val_eq_of_eq hch_idx
      have hch_k : huT.choose_spec.choose = d.steps[i'].path.length - 1 :=
        heq.2.1.trans (congrArg (fun x : Fin d.steps.length ↦ d.steps[x].path.length - 1) hch_idx)
      rw [h_rk_eq, hch_k, hch_idx_val]
      calc (i' + 1) * cactusB V + (d.steps[i'].path.length - 1)
          < (i' + 1) * cactusB V + cactusB V :=
            Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt_len) _
        _ = (i' + 2) * cactusB V := by ring
        _ ≤ (idx.1 + 1) * cactusB V := hmul
    · have h_rk_eq :
          d.rk u = ((d.stepOf a).1 + 1) * cactusB V + d.steps[d.stepOf a].path.length := by
        dsimp only [rk]; rw [dite_eq_right hu_nS, dite_eq_right huT, hu_cidx]
      have hlen_a : d.steps[d.stepOf a].path.length = d.steps[i'].path.length :=
        congrArg (fun x : Fin d.steps.length ↦ d.steps[x].path.length) hidx_step
      have hval_a : (d.stepOf a).1 = i' := Fin.val_eq_of_eq hidx_step
      rw [h_rk_eq, hlen_a, hval_a]
      calc (i' + 1) * cactusB V + d.steps[i'].path.length
          < (i' + 1) * cactusB V + cactusB V := Nat.add_lt_add_left hlt_len _
        _ = (i' + 2) * cactusB V := by ring
        _ ≤ (idx.1 + 1) * cactusB V := hmul

private lemma hpar_some_of_reached (d : CactusData sys C) {u : V} {idx : Fin d.steps.length}
    (hu : u ∈ reachedStates C (d.steps.take idx.1)) (hu_nc : d.cIdx u = none) :
    d.par u ≠ none := by
  rw [mem_reachedStates_iff] at hu
  rcases hu with hS | ⟨st, hst, htail⟩ | ⟨st, hst, hcyc⟩
  · dsimp only [par]; rw [dite_eq_left hS]; simp
  · by_cases hS : u ∈ stemSet C
    · dsimp only [par]; rw [dite_eq_left hS]; simp
    · obtain ⟨i', hi', hget_st⟩ := List.getElem_of_mem hst
      have hi'_lt : i' < idx.1 := by rw [List.length_take] at hi'; omega
      have hi'_steps : i' < d.steps.length := lt_trans hi'_lt idx.isLt
      have hst_eq : st = d.steps[i']'hi'_steps := by rw [← hget_st, List.getElem_take]
      subst hst_eq
      obtain ⟨j, hj, hget_u⟩ := List.getElem_of_mem htail
      have hj1 : j + 1 < d.steps[i'].path.length := by rw [List.length_tail] at hj; omega
      have hu_tail_eq :
          d.steps[(⟨i', hi'_steps⟩ : Fin d.steps.length)].path[j + 1]'hj1 = .inl u := by
        change d.steps[i'].path[j + 1]'hj1 = .inl u
        rw [← List.getElem_tail (h := hj)]; exact hget_u
      have huT : d.inTail u := ⟨⟨i', hi'_steps⟩, j + 1, ⟨by omega, hj1⟩, hu_tail_eq⟩
      dsimp only [par]; rw [dite_eq_right hS, dite_eq_left huT]; simp
  · rw [d.hcList_eq st.target] at hcyc; obtain ⟨x, hx, heq⟩ := List.mem_map.mp hcyc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hx_eq : (d.cList st.target)[j] = u := Sum.inl.inj heq
    have hc_eq := d.hcIdx_vert st.target ⟨j, hj⟩
    change d.cIdx (d.cList st.target)[j] = some st.target at hc_eq
    rw [hx_eq] at hc_eq; rw [hc_eq] at hu_nc; cases hu_nc

private lemma par_adj (d : CactusData sys C) (v : V) (w : SystemNode V U)
    (hpar : d.par v = some w) : sys.systemDigraph.Adj w (.inl v) := by
  dsimp only [par] at hpar
  by_cases hS : v ∈ stemSet C
  · rw [dite_eq_left hS] at hpar
    obtain rfl := Option.some.inj hpar
    set s := (d.hstem_uniq v hS).choose
    set k := (d.hstem_uniq v hS).choose_spec.choose
    have hk : 1 ≤ k ∧ k < C.stems[s].length :=
      (d.hstem_uniq v hS).choose_spec.choose_spec.choose
    have hget : C.stems[s][k]'hk.2 = .inl v :=
      (d.hstem_uniq v hS).choose_spec.choose_spec.choose_spec
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
    have hch := List.isChain_iff_getElem.mp
      (d.hval.1 C.stems[s] (List.getElem_mem s.isLt)).1.isChain (k - 1) (by omega)
    have hch' : sys.systemDigraph.Adj (C.stems[s][k - 1]'(by omega)) (C.stems[s][k]'hk.2) := by
      convert hch using 2; simp [hsub]
    simpa only [hget] using hch'
  · rw [dite_eq_right hS] at hpar
    by_cases hT : d.inTail v
    · rw [dite_eq_left hT] at hpar
      obtain rfl := Option.some.inj hpar
      set idx := hT.choose
      set k := hT.choose_spec.choose
      have hk : 1 ≤ k ∧ k < d.steps[idx].path.length := hT.choose_spec.choose_spec.choose
      have hget : d.steps[idx].path[k]'hk.2 = .inl v := hT.choose_spec.choose_spec.choose_spec
      have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
      have hch := List.isChain_iff_getElem.mp (d.hinv.2 idx).1.isChain (k - 1) (by omega)
      have hch' : sys.systemDigraph.Adj (d.steps[idx].path[k - 1]'(by omega))
          (d.steps[idx].path[k]'hk.2) := by
        convert hch using 2; simp [hsub]
      simpa only [hget] using hch'
    · rw [dite_eq_right hT] at hpar; cases hpar

private lemma par_stem (d : CactusData sys C) (v : V) (hv : v ∈ stemSet C) : d.par v ≠ none := by
  dsimp only [par]; rw [dite_eq_left hv]; simp

private lemma par_stem_cl (d : CactusData sys C) (u v : V) (hv : v ∈ stemSet C)
    (hpar : d.par v = some (.inl u)) : u ∈ stemSet C := by
  dsimp only [par] at hpar; rw [dite_eq_left hv] at hpar
  exact mem_stemSet_iff.mpr ⟨C.stems[(d.hstem_uniq v hv).choose], List.getElem_mem _,
    (Option.some.inj hpar) ▸ List.getElem_mem _⟩

private lemma par_rk (d : CactusData sys C) (u v : V) (hpar : d.par v = some (.inl u)) :
    d.rk u < d.rk v := by
  dsimp only [par] at hpar
  by_cases hS : v ∈ stemSet C
  · rw [dite_eq_left hS] at hpar
    have heq := Option.some.inj hpar
    set s := (d.hstem_uniq v hS).choose
    set k := (d.hstem_uniq v hS).choose_spec.choose
    have hk : 1 ≤ k ∧ k < C.stems[s].length :=
      (d.hstem_uniq v hS).choose_spec.choose_spec.choose
    have huS : u ∈ stemSet C := by
      refine mem_stemSet_iff.mpr ⟨C.stems[s], List.getElem_mem s.isLt, ?_⟩
      rw [← heq]; exact List.getElem_mem _
    set s' := (d.hstem_uniq u huS).choose
    set k' := (d.hstem_uniq u huS).choose_spec.choose
    have hk' : 1 ≤ k' ∧ k' < C.stems[s'].length :=
      (d.hstem_uniq u huS).choose_spec.choose_spec.choose
    have hget' : C.stems[s'][k']'hk'.2 = .inl u :=
      (d.hstem_uniq u huS).choose_spec.choose_spec.choose_spec
    have hs_eq : s' = s := by
      by_contra hne
      have hpw := List.pairwise_iff_getElem.mp (List.pairwise_append.mp d.hdisj).1
      have h1 : Sum.inl u ∈ C.stems[s'] := by
        have hmem := List.getElem_mem (l := C.stems[s']) hk'.2
        rwa [hget'] at hmem
      have h2 : Sum.inl u ∈ C.stems[s] := by
        have hmem := List.getElem_mem (l := C.stems[s]) (by omega : k - 1 < C.stems[s].length)
        rwa [heq] at hmem
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hpw s'.1 s.1 s'.isLt s.isLt hlt h1 h2
      · exact hpw s.1 s'.1 s.isLt s'.isLt hlt h2 h1
    have hcongr {a b : Fin C.stems.length} (hab : a = b) {i : ℕ}
        (ha : i < C.stems[a].length) (hb : i < C.stems[b].length) :
        C.stems[a][i]'ha = C.stems[b][i]'hb := by
      subst hab; rfl
    have hnd := List.nodup_iff_injective_getElem.mp
      (d.hval.1 C.stems[s] (List.getElem_mem s.isLt)).1.nodup
    have hlen_eq : C.stems[s'].length = C.stems[s].length :=
      congrArg (fun i : Fin C.stems.length ↦ C.stems[i].length) hs_eq
    have hk'_lt : k' < C.stems[s].length := by omega
    have hget'_s : C.stems[s][k']'hk'_lt = .inl u := (hcongr hs_eq hk'.2 hk'_lt).symm.trans hget'
    have hget_s : C.stems[s][k']'hk'_lt = C.stems[s][k - 1]'(by omega) :=
      hget'_s.trans heq.symm
    have hk'_eq : k' = k - 1 := by
      have hv := Fin.val_eq_of_eq (hnd (a₁ := ⟨k', hk'_lt⟩) (a₂ := ⟨k - 1, by omega⟩) hget_s)
      dsimp at hv; exact hv
    have hrk_u : d.rk u = k' := by dsimp only [rk]; rw [dite_eq_left huS]
    have hrk_v : d.rk v = k := by dsimp only [rk]; rw [dite_eq_left hS]
    rw [hrk_u, hrk_v, hk'_eq]; omega
  · rw [dite_eq_right hS] at hpar
    by_cases hT : d.inTail v
    · rw [dite_eq_left hT] at hpar
      have heq := Option.some.inj hpar
      set idx := hT.choose
      set k := hT.choose_spec.choose
      have hk : 1 ≤ k ∧ k < d.steps[idx].path.length := hT.choose_spec.choose_spec.choose
      by_cases hk1 : k = 1
      · have hhead : d.steps[idx].path.head? = some (.inl u) := by
          have hne := (d.hinv.2 idx).1.ne_nil
          rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero hne]
          have h0 : d.steps[idx].path[0]'(List.length_pos_iff.mpr hne) = .inl u := by
            calc d.steps[idx].path[0]'(List.length_pos_iff.mpr hne)
                = d.steps[idx].path[k - 1]'(by omega) := by congr 1; omega
              _ = .inl u := heq
          rw [h0]
        have hlt1 := d.hreached_rk_lt idx u ((d.hinv.2 idx).2.2.1 (.inl u) hhead)
        have hrk_v : d.rk v = (idx.1 + 1) * cactusB V + k := by
          dsimp only [rk]; rw [dite_eq_right hS, dite_eq_left hT]
        rw [hrk_v]; omega
      · have hu_nS : u ∉ stemSet C := fun huS ↦
          d.hstem_not_tail u huS idx (k - 1) (by omega) (by omega) heq
        have huT : d.inTail u := ⟨idx, k - 1, ⟨by omega, by omega⟩, heq⟩
        have huniq := d.hstep_tail_uniq u huT.choose idx huT.choose_spec.choose (k - 1)
          huT.choose_spec.choose_spec.choose ⟨by omega, by omega⟩
          huT.choose_spec.choose_spec.choose_spec heq
        have hrk_u : d.rk u = (huT.choose.1 + 1) * cactusB V + huT.choose_spec.choose := by
          dsimp only [rk]; rw [dite_eq_right hu_nS, dite_eq_left huT]
        have hrk_v : d.rk v = (idx.1 + 1) * cactusB V + k := by
          dsimp only [rk]; rw [dite_eq_right hS, dite_eq_left hT]
        have h_idx_eq : huT.choose.1 = idx.1 := Fin.val_eq_of_eq huniq.1
        rw [hrk_u, hrk_v, h_idx_eq, huniq.2]; omega
    · rw [dite_eq_right hT] at hpar; cases hpar

private lemma par_stem_inj (d : CactusData sys C) (v₁ v₂ : V) (w : SystemNode V U)
    (h₁ : d.par v₁ = some w) (h₂ : d.par v₂ = some w)
    (hv₁ : v₁ ∈ stemSet C) (hv₂ : v₂ ∈ stemSet C) : v₁ = v₂ := by
  dsimp only [par] at h₁ h₂
  rw [dite_eq_left hv₁] at h₁; rw [dite_eq_left hv₂] at h₂
  have heq₁ := Option.some.inj h₁; have heq₂ := Option.some.inj h₂
  set s₁ := (d.hstem_uniq v₁ hv₁).choose
  set k₁ := (d.hstem_uniq v₁ hv₁).choose_spec.choose
  have hk₁ : 1 ≤ k₁ ∧ k₁ < C.stems[s₁].length :=
    (d.hstem_uniq v₁ hv₁).choose_spec.choose_spec.choose
  set s₂ := (d.hstem_uniq v₂ hv₂).choose
  set k₂ := (d.hstem_uniq v₂ hv₂).choose_spec.choose
  have hk₂ : 1 ≤ k₂ ∧ k₂ < C.stems[s₂].length :=
    (d.hstem_uniq v₂ hv₂).choose_spec.choose_spec.choose
  have hs_eq : s₁ = s₂ := by
    by_contra hne
    have hpw := List.pairwise_iff_getElem.mp (List.pairwise_append.mp d.hdisj).1
    have hm₁ : C.stems[s₁][k₁ - 1]'(by omega) ∈ C.stems[s₁] := List.getElem_mem _
    have hm₂ : C.stems[s₂][k₂ - 1]'(by omega) ∈ C.stems[s₂] := List.getElem_mem _
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hpw s₁.1 s₂.1 s₁.isLt s₂.isLt hlt (heq₁ ▸ hm₁) (heq₂ ▸ hm₂)
    · exact hpw s₂.1 s₁.1 s₂.isLt s₁.isLt hlt (heq₂ ▸ hm₂) (heq₁ ▸ hm₁)
  have hidx_congr {a b : Fin C.stems.length} (hab : a = b) {i j : ℕ} (hij : i = j)
      (hi : i < C.stems[a].length) (hj : j < C.stems[b].length) :
      C.stems[a][i]'hi = C.stems[b][j]'hj := by
    subst hab hij; rfl
  have hnd := List.nodup_iff_injective_getElem.mp
    (d.hval.1 C.stems[s₁] (List.getElem_mem s₁.isLt)).1.nodup
  have hlen_eq : C.stems[s₁].length = C.stems[s₂].length :=
    congrArg (fun i : Fin C.stems.length ↦ C.stems[i].length) hs_eq
  have hk₂_pred_lt : k₂ - 1 < C.stems[s₁].length := by omega
  have hget_w : C.stems[s₁][k₁ - 1]'(by omega) = C.stems[s₁][k₂ - 1]'hk₂_pred_lt :=
    heq₁.trans (heq₂.symm.trans (hidx_congr hs_eq rfl hk₂_pred_lt _).symm)
  have hk_eq : k₁ = k₂ := by
    have hv := Fin.val_eq_of_eq
      (hnd (a₁ := ⟨k₁ - 1, by omega⟩) (a₂ := ⟨k₂ - 1, hk₂_pred_lt⟩) hget_w)
    dsimp at hv; omega
  have hget₁ : C.stems[s₁][k₁]'hk₁.2 = .inl v₁ :=
    (d.hstem_uniq v₁ hv₁).choose_spec.choose_spec.choose_spec
  have hget₂ : C.stems[s₂][k₂]'hk₂.2 = .inl v₂ :=
    (d.hstem_uniq v₂ hv₂).choose_spec.choose_spec.choose_spec
  exact Sum.inl.inj (hget₁.symm.trans ((hidx_congr hs_eq hk_eq hk₁.2 hk₂.2).trans hget₂))

private lemma cycSet_iff_isSome (d : CactusData sys C) (v : V) :
    v ∈ cycSet C ↔ (d.cIdx v).isSome := by
  classical
  rw [mem_cycSet_iff]; dsimp only [cIdx]
  by_cases h : ∃ a : Fin C.cycles.length, Sum.inl v ∈ C.cycles[a]
  · rw [dite_eq_left h]; exact iff_of_true h rfl
  · rw [dite_eq_right h]; exact iff_of_false h Bool.false_ne_true

private lemma cNext_none (d : CactusData sys C) (v : V) (h : d.cIdx v = none) :
    d.cNext v = none := by
  dsimp only [cNext]; split
  · rfl
  · next a ha => rw [h] at ha; cases ha

private lemma par_disj_cNext (d : CactusData sys C) (u v : V)
    (hpar : d.par v = some (.inl u)) (hcn : d.cNext u = some v) : False := by
  cases hci : d.cIdx u with
  | none => rw [d.cNext_none u hci] at hcn; cases hcn
  | some a =>
    obtain ⟨j, rfl⟩ := d.hcIdx_some hci
    rw [d.hcNext_vert a j] at hcn; obtain rfl := Option.some.inj hcn
    have hv_nS : d.cVert a ⟨(j.1 + 1) % d.cLen a, Nat.mod_lt _ (d.cPos a)⟩ ∉ stemSet C :=
      fun hS ↦ Finset.disjoint_left.mp (disjoint_stemSet_cycSet d.hdisj) hS (mem_cycSet_iff.mpr
        ⟨a, by rw [d.hcList_eq a]; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩⟩)
    dsimp only [par] at hpar; rw [dite_eq_right hv_nS] at hpar
    by_cases hT : d.inTail (d.cVert a ⟨(j.1 + 1) % d.cLen a, Nat.mod_lt _ (d.cPos a)⟩)
    · rw [dite_eq_left hT] at hpar
      set idx := hT.choose
      set k := hT.choose_spec.choose
      have hk : 1 ≤ k ∧ k < d.steps[idx].path.length := hT.choose_spec.choose_spec.choose
      have hget_t : d.steps[idx].path[k]'hk.2 =
          .inl (d.cVert a ⟨(j.1 + 1) % d.cLen a, Nat.mod_lt _ (d.cPos a)⟩) :=
        hT.choose_spec.choose_spec.choose_spec
      have heq : d.steps[idx].path[k - 1]'(by omega) = .inl (d.cVert a j) := Option.some.inj hpar
      obtain ⟨hidx, hk_last, _⟩ :=
        d.hcyc_tail_eq a ⟨(j.1 + 1) % d.cLen a, Nat.mod_lt _ (d.cPos a)⟩ idx k hk.1 hk.2 hget_t
      by_cases hlen2 : k = 1
      · have hhead : d.steps[idx].path.head? = some (.inl (d.cVert a j)) := by
          have hne := (d.hinv.2 idx).1.ne_nil
          rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero hne]
          have h0 : d.steps[idx].path[0]'(List.length_pos_iff.mpr hne) = .inl (d.cVert a j) := by
            calc d.steps[idx].path[0]'(List.length_pos_iff.mpr hne)
                = d.steps[idx].path[k - 1]'(by omega) := by congr 1; omega
              _ = .inl (d.cVert a j) := heq
          rw [h0]
        have hrk := d.hreached_rk_lt idx (d.cVert a j) ((d.hinv.2 idx).2.2.1 (.inl _) hhead)
        have hu_nS : d.cVert a j ∉ stemSet C := fun hS ↦
          Finset.disjoint_left.mp (disjoint_stemSet_cycSet d.hdisj) hS (mem_cycSet_iff.mpr ⟨a, by
            rw [d.hcList_eq a]; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩⟩)
        by_cases huT : d.inTail (d.cVert a j)
        · set idxu := huT.choose
          set ku := huT.choose_spec.choose
          have hku : 1 ≤ ku ∧ ku < d.steps[idxu].path.length := huT.choose_spec.choose_spec.choose
          have hget_u : d.steps[idxu].path[ku]'hku.2 = .inl (d.cVert a j) :=
            huT.choose_spec.choose_spec.choose_spec
          have h_rk_eq : d.rk (d.cVert a j) = (idxu.1 + 1) * cactusB V + ku := by
            dsimp only [rk]; rw [dite_eq_right hu_nS, dite_eq_left huT]
          have h' := d.hcyc_tail_eq a j idxu ku hku.1 hku.2 hget_u
          have hch_v : idxu.1 = (d.stepOf a).1 := Fin.val_eq_of_eq h'.1
          have hidx_v : idx.1 = (d.stepOf a).1 := Fin.val_eq_of_eq hidx
          have hrk' : (idxu.1 + 1) * cactusB V + ku < (idx.1 + 1) * cactusB V := h_rk_eq ▸ hrk
          rw [hch_v, ← hidx_v] at hrk'; omega
        · have h_rk_eq : d.rk (d.cVert a j) =
              ((d.stepOf a).1 + 1) * cactusB V + d.steps[d.stepOf a].path.length := by
            dsimp only [rk]; rw [dite_eq_right hu_nS, dite_eq_right huT, d.hcIdx_vert a j]
          have hidx_v : idx.1 = (d.stepOf a).1 := Fin.val_eq_of_eq hidx
          have hrk' : ((d.stepOf a).1 + 1) * cactusB V + d.steps[d.stepOf a].path.length <
              (idx.1 + 1) * cactusB V := h_rk_eq ▸ hrk
          have hmul_eq : (idx.1 + 1) * cactusB V = ((d.stepOf a).1 + 1) * cactusB V := by
            rw [hidx_v]
          omega
      · obtain ⟨x, hx, hx_ncyc⟩ := (d.hinv.2 idx).2.2.2.2.1 (k - 1) (by omega) (by omega)
        rw [List.getElem?_eq_getElem (by omega), heq, Option.some.injEq, Sum.inl.injEq] at hx
        exact hx_ncyc (mem_cycSet_iff.mpr ⟨a, by
          rw [← hx, d.hcList_eq a]; exact List.mem_map.mpr ⟨_, List.getElem_mem j.isLt, rfl⟩⟩)
    · rw [dite_eq_right hT] at hpar; cases hpar

private lemma par_cyc_root (d : CactusData sys C) (a : Fin C.cycles.length) :
    d.par (d.cVert a (d.cRoot a)) ≠ none ∧
      ∀ j, j ≠ d.cRoot a → d.par (d.cVert a j) = none := by
  have hv_nS (j : Fin (d.cLen a)) : d.cVert a j ∉ stemSet C := fun hS ↦
    Finset.disjoint_left.mp (disjoint_stemSet_cycSet d.hdisj) hS (mem_cycSet_iff.mpr ⟨a, by
      rw [d.hcList_eq a]; exact List.mem_map.mpr ⟨_, List.getElem_mem j.isLt, rfl⟩⟩)
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have hT : d.inTail (d.cVert a (d.cRoot a)) := by
      have hlen := (d.hinv.2 (d.stepOf a)).2.1; have hne := (d.hinv.2 (d.stepOf a)).1.ne_nil
      refine ⟨d.stepOf a, d.steps[d.stepOf a].path.length - 1, ⟨by omega, by omega⟩, ?_⟩
      rw [← List.getLast_eq_getElem hne]
      exact Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans (d.hcRoot a))
    dsimp only [par]; rw [dite_eq_right (hv_nS _), dite_eq_left hT]; simp
  · dsimp only [par]; rw [dite_eq_right (hv_nS _)]
    by_cases hT : d.inTail (d.cVert a j)
    · exfalso
      exact hj (d.hcyc_tail_eq a j hT.choose hT.choose_spec.choose
        hT.choose_spec.choose_spec.choose.1 hT.choose_spec.choose_spec.choose.2
        hT.choose_spec.choose_spec.choose_spec).2.2
    · rw [dite_eq_right hT]

private lemma par_chain (d : CactusData sys C) (v u : V)
    (hpar : d.par v = some (.inl u)) (hu_nc : d.cIdx u = none) : d.par u ≠ none := by
  dsimp only [par] at hpar
  by_cases hS : v ∈ stemSet C
  · rw [dite_eq_left hS] at hpar
    have huS : u ∈ stemSet C := mem_stemSet_iff.mpr
      ⟨C.stems[(d.hstem_uniq v hS).choose], List.getElem_mem _,
        (Option.some.inj hpar) ▸ List.getElem_mem _⟩
    dsimp only [par]; rw [dite_eq_left huS]; simp
  · rw [dite_eq_right hS] at hpar
    by_cases hT : d.inTail v
    · rw [dite_eq_left hT] at hpar
      set idx := hT.choose; set k := hT.choose_spec.choose
      have hk : 1 ≤ k ∧ k < d.steps[idx].path.length := hT.choose_spec.choose_spec.choose
      have heq : d.steps[idx].path[k - 1]'(by omega) = .inl u := Option.some.inj hpar
      by_cases hk1 : k = 1
      · have hhead : d.steps[idx].path.head? = some (.inl u) := by
          have hne := (d.hinv.2 idx).1.ne_nil
          rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero hne]
          have h0 : d.steps[idx].path[0]'(List.length_pos_iff.mpr hne) = .inl u := by
            calc d.steps[idx].path[0]'(List.length_pos_iff.mpr hne)
                = d.steps[idx].path[k - 1]'(by omega) := by congr 1; omega
              _ = .inl u := heq
          rw [h0]
        exact d.hpar_some_of_reached ((d.hinv.2 idx).2.2.1 (.inl u) hhead) hu_nc
      · by_cases huS : u ∈ stemSet C
        · dsimp only [par]; rw [dite_eq_left huS]; simp
        · have huT : d.inTail u := ⟨idx, k - 1, ⟨by omega, by omega⟩, heq⟩
          dsimp only [par]; rw [dite_eq_right huS, dite_eq_left huT]; simp
    · rw [dite_eq_right hT] at hpar; cases hpar

private lemma rk_cyc (d : CactusData sys C) (a : Fin C.cycles.length) (j : Fin (d.cLen a)) :
    d.rk (d.cVert a (d.cRoot a)) ≤ d.rk (d.cVert a j) := by
  have hv_nS (j' : Fin (d.cLen a)) : d.cVert a j' ∉ stemSet C := fun hS ↦
    Finset.disjoint_left.mp (disjoint_stemSet_cycSet d.hdisj) hS (mem_cycSet_iff.mpr ⟨a, by
      rw [d.hcList_eq a]; exact List.mem_map.mpr ⟨_, List.getElem_mem j'.isLt, rfl⟩⟩)
  have hTroot : d.inTail (d.cVert a (d.cRoot a)) := by
    have hlen := (d.hinv.2 (d.stepOf a)).2.1; have hne := (d.hinv.2 (d.stepOf a)).1.ne_nil
    refine ⟨d.stepOf a, d.steps[d.stepOf a].path.length - 1, ⟨by omega, by omega⟩, ?_⟩
    rw [← List.getLast_eq_getElem hne]
    exact Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans (d.hcRoot a))
  have hrk_root : d.rk (d.cVert a (d.cRoot a)) =
      ((d.stepOf a).1 + 1) * cactusB V + (d.steps[d.stepOf a].path.length - 1) := by
    dsimp only [rk]; rw [dite_eq_right (hv_nS _), dite_eq_left hTroot]
    have heq := d.hcyc_tail_eq a (d.cRoot a) hTroot.choose hTroot.choose_spec.choose
      hTroot.choose_spec.choose_spec.choose.1 hTroot.choose_spec.choose_spec.choose.2
      hTroot.choose_spec.choose_spec.choose_spec
    have hch_idx : hTroot.choose = d.stepOf a := heq.1
    have hch_idx_val : hTroot.choose.1 = (d.stepOf a).1 := Fin.val_eq_of_eq hch_idx
    have hch_k : hTroot.choose_spec.choose = d.steps[d.stepOf a].path.length - 1 :=
      heq.2.1.trans (congrArg (fun x : Fin d.steps.length ↦ d.steps[x].path.length - 1) hch_idx)
    rw [hch_k, hch_idx_val]
  by_cases hj : j = d.cRoot a
  · subst hj; exact le_rfl
  · have hTj : ¬ d.inTail (d.cVert a j) := fun hT ↦
      hj (d.hcyc_tail_eq a j hT.choose hT.choose_spec.choose hT.choose_spec.choose_spec.choose.1
        hT.choose_spec.choose_spec.choose.2 hT.choose_spec.choose_spec.choose_spec).2.2
    rw [hrk_root]
    have hrk_j :
        d.rk (d.cVert a j) = ((d.stepOf a).1 + 1) * cactusB V + d.steps[d.stepOf a].path.length :=
      by dsimp only [rk]; rw [dite_eq_right (hv_nS j), dite_eq_right hTj, d.hcIdx_vert a j]
    rw [hrk_j]; omega

end CactusData

/-- Constructs a cactus forest parent/rank map and cycle decomposition metadata for a valid
vertex-disjoint stem-cycle cover in an input-accessible structured system. -/
theorem exists_cactus_forest_map {V U P : Type*} [Fintype V] [DecidableEq V]
    {sys : StructuredSystem V U P} (hacc : sys.IsInputAccessible)
    {C : StemCycleCover V U} (hval : C.IsValidIn sys.systemDigraph)
    (hdisj : C.IsVertexDisjoint) :
    ∃ (par : V → Option (SystemNode V U)) (rk : V → ℕ)
      (cIdx : V → Option (Fin C.cycles.length)) (cNext : V → Option V)
      (cLen : Fin C.cycles.length → ℕ) (cPos : ∀ a, 0 < cLen a)
      (cVert : ∀ a, Fin (cLen a) → V) (cRoot : ∀ a, Fin (cLen a)),
      (∀ v w, par v = some w → sys.systemDigraph.Adj w (.inl v)) ∧
      (∀ u v, cNext u = some v → sys.systemDigraph.Adj (.inl u) (.inl v)) ∧
      (∀ v ∈ stemSet C, par v ≠ none) ∧
      (∀ u v, v ∈ stemSet C → par v = some (.inl u) → u ∈ stemSet C) ∧
      (∀ u v, par v = some (.inl u) → rk u < rk v) ∧
      (∀ v₁ v₂ w, par v₁ = some w → par v₂ = some w →
        v₁ ∈ stemSet C → v₂ ∈ stemSet C → v₁ = v₂) ∧
      (∀ a, Function.Injective (cVert a)) ∧
      (∀ a j, cIdx (cVert a j) = some a) ∧
      (∀ {v a}, cIdx v = some a → ∃ j, cVert a j = v) ∧
      (∀ v, v ∈ cycSet C ↔ (cIdx v).isSome) ∧
      (∀ a (j : Fin (cLen a)),
        cNext (cVert a j) = some (cVert a ⟨(j.1 + 1) % cLen a, Nat.mod_lt _ (cPos a)⟩)) ∧
      (∀ v, cIdx v = none → cNext v = none) ∧
      (∀ u v, par v = some (.inl u) → cNext u ≠ some v) ∧
      (∀ a, par (cVert a (cRoot a)) ≠ none ∧ ∀ j, j ≠ cRoot a → par (cVert a j) = none) ∧
      (∀ v u, par v = some (.inl u) → cIdx u = none → par u ≠ none) ∧
      (∀ a j, rk (cVert a (cRoot a)) ≤ rk (cVert a j)) := by
  let d := mkCactusData hacc hval hdisj
  exact ⟨d.par, d.rk, d.cIdx, d.cNext, d.cLen, d.cPos, d.cVert, d.cRoot,
    d.par_adj, d.hcNext_adj, d.par_stem, d.par_stem_cl, d.par_rk, d.par_stem_inj,
    d.hcVert_inj, d.hcIdx_vert, d.hcIdx_some, d.cycSet_iff_isSome, d.hcNext_vert,
    d.cNext_none, fun u v h1 h2 ↦ d.par_disj_cNext u v h1 h2, d.par_cyc_root, d.par_chain,
    d.rk_cyc⟩

/-- Recurrence propagation along a homogeneous cycle of length `L`. -/
theorem cycle_homog_pow {L : ℕ} (hL : 0 < L) {μ c : ℂ} {f : Fin L → ℂ}
    (hrec : ∀ j : Fin L, μ * f j = c * f ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩)
    (j : Fin L) (t : ℕ) :
    μ ^ t * f j = c ^ t * f ⟨(j.1 + t) % L, Nat.mod_lt _ hL⟩ := by
  induction t generalizing j with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ t ih =>
    have hmod : ((j.1 + 1) % L + t) % L = (j.1 + (t + 1)) % L := by
      rw [Nat.mod_add_mod]; congr 1; omega
    calc μ ^ (t + 1) * f j = μ ^ t * (μ * f j) := by ring
      _ = μ ^ t * (c * f ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩) := by rw [hrec j]
      _ = c * (μ ^ t * f ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩) := by ring
      _ = c * (c ^ t * f ⟨((j.1 + 1) % L + t) % L, Nat.mod_lt _ hL⟩) := by rw [ih]
      _ = c ^ (t + 1) * f ⟨(j.1 + (t + 1)) % L, Nat.mod_lt _ hL⟩ := by
        have hf : (⟨((j.1 + 1) % L + t) % L, Nat.mod_lt _ hL⟩ : Fin L) =
            ⟨(j.1 + (t + 1)) % L, Nat.mod_lt _ hL⟩ := Fin.ext hmod
        rw [hf]; ring

/-- A cycle recurrence with nonzero forcing at a single node forces every cycle entry to be
nonzero. -/
theorem cycle_single_forcing_ne_zero {L : ℕ} (hL : 0 < L) {μ c rhs : ℂ}
    (hμ : μ ≠ 0) (hc : c ≠ 0) (hrhs : rhs ≠ 0) {f : Fin L → ℂ} {j₀ : Fin L}
    (hneq : ∀ j : Fin L, j ≠ j₀ → μ * f j = c * f ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩)
    (heq : μ * f j₀ = c * f ⟨(j₀.1 + 1) % L, Nat.mod_lt _ hL⟩ + rhs)
    (r : Fin L) : f r ≠ 0 := by
  intro hfr
  have hstep_fwd (j : Fin L) (hj : j ≠ j₀) (hfj : f j = 0) :
      f ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩ = 0 := by
    have h1 := hneq j hj; rw [hfj, mul_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hc
  have hstep_bwd (j : Fin L) (hj : j ≠ j₀) (hfn : f ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩ = 0) :
      f j = 0 := by
    have h1 := hneq j hj; rw [hfn, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hμ
  have hfj₀ : f j₀ = 0 := by
    let d : ℕ := (j₀.1 + L - r.1) % L
    have hd_lt : d < L := Nat.mod_lt _ hL
    have hreach : ∀ t : ℕ, t ≤ d → f ⟨(r.1 + t) % L, Nat.mod_lt _ hL⟩ = 0 := by
      intro t; induction t with
      | zero => intro _; simpa [Nat.mod_eq_of_lt r.isLt] using hfr
      | succ t ih =>
        intro ht
        let cur : Fin L := ⟨(r.1 + t) % L, Nat.mod_lt _ hL⟩
        have hcur0 : f cur = 0 := ih (by omega)
        have hcur_ne : cur ≠ j₀ := by
          intro hcj; have hv : (r.1 + t) % L = j₀.1 := congrArg Fin.val hcj
          have h1 : (j₀.1 + L - r.1) % L = t := by
            have hle : r.1 ≤ j₀.1 + L := by have := r.isLt; omega
            have hsum : (r.1 + (j₀.1 + L - r.1)) % L = (r.1 + t) % L := by
              rw [Nat.add_sub_of_le hle, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt, hv]
            have htlt : t < L := by omega
            have hdiff : (j₀.1 + L - r.1) % L = ((r.1 + (j₀.1 + L - r.1)) + (L - r.1)) % L := by
              have hEq : r.1 + (j₀.1 + L - r.1) + (L - r.1) = (j₀.1 + L - r.1) + L := by
                have := r.isLt; omega
              rw [hEq, Nat.add_mod_right]
            have hdiff2 : t = ((r.1 + t) + (L - r.1)) % L := by
              have hEq : r.1 + t + (L - r.1) = t + L := by have := r.isLt; omega
              rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt htlt]
            rw [hdiff, hdiff2, Nat.add_mod, hsum, ← Nat.add_mod]
          omega
        have hnxt := hstep_fwd cur hcur_ne hcur0
        have hmod : ((r.1 + t) % L + 1) % L = (r.1 + (t + 1)) % L := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        exact (Fin.ext hmod : (⟨((r.1 + t) % L + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
          ⟨(r.1 + (t + 1)) % L, Nat.mod_lt _ hL⟩) ▸ hnxt
    have hd_land : (r.1 + d) % L = j₀.1 := by
      have hle : r.1 ≤ j₀.1 + L := by have := r.isLt; omega
      dsimp only [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le hle, Nat.add_mod_right,
        Nat.mod_eq_of_lt j₀.isLt]
    exact (Fin.ext hd_land : (⟨(r.1 + d) % L, Nat.mod_lt _ hL⟩ : Fin L) = j₀) ▸ hreach d le_rfl
  have hbwd : ∀ t : ℕ, t < L → f ⟨(j₀.1 + (L - t)) % L, Nat.mod_lt _ hL⟩ = 0 := by
    intro t; induction t with
    | zero =>
      intro _
      have h0 : (⟨(j₀.1 + (L - 0)) % L, Nat.mod_lt _ hL⟩ : Fin L) = j₀ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt j₀.isLt])
      exact h0.symm ▸ hfj₀
    | succ t ih =>
      intro ht
      let prev : Fin L := ⟨(j₀.1 + (L - (t + 1))) % L, Nat.mod_lt _ hL⟩
      have hmod : (⟨(prev.1 + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
          ⟨(j₀.1 + (L - t)) % L, Nat.mod_lt _ hL⟩ :=
        Fin.ext (by dsimp only [prev]; rw [Nat.mod_add_mod]; congr 1; omega)
      have hne : prev ≠ j₀ := by
        intro hpeq; have hv : (j₀.1 + (L - (t + 1))) % L = j₀.1 := congrArg Fin.val hpeq
        have hlt : L - (t + 1) < L := by omega
        have hpos : 0 < L - (t + 1) := by omega
        by_cases hsum : j₀.1 + (L - (t + 1)) < L
        · rw [Nat.mod_eq_of_lt hsum] at hv; omega
        · have hsub : j₀.1 + (L - (t + 1)) - L < L := by have := j₀.isLt; omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hv; omega
      exact hstep_bwd prev hne (hmod.symm ▸ ih (by omega))
  have hfnxt : f ⟨(j₀.1 + 1) % L, Nat.mod_lt _ hL⟩ = 0 := by
    have h1 := hbwd (L - 1) (by omega)
    have hLL : L - (L - 1) = 1 := by omega
    have heq1 : (⟨(j₀.1 + (L - (L - 1))) % L, Nat.mod_lt _ hL⟩ : Fin L) =
        ⟨(j₀.1 + 1) % L, Nat.mod_lt _ hL⟩ := Fin.ext (by rw [hLL])
    exact heq1 ▸ h1
  rw [hfj₀, hfnxt, mul_zero, mul_zero, zero_add] at heq
  exact hrhs heq.symm

/-- Closed-form telescoping solution to a forced cycle recurrence when `lam ^ L - c ^ L ≠ 0`. -/
theorem cycle_telescoping_eq {L : ℕ} (hL : 0 < L) {lam c : ℂ}
    (hden : lam ^ L - c ^ L ≠ 0) (rhs : Fin L → ℂ) (j : Fin L) :
    let w (i : Fin L) : ℂ :=
      (lam ^ L - c ^ L)⁻¹ *
        ∑ r : Fin L, lam ^ (L - 1 - r.1) * c ^ r.1 * rhs ⟨(i.1 + r.1) % L, Nat.mod_lt _ hL⟩
    lam * w j - c * w ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩ = rhs j := by
  intro w
  let term (r : ℕ) : ℂ :=
    lam ^ (L - r) * c ^ r * rhs ⟨(j.1 + r) % L, Nat.mod_lt _ hL⟩
  have hS1 : lam * ∑ r : Fin L, lam ^ (L - 1 - r.1) * c ^ r.1 *
        rhs ⟨(j.1 + r.1) % L, Nat.mod_lt _ hL⟩ = ∑ r ∈ Finset.range L, term r := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : L - r.1 = L - 1 - r.1 + 1 := by have := r.isLt; omega
    dsimp only [term]; rw [hexp, pow_succ]; ring
  have hS2 : c * ∑ r : Fin L, lam ^ (L - 1 - r.1) * c ^ r.1 *
        rhs ⟨((j.1 + 1) % L + r.1) % L, Nat.mod_lt _ hL⟩ =
      ∑ r ∈ Finset.range L, term (r + 1) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmod : ((j.1 + 1) % L + r.1) % L = (j.1 + (r.1 + 1)) % L := by
      rw [Nat.mod_add_mod]; congr 1; omega
    have hexp : L - (r.1 + 1) = L - 1 - r.1 := by omega
    have hf : (⟨((j.1 + 1) % L + r.1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
        ⟨(j.1 + (r.1 + 1)) % L, Nat.mod_lt _ hL⟩ := Fin.ext hmod
    dsimp only [term]; rw [hf, hexp, pow_succ]; ring
  have htele : (∑ r ∈ Finset.range L, term r) - (∑ r ∈ Finset.range L, term (r + 1)) =
      term 0 - term L := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub']
  have ht0 : term 0 = lam ^ L * rhs j := by
    dsimp only [term]; simp [Nat.mod_eq_of_lt j.isLt]
  have htL : term L = c ^ L * rhs j := by
    dsimp only [term]; simp [Nat.mod_eq_of_lt j.isLt]
  dsimp only [w]
  calc lam * ((lam ^ L - c ^ L)⁻¹ * _) - c * ((lam ^ L - c ^ L)⁻¹ * _)
      = (lam ^ L - c ^ L)⁻¹ *
          ((lam * ∑ r : Fin L, lam ^ (L - 1 - r.1) * c ^ r.1 *
              rhs ⟨(j.1 + r.1) % L, Nat.mod_lt _ hL⟩) -
           (c * ∑ r : Fin L, lam ^ (L - 1 - r.1) * c ^ r.1 *
              rhs ⟨((j.1 + 1) % L + r.1) % L, Nat.mod_lt _ hL⟩)) := by ring
    _ = (lam ^ L - c ^ L)⁻¹ * (term 0 - term L) := by rw [hS1, hS2, htele]
    _ = (lam ^ L - c ^ L)⁻¹ * ((lam ^ L - c ^ L) * rhs j) := by rw [ht0, htL]; ring
    _ = rhs j := by rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]


end CactusDecomposition

end Papers.arxiv_2504_17417
