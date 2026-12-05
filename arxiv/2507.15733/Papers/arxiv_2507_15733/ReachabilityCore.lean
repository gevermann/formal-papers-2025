module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15733.FNFRelations
public import Papers.arxiv_2507_15733.PushdownDefs

/-!
# Algebraic Reachability Decompositions for Saturated Trace-Pushdown Systems

This module proves the core algebraic characterizations of reachability in trace-pushdown systems
needed for Section 4 of Dietrich Kuske, *The theory of reachability in trace-pushdown systems*
(`arXiv:2507.15733`, `main.tex`, lines 1287–1491):

* the reverse-reading characterization for erasing tPDS (`prop:read`, `[KoeK26, Prop. 5.4]`);
* Kuske's write-path characterization Eq. `(eq:write1)` for single-twin-class non-erasing tPDS
  (`lem:write1` and `prop:write`, `[KoeK26, Lemma 5.5]`);
* the trace-product run decomposition, complete-erasure saturation lemma, and maximal-twin-class
  3-factor decomposition `Reach_𝒫 = Reach_{Δ \ Δ_T} ∘ Reach_{Δ_T} ∘ Reach_{Δ \ Δ_T}` for saturated
  tPDS (`[KoeK26, Theorem 5.12]`).

## Main definitions

* `PushdownSystem.filterTrans`: transition-filtered subsystem depending only on `(a, w)`.
* `PushdownSystem.eraseSub`, `PushdownSystem.onlyTwinClass`, `PushdownSystem.withoutTwinClass`:
  the erasing, single-twin-class writing, and complementary subsystems.
* `PushdownSystem.ReadPath`: reverse-reading path in an erasing tPDS.
* `PushdownSystem.WritePath`: write-path grammar corresponding to Kuske's `ε`-NFA `𝒜_{p,a,q}`.

## Main results

* `PushdownSystem.readPath_traceEquiv` and `PushdownSystem.reachRel_of_erase`: algebraic core of
  Proposition `prop:read`.
* `PushdownSystem.reach_iff_writePath` and `PushdownSystem.reachRel_of_twinWrite`: algebraic core
  of Lemma `lem:write1` and Proposition `prop:write`.
* `PushdownSystem.reachRel_eq_decomp_of_maximal`: maximal-twin-class 3-factor decomposition of
  reachability in saturated tPDS (`[KoeK26, Theorem 5.12]`).
-/

public section

namespace Papers.arxiv_2507_15733

namespace PushdownSystem

universe u v

variable {Q : Type u} {α : Type v} (P : PushdownSystem Q α)

/-! ### Transition-filtered subsystems -/

/-- Filter the transitions of `P` by a Boolean predicate on `(readLetter, writeWord)`. Because
the predicate does not depend on control states, `(P1)` and `(P2)` are preserved automatically. -/
abbrev filterTrans (pred : α → List α → Bool) : PushdownSystem Q α where
  D := P.D
  transitions := P.transitions.filter fun t => pred t.2.1 t.2.2.1

/-- Membership in `(P.filterTrans pred).transitions`. -/
theorem mem_filterTrans {pred : α → List α → Bool} {p q : Q} {a : α} {w : List α} :
    (p, a, w, q) ∈ (P.filterTrans pred).transitions ↔
      (p, a, w, q) ∈ P.transitions ∧ pred a w = true := by
  simp

/-- Filtering transitions by a state-independent predicate preserves `IsTPDS`. -/
theorem IsTPDS.filterTrans {P : PushdownSystem Q α} (hP : P.IsTPDS) (pred : α → List α → Bool) :
    (P.filterTrans pred).IsTPDS where
  dep_subset := fun htr => hP.dep_subset (P.mem_filterTrans.mp htr).1
  commute := fun h₁ h₂ hab => by
    obtain ⟨h₁', hp₁⟩ := P.mem_filterTrans.mp h₁
    obtain ⟨h₂', hp₂⟩ := P.mem_filterTrans.mp h₂
    obtain ⟨q', hq₁, hq₂⟩ := hP.commute h₁' h₂' hab
    exact ⟨q', P.mem_filterTrans.mpr ⟨hq₁, hp₂⟩, P.mem_filterTrans.mpr ⟨hq₂, hp₁⟩⟩

/-- Any step in `P.filterTrans pred` is a step in `P`. -/
theorem step_of_filterTrans {pred : α → List α → Bool} {c₁ c₂ : P.Conf}
    (h : (P.filterTrans pred).Step c₁ c₂) : P.Step c₁ c₂ := by
  rcases c₁ with ⟨p, s⟩
  rcases c₂ with ⟨q, t⟩
  obtain ⟨a, w, htr, x, hx1, hx2⟩ := (P.filterTrans pred).step_iff.mp h
  exact P.step_iff.mpr ⟨a, w, (P.mem_filterTrans.mp htr).1, x, hx1, hx2⟩

/-- Any reachability in `P.filterTrans pred` is a reachability in `P`. -/
theorem reach_of_filterTrans {pred : α → List α → Bool} {c₁ c₂ : P.Conf}
    (h : (P.filterTrans pred).Reach c₁ c₂) : P.Reach c₁ c₂ :=
  (P.filterTrans pred).reach_ind (P.reach_refl c₁)
    (fun _ hstep ih => P.reach_trans ih (P.reach_single (P.step_of_filterTrans hstep))) h

/-- The erasing subsystem `𝒫_ε` with transitions `Δ_ε = Δ ∩ (Q × Σ × {ε} × Q)`
(`main.tex` line 1466). -/
abbrev eraseSub : PushdownSystem Q α :=
  P.filterTrans fun _ w => w.isEmpty

/-- The single-twin-class writing subsystem `𝒫_T` with transitions
`Δ_T = Δ ∩ (Q × twins(b) × Σ⁺ × Q)` (`main.tex` line 1468). -/
abbrev onlyTwinClass [Fintype α] [DecidableRel P.D.rel] (b : α) : PushdownSystem Q α :=
  P.filterTrans fun a w => decide (∀ c, P.D.rel a c ↔ P.D.rel b c) && !w.isEmpty

/-- The complementary subsystem `𝒫 \ 𝒫_T` with transitions `Δ \ Δ_T`. -/
abbrev withoutTwinClass [Fintype α] [DecidableRel P.D.rel] (b : α) : PushdownSystem Q α :=
  P.filterTrans fun a w => !(decide (∀ c, P.D.rel a c ↔ P.D.rel b c) && !w.isEmpty)

/-- Membership in `P.eraseSub.transitions`. -/
theorem mem_eraseSub {p q : Q} {a : α} {w : List α} :
    (p, a, w, q) ∈ P.eraseSub.transitions ↔ (p, a, w, q) ∈ P.transitions ∧ w = [] := by
  simp [List.isEmpty_iff]

/-- Equivalence between `a ∈ P.D.twins b` and pointwise dependence equality. -/
theorem mem_twins_iff_forall_rel {a b : α} :
    a ∈ P.D.twins b ↔ ∀ c, P.D.rel a c ↔ P.D.rel b c := by
  rw [P.D.mem_twins]
  constructor
  · intro h c
    have hmem : c ∈ P.D.depOf a ↔ c ∈ P.D.depOf b := by rw [h]
    simpa [P.D.mem_depOf] using hmem
  · intro h
    ext c
    simpa [P.D.mem_depOf] using h c

/-- Membership in `(P.onlyTwinClass b).transitions`. -/
theorem mem_onlyTwinClass [Fintype α] [DecidableRel P.D.rel] {b : α} {p q : Q} {a : α}
    {w : List α} :
    (p, a, w, q) ∈ (P.onlyTwinClass b).transitions ↔
      (p, a, w, q) ∈ P.transitions ∧ a ∈ P.D.twins b ∧ w ≠ [] := by
  rw [onlyTwinClass, mem_filterTrans, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, P.mem_twins_iff_forall_rel]

/-- Membership in `(P.withoutTwinClass b).transitions`. -/
theorem mem_withoutTwinClass [Fintype α] [DecidableRel P.D.rel] {b : α} {p q : Q} {a : α}
    {w : List α} :
    (p, a, w, q) ∈ (P.withoutTwinClass b).transitions ↔
      (p, a, w, q) ∈ P.transitions ∧ ¬ (a ∈ P.D.twins b ∧ w ≠ []) := by
  rw [withoutTwinClass, mem_filterTrans, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Bool.not_eq_false', List.isEmpty_iff,
    ← P.mem_twins_iff_forall_rel]
  tauto

/-- Every transition of `P` belongs either to `onlyTwinClass b` or to `withoutTwinClass b`. -/
theorem step_or_of_twinClass [Fintype α] [DecidableRel P.D.rel] (b : α) {c₁ c₂ : P.Conf}
    (h : P.Step c₁ c₂) :
    (P.onlyTwinClass b).Step c₁ c₂ ∨ (P.withoutTwinClass b).Step c₁ c₂ := by
  rcases c₁ with ⟨p, s⟩
  rcases c₂ with ⟨q, t⟩
  obtain ⟨a, w, htr, x, hx1, hx2⟩ := P.step_iff.mp h
  by_cases htw : a ∈ P.D.twins b ∧ w ≠ []
  · exact Or.inl ((P.onlyTwinClass b).step_iff.mpr ⟨a, w, P.mem_onlyTwinClass.mpr ⟨htr, htw⟩,
      x, hx1, hx2⟩)
  · exact Or.inr ((P.withoutTwinClass b).step_iff.mpr ⟨a, w, P.mem_withoutTwinClass.mpr ⟨htr, htw⟩,
      x, hx1, hx2⟩)

/-- `onlyTwinClass b` preserves `IsLoopConnected` (`main.tex` lines 1477–1480). -/
theorem IsLoopConnected.onlyTwinClass {P : PushdownSystem Q α} [Fintype α] [DecidableRel P.D.rel]
    (hLC : P.IsLoopConnected) (b : α) : (P.onlyTwinClass b).IsLoopConnected := by
  rw [isLoopConnected_iff, isSaturated_iff]
  rw [isLoopConnected_iff] at hLC
  refine ⟨?_, ?_⟩
  · intro p q r a c u v _ h2 _
    exact False.elim ((P.mem_onlyTwinClass.mp h2).2.2 rfl)
  · intro n p a u v hp ha hchain
    exact hLC.2 n p a u v hp ha fun i =>
      ⟨(P.mem_onlyTwinClass.mp (hchain i).1).1, (hchain i).2⟩

/-- `withoutTwinClass b` preserves `IsSaturated`. -/
theorem IsSaturated.withoutTwinClass {P : PushdownSystem Q α} [Fintype α] [DecidableRel P.D.rel]
    (hsat : P.IsSaturated) (b : α) : (P.withoutTwinClass b).IsSaturated := by
  rw [isSaturated_iff] at hsat ⊢
  intro p q r a c u v h1 h2 hind
  obtain ⟨h1', hnot1⟩ := P.mem_withoutTwinClass.mp h1
  obtain ⟨h2', _⟩ := P.mem_withoutTwinClass.mp h2
  have hmem := hsat p q r a c u v h1' h2' hind
  refine P.mem_withoutTwinClass.mpr ⟨hmem, fun ⟨ha, _⟩ => ?_⟩
  exact hnot1 ⟨ha, by simp⟩

/-- `withoutTwinClass b` preserves `IsLoopConnected`. -/
theorem IsLoopConnected.withoutTwinClass {P : PushdownSystem Q α} [Fintype α]
    [DecidableRel P.D.rel] (hLC : P.IsLoopConnected) (b : α) :
    (P.withoutTwinClass b).IsLoopConnected := by
  rw [isLoopConnected_iff] at hLC ⊢
  exact ⟨hLC.1.withoutTwinClass b, fun n p a u v hp ha hchain =>
    hLC.2 n p a u v hp ha fun i =>
      ⟨(P.mem_withoutTwinClass.mp (hchain i).1).1, (hchain i).2⟩⟩

/-! ### Step relation formula (`main.tex` line 1300) -/

/-- `step_{p,q} = ⋃_{(p,a,w,q) ∈ Δ} Id_𝕄 · ({[a]} × {[w]})` (`main.tex` line 1300). -/
theorem stepRel_eq_biUnion [DecidableEq Q] (p q : Q) :
    P.stepRel p q =
      ⋃ tr ∈ P.transitions.filter (fun t => t.1 = p ∧ t.2.2.2 = q),
        P.D.relConcat (Set.diagonal P.D.TraceMonoid)
          {P.D.toTrace [tr.2.1]} {P.D.toTrace tr.2.2.1} := by
  ext ⟨s, t⟩
  simp only [mem_stepRel, step_iff, Set.mem_iUnion, Finset.mem_filter,
    P.D.mem_relConcat, Set.mem_diagonal_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, w, htr, x, rfl, rfl⟩
    exact ⟨(p, a, w, q), ⟨htr, rfl, rfl⟩, x, x, P.D.toTrace [a], P.D.toTrace w,
      rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨⟨p', a, w, q'⟩, ⟨htr, rfl, rfl⟩, x, y, k, l, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨a, w, htr, x, rfl, rfl⟩

/-! ### Erasing tPDS (`prop:read`, `[KoeK26, Prop. 5.4]`) -/

/-- A forward path of erasing transitions `(pᵢ, aᵢ, [], pᵢ₊₁) ∈ Δ`. Reading `w` along `ReadPath`
corresponds to popping `w.reverse` from the right end of the pushdown. -/
inductive ReadPath (P : PushdownSystem Q α) : Q → List α → Q → Prop
  | nil (p : Q) : ReadPath P p [] p
  | cons {p q r : Q} {a : α} {w : List α} :
      (p, a, [], q) ∈ P.transitions → ReadPath P q w r → ReadPath P p (a :: w) r

/-- Concatenation of `ReadPath`s. -/
theorem ReadPath.append {P : PushdownSystem Q α} {p q r : Q} {u v : List α}
    (h₁ : P.ReadPath p u q) (h₂ : P.ReadPath q v r) : P.ReadPath p (u ++ v) r := by
  induction h₁ with
  | nil _ => exact h₂
  | cons htr _ ih => exact ReadPath.cons htr (ih h₂)

/-- Splitting a `ReadPath` along list concatenation. -/
theorem readPath_append_iff {P : PushdownSystem Q α} {p r : Q} {u v : List α} :
    P.ReadPath p (u ++ v) r ↔ ∃ q, P.ReadPath p u q ∧ P.ReadPath q v r := by
  induction u generalizing p with
  | nil =>
    exact ⟨fun h => ⟨p, ReadPath.nil p, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; exact h2⟩
  | cons a us ih =>
    constructor
    · intro h
      cases h with
      | cons htr hrest =>
        obtain ⟨q, h1, h2⟩ := ih.mp hrest
        exact ⟨q, ReadPath.cons htr h1, h2⟩
    · rintro ⟨q, h1, h2⟩
      cases h1 with
      | cons htr hrest => exact ReadPath.cons htr (ih.mpr ⟨q, hrest, h2⟩)

/-- By `(P2)`, `ReadPath` is closed under Mazurkiewicz trace equivalence (`[KoeK26, Prop. 5.4]`). -/
theorem readPath_traceEquiv {P : PushdownSystem Q α} (hP : P.IsTPDS) {p q : Q} {u v : List α}
    (heq : P.D.TraceEquiv u v) (h : P.ReadPath p u q) : P.ReadPath p v q := by
  have hstep : ∀ {w₁ w₂ : List α}, P.D.TraceStep w₁ w₂ → P.ReadPath p w₁ q → P.ReadPath p w₂ q := by
    intro w₁ w₂ hst hw₁
    cases hst with
    | swap u₁ u₂ hab =>
      obtain ⟨r₁, hpre, hrest⟩ := readPath_append_iff.mp hw₁
      cases hrest with
      | cons htra hrest₁ =>
        cases hrest₁ with
        | cons htrb hsuf =>
          obtain ⟨r₂, htrb', htra'⟩ := hP.commute htra htrb hab
          exact hpre.append (ReadPath.cons htrb' (ReadPath.cons htra' hsuf))
  have hgen := P.D.traceEquiv_iff.mp heq
  clear heq
  induction hgen with
  | refl => exact h
  | tail _ hst ih => exact hstep hst ih

/-- For a pushdown system with only erasing transitions (`Δ ⊆ Q × Σ × {ε} × Q`), reachability
`(p, s) ⊢* (q, t)` holds iff `s = t · [u]` for a word `u` with `ReadPath P p u.reverse q`
(`[KoeK26, Prop. 5.4]`). -/
theorem reach_iff_readPath {P : PushdownSystem Q α}
    (hread : ∀ t ∈ P.transitions, t.2.2.1 = []) {p q : Q} {s t : P.D.TraceMonoid} :
    P.Reach (p, s) (q, t) ↔
      ∃ u : List α, s = t * P.D.toTrace u ∧ P.ReadPath p u.reverse q := by
  constructor
  · intro h
    refine P.reach_ind (c₁ := (p, s)) (motive := fun c =>
        ∃ u : List α, s = c.2 * P.D.toTrace u ∧ P.ReadPath p u.reverse c.1)
      ⟨[], by simp, ReadPath.nil p⟩ ?_ h
    intro c₂ c₃ _ hstep ih
    rcases c₂ with ⟨p₂, s₂⟩
    rcases c₃ with ⟨p₃, s₃⟩
    obtain ⟨u, hcu, hpath⟩ := ih
    obtain ⟨a, w, htr, x, hx2, hx3⟩ := P.step_iff.mp hstep
    have hw : w = [] := hread _ htr
    subst hw
    simp only [P.D.toTrace_nil, mul_one] at hx3
    refine ⟨a :: u, ?_, ?_⟩
    · rw [hcu, hx2, hx3, mul_assoc, ← P.D.toTrace_append [a] u]; rfl
    · rw [List.reverse_cons]
      exact hpath.append (ReadPath.cons htr (ReadPath.nil _))
  · rintro ⟨u, rfl, hpath⟩
    generalize hrev : u.reverse = v at hpath
    have hu : u = v.reverse := by rw [← hrev, List.reverse_reverse]
    subst hu
    clear hrev
    induction hpath with
    | nil p => simp [P.reach_refl]
    | @cons p r q a vs htr _ ih =>
      rw [List.reverse_cons, P.D.toTrace_append, ← mul_assoc]
      have h1 : P.Step (p, t * P.D.toTrace vs.reverse * P.D.toTrace [a])
          (r, t * P.D.toTrace vs.reverse) :=
        P.step_iff.mpr ⟨a, [], htr, t * P.D.toTrace vs.reverse, rfl, by simp⟩
      exact P.reach_trans (P.reach_single h1) ih

/-- Algebraic characterization of `reach_{p,q}` for erasing tPDS (`prop:read`,
`main.tex` line 1326): `reach_{p,q} = Id_𝕄 · (𝒦 × {1})` where
`𝒦 = {[u] | ReadPath P p u.reverse q}` and `tracePreimage 𝒦 = {u | ReadPath P p u.reverse q}`. -/
theorem reachRel_of_erase {P : PushdownSystem Q α} (hP : P.IsTPDS)
    (hread : ∀ t ∈ P.transitions, t.2.2.1 = []) (p q : Q) :
    P.reachRel p q =
      P.D.relConcat (Set.diagonal P.D.TraceMonoid)
        {k | ∃ u, P.D.toTrace u = k ∧ P.ReadPath p u.reverse q} {1} ∧
    ∀ u : List α,
      P.D.toTrace u ∈ {k | ∃ u', P.D.toTrace u' = k ∧ P.ReadPath p u'.reverse q} ↔
        P.ReadPath p u.reverse q := by
  constructor
  · ext ⟨s, t⟩
    rw [mem_reachRel, reach_iff_readPath hread, P.D.mem_relConcat]
    simp only [Set.mem_diagonal_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl, hpath⟩
      exact ⟨t, t, P.D.toTrace u, 1, rfl, ⟨u, rfl, hpath⟩, rfl, rfl, (mul_one t).symm⟩
    · rintro ⟨x, y, _, l, rfl, ⟨u, rfl, hpath⟩, rfl, rfl, rfl⟩
      exact ⟨u, by simp, hpath⟩
  · intro u
    constructor
    · rintro ⟨u', hu', hpath⟩
      have hrev : P.D.TraceEquiv u'.reverse u.reverse :=
        P.D.toTrace_eq_iff.mp (by rw [← P.D.traceReverse_toTrace, ← P.D.traceReverse_toTrace, hu'])
      exact readPath_traceEquiv hP hrev hpath
    · intro h
      exact ⟨u, rfl, h⟩

/-! ### Single-twin-class non-erasing tPDS (`lem:write1` and `prop:write`, `[KoeK26, Lemma 5.5]`) -/

/-- Kuske's write-path grammar (`main.tex` lines 1366–1379): paths from `(p, a)` to `(q, ε)` in
the `ε`-NFA `𝒜_{p,a,q}`. -/
inductive WritePath (P : PushdownSystem Q α) : Q → α → List α → Q → Prop
  | stop (q : Q) (c : α) : WritePath P q c [c] q
  | step {r s q : Q} {c d : α} {u v w : List α} :
      (r, c, u ++ d :: v, s) ∈ P.transitions →
      (∀ e ∈ v, P.D.indep d e) →
      WritePath P s d w q →
      WritePath P r c ((u ++ v) ++ w) q

private theorem toTrace_split_indep {D : DependenceAlphabet α} {d : α} {u v : List α}
    (hind : ∀ e ∈ v, D.indep d e) :
    D.toTrace (u ++ d :: v) = D.toTrace (u ++ v) * D.toTrace [d] := by
  have hcomm : D.toTrace [d] * D.toTrace v = D.toTrace v * D.toTrace [d] :=
    D.mul_comm_of_traceIndep (D.traceIndep_iff.mpr fun a ha b hb => by
      rw [D.mem_traceAlph_toTrace] at ha hb
      simp only [List.mem_singleton] at ha
      subst ha
      exact hind b hb)
  calc
    D.toTrace (u ++ d :: v) = D.toTrace u * (D.toTrace [d] * D.toTrace v) := by
      rw [D.toTrace_append, ← D.toTrace_append [d] v]; rfl
    _ = D.toTrace u * (D.toTrace v * D.toTrace [d]) := by rw [hcomm]
    _ = D.toTrace (u ++ v) * D.toTrace [d] := by rw [← mul_assoc, ← D.toTrace_append]

/-- Soundness of `WritePath`: every word in `L(𝒜_{p,a,q})` yields a reachability run
`(p, x · [a]) ⊢* (q, x · [w])`. -/
theorem WritePath.reach {P : PushdownSystem Q α} {p q : Q} {a : α} {w : List α}
    (h : P.WritePath p a w q) (x : P.D.TraceMonoid) :
    P.Reach (p, x * P.D.toTrace [a]) (q, x * P.D.toTrace w) := by
  induction h generalizing x with
  | stop q c => exact P.reach_refl _
  | @step r s q c d u v w htr hind _ ih =>
    have h1 : P.Step (r, x * P.D.toTrace [c]) (s, (x * P.D.toTrace (u ++ v)) * P.D.toTrace [d]) :=
      P.step_iff.mpr ⟨c, u ++ d :: v, htr, x, rfl, by rw [toTrace_split_indep hind, mul_assoc]⟩
    have h2 := ih (x * P.D.toTrace (u ++ v))
    have h2' : P.Reach (s, (x * P.D.toTrace (u ++ v)) * P.D.toTrace [d])
        (q, x * P.D.toTrace ((u ++ v) ++ w)) := by
      simpa [P.D.toTrace_append, mul_assoc] using h2
    exact P.reach_trans (P.reach_single h1) h2'

/-- Length-indexed `n`-step runs in `P`. -/
inductive RunN (P : PushdownSystem Q α) : ℕ → P.Conf → P.Conf → Prop
  | zero (c : P.Conf) : RunN P 0 c c
  | step {n : ℕ} {c₁ c₂ c₃ : P.Conf} :
      P.Step c₁ c₂ → RunN P n c₂ c₃ → RunN P (n + 1) c₁ c₃

/-- `P.Reach` is equivalent to the existence of a `RunN`. -/
theorem reach_iff_exists_runN {c₁ c₂ : P.Conf} :
    P.Reach c₁ c₂ ↔ ∃ n, P.RunN n c₁ c₂ := by
  constructor
  · intro h
    refine P.reach_ind (c₁ := c₁) (motive := fun c => ∃ n, P.RunN n c₁ c)
      ⟨0, RunN.zero c₁⟩ ?_ h
    intro a b _ hst ⟨n, hr⟩
    suffices ∀ {m x y z}, P.RunN m x y → P.Step y z → P.RunN (m + 1) x z from
      ⟨n + 1, this hr hst⟩
    intro m x y z hr' hst'
    induction hr' with
    | zero _ => exact RunN.step hst' (RunN.zero _)
    | step h1 _ ihr => exact RunN.step h1 (ihr hst')
  · rintro ⟨n, hr⟩
    induction hr with
    | zero _ => exact P.reach_refl _
    | step hst _ ih => exact P.reach_trans (P.reach_single hst) ih

/-- **Algebraic core of Lemma `lem:write1` (`[KoeK26, Lemma 5.5]`)**: for a single-twin-class
non-erasing tPDS (`Δ ⊆ Q × twins(b) × Σ⁺ × Q`) and any `a ∈ twins(b)`,
`(p, x · [a]) ⊢* (q, y)` iff `y = x · [w]` for some `w` with `WritePath P p a w q`. -/
theorem reach_iff_writePath {P : PushdownSystem Q α} (hP : P.IsTPDS) {b : α}
    (htwin : ∀ t ∈ P.transitions, t.2.1 ∈ P.D.twins b ∧ t.2.2.1 ≠ [])
    {p q : Q} {a : α} (ha : a ∈ P.D.twins b) (x y : P.D.TraceMonoid) :
    P.Reach (p, x * P.D.toTrace [a]) (q, y) ↔
      ∃ w : List α, P.WritePath p a w q ∧ y = x * P.D.toTrace w := by
  constructor
  · intro hreach
    obtain ⟨n, hr⟩ := P.reach_iff_exists_runN.mp hreach
    clear hreach
    induction n generalizing p a x with
    | zero =>
      cases hr
      exact ⟨[a], WritePath.stop q a, rfl⟩
    | succ k ih =>
      cases hr with
      | @step _ _ c₂ _ hst hr' =>
        rcases c₂ with ⟨r, z⟩
        obtain ⟨c, w₀, htr, x₀, hx_eq, rfl⟩ := P.step_iff.mp hst
        obtain ⟨hc_tw, hw₀_ne⟩ := htwin _ htr
        have hrel_ac : P.D.rel a c := by
          have ha_tw : c ∈ P.D.twins a := P.D.mem_twins.mpr
            ((P.D.mem_twins.mp hc_tw).trans (P.D.mem_twins.mp ha).symm)
          exact P.D.rel_of_mem_twins ha_tw
        obtain ⟨r₁, r₂, s₁, s₂, hx1, ha1, hx0, hc1, hind⟩ := P.D.levi_lemma hx_eq
        have hlen_a : P.D.traceLength s₁ + P.D.traceLength s₂ = 1 := by
          have := congrArg P.D.traceLength ha1
          simpa [P.D.traceLength_mul] using this.symm
        have hlen_c : P.D.traceLength r₂ + P.D.traceLength s₂ = 1 := by
          have := congrArg P.D.traceLength hc1
          simpa [P.D.traceLength_mul] using this.symm
        have hs₂_eq : s₂ = P.D.toTrace [a] := by
          by_cases h0 : P.D.traceLength s₂ = 0
          · have hs2 : s₂ = 1 := P.D.traceLength_eq_zero_iff.mp h0
            rw [hs2, mul_one] at ha1 hc1
            have hind_ca : P.D.indep c a :=
              P.D.traceIndep_iff.mp hind c (by rw [← hc1, P.D.mem_traceAlph_toTrace]; simp)
                a (by rw [← ha1, P.D.mem_traceAlph_toTrace]; simp)
            exact False.elim (hind_ca.not_rel (P.D.symm hrel_ac))
          · have hs1 : P.D.traceLength s₁ = 0 := by omega
            have hs1_eq : s₁ = 1 := P.D.traceLength_eq_zero_iff.mp hs1
            rw [hs1_eq, one_mul] at ha1
            exact ha1.symm
        have hr2_eq : r₂ = 1 := P.D.traceLength_eq_zero_iff.mp (by
          rw [hs₂_eq, P.D.traceLength_toTrace] at hlen_c; simp at hlen_c; omega)
        have hs1_eq : s₁ = 1 := P.D.traceLength_eq_zero_iff.mp (by
          rw [hs₂_eq, P.D.traceLength_toTrace] at hlen_a; simp at hlen_a; omega)
        have hca : c = a := by
          rw [hr2_eq, one_mul, hs₂_eq] at hc1
          have hc_mem : c ∈ P.D.traceAlph (P.D.toTrace [a]) := by
            rw [← hc1, P.D.mem_traceAlph_toTrace]; simp
          simpa [P.D.mem_traceAlph_toTrace] using hc_mem
        have hx0_eq : x₀ = x := by rw [hx0, hs1_eq, mul_one, hx1, hr2_eq, mul_one]
        clear hx0
        subst c; subst x₀
        cases hr' with
        | zero _ =>
          have hcat : w₀.dropLast ++ [w₀.getLast hw₀_ne] = w₀ := List.dropLast_append_getLast hw₀_ne
          refine ⟨w₀, ?_, rfl⟩
          rw [← hcat]
          have htr' : (p, a, w₀.dropLast ++ w₀.getLast hw₀_ne :: [], q) ∈ P.transitions := by
            simpa [hcat] using htr
          have hstep_wp := WritePath.step (u := w₀.dropLast) (v := [])
            (d := w₀.getLast hw₀_ne) htr' (by simp) (WritePath.stop q (w₀.getLast hw₀_ne))
          simpa using hstep_wp
        | @step k' _ c₃ _ hst2 hr'' =>
          rcases c₃ with ⟨r', z'⟩
          obtain ⟨d, w₁, htr2, x₁, hx1_eq, hc3_eq⟩ := P.step_iff.mp hst2
          obtain ⟨hd_tw, _⟩ := htwin _ htr2
          obtain ⟨r₁', r₂', s₁', s₂', hx_sp, hw₀_sp, hx1_sp, hd_sp, hind'⟩ :=
            P.D.levi_lemma hx1_eq
          have hlen_d : P.D.traceLength r₂' + P.D.traceLength s₂' = 1 := by
            have := congrArg P.D.traceLength hd_sp
            simpa [P.D.traceLength_mul] using this.symm
          have hs₂'_eq : s₂' = P.D.toTrace [d] := by
            by_cases h0 : P.D.traceLength s₂' = 0
            · have hs2 : s₂' = 1 := P.D.traceLength_eq_zero_iff.mp h0
              rw [hs2, mul_one] at hd_sp hw₀_sp
              cases hw₀_cases : w₀ with
              | nil => exact False.elim (hw₀_ne hw₀_cases)
              | cons e es =>
                have he_mem : e ∈ w₀ := by rw [hw₀_cases]; simp
                have hrel_ae : P.D.rel a e := hP.rel_of_mem_write htr he_mem
                have hrel_de : P.D.rel d e := by
                  have : e ∈ P.D.depOf a := P.D.mem_depOf.mpr hrel_ae
                  rw [P.D.mem_twins.mp ha, ← P.D.mem_twins.mp hd_tw] at this
                  exact P.D.mem_depOf.mp this
                have hind_de : P.D.indep d e :=
                  P.D.traceIndep_iff.mp hind' d
                    (by rw [← hd_sp, P.D.mem_traceAlph_toTrace]; simp)
                    e (by rw [← hw₀_sp, P.D.mem_traceAlph_toTrace]; exact he_mem)
                exact False.elim (hind_de.not_rel hrel_de)
            · have hr2_0 : P.D.traceLength r₂' = 0 := by omega
              have hr2_1 : r₂' = 1 := P.D.traceLength_eq_zero_iff.mp hr2_0
              rw [hr2_1, one_mul] at hd_sp
              exact hd_sp.symm
          rw [hs₂'_eq] at hw₀_sp
          obtain ⟨u, v, rfl, hind_dv, _⟩ := P.D.exists_split_of_mul_toTrace_singleton hw₀_sp
          have hstep_full : P.RunN (k' + 1)
              (r, (x * P.D.toTrace (u ++ v)) * P.D.toTrace [d]) (q, y) := by
            have heq_tr : (x * P.D.toTrace (u ++ v)) * P.D.toTrace [d] =
                x * P.D.toTrace (u ++ d :: v) := by
              rw [toTrace_split_indep hind_dv, mul_assoc]
            rw [heq_tr]
            exact RunN.step (P.step_iff.mpr ⟨d, w₁, htr2, x₁, hx1_eq, hc3_eq⟩) hr''
          obtain ⟨w', hwp', hy'⟩ := ih hd_tw (x * P.D.toTrace (u ++ v)) hstep_full
          refine ⟨(u ++ v) ++ w', WritePath.step htr hind_dv hwp', ?_⟩
          rw [hy', P.D.toTrace_append (u ++ v) w', mul_assoc]
  · rintro ⟨w, hwp, rfl⟩
    exact hwp.reach x

/-- Algebraic characterization of `reach_{p,q}` for single-twin-class non-erasing tPDS
(`prop:write`, `main.tex` line 1447). -/
theorem reachRel_of_twinWrite [DecidableEq Q] {P : PushdownSystem Q α} (hP : P.IsTPDS) {b : α}
    (htwin : ∀ t ∈ P.transitions, t.2.1 ∈ P.D.twins b ∧ t.2.2.1 ≠ []) (p q : Q) :
    P.reachRel p q =
      (⋃ a ∈ P.D.twins b,
        P.D.relConcat (Set.diagonal P.D.TraceMonoid)
          {P.D.toTrace [a]} {t | ∃ w, P.WritePath p a w q ∧ P.D.toTrace w = t}) ∪
      (if p = q then Set.diagonal P.D.TraceMonoid else ∅) := by
  ext ⟨s, t⟩
  simp only [mem_reachRel, Set.mem_union, Set.mem_iUnion, P.D.mem_relConcat,
    Set.mem_diagonal_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · intro hreach
    obtain ⟨n, hr⟩ := P.reach_iff_exists_runN.mp hreach
    cases hr with
    | zero _ => exact Or.inr (by simp)
    | @step k _ c₂ _ hst hr' =>
      rcases c₂ with ⟨r, z⟩
      obtain ⟨a, w, htr, x, rfl, hc2⟩ := P.step_iff.mp hst
      obtain ⟨ha_tw, _⟩ := htwin _ htr
      have hfull : P.Reach (p, x * P.D.toTrace [a]) (q, t) :=
        P.reach_iff_exists_runN.mpr
          ⟨k + 1, RunN.step (P.step_iff.mpr ⟨a, w, htr, x, rfl, hc2⟩) hr'⟩
      obtain ⟨w', hwp', rfl⟩ := (reach_iff_writePath hP htwin ha_tw x t).mp hfull
      exact Or.inl ⟨a, ha_tw, x, x, P.D.toTrace [a], P.D.toTrace w',
        rfl, rfl, ⟨w', hwp', rfl⟩, rfl, rfl⟩
  · rintro (⟨a, ha_tw, x, y, k, _, rfl, rfl, ⟨w, hwp, rfl⟩, rfl, rfl⟩ | hdiag)
    · exact (reach_iff_writePath hP htwin ha_tw x (x * P.D.toTrace w)).mpr ⟨w, hwp, rfl⟩
    · split_ifs at hdiag with hpq
      · subst hpq
        have hst : s = t := hdiag
        subst hst
        exact P.reach_refl _
      · exact False.elim hdiag

/-! ### Trace-product run decomposition, saturation erasure, and maximal-twin-class decomposition -/

/-- A length-`n` run in `P` whose every transition reads a letter independent of a trace `y`. -/
inductive IndepRunN (P : PushdownSystem Q α) (y : P.D.TraceMonoid) :
    ℕ → P.Conf → P.Conf → Prop
  | zero (c : P.Conf) : IndepRunN P y 0 c c
  | step {n : ℕ} {p r q : Q} {a : α} {w : List α} {x s t : P.D.TraceMonoid} :
      (p, a, w, r) ∈ P.transitions →
      P.D.TraceIndep (P.D.toTrace [a]) y →
      s = x * P.D.toTrace [a] →
      IndepRunN P y n (r, x * P.D.toTrace w) (q, t) →
      IndepRunN P y (n + 1) (p, s) (q, t)

/-- Every `IndepRunN` is in particular a `RunN`. -/
theorem IndepRunN.toRunN {P : PushdownSystem Q α} {y : P.D.TraceMonoid} {n : ℕ}
    {c₁ c₂ : P.Conf} (h : P.IndepRunN y n c₁ c₂) : P.RunN n c₁ c₂ := by
  induction h with
  | zero _ => exact RunN.zero _
  | step htr _ hs _ ih => exact RunN.step (P.step_iff.mpr ⟨_, _, htr, _, hs, rfl⟩) ih

/-- Right-multiplying every configuration of an `IndepRunN P y` by `y` yields a valid `RunN`
(using `(P1)` so each written word `w` also commutes with `y`). -/
theorem IndepRunN.mul_right {P : PushdownSystem Q α} (hP : P.IsTPDS) {y : P.D.TraceMonoid}
    {n : ℕ} {p q : Q} {x x' : P.D.TraceMonoid} (h : P.IndepRunN y n (p, x) (q, x')) :
    P.RunN n (p, x * y) (q, x' * y) := by
  suffices ∀ {m} c₁ c₂, P.IndepRunN y m c₁ c₂ → P.RunN m (c₁.1, c₁.2 * y) (c₂.1, c₂.2 * y) from
    this (p, x) (q, x') h
  intro m c₁ c₂ hr
  induction hr with
  | zero _ => exact RunN.zero _
  | @step m p r q a w x₀ s t htr hind hs _ ih =>
    have ha_comm : P.D.toTrace [a] * y = y * P.D.toTrace [a] := P.D.mul_comm_of_traceIndep hind
    have hw_ind : P.D.TraceIndep (P.D.toTrace w) y := by
      rw [P.D.traceIndep_iff]
      intro c hc d hd
      rw [P.D.mem_traceAlph_toTrace] at hc
      have ha_d : P.D.indep a d :=
        P.D.traceIndep_iff.mp hind a (by rw [P.D.mem_traceAlph_toTrace]; simp) d hd
      exact P.D.indep_symm (hP.indep_of_mem_write htr ha_d hc)
    have hw_comm : P.D.toTrace w * y = y * P.D.toTrace w := P.D.mul_comm_of_traceIndep hw_ind
    have hst : P.Step (p, s * y) (r, x₀ * P.D.toTrace w * y) :=
      P.step_iff.mpr ⟨a, w, htr, x₀ * y,
        by rw [hs, mul_assoc, ha_comm, ← mul_assoc],
        by rw [mul_assoc, hw_comm, ← mul_assoc]⟩
    exact RunN.step hst ih

/-- Commuting a single transition `(p, a, w, p₁)` right past a run `(p₁, y) ⊢^n (r, y')` when
`a ∥ y`. -/
private theorem commute_step_right_of_indep_trace {P : PushdownSystem Q α} (hP : P.IsTPDS)
    {n : ℕ} {p p₁ r : Q} {a : α} {w : List α} {y y' : P.D.TraceMonoid}
    (htr : (p, a, w, p₁) ∈ P.transitions)
    (hind : P.D.TraceIndep (P.D.toTrace [a]) y)
    (hrun : P.RunN n (p₁, y) (r, y')) :
    ∃ r', P.RunN n (p, y) (r', y') ∧ (r', a, w, r) ∈ P.transitions ∧
      P.D.TraceIndep (P.D.toTrace [a]) y' := by
  induction n generalizing p p₁ y with
  | zero =>
    cases hrun
    exact ⟨p, RunN.zero _, htr, hind⟩
  | succ k ih =>
    cases hrun with
    | @step _ _ c₂ _ hst hr' =>
      rcases c₂ with ⟨p₂, y₁⟩
      obtain ⟨c, v, htr_c, u, hy_eq, hy1_eq⟩ := P.step_iff.mp hst
      have hac : P.D.indep a c :=
        P.D.traceIndep_iff.mp hind a (by rw [P.D.mem_traceAlph_toTrace]; simp) c
          (by rw [hy_eq, P.D.traceAlph_mul]; exact Or.inr (by rw [P.D.mem_traceAlph_toTrace]; simp))
      obtain ⟨p₁', htr_c', htr'⟩ := hP.commute htr htr_c hac
      have hind_y1 : P.D.TraceIndep (P.D.toTrace [a]) y₁ := by
        rw [P.D.traceIndep_iff]
        intro a' ha' d hd
        rw [P.D.mem_traceAlph_toTrace, List.mem_singleton] at ha'
        subst a'
        rw [hy1_eq, P.D.traceAlph_mul, Set.mem_union] at hd
        rcases hd with hdu | hdv
        · exact P.D.traceIndep_iff.mp hind a (by rw [P.D.mem_traceAlph_toTrace]; simp) d
            (by rw [hy_eq, P.D.traceAlph_mul]; exact Or.inl hdu)
        · rw [P.D.mem_traceAlph_toTrace] at hdv
          exact hP.indep_of_mem_write htr_c (P.D.indep_symm hac) hdv
      obtain ⟨r', hrun', htr_end, hind_end⟩ := ih htr' hind_y1 hr'
      exact ⟨r', RunN.step (P.step_iff.mpr ⟨c, v, htr_c', u, hy_eq, hy1_eq⟩) hrun',
        htr_end, hind_end⟩

/-- **Trace-product run decomposition** for any tPDS: every `n`-step run from `(p, x · y)` to
`(q, z)` splits into an `n₁`-step run on `y` to `(r, y')` followed by an `n₂`-step run on `x`
to `(q, x')` (`n₁ + n₂ = n`, `z = x' · y'`) whose every transition is independent of `y'`. -/
theorem trace_product_run_decomp {P : PushdownSystem Q α} (hP : P.IsTPDS) :
    ∀ n p q x y z,
      P.RunN n (p, x * y) (q, z) →
      ∃ r x' y' n₁ n₂, n₁ + n₂ = n ∧ z = x' * y' ∧
        P.RunN n₁ (p, y) (r, y') ∧ P.IndepRunN y' n₂ (r, x) (q, x') := by
  intro n
  induction n with
  | zero =>
    intro p q x y z hr
    cases hr
    exact ⟨p, x, y, 0, 0, rfl, rfl, RunN.zero _, IndepRunN.zero _⟩
  | succ k ih =>
    intro p q x y z hr
    cases hr with
    | @step _ _ c₂ _ hst hr' =>
      rcases c₂ with ⟨p₁, z₁⟩
      obtain ⟨a, w, htr, u, hxy_eq, hz1_eq⟩ := P.step_iff.mp hst
      obtain ⟨r₁, r₂, s₁, s₂, hx_eq, hy_eq, hu_eq, ha_eq, hind⟩ := P.D.levi_lemma hxy_eq
      have hlen_a : P.D.traceLength r₂ + P.D.traceLength s₂ = 1 := by
        have := congrArg P.D.traceLength ha_eq
        simpa [P.D.traceLength_mul] using this.symm
      by_cases hs2 : P.D.traceLength s₂ = 1
      · have hr2_1 : r₂ = 1 := P.D.traceLength_eq_zero_iff.mp (by omega)
        rw [hr2_1, mul_one] at hx_eq
        rw [hr2_1, one_mul] at ha_eq
        have hz1 : z₁ = x * (s₁ * P.D.toTrace w) := by
          rw [hz1_eq, hu_eq, ← hx_eq, mul_assoc]
        obtain ⟨r, x', y', n₁, n₂, hsum, hz, hry, hrx⟩ :=
          ih p₁ q x (s₁ * P.D.toTrace w) z (hz1 ▸ hr')
        have hstep_y : P.Step (p, y) (p₁, s₁ * P.D.toTrace w) :=
          P.step_iff.mpr ⟨a, w, htr, s₁, by rw [hy_eq, ← ha_eq], rfl⟩
        exact ⟨r, x', y', n₁ + 1, n₂, by omega, hz, RunN.step hstep_y hry, hrx⟩
      · have hs2_1 : s₂ = 1 := P.D.traceLength_eq_zero_iff.mp (by omega)
        rw [hs2_1, mul_one] at hy_eq ha_eq
        have hind_ay : P.D.TraceIndep (P.D.toTrace [a]) y := by
          rw [ha_eq, hy_eq]; exact hind
        have hind_wy : P.D.TraceIndep (P.D.toTrace w) y := by
          rw [P.D.traceIndep_iff]
          intro c hc d hd
          rw [P.D.mem_traceAlph_toTrace] at hc
          have ha_d : P.D.indep a d :=
            P.D.traceIndep_iff.mp hind_ay a (by rw [P.D.mem_traceAlph_toTrace]; simp) d hd
          exact P.D.indep_symm (hP.indep_of_mem_write htr ha_d hc)
        have hz1 : z₁ = (r₁ * P.D.toTrace w) * y := by
          rw [hz1_eq, hu_eq, ← hy_eq, mul_assoc, P.D.mul_comm_of_traceIndep hind_wy.symm,
            ← mul_assoc]
        obtain ⟨r, x', y', n₁, n₂, hsum, hz, hry, hrx⟩ :=
          ih p₁ q (r₁ * P.D.toTrace w) y z (hz1 ▸ hr')
        obtain ⟨r', hry', htr', hind_ay'⟩ :=
          commute_step_right_of_indep_trace hP htr hind_ay hry
        have hrx' : P.IndepRunN y' (n₂ + 1) (r', x) (q, x') :=
          IndepRunN.step htr' hind_ay' (by rw [hx_eq, ← ha_eq]) hrx
        exact ⟨r', x', y', n₁, n₂ + 1, by omega, hz, hry', hrx'⟩

/-- Commuting a single transition `(p₂, b, v_b, p₃) ∈ P.transitions` left past an `IndepRunN`
independent of `z * [b]` in a state-independent filtered subsystem `P.filterTrans pred`, yielding
an `IndepRunN` independent of `z * [v_b]`. -/
private theorem indepRunN_commute_step_left {P : PushdownSystem Q α} (hP : P.IsTPDS)
    (pred : α → List α → Bool)
    {n : ℕ} {r p₂ p₃ : Q} {b : α} {v_b : List α} {z x x' : P.D.TraceMonoid}
    (hrun : (P.filterTrans pred).IndepRunN (z * P.D.toTrace [b]) n (r, x) (p₂, x'))
    (htr : (p₂, b, v_b, p₃) ∈ P.transitions) :
    ∃ r', (r, b, v_b, r') ∈ P.transitions ∧
      (P.filterTrans pred).IndepRunN (z * P.D.toTrace v_b) n (r', x) (p₃, x') := by
  induction n generalizing r x with
  | zero =>
    cases hrun
    exact ⟨p₃, htr, IndepRunN.zero _⟩
  | succ k ih =>
    cases hrun with
    | @step _ _ r₁ _ c u x₀ _ _ htr_c hind_czb hx_eq hr' =>
      obtain ⟨r₁', htr_b1, hrun'⟩ := ih hr'
      obtain ⟨htr_cP, hpred_c⟩ := P.mem_filterTrans.mp htr_c
      have hcb : P.D.indep c b :=
        P.D.traceIndep_iff.mp hind_czb c (by rw [P.D.mem_traceAlph_toTrace]; simp) b
          (by rw [P.D.traceAlph_mul]; exact Or.inr (by rw [P.D.mem_traceAlph_toTrace]; simp))
      obtain ⟨r', htr_b', htr_c'⟩ := hP.commute htr_cP htr_b1 hcb
      have hind_czv : P.D.TraceIndep (P.D.toTrace [c]) (z * P.D.toTrace v_b) := by
        rw [P.D.traceIndep_iff]
        intro c' hc' d hd
        rw [P.D.mem_traceAlph_toTrace, List.mem_singleton] at hc'
        subst c'
        rw [P.D.traceAlph_mul, Set.mem_union] at hd
        rcases hd with hdz | hdv
        · exact P.D.traceIndep_iff.mp hind_czb c (by rw [P.D.mem_traceAlph_toTrace]; simp) d
            (by rw [P.D.traceAlph_mul]; exact Or.inl hdz)
        · rw [P.D.mem_traceAlph_toTrace] at hdv
          exact hP.indep_of_mem_write htr_b' (P.D.indep_symm hcb) hdv
      exact ⟨r', htr_b', IndepRunN.step (P.mem_filterTrans.mpr ⟨htr_c', hpred_c⟩)
        hind_czv hx_eq hrun'⟩

/-- In a saturated tPDS, if `(p, a, w, p₁) ∈ Δ` and `(p₁, [w]) ⊢*_{Δ_ε} (r, 1)`, then
`(p, a, [], r) ∈ Δ`. -/
private theorem saturated_erase_word {P : PushdownSystem Q α} (hsat : P.IsSaturated) :
    ∀ (k : ℕ) (w : List α), w.length = k →
      ∀ p a p₁ r,
        (p, a, w, p₁) ∈ P.transitions →
        P.eraseSub.Reach (p₁, P.D.toTrace w) (r, 1) →
        (p, a, [], r) ∈ P.transitions := by
  intro k
  induction k with
  | zero =>
    intro w hw p a p₁ r htr hreach
    have hw_nil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hw_nil
    simp only [P.D.toTrace_nil] at hreach
    obtain ⟨rfl, _⟩ := P.eraseSub.reach_one_left hreach
    exact htr
  | succ k ih =>
    intro w hw p a p₁ r htr hreach
    obtain ⟨m, hr⟩ := P.eraseSub.reach_iff_exists_runN.mp hreach
    generalize hc1 : ((p₁, P.D.toTrace w) : P.eraseSub.Conf) = c₁ at hr
    generalize hc2 : ((r, (1 : P.D.TraceMonoid)) : P.eraseSub.Conf) = c₂ at hr
    cases hr with
    | zero _ =>
      have h12 : P.D.toTrace w = 1 := congrArg Prod.snd (hc1.trans hc2.symm)
      have hlen := congrArg P.D.traceLength h12
      simp only [P.D.traceLength_toTrace, P.D.traceLength_one] at hlen
      omega
    | @step m' _ c_mid _ hst hr' =>
      subst hc1; subst hc2
      rcases c_mid with ⟨p₂, x₀⟩
      obtain ⟨b, wb, htr_b, x₁, hw_eq, hx0_eq⟩ := P.eraseSub.step_iff.mp hst
      obtain ⟨htr_bP, hwb_nil⟩ := P.mem_eraseSub.mp htr_b
      subst hwb_nil
      simp only [P.D.toTrace_nil, mul_one] at hx0_eq
      subst hx0_eq
      obtain ⟨u, v, rfl, hind_bv, hx1_eq⟩ :=
        P.D.exists_split_of_mul_toTrace_singleton hw_eq
      have htr_short : (p, a, u ++ v, p₂) ∈ P.transitions :=
        P.isSaturated_iff.mp hsat p p₁ p₂ a b u v htr htr_bP hind_bv
      have hlen_uv : (u ++ v).length = k := by
        simp only [List.length_append, List.length_cons] at hw ⊢; omega
      exact ih (u ++ v) hlen_uv p a p₂ r htr_short
        (P.eraseSub.reach_iff_exists_runN.mpr ⟨m', hx1_eq ▸ hr'⟩)

/-- **Complete-erasure lemma**: in any saturated tPDS, every run to the empty pushdown `(q, 1)`
can be realized using only erasing transitions `Δ_ε`. -/
theorem complete_erasure {P : PushdownSystem Q α} (hP : P.IsTPDS) (hsat : P.IsSaturated) :
    ∀ n p q s, P.RunN n (p, s) (q, 1) → P.eraseSub.Reach (p, s) (q, 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p q s hr
    cases hr with
    | zero _ => exact P.eraseSub.reach_refl _
    | @step k _ c₂ _ hst hr' =>
      rcases c₂ with ⟨p₁, z⟩
      obtain ⟨a, w, htr, x, rfl, rfl⟩ := P.step_iff.mp hst
      obtain ⟨r, x', y', n₁, n₂, hsum, h1, hrw, hrx⟩ :=
        trace_product_run_decomp hP k p₁ q x (P.D.toTrace w) 1 hr'
      have hlen1 := congrArg P.D.traceLength h1
      simp only [P.D.traceLength_one, P.D.traceLength_mul] at hlen1
      have hx'_1 : x' = 1 := P.D.traceLength_eq_zero_iff.mp (by omega)
      have hy'_1 : y' = 1 := P.D.traceLength_eq_zero_iff.mp (by omega)
      subst hx'_1; subst hy'_1
      have her_w : P.eraseSub.Reach (p₁, P.D.toTrace w) (r, 1) :=
        ih n₁ (by omega) p₁ r (P.D.toTrace w) hrw
      have her_x : P.eraseSub.Reach (r, x) (q, 1) :=
        ih n₂ (by omega) r q x hrx.toRunN
      have htr_er : (p, a, [], r) ∈ P.eraseSub.transitions :=
        P.mem_eraseSub.mpr ⟨saturated_erase_word hsat w.length w rfl p a p₁ r htr her_w, rfl⟩
      have hst_er : P.eraseSub.Step (p, x * P.D.toTrace [a]) (r, x) :=
        P.eraseSub.step_iff.mpr ⟨a, [], htr_er, x, rfl, by simp⟩
      exact P.eraseSub.reach_trans (P.eraseSub.reach_single hst_er) her_x

/-- Corollary of `complete_erasure`: in a saturated tPDS, `(p, [a]) ⊢* (q, 1)` implies
`(p, a, [], q) ∈ Δ`. -/
theorem saturated_erase_letter {P : PushdownSystem Q α} (hP : P.IsTPDS) (hsat : P.IsSaturated)
    {p q : Q} {a : α} (h : P.Reach (p, P.D.toTrace [a]) (q, 1)) :
    (p, a, [], q) ∈ P.transitions := by
  obtain ⟨n, hr⟩ := P.reach_iff_exists_runN.mp h
  have her := complete_erasure hP hsat n p q (P.D.toTrace [a]) hr
  obtain ⟨m, hrm⟩ := P.eraseSub.reach_iff_exists_runN.mp her
  generalize hc1 : ((p, P.D.toTrace [a]) : P.eraseSub.Conf) = c₁ at hrm
  generalize hc2 : ((q, (1 : P.D.TraceMonoid)) : P.eraseSub.Conf) = c₂ at hrm
  cases hrm with
  | zero _ =>
    have h12 : P.D.toTrace [a] = 1 := congrArg Prod.snd (hc1.trans hc2.symm)
    have := congrArg P.D.traceLength h12
    simp at this
  | @step m' _ c_mid _ hst hrm' =>
    subst hc1; subst hc2
    rcases c_mid with ⟨r, x'⟩
    obtain ⟨b, wb, htr_b, x₀, ha_eq, hx'_eq⟩ := P.eraseSub.step_iff.mp hst
    obtain ⟨htr_bP, hwb_nil⟩ := P.mem_eraseSub.mp htr_b
    subst hwb_nil
    simp only [P.D.toTrace_nil, mul_one] at hx'_eq
    subst x'
    have hlen := congrArg P.D.traceLength ha_eq
    simp only [P.D.traceLength_toTrace, List.length_singleton, P.D.traceLength_mul] at hlen
    have hx0_1 : x₀ = 1 := P.D.traceLength_eq_zero_iff.mp (by omega)
    subst hx0_1
    rw [one_mul] at ha_eq
    have hab : a = b := by
      have ha_mem : a ∈ P.D.traceAlph (P.D.toTrace [b]) := by
        rw [← ha_eq, P.D.mem_traceAlph_toTrace]; simp
      simpa [P.D.mem_traceAlph_toTrace] using ha_mem
    subst hab
    obtain ⟨rfl, _⟩ := P.eraseSub.reach_one_left (P.eraseSub.reach_iff_exists_runN.mpr ⟨m', hrm'⟩)
    exact htr_bP

/-- **Maximal-twin-class saturation pullback**: if `T = twins(b₀)` is maximal among non-erasing
read letters of a saturated tPDS `P`, `(p₀, a, w, p₁) ∈ Δ_T`, and
`(p₁, [w]) ⊢^m_{Δ \ Δ_T} (r, w'' · [b])` with `b ∈ T`, then there is a single shortcut transition
`(p₀, a, w₁ ++ [b], p₁') ∈ Δ_T` followed by a `b`-independent `Δ \ Δ_T` run
`(p₁', [w₁]) ⊢^{m'}_{Δ \ Δ_T} (r, w'')`. -/
private theorem saturated_pull_maximal [Fintype α] [DecidableRel P.D.rel]
    (hP : P.IsTPDS) (hsat : P.IsSaturated) {b₀ : α}
    (hmax : ∀ p c w q, (p, c, w, q) ∈ P.transitions → w ≠ [] →
      P.D.depOf b₀ ⊆ P.D.depOf c → c ∈ P.D.twins b₀) :
    ∀ m p₀ a w p₁ r w'' b,
      (p₀, a, w, p₁) ∈ (P.onlyTwinClass b₀).transitions →
      b ∈ P.D.twins b₀ →
      (P.withoutTwinClass b₀).RunN m (p₁, P.D.toTrace w) (r, w'' * P.D.toTrace [b]) →
      ∃ p₁' w₁ m', m' ≤ m ∧
        (p₀, a, w₁ ++ [b], p₁') ∈ (P.onlyTwinClass b₀).transitions ∧
        (P.withoutTwinClass b₀).IndepRunN (P.D.toTrace [b]) m' (p₁', P.D.toTrace w₁) (r, w'') := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p₀ a w p₁ r w'' b htr_T hb_tw hrun
    obtain ⟨htr_P, ha_tw, _⟩ := P.mem_onlyTwinClass.mp htr_T
    generalize hc1 : ((p₁, P.D.toTrace w) : (P.withoutTwinClass b₀).Conf) = c₁ at hrun
    generalize hc2 : ((r, w'' * P.D.toTrace [b]) : (P.withoutTwinClass b₀).Conf) = c₂ at hrun
    cases hrun with
    | zero _ =>
      have hp1r : p₁ = r := congrArg Prod.fst (hc1.trans hc2.symm)
      have hw_eq0 : P.D.toTrace w = w'' * P.D.toTrace [b] :=
        congrArg Prod.snd (hc1.trans hc2.symm)
      subst hp1r
      obtain ⟨u, v, rfl, hind_bv, hw''_eq⟩ := P.D.exists_split_of_mul_toTrace_singleton hw_eq0
      have hv_nil : v = [] := by
        cases hv : v with
        | nil => rfl
        | cons e es =>
          have he_mem : e ∈ u ++ b :: v := by rw [hv]; simp
          have hrel_ae : P.D.rel a e := hP.rel_of_mem_write htr_P he_mem
          have hrel_be : P.D.rel b e := by
            have : e ∈ P.D.depOf a := P.D.mem_depOf.mpr hrel_ae
            rw [P.D.mem_twins.mp ha_tw, ← P.D.mem_twins.mp hb_tw] at this
            exact P.D.mem_depOf.mp this
          exact False.elim ((hind_bv e (by rw [hv]; simp)).not_rel hrel_be)
      subst hv_nil
      simp only [List.append_nil] at hw''_eq
      exact ⟨p₁, u, 0, le_refl 0, htr_T, hw''_eq ▸ IndepRunN.zero _⟩
    | @step k _ c_mid _ hst hr' =>
      subst hc1; subst hc2
      rcases c_mid with ⟨q₁, z₁⟩
      obtain ⟨d, v, htr_d, w₀, hw_eq, rfl⟩ := (P.withoutTwinClass b₀).step_iff.mp hst
      obtain ⟨htr_dP, hnot_T⟩ := P.mem_withoutTwinClass.mp htr_d
      obtain ⟨u₁, u₂, rfl, hind_du₂, hw₀_eq⟩ :=
        P.D.exists_split_of_mul_toTrace_singleton hw_eq
      by_cases hv_nil : v = []
      · subst hv_nil
        simp only [P.D.toTrace_nil, mul_one] at hr'
        have htr_short : (p₀, a, u₁ ++ u₂, q₁) ∈ P.transitions :=
          P.isSaturated_iff.mp hsat p₀ p₁ q₁ a d u₁ u₂ htr_P htr_dP hind_du₂
        have huv_ne : u₁ ++ u₂ ≠ [] := by
          intro hnil
          rw [hnil, P.D.toTrace_nil] at hw₀_eq
          have hreach1 : (P.withoutTwinClass b₀).Reach (q₁, 1) (r, w'' * P.D.toTrace [b]) :=
            (P.withoutTwinClass b₀).reach_iff_exists_runN.mpr ⟨k, hw₀_eq ▸ hr'⟩
          obtain ⟨_, h1⟩ := (P.withoutTwinClass b₀).reach_one_left hreach1
          have hlen := congrArg P.D.traceLength h1
          simp [P.D.traceLength_mul] at hlen
        obtain ⟨p₁', w₁, m', hm', htr', hind'⟩ := ih k (Nat.lt_succ_self k) p₀ a (u₁ ++ u₂) q₁ r w''
          b (P.mem_onlyTwinClass.mpr ⟨htr_short, ha_tw, huv_ne⟩) hb_tw (hw₀_eq ▸ hr')
        exact ⟨p₁', w₁, m', Nat.le_succ_of_le hm', htr', hind'⟩
      · have hP_rest : (P.withoutTwinClass b₀).IsTPDS := hP.filterTrans _
        obtain ⟨s', w₀', v', k₁, k₂, hsum, hprod, hrv, hrw₀⟩ :=
          trace_product_run_decomp hP_rest k q₁ r (P.D.toTrace (u₁ ++ u₂)) (P.D.toTrace v)
            (w'' * P.D.toTrace [b]) (hw₀_eq ▸ hr')
        by_cases hv'_1 : v' = 1
        · subst hv'_1
          rw [mul_one] at hprod
          have hreach_d1 : P.Reach (p₁, P.D.toTrace [d]) (s', 1) :=
            P.reach_trans
              (P.reach_single (P.step_iff.mpr ⟨d, v, htr_dP, 1, by simp, by simp⟩))
              (P.reach_of_filterTrans ((P.withoutTwinClass b₀).reach_iff_exists_runN.mpr ⟨k₁, hrv⟩))
          have htr_der : (p₁, d, [], s') ∈ P.transitions :=
            saturated_erase_letter hP hsat hreach_d1
          have htr_short : (p₀, a, u₁ ++ u₂, s') ∈ P.transitions :=
            P.isSaturated_iff.mp hsat p₀ p₁ s' a d u₁ u₂ htr_P htr_der hind_du₂
          have huv_ne : u₁ ++ u₂ ≠ [] := by
            intro hnil
            have hreach1 : (P.withoutTwinClass b₀).Reach (s', 1) (r, w'' * P.D.toTrace [b]) :=
              (P.withoutTwinClass b₀).reach_iff_exists_runN.mpr
                ⟨k₂, hprod ▸ (by simpa [hnil] using hrw₀.toRunN)⟩
            obtain ⟨_, h1⟩ := (P.withoutTwinClass b₀).reach_one_left hreach1
            have hlen := congrArg P.D.traceLength h1
            simp [P.D.traceLength_mul] at hlen
          obtain ⟨p₁', w₁, m', hm', htr', hind'⟩ :=
            ih k₂ (by omega) p₀ a (u₁ ++ u₂) s' r w'' b
              (P.mem_onlyTwinClass.mpr ⟨htr_short, ha_tw, huv_ne⟩) hb_tw (hprod ▸ hrw₀.toRunN)
          exact ⟨p₁', w₁, m', by omega, htr', hind'⟩
        · exfalso
          have hd_not_tw : d ∉ P.D.twins b₀ := fun h => hnot_T ⟨h, hv_nil⟩
          obtain ⟨w_v', hw_v'⟩ := P.D.exists_toTrace v'
          have hne_wv' : w_v' ≠ [] := by
            intro hnil; rw [hnil, P.D.toTrace_nil] at hw_v'; exact hv'_1 hw_v'.symm
          cases hcases : w_v' with
          | nil => exact hne_wv' hcases
          | cons e es =>
            have he_v' : e ∈ P.D.traceAlph v' := by
              rw [← hw_v', hcases, P.D.mem_traceAlph_toTrace]; simp
            have hdep_v'_sub_d : P.D.depSet (P.D.traceAlph v') ⊆ P.D.depOf d := by
              have h1 := hP_rest.depSet_traceAlph_reach
                ((P.withoutTwinClass b₀).reach_iff_exists_runN.mpr ⟨k₁, hrv⟩)
              intro c hc
              have hc' := h1 hc
              obtain ⟨x, hx, hxc⟩ := P.D.mem_depSet.mp hc'
              rw [P.D.mem_traceAlph_toTrace] at hx
              exact hP.depOf_subset_of_mem htr_dP hx (P.D.mem_depOf.mpr hxc)
            have hb_not_v' : b ∉ P.D.traceAlph v' := by
              intro hb_in
              have hsub : P.D.depOf b₀ ⊆ P.D.depOf d := by
                intro c hc
                rw [← P.D.mem_twins.mp hb_tw] at hc
                exact hdep_v'_sub_d (P.D.mem_depSet.mpr ⟨b, hb_in, P.D.mem_depOf.mp hc⟩)
              exact hd_not_tw (hmax p₁ d v q₁ htr_dP hv_nil hsub)
            have hrel_be : P.D.rel b e := by
              have he_d : e ∈ P.D.depOf d :=
                hdep_v'_sub_d (P.D.mem_depSet.mpr ⟨e, he_v', P.D.refl e⟩)
              have he_a : e ∈ P.D.depOf a :=
                hP.depOf_subset_of_mem htr_P (by simp) he_d
              rw [P.D.mem_twins.mp ha_tw, ← P.D.mem_twins.mp hb_tw] at he_a
              exact P.D.mem_depOf.mp he_a
            obtain ⟨r₁, r₂, s₁, s₂, _, hb_sp, _, hv'_sp, hind_rs⟩ := P.D.levi_lemma hprod
            have hlen_b : P.D.traceLength s₁ + P.D.traceLength s₂ = 1 := by
              have := congrArg P.D.traceLength hb_sp
              simpa [P.D.traceLength_mul] using this.symm
            by_cases hs2_0 : P.D.traceLength s₂ = 0
            · have hs2_1 : s₂ = 1 := P.D.traceLength_eq_zero_iff.mp hs2_0
              rw [hs2_1, mul_one] at hb_sp hv'_sp
              have hind_eb : P.D.indep e b :=
                P.D.traceIndep_iff.mp hind_rs e (by rw [← hv'_sp]; exact he_v')
                  b (by rw [← hb_sp, P.D.mem_traceAlph_toTrace]; simp)
              exact hind_eb.not_rel (P.D.symm hrel_be)
            · have hs1_1 : s₁ = 1 := P.D.traceLength_eq_zero_iff.mp (by omega)
              rw [hs1_1, one_mul] at hb_sp
              have hb_in : b ∈ P.D.traceAlph v' := by
                rw [hv'_sp, ← hb_sp, P.D.traceAlph_mul]
                exact Or.inr (by rw [P.D.mem_traceAlph_toTrace]; simp)
              exact hb_not_v' hb_in

/-- The 3-factor relation `Reach_{Δ \ Δ_T} ∘ Reach_{Δ_T} ∘ Reach_{Δ \ Δ_T}`. -/
def Reach3 [Fintype α] [DecidableRel P.D.rel] (b₀ : α) (c₁ c₂ : P.Conf) : Prop :=
  ∃ r₁ s₁ r₂ s₂,
    (P.withoutTwinClass b₀).Reach c₁ (r₁, s₁) ∧
    (P.onlyTwinClass b₀).Reach (r₁, s₁) (r₂, s₂) ∧
    (P.withoutTwinClass b₀).Reach (r₂, s₂) c₂

/-- Two-step merge lemma for a maximal twin class `T = twins(b₀)`: a `Δ_T` step, a `Δ \ Δ_T` run,
and a second `Δ_T` step either collapses the first `Δ_T` step into `Δ \ Δ_T` or merges both `Δ_T`
steps ahead of a `Δ \ Δ_T` run. -/
private theorem merge_twin_steps [Fintype α] [DecidableRel P.D.rel]
    (hP : P.IsTPDS) (hsat : P.IsSaturated) {b₀ : α}
    (hmax : ∀ p c w q, (p, c, w, q) ∈ P.transitions → w ≠ [] →
      P.D.depOf b₀ ⊆ P.D.depOf c → c ∈ P.D.twins b₀)
    {p₀ p₁ p₂ p₃ : Q} {s₀ s₁ s₂ s₃ : P.D.TraceMonoid}
    (h1 : (P.onlyTwinClass b₀).Step (p₀, s₀) (p₁, s₁))
    (hmid : (P.withoutTwinClass b₀).Reach (p₁, s₁) (p₂, s₂))
    (h2 : (P.onlyTwinClass b₀).Step (p₂, s₂) (p₃, s₃)) :
    ((P.withoutTwinClass b₀).Reach (p₀, s₀) (p₂, s₂) ∧
      (P.onlyTwinClass b₀).Step (p₂, s₂) (p₃, s₃)) ∨
    (∃ q₁ z₁ q₂ z₂,
      (P.onlyTwinClass b₀).Step (p₀, s₀) (q₁, z₁) ∧
      (P.onlyTwinClass b₀).Step (q₁, z₁) (q₂, z₂) ∧
      (P.withoutTwinClass b₀).Reach (q₂, z₂) (p₃, s₃)) := by
  obtain ⟨a, w, htr1_T, x, rfl, rfl⟩ := (P.onlyTwinClass b₀).step_iff.mp h1
  obtain ⟨htr1_P, ha_tw, _⟩ := P.mem_onlyTwinClass.mp htr1_T
  obtain ⟨m, hm⟩ := (P.withoutTwinClass b₀).reach_iff_exists_runN.mp hmid
  have hP_rest : (P.withoutTwinClass b₀).IsTPDS := hP.filterTrans _
  obtain ⟨r, x', w', m₁, m₂, _, hs2_eq, hrw, hrx⟩ :=
    trace_product_run_decomp hP_rest m p₁ p₂ x (P.D.toTrace w) s₂ hm
  by_cases hw'_1 : w' = 1
  · left
    subst hw'_1
    rw [mul_one] at hs2_eq
    have hreach_a1 : P.Reach (p₀, P.D.toTrace [a]) (r, 1) :=
      P.reach_trans (P.reach_single (P.step_iff.mpr ⟨a, w, htr1_P, 1, by simp, by simp⟩))
        (P.reach_of_filterTrans ((P.withoutTwinClass b₀).reach_iff_exists_runN.mpr ⟨m₁, hrw⟩))
    have htr_er : (p₀, a, [], r) ∈ (P.withoutTwinClass b₀).transitions :=
      P.mem_withoutTwinClass.mpr ⟨saturated_erase_letter hP hsat hreach_a1, fun h => h.2 rfl⟩
    have hst_er : (P.withoutTwinClass b₀).Step (p₀, x * P.D.toTrace [a]) (r, x) :=
      (P.withoutTwinClass b₀).step_iff.mpr ⟨a, [], htr_er, x, rfl, by simp⟩
    have hrest_x : (P.withoutTwinClass b₀).Reach (r, x) (p₂, s₂) :=
      hs2_eq ▸ (P.withoutTwinClass b₀).reach_iff_exists_runN.mpr ⟨m₂, hrx.toRunN⟩
    exact ⟨(P.withoutTwinClass b₀).reach_trans
      ((P.withoutTwinClass b₀).reach_single hst_er) hrest_x, h2⟩
  · right
    obtain ⟨b, v_b, htr2_T, y, hs2_y, rfl⟩ := (P.onlyTwinClass b₀).step_iff.mp h2
    obtain ⟨htr2_P, hb_tw, hvb_ne⟩ := P.mem_onlyTwinClass.mp htr2_T
    have hxy_eq : x' * w' = y * P.D.toTrace [b] := hs2_eq.symm.trans hs2_y
    obtain ⟨r₁, r₂, s₁, s₂', hx'_sp, hw'_sp, hy_sp, hb_sp, hind_rs⟩ := P.D.levi_lemma hxy_eq
    have hlen_b : P.D.traceLength r₂ + P.D.traceLength s₂' = 1 := by
      have := congrArg P.D.traceLength hb_sp
      simpa [P.D.traceLength_mul] using this.symm
    have hs₂'_eq : s₂' = P.D.toTrace [b] := by
      by_cases h0 : P.D.traceLength s₂' = 0
      · have hs2_1 : s₂' = 1 := P.D.traceLength_eq_zero_iff.mp h0
        rw [hs2_1, mul_one] at hb_sp hw'_sp
        obtain ⟨u_w', hu_w'⟩ := P.D.exists_toTrace w'
        have hne_uw' : u_w' ≠ [] := by
          intro hnil; rw [hnil, P.D.toTrace_nil] at hu_w'; exact hw'_1 hu_w'.symm
        cases hcases : u_w' with
        | nil => exact False.elim (hne_uw' hcases)
        | cons e es =>
          have he_w' : e ∈ P.D.traceAlph w' := by
            rw [← hu_w', hcases, P.D.mem_traceAlph_toTrace]; simp
          have hrel_be : P.D.rel b e := by
            have h1 := hP_rest.depSet_traceAlph_reach
              ((P.withoutTwinClass b₀).reach_iff_exists_runN.mpr ⟨m₁, hrw⟩)
            have he_dw : e ∈ P.D.depSet (P.D.traceAlph (P.D.toTrace w)) :=
              h1 (P.D.mem_depSet.mpr ⟨e, he_w', P.D.refl e⟩)
            obtain ⟨c, hc, hce⟩ := P.D.mem_depSet.mp he_dw
            rw [P.D.mem_traceAlph_toTrace] at hc
            have he_a : e ∈ P.D.depOf a :=
              hP.depOf_subset_of_mem htr1_P hc (P.D.mem_depOf.mpr hce)
            rw [P.D.mem_twins.mp ha_tw, ← P.D.mem_twins.mp hb_tw] at he_a
            exact P.D.mem_depOf.mp he_a
          have hind_be : P.D.indep b e :=
            P.D.traceIndep_iff.mp hind_rs b (by rw [← hb_sp, P.D.mem_traceAlph_toTrace]; simp)
              e (by rw [← hw'_sp]; exact he_w')
          exact False.elim (hind_be.not_rel hrel_be)
      · have hr2_1 : r₂ = 1 := P.D.traceLength_eq_zero_iff.mp (by omega)
        rw [hr2_1, one_mul] at hb_sp
        exact hb_sp.symm
    have hr2_1 : r₂ = 1 := P.D.traceLength_eq_zero_iff.mp (by
      rw [hs₂'_eq, P.D.traceLength_toTrace] at hlen_b; simp at hlen_b; omega)
    rw [hr2_1, mul_one] at hx'_sp
    rw [hs₂'_eq] at hw'_sp
    have hy_eq : y = x' * s₁ := by rw [hy_sp, hx'_sp]
    -- Step 1: commute `(p₂, b, v_b, p₃)` left past `hrx` (independent of `w' = s₁ * [b]`).
    obtain ⟨r', htr_b_r', hrx_s₁vb⟩ :=
      indepRunN_commute_step_left hP _ (hw'_sp ▸ hrx) htr2_P
    -- Step 2: pull `(p₀, a, w, p₁)` through `(p₁, [w]) ⊢^{m₁} (r, s₁ * [b])`.
    obtain ⟨p₁', w₁, m₁', _, htr_pull, hrw₁_b⟩ :=
      P.saturated_pull_maximal hP hsat hmax m₁ p₀ a w p₁ r s₁ b htr1_T hb_tw (hw'_sp ▸ hrw)
    -- Step 3: commute `(r, b, v_b, r')` left past `hrw₁_b` (taking `z = 1`).
    obtain ⟨p₂', htr_b_p₂', hrw₁_vb⟩ :=
      indepRunN_commute_step_left hP _ (z := 1) (by simpa using hrw₁_b) htr_b_r'
    -- Assemble two consecutive `Δ_T` steps followed by `Δ \ Δ_T` reachability.
    have hstep1 : (P.onlyTwinClass b₀).Step (p₀, x * P.D.toTrace [a])
        (p₁', (x * P.D.toTrace w₁) * P.D.toTrace [b]) :=
      (P.onlyTwinClass b₀).step_iff.mpr
        ⟨a, w₁ ++ [b], htr_pull, x, rfl, by rw [P.D.toTrace_append, mul_assoc]⟩
    have hstep2 : (P.onlyTwinClass b₀).Step (p₁', (x * P.D.toTrace w₁) * P.D.toTrace [b])
        (p₂', (x * P.D.toTrace w₁) * P.D.toTrace v_b) :=
      (P.onlyTwinClass b₀).step_iff.mpr
        ⟨b, v_b, P.mem_onlyTwinClass.mpr ⟨htr_b_p₂', hb_tw, hvb_ne⟩, x * P.D.toTrace w₁, rfl, rfl⟩
    have hrw₁_vb' : (P.withoutTwinClass b₀).IndepRunN (P.D.toTrace v_b) m₁'
        (p₂', P.D.toTrace w₁) (r', s₁) := by
      simpa using hrw₁_vb
    have hrest1 : (P.withoutTwinClass b₀).Reach
        (p₂', (x * P.D.toTrace w₁) * P.D.toTrace v_b)
        (r', x * (s₁ * P.D.toTrace v_b)) := by
      have hr1 := (P.withoutTwinClass b₀).reach_mul_left x
        ((P.withoutTwinClass b₀).reach_iff_exists_runN.mpr ⟨m₁', hrw₁_vb'.mul_right hP_rest⟩)
      simpa [mul_assoc] using hr1
    have hrest2 : (P.withoutTwinClass b₀).Reach
        (r', x * (s₁ * P.D.toTrace v_b))
        (p₃, y * P.D.toTrace v_b) := by
      have hr2 := (P.withoutTwinClass b₀).reach_iff_exists_runN.mpr
        ⟨m₂, hrx_s₁vb.mul_right hP_rest⟩
      simpa [hy_eq, mul_assoc] using hr2
    exact ⟨p₁', _, p₂', _, hstep1, hstep2,
      (P.withoutTwinClass b₀).reach_trans hrest1 hrest2⟩

/-- Pulling one trailing `Δ_T` step into a `Reach3` prefix by induction on the length `k` of the
`Δ_T` middle run. -/
private theorem reach3_append_twin_step [Fintype α] [DecidableRel P.D.rel]
    (hP : P.IsTPDS) (hsat : P.IsSaturated) {b₀ : α}
    (hmax : ∀ p c w q, (p, c, w, q) ∈ P.transitions → w ≠ [] →
      P.D.depOf b₀ ⊆ P.D.depOf c → c ∈ P.D.twins b₀) :
    ∀ k c₁ c₂ c₃ c₄,
      (P.onlyTwinClass b₀).RunN k c₁ c₂ →
      (P.withoutTwinClass b₀).Reach c₂ c₃ →
      (P.onlyTwinClass b₀).Step c₃ c₄ →
      P.Reach3 b₀ c₁ c₄ := by
  intro k
  induction k with
  | zero =>
    intro c₁ c₂ c₃ c₄ hT hrest hstep
    cases hT
    exact ⟨c₃.1, c₃.2, c₄.1, c₄.2, hrest, (P.onlyTwinClass b₀).reach_single hstep,
      (P.withoutTwinClass b₀).reach_refl _⟩
  | succ k ih =>
    intro c₁ c₂ c₃ c₄ hT hrest hstep
    have hsplit : ∀ {n a b}, (P.onlyTwinClass b₀).RunN (n + 1) a b →
        ∃ m, (P.onlyTwinClass b₀).RunN n a m ∧ (P.onlyTwinClass b₀).Step m b := by
      intro n
      induction n with
      | zero =>
        intro a b hr
        cases hr with
        | step hs hr0 => cases hr0; exact ⟨a, RunN.zero a, hs⟩
      | succ n' ihn =>
        intro a b hr
        cases hr with
        | step hs hr' =>
          obtain ⟨m, hm1, hm2⟩ := ihn hr'
          exact ⟨m, RunN.step hs hm1, hm2⟩
    obtain ⟨cm, hT_pre, hT_last⟩ := hsplit hT
    rcases cm with ⟨u, z⟩
    rcases c₂ with ⟨p₁, s₁⟩
    rcases c₃ with ⟨p₂, s₂⟩
    rcases c₄ with ⟨p₃, s₃⟩
    rcases P.merge_twin_steps hP hsat hmax hT_last hrest hstep with
      ⟨hrest', hstep'⟩ | ⟨q₁, z₁, q₂, z₂, hs1, hs2, hrest'⟩
    · exact ih c₁ (u, z) (p₂, s₂) (p₃, s₃) hT_pre hrest' hstep'
    · have hT_all : (P.onlyTwinClass b₀).Reach c₁ (q₂, z₂) :=
        (P.onlyTwinClass b₀).reach_trans
          ((P.onlyTwinClass b₀).reach_iff_exists_runN.mpr ⟨k, hT_pre⟩)
          ((P.onlyTwinClass b₀).reach_trans ((P.onlyTwinClass b₀).reach_single hs1)
            ((P.onlyTwinClass b₀).reach_single hs2))
      exact ⟨c₁.1, c₁.2, q₂, z₂, (P.withoutTwinClass b₀).reach_refl _, hT_all, hrest'⟩

/-- **Maximal-twin-class 3-factor decomposition** (`[KoeK26, Theorem 5.12]`): for any saturated
tPDS `P` and maximal non-erasing twin class `T = twins(b₀)`,
`P.Reach c₁ c₂ ↔ P.Reach3 b₀ c₁ c₂`. -/
theorem reach_iff_reach3_of_maximal [Fintype α] [DecidableRel P.D.rel]
    (hP : P.IsTPDS) (hsat : P.IsSaturated) {b₀ : α}
    (hmax : ∀ p c w q, (p, c, w, q) ∈ P.transitions → w ≠ [] →
      P.D.depOf b₀ ⊆ P.D.depOf c → c ∈ P.D.twins b₀)
    {c₁ c₂ : P.Conf} :
    P.Reach c₁ c₂ ↔ P.Reach3 b₀ c₁ c₂ := by
  constructor
  · intro hreach
    refine P.reach_ind (c₁ := c₁) (motive := fun c => P.Reach3 b₀ c₁ c)
      ⟨c₁.1, c₁.2, c₁.1, c₁.2, (P.withoutTwinClass b₀).reach_refl _,
        (P.onlyTwinClass b₀).reach_refl _, (P.withoutTwinClass b₀).reach_refl _⟩
      ?_ hreach
    intro a b _ hstep ih
    obtain ⟨r₁, s₁, r₂, s₂, h1, hT, h2⟩ := ih
    rcases P.step_or_of_twinClass b₀ hstep with hstep_T | hstep_rest
    · obtain ⟨k, hk⟩ := (P.onlyTwinClass b₀).reach_iff_exists_runN.mp hT
      obtain ⟨u₁, z₁, u₂, z₂, ha, hb, hc⟩ :=
        P.reach3_append_twin_step hP hsat hmax k (r₁, s₁) (r₂, s₂) a b hk h2 hstep_T
      exact ⟨u₁, z₁, u₂, z₂, (P.withoutTwinClass b₀).reach_trans h1 ha, hb, hc⟩
    · exact ⟨r₁, s₁, r₂, s₂, h1, hT,
        (P.withoutTwinClass b₀).reach_trans h2 ((P.withoutTwinClass b₀).reach_single hstep_rest)⟩
  · rintro ⟨r₁, s₁, r₂, s₂, h1, hT, h2⟩
    exact P.reach_trans (P.reach_of_filterTrans h1)
      (P.reach_trans (P.reach_of_filterTrans hT) (P.reach_of_filterTrans h2))

/-- Relational form of the maximal-twin-class decomposition (`[KoeK26, Theorem 5.12]`):
`reach_{p,q}^𝒫 = ⋃_{r,s ∈ Q} reach_{p,r}^{Δ\Δ_T} ∘ reach_{r,s}^{Δ_T} ∘ reach_{s,q}^{Δ\Δ_T}`. -/
theorem reachRel_eq_decomp_of_maximal [Fintype α] [DecidableRel P.D.rel]
    (hP : P.IsTPDS) (hsat : P.IsSaturated) {b₀ : α}
    (hmax : ∀ p c w q, (p, c, w, q) ∈ P.transitions → w ≠ [] →
      P.D.depOf b₀ ⊆ P.D.depOf c → c ∈ P.D.twins b₀) (p q : Q) :
    P.reachRel p q =
      ⋃ r : Q, ⋃ s : Q,
        P.D.relComp ((P.withoutTwinClass b₀).reachRel p r)
          (P.D.relComp ((P.onlyTwinClass b₀).reachRel r s)
            ((P.withoutTwinClass b₀).reachRel s q)) := by
  ext ⟨x, y⟩
  simp only [mem_reachRel, Set.mem_iUnion, DependenceAlphabet.mem_relComp,
    P.reach_iff_reach3_of_maximal hP hsat hmax, Reach3]
  constructor
  · rintro ⟨r₁, s₁, r₂, s₂, h1, hT, h2⟩
    exact ⟨r₁, r₂, s₁, h1, s₂, hT, h2⟩
  · rintro ⟨r₁, r₂, s₁, h1, s₂, hT, h2⟩
    exact ⟨r₁, s₁, r₂, s₂, h1, hT, h2⟩

end PushdownSystem

end Papers.arxiv_2507_15733
