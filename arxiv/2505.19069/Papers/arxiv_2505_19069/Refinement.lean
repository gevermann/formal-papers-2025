module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Stock, Michael Leuschel, Atif
   Mashkoor, "Failure divergence refinement for Event-B", arXiv:2505.19069,
   https://arxiv.org/abs/2505.19069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2505_19069.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Push

/-!
# Failure Divergence Refinement for Event-B: Main Results

This module proves the main theoretical results of:

* Sebastian Stock, Michael Leuschel, and Atif Mashkoor,
  *Failure divergence refinement for Event-B*, `arXiv:2505.19069`, Sections 3–4 and Appendix A.

## Main results

- `exists_stable_of_divergence_empty`: In a finite-state divergence-free machine, every state can
  reach a stable state via a finite sequence of `skip`-refining events.
- `convergence_induces_stable_states`: **Proposition 1**
  (`def:prop:convergence_induces_stable_states`, `main.tex:479-490`): divergence freeness in a
  finite state space guarantees that any nonempty fiber `Π = { π ∈ traces(C) | τ_{C,A}(π) = σ }`
  contains a trace ending in a stable state.
- `FailureDivergenceRefines.traceRefines`: Failure divergence refinement on a finite concrete state
  space implies trace refinement `A ⊑_t C`.
- `traces_subset_of_failureDivergenceRefines` and `infTraces_subset_of_failureDivergenceRefines`:
  Forward finite and infinite trace inclusions under failure divergence refinement and event
  determinism of `A`.
- `failureDivergenceRefines_preserves_traces` and
  `failureDivergenceRefines_implies_trace_equivalence`: **Proposition 2** (`def:prop:mainProp`,
  `main.tex:651-657`): failure divergence refinement with an event-deterministic abstract machine
  implies finite and infinite trace inclusion and full trace equivalence
  `traces(A) = τ_{C,A}(traces(C))` and `traces(A)_Δ = τ_{C,A}(traces(C)_Δ)`.
- `coupledFDCheck_sound`, `coupledFDCheck_complete`, and
  `coupledFDCheck_iff_failureDivergenceRefines`: Soundness and completeness of the coupled
  state-space exploration criterion underlying Algorithm 1 (`alg:algB`, `main.tex:697-754`).
- `isDivergentBool`, `alg1PairOK`, `alg1DFS`, `alg1DFS_eq_none_iff_coupledFDCheck`,
  `alg1DFS_sound`, and `alg1DFS_counterexample_spec`: Computable, counterexample-producing DFS
  formalization of Algorithm 1 (`alg:algB`, `main.tex:697-754`), proved equivalent to
  `CoupledFDCheck` and sound for producing finite counterexample trace pairs `(t_c, t_a)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_19069

open Cslib

universe u v w z

variable {S_A : Type u} {E_A : Type v} {S_C : Type w} {E_C : Type z}

/-! ## Proposition 1: Divergence Freeness Guarantees Stable States -/

/-- Auxiliary lemma: given an infinite chain of transitions in `newEvents`, any two indices `i < j`
induce a nonempty multistep transition of `newEvents` between the `i`-th and `j`-th states. -/
private theorem mTr_of_chain {S : Type u} {E : Type v} (M : Machine S E) (newEvents : Set E)
    (st : ℕ → S) (ev : ℕ → E)
    (hev : ∀ k, ev k ∈ newEvents)
    (htr : ∀ k, M.Tr (st k) (ev k) (st (k + 1))) :
    ∀ i d, 0 < d →
      ∃ σ : List E, σ ≠ [] ∧ (∀ e ∈ σ, e ∈ newEvents) ∧ M.MTr (st i) σ (st (i + d)) := by
  intro i d hd
  induction d with
  | zero => exact absurd hd (Nat.lt_irrefl 0)
  | succ d ih =>
    cases d with
    | zero =>
      refine ⟨[ev i], List.cons_ne_nil _ _, ?_, LTS.MTr.single _ (htr i)⟩
      intro e he
      simp only [List.mem_singleton] at he
      exact he ▸ hev i
    | succ d' =>
      obtain ⟨σ, _, hmem, hmtr⟩ := ih (Nat.succ_pos d')
      refine ⟨σ ++ [ev (i + (d' + 1))], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        ?_, hmtr.stepR _ (htr (i + (d' + 1)))⟩
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hmem e h1
      · simp only [List.mem_singleton] at h2
        exact h2 ▸ hev (i + (d' + 1))

/-- In a finite-state machine with no divergent states (`divergence = ∅`), every state `s` can
reach a stable state via a finite sequence of `skip`-refining events in `newEvents`. -/
theorem exists_stable_of_divergence_empty [Finite S_C]
    (C : Machine S_C E_C) (newEvents : Set E_C)
    (hdiv : C.divergence newEvents = ∅) (s : S_C) :
    ∃ ρ : List E_C, (∀ e ∈ ρ, e ∈ newEvents) ∧
      ∃ s', C.MTr s ρ s' ∧ s' ∈ C.stable newEvents := by
  classical
  by_contra hno
  -- Every state reachable from `s` via `newEvents` is unstable, so it admits a `newEvents` step.
  have hstep : ∀ t : { t : S_C // ∃ ρ : List E_C, (∀ e ∈ ρ, e ∈ newEvents) ∧ C.MTr s ρ t },
      ∃ e ∈ newEvents, ∃ t', C.Tr t.1 e t' := by
    intro ⟨t, ρ, hρ, hmtr⟩
    have hunst : t ∉ C.stable newEvents := fun hstab ↦ hno ⟨ρ, hρ, t, hmtr, hstab⟩
    rw [Machine.mem_stable_iff] at hunst
    push Not at hunst
    exact hunst
  -- Recursively construct an infinite chain of `newEvents`-transitions starting at `s`.
  let nextState : { t : S_C // ∃ ρ : List E_C, (∀ e ∈ ρ, e ∈ newEvents) ∧ C.MTr s ρ t } →
      { t : S_C // ∃ ρ : List E_C, (∀ e ∈ ρ, e ∈ newEvents) ∧ C.MTr s ρ t } :=
    fun t ↦
      let e := Classical.choose (hstep t)
      let he := Classical.choose_spec (hstep t)
      let t' := Classical.choose he.2
      let ht' := Classical.choose_spec he.2
      ⟨t', t.2.choose ++ [e], by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact t.2.choose_spec.1 x h1
        · simp only [List.mem_singleton] at h2
          exact h2 ▸ he.1,
        t.2.choose_spec.2.stepR _ ht'⟩
  let chain : ℕ → { t : S_C // ∃ ρ : List E_C, (∀ e ∈ ρ, e ∈ newEvents) ∧ C.MTr s ρ t } :=
    fun n ↦ nextState^[n] ⟨s, [], fun _ h ↦ absurd h (List.not_mem_nil), .refl⟩
  let st : ℕ → S_C := fun n ↦ (chain n).1
  let ev : ℕ → E_C := fun n ↦ Classical.choose (hstep (chain n))
  have hev : ∀ n, ev n ∈ newEvents := fun n ↦ (Classical.choose_spec (hstep (chain n))).1
  have htr : ∀ n, C.Tr (st n) (ev n) (st (n + 1)) := by
    intro n
    have hsucc : chain (n + 1) = nextState (chain n) := Function.iterate_succ_apply' nextState n _
    change C.Tr (chain n).1 (ev n) (chain (n + 1)).1
    rw [hsucc]
    exact Classical.choose_spec (Classical.choose_spec (hstep (chain n))).2
  -- By finiteness of `S_C`, two indices visit the same state, producing a `newEvents` loop.
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite st
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (by omega)
  have hpos : 0 < j - i := by omega
  obtain ⟨σ, hσne, hσmem, hmtr⟩ := mTr_of_chain C newEvents st ev hev htr i (j - i) hpos
  have hadd : i + (j - i) = j := by omega
  rw [hadd, ← hij] at hmtr
  have hmem_div : st i ∈ C.divergence newEvents :=
    (C.mem_divergence_iff newEvents (st i)).mpr ⟨σ, hσne, hσmem, hmtr⟩
  rw [hdiv] at hmem_div
  exact hmem_div

/-- **Proposition 1** (`def:prop:convergence_induces_stable_states`, `main.tex:479-490`):
Divergence freeness in a finite state space guarantees that whenever the fiber
`Π = { π ∈ traces(C) | τ_{C,A}(π) = σ }` is nonempty, it contains a trace `π ∈ Π` admitting an
execution ending in a stable state of `C`. -/
theorem convergence_induces_stable_states [Finite S_C]
    (r : EventMapping E_C E_A) (A : Machine S_A E_A) (C : Machine S_C E_C)
    (href : TraceDivergenceRefines r A C) (σ : List E_A)
    (hne : { π ∈ C.traces | r.concealRename π = σ }.Nonempty) :
    ∃ π ∈ { π ∈ C.traces | r.concealRename π = σ },
      ∃ s₀ ∈ C.init, ∃ s, C.MTr s₀ π s ∧ s ∈ C.stable r.newEvents := by
  obtain ⟨π₀, hπ₀, hτ⟩ := hne
  rw [C.mem_traces_iff] at hπ₀
  obtain ⟨s₀, hs₀, s, hmtr⟩ := hπ₀
  obtain ⟨ρ, hρmem, s', hmtr', hstab⟩ :=
    exists_stable_of_divergence_empty C r.newEvents href.divergence_eq_empty s
  refine ⟨π₀ ++ ρ, ⟨(C.mem_traces_iff _).mpr ⟨s₀, hs₀, s', hmtr.comp _ hmtr'⟩, ?_⟩,
    s₀, hs₀, s', hmtr.comp _ hmtr', hstab⟩
  rw [r.concealRename_append, hτ, r.concealRename_eq_nil_of_mem_newEvents hρmem, List.append_nil]

/-! ## Consequences of Failure Divergence Refinement -/

/-- On a finite concrete state space, failure divergence refinement `A ⊑_fd C` implies trace
refinement `A ⊑_t C`. -/
theorem FailureDivergenceRefines.traceRefines [Finite S_C]
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    (hfd : FailureDivergenceRefines r A C) : TraceRefines r A C := by
  rw [traceRefines_iff]
  intro π hπ
  rw [C.mem_traces_iff] at hπ
  obtain ⟨s₀, hs₀, s, hmtr⟩ := hπ
  obtain ⟨ρ, hρmem, s', hmtr', hstab⟩ :=
    exists_stable_of_divergence_empty C r.newEvents hfd.divergence_eq_empty s
  have hfailC : (π ++ ρ, C.refusal s') ∈ C.failures r.newEvents :=
    (C.mem_failures_iff r.newEvents _ _).mpr ⟨s₀, hs₀, s', hmtr.comp _ hmtr', hstab, rfl⟩
  have hfailA := (failureRefines_iff r A C).mp hfd.failureRefines (π ++ ρ) (C.refusal s') hfailC
  have htrA : r.concealRename (π ++ ρ) ∈ A.traces := Machine.mem_traces_of_mem_failures hfailA
  rwa [r.concealRename_append, r.concealRename_eq_nil_of_mem_newEvents hρmem,
    List.append_nil] at htrA

/-- On a finite concrete state space, failure divergence refinement `A ⊑_fd C` implies trace
divergence refinement `A ⊑_td C`. -/
theorem FailureDivergenceRefines.traceDivergenceRefines [Finite S_C]
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    (hfd : FailureDivergenceRefines r A C) : TraceDivergenceRefines r A C :=
  (traceDivergenceRefines_iff r A C).mpr ⟨hfd.traceRefines, hfd.divergence_eq_empty⟩

/-! ## Infinite Traces, Divergence Freeness, and Finite-State König's Lemma -/

/-- In a finite-state divergence-free concrete machine, every infinite trace visits infinitely many
visible (non-`𝒩_C`) events. -/
theorem infinite_visible_positions_of_divergence_empty [Finite S_C]
    {r : EventMapping E_C E_A} {C : Machine S_C E_C}
    (hdiv : C.divergence r.newEvents = ∅) {π : ωSequence E_C} (hπ : π ∈ C.infTraces) :
    { k : ℕ | π k ∉ r.newEvents }.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  by_contra hno
  push Not at hno
  rw [C.mem_infTraces_iff] at hπ
  obtain ⟨ss, _, hexec⟩ := hπ
  let st : ℕ → S_C := fun m ↦ ss (N + 1 + m)
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite st
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (by omega)
  have hle : N + 1 + a ≤ N + 1 + b := by omega
  have hmtr := hexec.extract_mTr hle
  have hlen : 0 < (π.extract (N + 1 + a) (N + 1 + b)).length := by
    simp only [ωSequence.extract, ωSequence.length_take]
    omega
  have hne_nil : π.extract (N + 1 + a) (N + 1 + b) ≠ [] :=
    List.ne_nil_of_length_pos hlen
  have hmem_new : ∀ e ∈ π.extract (N + 1 + a) (N + 1 + b), e ∈ r.newEvents := by
    intro e he
    rw [List.mem_iff_getElem] at he
    obtain ⟨j, hj, rfl⟩ := he
    have hj' : j < (N + 1 + b) - (N + 1 + a) := by
      simpa only [ωSequence.extract, ωSequence.length_take] using hj
    have hget : (π.extract (N + 1 + a) (N + 1 + b))[j]'hj = π (N + 1 + a + j) := by
      simp only [ωSequence.extract, ωSequence.take_get, ωSequence.get_drop]
    rw [hget]
    by_contra hvis
    exact absurd (hno (N + 1 + a + j) hvis) (by omega)
  change ss (N + 1 + a) = ss (N + 1 + b) at hab
  rw [← hab] at hmtr
  have hmem_div : ss (N + 1 + a) ∈ C.divergence r.newEvents :=
    (C.mem_divergence_iff r.newEvents _).mpr ⟨_, hne_nil, hmem_new, hmtr⟩
  rw [hdiv] at hmem_div
  exact hmem_div

/-- In a finite-state divergence-free concrete machine, every infinite trace `π ∈ traces(C)_Δ` has
a unique concealed-and-renamed infinite image `σ` satisfying `r.ConcealRenameInf π σ`. -/
theorem existsUnique_concealRenameInf_of_divergence_empty [Finite S_C]
    {r : EventMapping E_C E_A} {C : Machine S_C E_C}
    (hdiv : C.divergence r.newEvents = ∅) {π : ωSequence E_C} (hπ : π ∈ C.infTraces) :
    ∃! σ : ωSequence E_A, r.ConcealRenameInf π σ := by
  classical
  have hinf := infinite_visible_positions_of_divergence_empty hdiv hπ
  let p : ℕ → Prop := fun k ↦ π k ∉ r.newEvents
  let idx : ℕ → ℕ := Nat.nth p
  have hm : StrictMono idx := Nat.nth_strictMono hinf
  have hvis : ∀ n, ∃ a, r.eventMap (π (idx n)) = some a := fun n ↦
    (r.not_mem_newEvents_iff (π (idx n))).mp (Nat.nth_mem_of_infinite hinf n)
  let σ : ωSequence E_A := ωSequence.mk (fun n ↦ Classical.choose (hvis n))
  have hrel : r.ConcealRenameInf π σ := by
    rw [r.concealRenameInf_iff]
    refine ⟨idx, hm, fun n ↦ Classical.choose_spec (hvis n), ?_⟩
    intro k hk
    by_contra hpk
    have hrange := Nat.range_nth_of_infinite hinf
    have hk_mem : k ∈ Set.range idx := by
      rw [hrange]
      exact hpk
    obtain ⟨n, hn⟩ := hk_mem
    exact hk n hn.symm
  exact ⟨σ, hrel, fun σ' h' ↦ h'.unique hrel⟩

/-- Auxiliary lemma for finite-state König's lemma: splitting `ωSequence.extract`. -/
private theorem extract_append_extract {α : Type*} (σ : ωSequence α)
    {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    σ.extract n m ++ σ.extract m k = σ.extract n k := by
  apply List.ext_getElem
  · simp only [List.length_append, ωSequence.extract, ωSequence.length_take]
    omega
  · intro i hi1 hi2
    simp only [ωSequence.extract, ωSequence.length_take, List.length_append] at hi1 hi2
    by_cases him : i < m - n
    · rw [List.getElem_append_left (by simpa [ωSequence.extract] using him)]
      simp only [ωSequence.extract, ωSequence.take_get, ωSequence.get_drop]
    · rw [List.getElem_append_right (by simpa [ωSequence.extract] using Nat.le_of_not_lt him)]
      simp only [ωSequence.extract, ωSequence.take_get, ωSequence.get_drop, ωSequence.length_take]
      congr 1
      omega

/-- Auxiliary lemma: `σ.extract n (n + 1 + k) = σ n :: σ.extract (n + 1) (n + 1 + k)`. -/
private theorem extract_succ_left {α : Type*} (σ : ωSequence α) (n k : ℕ) :
    σ.extract n (n + 1 + k) = σ n :: σ.extract (n + 1) (n + 1 + k) := by
  apply List.ext_getElem
  · simp only [List.length_cons, ωSequence.extract, ωSequence.length_take]
    omega
  · intro i hi1 hi2
    cases i with
    | zero =>
      simp only [ωSequence.extract, ωSequence.take_get, ωSequence.get_drop, Nat.add_zero,
        List.getElem_cons_zero]
    | succ j =>
      simp only [ωSequence.extract, ωSequence.take_get, ωSequence.get_drop,
        List.getElem_cons_succ]
      congr 1
      omega

/-- König's lemma for finite-state Event-B machines: if every finite prefix `σ.take n` of an
infinite sequence `σ` belongs to `A.traces`, then `σ ∈ A.infTraces`. -/
theorem mem_infTraces_of_forall_take_mem_traces [Finite S_A]
    {A : Machine S_A E_A} {σ : ωSequence E_A}
    (hpref : ∀ n, σ.take n ∈ A.traces) : σ ∈ A.infTraces := by
  classical
  let Extendable : ℕ → S_A → Prop :=
    fun n s ↦ ∀ m, n ≤ m → ∃ t, A.MTr s (σ.extract n m) t
  have ext_of_inf : ∀ n s,
      { m : ℕ | n ≤ m ∧ ∃ t, A.MTr s (σ.extract n m) t }.Infinite → Extendable n s := by
    intro n s hinf m hnm
    obtain ⟨m', ⟨_, t', hmtr'⟩, hgt⟩ := hinf.exists_gt m
    have hsplit := extract_append_extract σ hnm (Nat.le_of_lt hgt)
    rw [← hsplit] at hmtr'
    obtain ⟨t, hmtr, _⟩ := hmtr'.split
    exact ⟨t, hmtr⟩
  -- Step 1: Find an extendable initial state `a₀ ∈ A.init`.
  have hbase : ∃ a₀ ∈ A.init, Extendable 0 a₀ := by
    have hpref' : ∀ m, ∃ s₀ ∈ A.init, ∃ t, A.MTr s₀ (σ.take m) t := fun m ↦
      (A.mem_traces_iff _).mp (hpref m)
    let initOf : ℕ → S_A := fun m ↦ Classical.choose (hpref' m)
    have hinit_mem : ∀ m, initOf m ∈ A.init := fun m ↦ (Classical.choose_spec (hpref' m)).1
    have hinit_mtr : ∀ m, ∃ t, A.MTr (initOf m) (σ.extract 0 m) t := by
      intro m
      have hspec := (Classical.choose_spec (hpref' m)).2
      have htake : σ.extract 0 m = σ.take m := by simp [ωSequence.extract]
      rw [htake]
      exact hspec
    obtain ⟨a₀, hfib⟩ := Finite.exists_infinite_fiber initOf
    have hfib_inf : (initOf ⁻¹' {a₀}).Infinite := Set.infinite_coe_iff.mp hfib
    obtain ⟨m₀, hm₀⟩ := hfib_inf.nonempty
    have ha₀_init : a₀ ∈ A.init := by
      have : initOf m₀ = a₀ := hm₀
      exact this ▸ hinit_mem m₀
    refine ⟨a₀, ha₀_init, ext_of_inf 0 a₀ ?_⟩
    apply hfib_inf.mono
    intro m hm
    have heq : initOf m = a₀ := hm
    exact ⟨Nat.zero_le m, heq ▸ hinit_mtr m⟩
  -- Step 2: Every extendable state at depth `n` has an extendable `σ n`-successor at `n + 1`.
  have hstep : ∀ n s, Extendable n s → ∃ u, A.Tr s (σ n) u ∧ Extendable (n + 1) u := by
    intro n s hext
    have hnext : ∀ k : ℕ, ∃ u, A.Tr s (σ n) u ∧ ∃ t, A.MTr u (σ.extract (n + 1) (n + 1 + k)) t := by
      intro k
      obtain ⟨t, hmtr⟩ := hext (n + 1 + k) (by omega)
      rw [extract_succ_left σ n k, LTS.MTr.cons_iff] at hmtr
      obtain ⟨u, htr, hmtr'⟩ := hmtr
      exact ⟨u, htr, t, hmtr'⟩
    let succOf : ℕ → S_A := fun k ↦ Classical.choose (hnext k)
    obtain ⟨u₀, hfib⟩ := Finite.exists_infinite_fiber succOf
    have hfib_inf : (succOf ⁻¹' {u₀}).Infinite := Set.infinite_coe_iff.mp hfib
    obtain ⟨k₀, hk₀⟩ := hfib_inf.nonempty
    have hu₀_tr : A.Tr s (σ n) u₀ := by
      have : succOf k₀ = u₀ := hk₀
      exact this ▸ (Classical.choose_spec (hnext k₀)).1
    refine ⟨u₀, hu₀_tr, ext_of_inf (n + 1) u₀ ?_⟩
    have himg : ((fun k ↦ n + 1 + k) '' (succOf ⁻¹' {u₀})).Infinite :=
      hfib_inf.image (fun _ _ _ _ h ↦ by omega)
    apply himg.mono
    rintro m ⟨k, hk, rfl⟩
    have heq : succOf k = u₀ := hk
    exact ⟨Nat.le_add_right (n + 1) k, heq ▸ (Classical.choose_spec (hnext k)).2⟩
  -- Step 3: Recursively extract an infinite execution of `A` along `σ`.
  let seq : (n : ℕ) → { s : S_A // Extendable n s } :=
    Nat.rec
      ⟨Classical.choose hbase, (Classical.choose_spec hbase).2⟩
      (fun n prev ↦
        ⟨Classical.choose (hstep n prev.1 prev.2),
         (Classical.choose_spec (hstep n prev.1 prev.2)).2⟩)
  rw [A.mem_infTraces_iff]
  refine ⟨ωSequence.mk (fun n ↦ (seq n).1), (Classical.choose_spec hbase).1, ?_⟩
  intro n
  exact (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).1

/-- Under trace refinement with a finite abstract state space, the concealed-and-renamed image of
infinite traces of `C` is contained in the infinite traces of `A`. -/
theorem concealRenameInfSet_subset_infTraces [Finite S_A]
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    (htr : TraceRefines r A C) :
    r.concealRenameInfSet C.infTraces ⊆ A.infTraces := by
  intro σ hσ
  rw [r.mem_concealRenameInfSet_iff] at hσ
  obtain ⟨π, hπ, hrel⟩ := hσ
  rw [r.concealRenameInf_iff] at hrel
  obtain ⟨idx, hm, hev, hnew⟩ := hrel
  apply mem_infTraces_of_forall_take_mem_traces
  intro n
  have htake_eq := r.concealRename_take_eq hm hev hnew n
  have htakeC : π.take (idx n) ∈ C.traces := Machine.take_mem_traces_of_mem_infTraces hπ (idx n)
  rw [← htake_eq]
  exact (traceRefines_iff r A C).mp htr (π.take (idx n)) htakeC

/-! ## Proposition 2: Failure Divergence Refinement Implies Trace Equivalence -/

/-- Core one-step simulation lemma behind Proposition 2: given a concrete execution `c₀ --π--> c`
whose concealed-and-renamed trace `τ_{C,A}(π)` can be extended by `a` in an event-deterministic
abstract machine `A` with `A ⊑_fd C`, we can extend `c` by a finite sequence `ρ` of `skip`-refining
events followed by a visible event `e` refining `a`. -/
private theorem exists_step_of_failureDivergenceRefines [Finite S_C]
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    (hdet : A.EventDeterministic) (hfd : FailureDivergenceRefines r A C)
    {c₀ c : S_C} {π : List E_C} {a : E_A}
    (hc₀ : c₀ ∈ C.init) (hmtrC : C.MTr c₀ π c)
    (hnextA : r.concealRename π ++ [a] ∈ A.traces) :
    ∃ (ρ : List E_C) (e : E_C) (c' : S_C),
      (∀ x ∈ ρ, x ∈ r.newEvents) ∧ r.eventMap e = some a ∧ C.MTr c (ρ ++ [e]) c' := by
  -- Step 1: Extend `c` via `𝒩_C`-steps to a stable state `c*` using divergence freeness.
  obtain ⟨ρ, hρmem, cstar, hmtrρ, hstab⟩ :=
    exists_stable_of_divergence_empty C r.newEvents hfd.divergence_eq_empty c
  have hmtr_star : C.MTr c₀ (π ++ ρ) cstar := hmtrC.comp _ hmtrρ
  have hfailC : (π ++ ρ, C.refusal cstar) ∈ C.failures r.newEvents :=
    (C.mem_failures_iff r.newEvents _ _).mpr ⟨c₀, hc₀, cstar, hmtr_star, hstab, rfl⟩
  -- Step 2: Map this failure trace to `A` via `A ⊑_f C`.
  have hfailA₁ : (r.concealRename π, r.absRefusal (C.refusal cstar)) ∈ A.failures ∅ := by
    have h := (failureRefines_iff r A C).mp hfd.failureRefines (π ++ ρ) (C.refusal cstar) hfailC
    rwa [r.concealRename_append, r.concealRename_eq_nil_of_mem_newEvents hρmem,
      List.append_nil] at h
  -- Step 3: Extract an abstract state `s₁` reached by `τ_{C,A}(π)` where `a` is enabled.
  rw [A.mem_traces_iff] at hnextA
  obtain ⟨a₀, ha₀, s₂, hmtrA⟩ := hnextA
  obtain ⟨s₁, hmtrA₁, hmtrA₂⟩ := hmtrA.split
  have htrA : A.Tr s₁ a s₂ := (LTS.MTr.singleton_iff A.toLTS s₁ a s₂).mp hmtrA₂
  have ha_enabled : a ∈ A.enabled s₁ := (A.mem_enabled_iff s₁ a).mpr ⟨s₂, htrA⟩
  have hfailA₂ : (r.concealRename π, A.refusal s₁) ∈ A.failures ∅ :=
    (A.mem_failures_empty_iff _ _).mpr ⟨a₀, ha₀, s₁, hmtrA₁, rfl⟩
  -- Step 4: By event determinism of `A`, the refusal sets coincide, so `a` is not refused.
  have href_eq : r.absRefusal (C.refusal cstar) = A.refusal s₁ :=
    (A.eventDeterministic_iff).mp hdet (r.concealRename π) _ _ hfailA₁ hfailA₂
  have ha_not_ref : a ∉ r.absRefusal (C.refusal cstar) := by
    rw [href_eq, Machine.not_mem_refusal_iff]
    exact ha_enabled
  -- Step 5: Unfold `AbsRefusal` to find an enabled concrete event `e` mapping to `a`.
  rw [r.not_mem_absRefusal_refusal_iff] at ha_not_ref
  obtain ⟨e, he_map, he_en⟩ := ha_not_ref
  rw [C.mem_enabled_iff] at he_en
  obtain ⟨c', htrC⟩ := he_en
  exact ⟨ρ, e, c', hρmem, he_map, hmtrρ.stepR _ htrC⟩

/-- First half of **Proposition 2** (`def:prop:mainProp`, `main.tex:651-657`):
under failure divergence refinement with finite concrete state space, nonempty concrete initial
states, and event-deterministic `A`, every finite trace of `A` has a concrete equivalent, i.e.
`traces(A) ⊆ τ_{C,A}(traces(C))`. -/
theorem traces_subset_of_failureDivergenceRefines [Finite S_C]
    (r : EventMapping E_C E_A) (A : Machine S_A E_A) (C : Machine S_C E_C)
    (hinit : C.init.Nonempty) (hdet : A.EventDeterministic)
    (hfd : FailureDivergenceRefines r A C) :
    A.traces ⊆ r.concealRenameSet C.traces := by
  intro σ hσ
  induction σ using List.reverseRecOn with
  | nil =>
    exact (r.mem_concealRenameSet_iff C.traces []).mpr
      ⟨[], Machine.nil_mem_traces hinit, r.concealRename_nil⟩
  | append_singleton τ a ih =>
    have hτ : τ ∈ A.traces := Machine.mem_traces_of_append_mem hσ
    have hih := (r.mem_concealRenameSet_iff C.traces τ).mp (ih hτ)
    obtain ⟨π, hπC, hτeq⟩ := hih
    rw [C.mem_traces_iff] at hπC
    obtain ⟨c₀, hc₀, c, hmtrC⟩ := hπC
    have hnextA : r.concealRename π ++ [a] ∈ A.traces := hτeq.symm ▸ hσ
    obtain ⟨ρ, e, c', hρmem, he_map, hmtr_ext⟩ :=
      exists_step_of_failureDivergenceRefines hdet hfd hc₀ hmtrC hnextA
    rw [r.mem_concealRenameSet_iff]
    refine ⟨π ++ (ρ ++ [e]), (C.mem_traces_iff _).mpr ⟨c₀, hc₀, c', hmtrC.comp _ hmtr_ext⟩, ?_⟩
    rw [r.concealRename_append, r.concealRename_append, hτeq,
      r.concealRename_eq_nil_of_mem_newEvents hρmem, List.nil_append,
      r.concealRename_cons_visible he_map, r.concealRename_nil]

/-- Second half of **Proposition 2** (`def:prop:mainProp`, `main.tex:651-657`):
under failure divergence refinement with finite concrete state space, nonempty concrete initial
states, and event-deterministic `A`, every infinite trace of `A` has a concrete equivalent, i.e.
`traces(A)_Δ ⊆ τ_{C,A}(traces(C)_Δ)`. -/
theorem infTraces_subset_of_failureDivergenceRefines [Finite S_C]
    (r : EventMapping E_C E_A) (A : Machine S_A E_A) (C : Machine S_C E_C)
    (hinit : C.init.Nonempty) (hdet : A.EventDeterministic)
    (hfd : FailureDivergenceRefines r A C) :
    A.infTraces ⊆ r.concealRenameInfSet C.infTraces := by
  classical
  intro σ hσ
  obtain ⟨c₀, hc₀⟩ := hinit
  -- Build a sequence of reachable concrete states `(c_k, π_k)` matching `σ.take k`, together with
  -- nonempty transition segments `ρ_k ++ [e_k]` stepping from `c_k` to `c_{k+1}`.
  let StateAt (k : ℕ) :=
    { p : S_C × List E_C // C.MTr c₀ p.2 p.1 ∧ r.concealRename p.2 = σ.take k }
  have hstep : ∀ k (st : StateAt k),
      ∃ (ρ : List E_C) (e : E_C) (c' : S_C),
        (∀ x ∈ ρ, x ∈ r.newEvents) ∧ r.eventMap e = some (σ k) ∧ C.MTr st.1.1 (ρ ++ [e]) c' := by
    intro k st
    have hnext : r.concealRename st.1.2 ++ [σ k] ∈ A.traces := by
      rw [st.2.2, ωSequence.concat_take_get]
      exact Machine.take_mem_traces_of_mem_infTraces hσ (k + 1)
    exact exists_step_of_failureDivergenceRefines hdet hfd hc₀ st.2.1 hnext
  let seq : (k : ℕ) → StateAt k :=
    Nat.rec
      ⟨(c₀, []), .refl, r.concealRename_nil⟩
      (fun k prev ↦
        let h := hstep k prev
        let ρ := Classical.choose h
        let h₁ := Classical.choose_spec h
        let e := Classical.choose h₁
        let h₂ := Classical.choose_spec h₁
        let c' := Classical.choose h₂
        let h₃ := Classical.choose_spec h₂
        ⟨(c', prev.1.2 ++ (ρ ++ [e])),
          prev.2.1.comp _ h₃.2.2,
          by
            rw [r.concealRename_append, r.concealRename_append, prev.2.2,
              r.concealRename_eq_nil_of_mem_newEvents h₃.1, List.nil_append,
              r.concealRename_cons_visible h₃.2.1, r.concealRename_nil,
              ωSequence.concat_take_get]⟩)
  let ρAt : ℕ → List E_C := fun k ↦ Classical.choose (hstep k (seq k))
  let eAt : ℕ → E_C := fun k ↦ Classical.choose (Classical.choose_spec (hstep k (seq k)))
  have hseg_spec : ∀ k, (∀ x ∈ ρAt k, x ∈ r.newEvents) ∧ r.eventMap (eAt k) = some (σ k) ∧
      C.MTr (seq k).1.1 (ρAt k ++ [eAt k]) (seq (k + 1)).1.1 := by
    intro k
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep k (seq k))))
  let _ : Inhabited E_C := ⟨eAt 0⟩
  let ts : ωSequence S_C := ωSequence.mk (fun k ↦ (seq k).1.1)
  let w : ωSequence (List E_C) := ωSequence.mk (fun k ↦ ρAt k ++ [eAt k])
  have hpos : ∀ k, 0 < (w k).length := by
    intro k
    simp [w]
  have hmtr_seg : ∀ k, C.MTr (ts k) (w k) (ts (k + 1)) := fun k ↦ (hseg_spec k).2.2
  obtain ⟨ss, hexec, hss_cum⟩ := LTS.OmegaExecution.flatten_mTr hmtr_seg hpos
  have hss0 : ss 0 ∈ C.init := by
    have h0 : ss (w.cumLen 0) = ts 0 := hss_cum 0
    simpa [ts, seq] using h0.symm ▸ hc₀
  have hinfC : w.flatten ∈ C.infTraces := (C.mem_infTraces_iff _).mpr ⟨ss, hss0, hexec⟩
  have hrel : r.ConcealRenameInf w.flatten σ :=
    r.concealRenameInf_flatten w σ (fun k ↦ ⟨ρAt k, eAt k, rfl, (hseg_spec k).1, (hseg_spec k).2.1⟩)
  exact (r.mem_concealRenameInfSet_iff C.infTraces σ).mpr ⟨w.flatten, hinfC, hrel⟩

/-- **Proposition 2 — Inclusion statement** (`def:prop:mainProp`, `main.tex:651-657`):
under failure divergence refinement with finite concrete state space, nonempty concrete initial
states, and event-deterministic `A`, every finite and infinite abstract trace has a concrete
equivalent. -/
theorem failureDivergenceRefines_preserves_traces [Finite S_C]
    (r : EventMapping E_C E_A) (A : Machine S_A E_A) (C : Machine S_C E_C)
    (hinit : C.init.Nonempty) (hdet : A.EventDeterministic)
    (hfd : FailureDivergenceRefines r A C) :
    A.traces ⊆ r.concealRenameSet C.traces ∧
      A.infTraces ⊆ r.concealRenameInfSet C.infTraces :=
  ⟨traces_subset_of_failureDivergenceRefines r A C hinit hdet hfd,
   infTraces_subset_of_failureDivergenceRefines r A C hinit hdet hfd⟩

/-- **Proposition 2 — Full trace equivalence** (`def:prop:mainProp`, `main.tex:651-657`):
for finite-state machines `A` and `C` with `C.init.Nonempty`, event-deterministic `A`, and
`A ⊑_fd C`, the finite and infinite trace sets of `A` and `τ_{C,A}(C)` coincide identically. -/
theorem failureDivergenceRefines_implies_trace_equivalence [Finite S_A] [Finite S_C]
    (r : EventMapping E_C E_A) (A : Machine S_A E_A) (C : Machine S_C E_C)
    (hinit : C.init.Nonempty) (hdet : A.EventDeterministic)
    (hfd : FailureDivergenceRefines r A C) :
    A.traces = r.concealRenameSet C.traces ∧
      A.infTraces = r.concealRenameInfSet C.infTraces :=
  ⟨Set.Subset.antisymm
      (traces_subset_of_failureDivergenceRefines r A C hinit hdet hfd)
      ((traceRefines_subset_iff r A C).mp hfd.traceRefines),
   Set.Subset.antisymm
      (infTraces_subset_of_failureDivergenceRefines r A C hinit hdet hfd)
      (concealRenameInfSet_subset_infTraces hfd.traceRefines)⟩

/-! ## Algorithm 1: Coupled State-Space Exploration Characterization -/

/-- One-step coupled transition relation between concrete states of `C` and abstract states of `A`
corresponding to the exploration transitions in Algorithm 1 (`alg:algB`, `main.tex:697-754`):
- a `skip`-refining event `e_c ∈ 𝒩_C` advances `C` while holding `A` fixed;
- a visible event `e_c` with `ψ_{C,A}(e_c) = e_a` advances `C` and `A` synchronously. -/
def CoupledStep (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) :
    (S_C × S_A) → (S_C × S_A) → Prop :=
  fun p q ↦
    (∃ e_c ∈ r.newEvents, C.Tr p.1 e_c q.1 ∧ q.2 = p.2) ∨
    (∃ e_c e_a, r.eventMap e_c = some e_a ∧ C.Tr p.1 e_c q.1 ∧ A.Tr p.2 e_a q.2)

/-- Characterization of `CoupledStep`. -/
theorem coupledStep_iff (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) (p q : S_C × S_A) :
    CoupledStep r A C p q ↔
      (∃ e_c ∈ r.newEvents, C.Tr p.1 e_c q.1 ∧ q.2 = p.2) ∨
      (∃ e_c e_a, r.eventMap e_c = some e_a ∧ C.Tr p.1 e_c q.1 ∧ A.Tr p.2 e_a q.2) := by rfl

/-- The set of state pairs `(s_c, s_a)` reachable from `(c₀, a₀)` via coupled transitions
(`alg:algB`, `main.tex:697-754`). -/
def CoupledReachable (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) (c₀ : S_C) (a₀ : S_A) :
    Set (S_C × S_A) :=
  { p | Relation.ReflTransGen (CoupledStep r A C) (c₀, a₀) p }

/-- Characterization of membership in `CoupledReachable`. -/
theorem mem_coupledReachable_iff (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) (c₀ : S_C) (a₀ : S_A) (p : S_C × S_A) :
    p ∈ CoupledReachable r A C c₀ a₀ ↔
      Relation.ReflTransGen (CoupledStep r A C) (c₀, a₀) p := by rfl

/-- Termination bound for Algorithm 1 (`main.tex:686`): when both `S_C` and `S_A` are finite, the
set of coupled reachable state pairs explored by the seen-set recursion is finite. -/
theorem coupledReachable_finite [Finite S_A] [Finite S_C]
    (r : EventMapping E_C E_A) (A : Machine S_A E_A) (C : Machine S_C E_C)
    (c₀ : S_C) (a₀ : S_A) :
    (CoupledReachable r A C c₀ a₀).Finite :=
  Set.toFinite (CoupledReachable r A C c₀ a₀)

/-- The mathematical pair-level failure-divergence check performed over all coupled reachable
pairs `(s_c, s_a)` in Algorithm 1 (`alg:algB`, `main.tex:697-754`, with the corrected refusal
comparison and non-divergence check):
1. Every visible concrete transition from `s_c` is matched by some abstract transition from `s_a`.
2. At every stable concrete state `s_c`, `AbsRefusal(refusal(s_c)) = refusal(s_a)`.
3. At every unstable concrete state `s_c`, `s_c ∉ divergence_C`. -/
def CoupledFDCheck (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) (c₀ : S_C) (a₀ : S_A) : Prop :=
  ∀ s_c s_a, (s_c, s_a) ∈ CoupledReachable r A C c₀ a₀ →
    (∀ e_c e_a s_c', r.eventMap e_c = some e_a → C.Tr s_c e_c s_c' →
      ∃ s_a', A.Tr s_a e_a s_a') ∧
    (s_c ∈ C.stable r.newEvents → r.absRefusal (C.refusal s_c) = A.refusal s_a) ∧
    (s_c ∉ C.stable r.newEvents → s_c ∉ C.divergence r.newEvents)

/-- Characterization of `CoupledFDCheck`. -/
theorem coupledFDCheck_iff (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) (c₀ : S_C) (a₀ : S_A) :
    CoupledFDCheck r A C c₀ a₀ ↔
      ∀ s_c s_a, (s_c, s_a) ∈ CoupledReachable r A C c₀ a₀ →
        (∀ e_c e_a s_c', r.eventMap e_c = some e_a → C.Tr s_c e_c s_c' →
          ∃ s_a', A.Tr s_a e_a s_a') ∧
        (s_c ∈ C.stable r.newEvents → r.absRefusal (C.refusal s_c) = A.refusal s_a) ∧
        (s_c ∉ C.stable r.newEvents → s_c ∉ C.divergence r.newEvents) := by rfl

/-- Every coupled reachable pair `(s_c, s_a)` is witnessed by a concrete trace `π` and its
concealed-and-renamed abstract trace `τ_{C,A}(π)`. -/
theorem exists_trace_of_mem_coupledReachable
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    {c₀ s_c : S_C} {a₀ s_a : S_A}
    (hreach : (s_c, s_a) ∈ CoupledReachable r A C c₀ a₀) :
    ∃ π : List E_C, C.MTr c₀ π s_c ∧ A.MTr a₀ (r.concealRename π) s_a := by
  have hgen : ∀ p : S_C × S_A, Relation.ReflTransGen (CoupledStep r A C) (c₀, a₀) p →
      ∃ π : List E_C, C.MTr c₀ π p.1 ∧ A.MTr a₀ (r.concealRename π) p.2 := by
    intro p hp
    induction hp with
    | refl =>
      exact ⟨[], .refl, by rw [r.concealRename_nil]; exact .refl⟩
    | tail _ hstep ih =>
      obtain ⟨π, hmtrC, hmtrA⟩ := ih
      rcases hstep with ⟨e_c, he_new, htrC, heq⟩ | ⟨e_c, e_a, he_map, htrC, htrA⟩
      · refine ⟨π ++ [e_c], hmtrC.stepR _ htrC, ?_⟩
        rw [r.concealRename_append, r.concealRename_cons_new he_new, r.concealRename_nil,
          List.append_nil, heq]
        exact hmtrA
      · refine ⟨π ++ [e_c], hmtrC.stepR _ htrC, ?_⟩
        rw [r.concealRename_append, r.concealRename_cons_visible he_map, r.concealRename_nil]
        exact hmtrA.stepR _ htrA
  exact hgen (s_c, s_a) hreach

/-- Under `CoupledFDCheck`, every concrete multistep transition `c₀ --π--> s_c` can be simulated
by a coupled reachable pair `(s_c, s_a)` with `a₀ --τ_{C,A}(π)--> s_a`. -/
private theorem exists_coupled_of_mTr
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    {c₀ : S_C} {a₀ : S_A}
    (hchk : CoupledFDCheck r A C c₀ a₀) :
    ∀ π s_c, C.MTr c₀ π s_c →
      ∃ s_a, (s_c, s_a) ∈ CoupledReachable r A C c₀ a₀ ∧ A.MTr a₀ (r.concealRename π) s_a := by
  intro π
  induction π using List.reverseRecOn with
  | nil =>
    intro s_c hmtr
    obtain rfl := hmtr.nil_eq
    exact ⟨a₀, Relation.ReflTransGen.refl, by rw [r.concealRename_nil]; exact .refl⟩
  | append_singleton π e_c ih =>
    intro s_c' hmtr
    obtain ⟨s_c, hmtr₁, hmtr₂⟩ := hmtr.split
    have htrC : C.Tr s_c e_c s_c' := (LTS.MTr.singleton_iff C.toLTS s_c e_c s_c').mp hmtr₂
    obtain ⟨s_a, hreach, hmtrA⟩ := ih s_c hmtr₁
    cases hmap : r.eventMap e_c with
    | none =>
      have he_new : e_c ∈ r.newEvents := (r.mem_newEvents_iff e_c).mpr hmap
      have hstep : CoupledStep r A C (s_c, s_a) (s_c', s_a) :=
        Or.inl ⟨e_c, he_new, htrC, rfl⟩
      refine ⟨s_a, Relation.ReflTransGen.tail hreach hstep, ?_⟩
      rw [r.concealRename_append, r.concealRename_cons_new he_new, r.concealRename_nil,
        List.append_nil]
      exact hmtrA
    | some e_a =>
      obtain ⟨s_a', htrA⟩ := (hchk s_c s_a hreach).1 e_c e_a s_c' hmap htrC
      have hstep : CoupledStep r A C (s_c, s_a) (s_c', s_a') :=
        Or.inr ⟨e_c, e_a, hmap, htrC, htrA⟩
      refine ⟨s_a', Relation.ReflTransGen.tail hreach hstep, ?_⟩
      rw [r.concealRename_append, r.concealRename_cons_visible hmap, r.concealRename_nil]
      exact hmtrA.stepR _ htrA

/-- **Soundness of coupled exploration** (Algorithm 1, `alg:algB`, `main.tex:697-754`):
if `C.init = {c₀}`, `A.init = {a₀}`, and `CoupledFDCheck r A C c₀ a₀` holds, then `A ⊑_t C`,
`A ⊑_f C`, and no reachable state of `C` is divergent. -/
theorem coupledFDCheck_sound
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    {c₀ : S_C} {a₀ : S_A}
    (hinitC : C.init = {c₀}) (hinitA : A.init = {a₀})
    (hchk : CoupledFDCheck r A C c₀ a₀) :
    TraceRefines r A C ∧ FailureRefines r A C ∧
      ∀ s, C.CanReachInit s → s ∉ C.divergence r.newEvents := by
  refine ⟨?_, ?_, ?_⟩
  · rw [traceRefines_iff]
    intro π hπ
    rw [C.mem_traces_iff] at hπ
    obtain ⟨s₀, hs₀, s_c, hmtrC⟩ := hπ
    rw [hinitC, Set.mem_singleton_iff] at hs₀
    subst hs₀
    obtain ⟨s_a, _, hmtrA⟩ := exists_coupled_of_mTr hchk π s_c hmtrC
    exact (A.mem_traces_iff _).mpr ⟨a₀, by simp [hinitA], s_a, hmtrA⟩
  · rw [failureRefines_iff]
    intro π X hfail
    rw [C.mem_failures_iff] at hfail
    obtain ⟨s₀, hs₀, s_c, hmtrC, hstab, rfl⟩ := hfail
    rw [hinitC, Set.mem_singleton_iff] at hs₀
    subst hs₀
    obtain ⟨s_a, hreach, hmtrA⟩ := exists_coupled_of_mTr hchk π s_c hmtrC
    have href := (hchk s_c s_a hreach).2.1 hstab
    exact (A.mem_failures_empty_iff _ _).mpr ⟨a₀, by simp [hinitA], s_a, hmtrA, href⟩
  · intro s hreach hdiv
    rw [C.canReachInit_iff] at hreach
    obtain ⟨s₀, hs₀, π, hmtrC⟩ := hreach
    rw [hinitC, Set.mem_singleton_iff] at hs₀
    subst hs₀
    obtain ⟨s_a, hreach', _⟩ := exists_coupled_of_mTr hchk π s hmtrC
    exact (hchk s s_a hreach').2.2 (Machine.not_stable_of_mem_divergence hdiv) hdiv

/-- **Completeness of coupled exploration** (Algorithm 1, `alg:algB`, `main.tex:697-754`):
when `C` has a finite state space, `A` is deterministic with unique initial state `a₀`, and
`C.init = {c₀}`, failure divergence refinement `A ⊑_fd C` implies `CoupledFDCheck r A C c₀ a₀`. -/
theorem coupledFDCheck_complete [Finite S_C]
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    (hdet : A.toLTS.Deterministic) {c₀ : S_C} {a₀ : S_A}
    (hinitC : C.init = {c₀}) (hinitA : A.init = {a₀})
    (hfd : FailureDivergenceRefines r A C) :
    CoupledFDCheck r A C c₀ a₀ := by
  intro s_c s_a hreach
  obtain ⟨π, hmtrC, hmtrA⟩ := exists_trace_of_mem_coupledReachable hreach
  refine ⟨?_, ?_, ?_⟩
  · intro e_c e_a s_c' hmap htrC
    have htr_ext : π ++ [e_c] ∈ C.traces :=
      (C.mem_traces_iff _).mpr ⟨c₀, by simp [hinitC], s_c', hmtrC.stepR _ htrC⟩
    have htrA_ext : r.concealRename (π ++ [e_c]) ∈ A.traces :=
      (traceRefines_iff r A C).mp hfd.traceRefines _ htr_ext
    rw [r.concealRename_append, r.concealRename_cons_visible hmap, r.concealRename_nil,
      A.mem_traces_iff] at htrA_ext
    obtain ⟨a₀', ha₀', s_a', hmtrA_full⟩ := htrA_ext
    rw [hinitA, Set.mem_singleton_iff] at ha₀'
    subst ha₀'
    obtain ⟨s_mid, hmtr₁, hmtr₂⟩ := hmtrA_full.split
    have heq : s_mid = s_a := by
      let _ : A.toLTS.Deterministic := hdet
      exact LTS.Deterministic.eq_of_mTr hmtr₁ hmtrA
    subst heq
    exact ⟨s_a', (LTS.MTr.singleton_iff A.toLTS s_mid e_a s_a').mp hmtr₂⟩
  · intro hstab
    have hfailC : (π, C.refusal s_c) ∈ C.failures r.newEvents :=
      (C.mem_failures_iff r.newEvents _ _).mpr ⟨c₀, by simp [hinitC], s_c, hmtrC, hstab, rfl⟩
    have hfailA :=
      (failureRefines_iff r A C).mp hfd.failureRefines π (C.refusal s_c) hfailC
    rw [A.mem_failures_empty_iff] at hfailA
    obtain ⟨a₀', ha₀', s_a', hmtrA', href⟩ := hfailA
    rw [hinitA, Set.mem_singleton_iff] at ha₀'
    subst ha₀'
    have heq : s_a' = s_a := by
      let _ : A.toLTS.Deterministic := hdet
      exact LTS.Deterministic.eq_of_mTr hmtrA' hmtrA
    rw [heq] at href
    exact href
  · intro _ hdiv
    rw [hfd.divergence_eq_empty] at hdiv
    exact hdiv

/-- Exact equivalence between `CoupledFDCheck` and `FailureDivergenceRefines` when `S_C` is finite,
`A` is deterministic, both initial state sets are singletons, and every state of `C` is reachable
from `c₀`. -/
theorem coupledFDCheck_iff_failureDivergenceRefines [Finite S_C]
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    (hdet : A.toLTS.Deterministic) {c₀ : S_C} {a₀ : S_A}
    (hinitC : C.init = {c₀}) (hinitA : A.init = {a₀})
    (hreach_all : ∀ s : S_C, C.CanReachInit s) :
    CoupledFDCheck r A C c₀ a₀ ↔ FailureDivergenceRefines r A C := by
  constructor
  · intro hchk
    obtain ⟨_, hfail, hnodiv⟩ := coupledFDCheck_sound hinitC hinitA hchk
    refine (failureDivergenceRefines_iff r A C).mpr ⟨hfail, ?_⟩
    ext s
    simp only [Set.mem_empty_iff_false, iff_false]
    exact hnodiv s (hreach_all s)
  · exact coupledFDCheck_complete hdet hinitC hinitA

/-! ### Executable Counterexample-Producing DFS for Algorithm 1 (`alg:algB`) -/

/-- One-step `newEvents`-reachability list from state `s` using explicit event and state lists. -/
private def newStepList (r : EventMapping E_C E_A) (C : Machine S_C E_C)
    [∀ s e s', Decidable (C.Tr s e s')]
    (eventsC : List E_C) (statesC : List S_C) (s : S_C) : List S_C :=
  statesC.filter fun s' ↦
    eventsC.any fun e ↦ (r.eventMap e).isNone && decide (C.Tr s e s')

private theorem mem_newStepList_iff {r : EventMapping E_C E_A} {C : Machine S_C E_C}
    [∀ s e s', Decidable (C.Tr s e s')]
    {eventsC : List E_C} {statesC : List S_C}
    (hev : ∀ e, e ∈ eventsC) (hst : ∀ s, s ∈ statesC) (s s' : S_C) :
    s' ∈ newStepList r C eventsC statesC s ↔ ∃ e ∈ r.newEvents, C.Tr s e s' := by
  simp only [newStepList, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
    Option.isNone_iff_eq_none, decide_eq_true_eq, hst s', true_and]
  constructor
  · rintro ⟨e, _, he, htr⟩
    exact ⟨e, (r.mem_newEvents_iff e).mpr he, htr⟩
  · rintro ⟨e, he, htr⟩
    exact ⟨e, hev e, (r.mem_newEvents_iff e).mp he, htr⟩

/-- Depth-first worklist loop checking whether `target` can reach itself via a nonempty
`newEvents`-path. -/
private def divDFSLoop [Fintype S_C] [DecidableEq S_C]
    (r : EventMapping E_C E_A) (C : Machine S_C E_C)
    [∀ s e s', Decidable (C.Tr s e s')]
    (eventsC : List E_C) (statesC : List S_C)
    (target : S_C) (seen : Finset S_C) (stack : List S_C) : Bool :=
  match stack with
  | [] => false
  | s :: rest =>
    if s = target then true
    else if hmem : s ∈ seen then
      divDFSLoop r C eventsC statesC target seen rest
    else
      let _ := hmem
      divDFSLoop r C eventsC statesC target (insert s seen)
        (newStepList r C eventsC statesC s ++ rest)
termination_by (Fintype.card S_C - seen.card, stack.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    have hlt : seen.card < (insert s seen).card :=
      Finset.card_lt_card (Finset.ssubset_insert hmem)
    have hle : (insert s seen).card ≤ Fintype.card S_C := Finset.card_le_univ _
    omega

/-- Computable divergence check: returns `true` iff `s ∈ C.divergence r.newEvents`. -/
def isDivergentBool [Fintype S_C] [DecidableEq S_C]
    (r : EventMapping E_C E_A) (C : Machine S_C E_C)
    [∀ s e s', Decidable (C.Tr s e s')]
    (eventsC : List E_C) (statesC : List S_C) (s : S_C) : Bool :=
  divDFSLoop r C eventsC statesC s ∅ (newStepList r C eventsC statesC s)

private theorem mTr_of_transGen_newStep {r : EventMapping E_C E_A} {C : Machine S_C E_C}
    {s t : S_C}
    (h : Relation.TransGen (fun u v ↦ ∃ e ∈ r.newEvents, C.Tr u e v) s t) :
    ∃ σ : List E_C, σ ≠ [] ∧ (∀ e ∈ σ, e ∈ r.newEvents) ∧ C.MTr s σ t := by
  induction h with
  | single hstep =>
    obtain ⟨e, he, htr⟩ := hstep
    exact ⟨[e], List.cons_ne_nil _ _, fun x hx ↦ (List.mem_singleton.mp hx) ▸ he,
      LTS.MTr.single _ htr⟩
  | tail _ hstep ih =>
    obtain ⟨σ, _, hmem, hmtr⟩ := ih
    obtain ⟨e, he, htr⟩ := hstep
    refine ⟨σ ++ [e], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
      fun x hx ↦ ?_, hmtr.stepR _ htr⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact hmem x h1
    · exact (List.mem_singleton.mp h2) ▸ he

private theorem divDFSLoop_sound [Fintype S_C] [DecidableEq S_C]
    {r : EventMapping E_C E_A} {C : Machine S_C E_C}
    [∀ s e s', Decidable (C.Tr s e s')]
    {eventsC : List E_C} {statesC : List S_C}
    (hev : ∀ e, e ∈ eventsC) (hst : ∀ s, s ∈ statesC)
    (target : S_C) (seen : Finset S_C) (stack : List S_C)
    (hreach : ∀ u ∈ stack,
      Relation.TransGen (fun x y ↦ ∃ e ∈ r.newEvents, C.Tr x e y) target u)
    (hres : divDFSLoop r C eventsC statesC target seen stack = true) :
    target ∈ C.divergence r.newEvents := by
  match stack with
  | [] => simp [divDFSLoop] at hres
  | s :: rest =>
    rw [divDFSLoop] at hres
    by_cases heq : s = target
    · subst heq
      obtain ⟨σ, hne, hmem', hmtr⟩ := mTr_of_transGen_newStep (hreach s List.mem_cons_self)
      exact (C.mem_divergence_iff r.newEvents s).mpr ⟨σ, hne, hmem', hmtr⟩
    · simp only [heq, ↓reduceIte] at hres
      by_cases hmem : s ∈ seen
      · simp only [hmem, ↓reduceDIte] at hres
        exact divDFSLoop_sound hev hst target seen rest
          (fun u hu ↦ hreach u (List.mem_cons_of_mem _ hu)) hres
      · simp only [hmem, ↓reduceDIte] at hres
        refine divDFSLoop_sound hev hst target (insert s seen)
          (newStepList r C eventsC statesC s ++ rest) (fun u hu ↦ ?_) hres
        rcases List.mem_append.mp hu with hnew | hrest
        · have hs := hreach s List.mem_cons_self
          have hstep := (mem_newStepList_iff hev hst s u).mp hnew
          exact Relation.TransGen.tail hs hstep
        · exact hreach u (List.mem_cons_of_mem _ hrest)
termination_by (Fintype.card S_C - seen.card, stack.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    have hlt : seen.card < (insert s seen).card :=
      Finset.card_lt_card (Finset.ssubset_insert hmem)
    have hle : (insert s seen).card ≤ Fintype.card S_C := Finset.card_le_univ _
    omega

private theorem reflTransGen_mem_of_closed {α : Type*} {Step : α → α → Prop}
    {S : Finset α} (hclosed : ∀ u ∈ S, ∀ v, Step u v → v ∈ S)
    {x y : α} (hx : x ∈ S) (hpath : Relation.ReflTransGen Step x y) : y ∈ S := by
  induction hpath with
  | refl => exact hx
  | tail _ hstep ih => exact hclosed _ ih _ hstep

private theorem divDFSLoop_complete_aux [Fintype S_C] [DecidableEq S_C]
    {r : EventMapping E_C E_A} {C : Machine S_C E_C}
    [∀ s e s', Decidable (C.Tr s e s')]
    {eventsC : List E_C} {statesC : List S_C}
    (hev : ∀ e, e ∈ eventsC) (hst : ∀ s, s ∈ statesC)
    (target : S_C) (seen : Finset S_C) (stack : List S_C)
    (hclosed : ∀ u ∈ seen, u ≠ target ∧
      ∀ v, (∃ e ∈ r.newEvents, C.Tr u e v) → v ∈ seen ∨ v ∈ stack)
    (hres : divDFSLoop r C eventsC statesC target seen stack = false) :
    ∀ y, (y ∈ seen ∨ y ∈ stack) →
      ¬ Relation.ReflTransGen (fun x z ↦ ∃ e ∈ r.newEvents, C.Tr x e z) y target := by
  match stack with
  | [] =>
    intro y hy hpath
    have hy_seen : y ∈ seen := by
      rcases hy with h | h
      · exact h
      · simp at h
    have hcl : ∀ u ∈ seen, ∀ v,
        (∃ e ∈ r.newEvents, C.Tr u e v) → v ∈ seen := by
      intro u hu v hv
      rcases (hclosed u hu).2 v hv with h1 | h2
      · exact h1
      · simp at h2
    exact (hclosed target (reflTransGen_mem_of_closed hcl hy_seen hpath)).1 rfl
  | s :: rest =>
    rw [divDFSLoop] at hres
    by_cases heq : s = target
    · simp only [heq, ↓reduceIte] at hres
      cases hres
    · simp only [heq, ↓reduceIte] at hres
      by_cases hmem : s ∈ seen
      · simp only [hmem, ↓reduceDIte] at hres
        have hclosed' : ∀ u ∈ seen, u ≠ target ∧
            ∀ v, (∃ e ∈ r.newEvents, C.Tr u e v) → v ∈ seen ∨ v ∈ rest := by
          intro u hu
          refine ⟨(hclosed u hu).1, fun v hv ↦ ?_⟩
          rcases (hclosed u hu).2 v hv with h1 | h2
          · exact Or.inl h1
          · rcases List.mem_cons.mp h2 with rfl | hr
            · exact Or.inl hmem
            · exact Or.inr hr
        have ih := divDFSLoop_complete_aux hev hst target seen rest hclosed' hres
        intro y hy
        apply ih y
        rcases hy with h1 | h2
        · exact Or.inl h1
        · rcases List.mem_cons.mp h2 with rfl | hr
          · exact Or.inl hmem
          · exact Or.inr hr
      · simp only [hmem, ↓reduceDIte] at hres
        have hclosed' : ∀ u ∈ insert s seen, u ≠ target ∧
            ∀ v, (∃ e ∈ r.newEvents, C.Tr u e v) →
              v ∈ insert s seen ∨ v ∈ newStepList r C eventsC statesC s ++ rest := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu_seen
          · refine ⟨heq, fun v hv ↦ Or.inr ?_⟩
            exact List.mem_append_left _ ((mem_newStepList_iff hev hst u v).mpr hv)
          · refine ⟨(hclosed u hu_seen).1, fun v hv ↦ ?_⟩
            rcases (hclosed u hu_seen).2 v hv with h1 | h2
            · exact Or.inl (Finset.mem_insert_of_mem h1)
            · rcases List.mem_cons.mp h2 with rfl | hr
              · exact Or.inl (Finset.mem_insert_self _ _)
              · exact Or.inr (List.mem_append_right _ hr)
        have ih := divDFSLoop_complete_aux hev hst target (insert s seen)
          (newStepList r C eventsC statesC s ++ rest) hclosed' hres
        intro y hy
        apply ih y
        rcases hy with h1 | h2
        · exact Or.inl (Finset.mem_insert_of_mem h1)
        · rcases List.mem_cons.mp h2 with rfl | hr
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr (List.mem_append_right _ hr)
termination_by (Fintype.card S_C - seen.card, stack.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    have hlt : seen.card < (insert s seen).card :=
      Finset.card_lt_card (Finset.ssubset_insert hmem)
    have hle : (insert s seen).card ≤ Fintype.card S_C := Finset.card_le_univ _
    omega

/-- `isDivergentBool` returns `true` iff `s` is divergent (`s ∈ C.divergence r.newEvents`). -/
theorem isDivergentBool_eq_true_iff [Fintype S_C] [DecidableEq S_C]
    {r : EventMapping E_C E_A} {C : Machine S_C E_C}
    [∀ s e s', Decidable (C.Tr s e s')]
    {eventsC : List E_C} {statesC : List S_C}
    (hev : ∀ e, e ∈ eventsC) (hst : ∀ s, s ∈ statesC) (s : S_C) :
    isDivergentBool r C eventsC statesC s = true ↔ s ∈ C.divergence r.newEvents := by
  constructor
  · intro h
    refine divDFSLoop_sound hev hst s ∅ (newStepList r C eventsC statesC s) ?_ h
    intro u hu
    exact Relation.TransGen.single ((mem_newStepList_iff hev hst s u).mp hu)
  · intro hdiv
    by_contra hfalse
    have hres : divDFSLoop r C eventsC statesC s ∅ (newStepList r C eventsC statesC s) = false :=
      Bool.eq_false_iff.mpr hfalse
    have hno := divDFSLoop_complete_aux hev hst s ∅ (newStepList r C eventsC statesC s)
      (fun u hu ↦ absurd hu (Finset.notMem_empty u)) hres
    rw [C.mem_divergence_iff] at hdiv
    obtain ⟨σ, hne, hmem, hmtr⟩ := hdiv
    cases σ with
    | nil => exact hne rfl
    | cons e es =>
      rw [LTS.MTr.cons_iff] at hmtr
      obtain ⟨s₁, htr, hmtr'⟩ := hmtr
      have hs₁_in : s₁ ∈ newStepList r C eventsC statesC s :=
        (mem_newStepList_iff hev hst s s₁).mpr ⟨e, hmem e List.mem_cons_self, htr⟩
      have hmem_es : ∀ x ∈ es, x ∈ r.newEvents :=
        fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)
      have hpath : Relation.ReflTransGen (fun x z ↦ ∃ e' ∈ r.newEvents, C.Tr x e' z) s₁ s := by
        clear hne htr hmem hs₁_in hno hres hfalse
        induction es generalizing s₁ with
        | nil =>
          obtain rfl := hmtr'.nil_eq
          exact Relation.ReflTransGen.refl
        | cons e₂ es₂ ih =>
          rw [LTS.MTr.cons_iff] at hmtr'
          obtain ⟨s₂, htr₂, hmtr₂⟩ := hmtr'
          exact Relation.ReflTransGen.head
            ⟨e₂, hmem_es e₂ List.mem_cons_self, htr₂⟩
            (ih s₂ hmtr₂ (fun x hx ↦ hmem_es x (List.mem_cons_of_mem _ hx)))
      exact hno s₁ (Or.inr hs₁_in) hpath

/-- Computable pair-level check performed at each visited pair `(s_c, s_a)` in Algorithm 1
(`alg:algB`, `main.tex:697-754`, incorporating the refusal-set and non-divergence repairs). -/
def alg1PairOK [Fintype S_A] [Fintype E_A] [Fintype S_C] [Fintype E_C]
    [DecidableEq E_A] [DecidableEq S_C]
    (r : EventMapping E_C E_A) (A : Machine S_A E_A) (C : Machine S_C E_C)
    [∀ s e s', Decidable (A.Tr s e s')] [∀ s e s', Decidable (C.Tr s e s')]
    (eventsC : List E_C) (statesC : List S_C) (p : S_C × S_A) : Bool :=
  decide (
    (∀ e_c : E_C, ∀ e_a : E_A, r.eventMap e_c = some e_a →
      (∃ s_c', C.Tr p.1 e_c s_c') → ∃ s_a', A.Tr p.2 e_a s_a') ∧
    ((∀ e_c : E_C, r.eventMap e_c = none → ∀ s_c', ¬ C.Tr p.1 e_c s_c') →
      ∀ y : E_A, (∀ e_c : E_C, r.eventMap e_c = some y → ∀ s_c', ¬ C.Tr p.1 e_c s_c') ↔
        (∀ s_a', ¬ A.Tr p.2 y s_a')) ∧
    ((¬ ∀ e_c : E_C, r.eventMap e_c = none → ∀ s_c', ¬ C.Tr p.1 e_c s_c') →
      isDivergentBool r C eventsC statesC p.1 = false))

private theorem alg1PairOK_eq_true_iff [Fintype S_A] [Fintype E_A] [Fintype S_C] [Fintype E_C]
    [DecidableEq E_A] [DecidableEq S_C]
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    [∀ s e s', Decidable (A.Tr s e s')] [∀ s e s', Decidable (C.Tr s e s')]
    {eventsC : List E_C} {statesC : List S_C}
    (hev : ∀ e, e ∈ eventsC) (hst : ∀ s, s ∈ statesC) (p : S_C × S_A) :
    alg1PairOK r A C eventsC statesC p = true ↔
      (∀ e_c e_a s_c', r.eventMap e_c = some e_a → C.Tr p.1 e_c s_c' →
        ∃ s_a', A.Tr p.2 e_a s_a') ∧
      (p.1 ∈ C.stable r.newEvents → r.absRefusal (C.refusal p.1) = A.refusal p.2) ∧
      (p.1 ∉ C.stable r.newEvents → p.1 ∉ C.divergence r.newEvents) := by
  rw [alg1PairOK, decide_eq_true_eq]
  have hstab_iff :
      p.1 ∈ C.stable r.newEvents ↔
        ∀ e_c : E_C, r.eventMap e_c = none → ∀ s_c', ¬ C.Tr p.1 e_c s_c' := by
    rw [C.mem_stable_iff]
    simp_rw [r.mem_newEvents_iff]
  have href_iff :
      r.absRefusal (C.refusal p.1) = A.refusal p.2 ↔
        ∀ y : E_A,
          (∀ e_c : E_C, r.eventMap e_c = some y → ∀ s_c', ¬ C.Tr p.1 e_c s_c') ↔
            (∀ s_a', ¬ A.Tr p.2 y s_a') := by
    rw [Set.ext_iff]
    refine forall_congr' fun y ↦ ?_
    rw [r.mem_absRefusal_iff, A.mem_refusal_iff]
    simp_rw [C.mem_refusal_iff]
  have hdiv_iff :
      isDivergentBool r C eventsC statesC p.1 = false ↔ p.1 ∉ C.divergence r.newEvents := by
    rw [Bool.eq_false_iff, ne_eq, isDivergentBool_eq_true_iff hev hst p.1]
  have hstep_iff :
      (∀ e_c : E_C, ∀ e_a : E_A, r.eventMap e_c = some e_a →
        (∃ s_c', C.Tr p.1 e_c s_c') → ∃ s_a', A.Tr p.2 e_a s_a') ↔
      (∀ e_c e_a s_c', r.eventMap e_c = some e_a → C.Tr p.1 e_c s_c' →
        ∃ s_a', A.Tr p.2 e_a s_a') :=
    ⟨fun h e_c e_a s_c' hm htr ↦ h e_c e_a hm ⟨s_c', htr⟩,
     fun h e_c e_a hm ⟨s_c', htr⟩ ↦ h e_c e_a s_c' hm htr⟩
  rw [hstep_iff, ← hstab_iff, ← href_iff, hdiv_iff]

/-- Computable list of coupled successors `(s_c', s_a', t_c', t_a')` of `(s_c, s_a)` carrying
extended concrete and abstract traces. -/
private def coupledSuccs
    (r : EventMapping E_C E_A) (A : Machine S_A E_A) (C : Machine S_C E_C)
    [∀ s e s', Decidable (A.Tr s e s')] [∀ s e s', Decidable (C.Tr s e s')]
    (eventsC : List E_C) (statesC : List S_C) (statesA : List S_A)
    (s_c : S_C) (s_a : S_A) (t_c : List E_C) (t_a : List E_A) :
    List (S_C × S_A × List E_C × List E_A) :=
  eventsC.flatMap fun e_c ↦
    match r.eventMap e_c with
    | none =>
      (statesC.filter fun s_c' ↦ decide (C.Tr s_c e_c s_c')).map fun s_c' ↦
        (s_c', s_a, t_c ++ [e_c], t_a)
    | some e_a =>
      (statesC.filter fun s_c' ↦ decide (C.Tr s_c e_c s_c')).flatMap fun s_c' ↦
        (statesA.filter fun s_a' ↦ decide (A.Tr s_a e_a s_a')).map fun s_a' ↦
          (s_c', s_a', t_c ++ [e_c], t_a ++ [e_a])

private theorem coupledSuccs_sound
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    [∀ s e s', Decidable (A.Tr s e s')] [∀ s e s', Decidable (C.Tr s e s')]
    {eventsC : List E_C} {statesC : List S_C} {statesA : List S_A}
    {c₀ s_c s_c' : S_C} {a₀ s_a s_a' : S_A}
    {t_c t_c' : List E_C} {t_a t_a' : List E_A}
    (hmtrC : C.MTr c₀ t_c s_c) (hmtrA : A.MTr a₀ t_a s_a)
    (hteq : t_a = r.concealRename t_c)
    (hreach : (s_c, s_a) ∈ CoupledReachable r A C c₀ a₀)
    (hmem : (s_c', s_a', t_c', t_a') ∈
      coupledSuccs r A C eventsC statesC statesA s_c s_a t_c t_a) :
    C.MTr c₀ t_c' s_c' ∧ A.MTr a₀ t_a' s_a' ∧ t_a' = r.concealRename t_c' ∧
      (s_c', s_a') ∈ CoupledReachable r A C c₀ a₀ := by
  simp only [coupledSuccs, List.mem_flatMap] at hmem
  obtain ⟨e_c, _, hmem⟩ := hmem
  cases hmap : r.eventMap e_c with
  | none =>
    rw [hmap] at hmem
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
    obtain ⟨u, ⟨_, htrC⟩, htuple⟩ := hmem
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj htuple
    have he_new : e_c ∈ r.newEvents := (r.mem_newEvents_iff e_c).mpr hmap
    have hstep : CoupledStep r A C (s_c, s_a) (u, s_a) := Or.inl ⟨e_c, he_new, htrC, rfl⟩
    refine ⟨hmtrC.stepR _ htrC, hmtrA, ?_, Relation.ReflTransGen.tail hreach hstep⟩
    rw [r.concealRename_append, r.concealRename_cons_new he_new, r.concealRename_nil,
      List.append_nil, hteq]
  | some e_a =>
    rw [hmap] at hmem
    obtain ⟨u, hu, hmem⟩ := List.mem_flatMap.mp hmem
    simp only [List.mem_filter, decide_eq_true_eq] at hu
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
    obtain ⟨v, ⟨_, htrA⟩, htuple⟩ := hmem
    simp only [Prod.mk.injEq] at htuple
    rcases htuple with ⟨rfl, rfl, rfl, rfl⟩
    have hstep : CoupledStep r A C (s_c, s_a) (u, v) := Or.inr ⟨e_c, e_a, hmap, hu.2, htrA⟩
    refine ⟨hmtrC.stepR _ hu.2, hmtrA.stepR _ htrA, ?_, Relation.ReflTransGen.tail hreach hstep⟩
    rw [r.concealRename_append, r.concealRename_cons_visible hmap, r.concealRename_nil, hteq]

private theorem coupledSuccs_complete
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    [∀ s e s', Decidable (A.Tr s e s')] [∀ s e s', Decidable (C.Tr s e s')]
    {eventsC : List E_C} {statesC : List S_C} {statesA : List S_A}
    (hev : ∀ e, e ∈ eventsC) (hstC : ∀ s, s ∈ statesC) (hstA : ∀ s, s ∈ statesA)
    {s_c : S_C} {s_a : S_A} (t_c : List E_C) (t_a : List E_A)
    {q : S_C × S_A} (hstep : CoupledStep r A C (s_c, s_a) q) :
    ∃ t_c' t_a', (q.1, q.2, t_c', t_a') ∈
      coupledSuccs r A C eventsC statesC statesA s_c s_a t_c t_a := by
  rcases hstep with ⟨e_c, he_new, htrC, heq⟩ | ⟨e_c, e_a, hmap, htrC, htrA⟩
  · have hmap : r.eventMap e_c = none := (r.mem_newEvents_iff e_c).mp he_new
    refine ⟨t_c ++ [e_c], t_a, ?_⟩
    simp only [coupledSuccs, List.mem_flatMap]
    refine ⟨e_c, hev e_c, ?_⟩
    rw [hmap]
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨q.1, ⟨hstC q.1, htrC⟩, by simp [heq]⟩
  · refine ⟨t_c ++ [e_c], t_a ++ [e_a], ?_⟩
    simp only [coupledSuccs, List.mem_flatMap]
    refine ⟨e_c, hev e_c, ?_⟩
    rw [hmap]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨q.1, ⟨hstC q.1, htrC⟩, q.2, ⟨hstA q.2, htrA⟩, rfl⟩

/-- Worklist DFS implementing Algorithm 1 (`alg:algB`, `main.tex:697-754`): returns `none` when
all coupled reachable pairs pass, or `some (t_c, t_a)` witnessing a counterexample trace pair. -/
private def alg1DFSLoop [Fintype S_A] [Fintype E_A] [Fintype S_C] [Fintype E_C]
    [DecidableEq S_A] [DecidableEq E_A] [DecidableEq S_C] [DecidableEq E_C]
    (r : EventMapping E_C E_A) (A : Machine S_A E_A) (C : Machine S_C E_C)
    [∀ s e s', Decidable (A.Tr s e s')] [∀ s e s', Decidable (C.Tr s e s')]
    (eventsC : List E_C) (statesC : List S_C) (statesA : List S_A)
    (seen : Finset (S_C × S_A))
    (stack : List (S_C × S_A × List E_C × List E_A)) :
    Option (List E_C × List E_A) :=
  match stack with
  | [] => none
  | (s_c, s_a, t_c, t_a) :: rest =>
    if hmem : (s_c, s_a) ∈ seen then
      alg1DFSLoop r A C eventsC statesC statesA seen rest
    else
      let _ := hmem
      if alg1PairOK r A C eventsC statesC (s_c, s_a) then
        let seen' := insert (s_c, s_a) seen
        let succs := coupledSuccs r A C eventsC statesC statesA s_c s_a t_c t_a
        alg1DFSLoop r A C eventsC statesC statesA seen' (succs ++ rest)
      else
        some (t_c, t_a)
termination_by (Fintype.card (S_C × S_A) - seen.card, stack.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    have hlt : seen.card < (insert (s_c, s_a) seen).card :=
      Finset.card_lt_card (Finset.ssubset_insert hmem)
    have hle : (insert (s_c, s_a) seen).card ≤ Fintype.card (S_C × S_A) :=
      Finset.card_le_univ _
    omega

/-- Executable, counterexample-producing DFS for Algorithm 1 (`alg:algB`, `main.tex:697-754`,
with the printed pseudocode slips repaired): returns `none` when `(c₀, a₀)` satisfies coupled
failure-divergence refinement checking, or `some (t_c, t_a)` with a concrete/abstract
counterexample trace pair. -/
def alg1DFS [Fintype S_A] [Fintype E_A] [Fintype S_C] [Fintype E_C]
    [DecidableEq S_A] [DecidableEq E_A] [DecidableEq S_C] [DecidableEq E_C]
    (r : EventMapping E_C E_A) (A : Machine S_A E_A) (C : Machine S_C E_C)
    [∀ s e s', Decidable (A.Tr s e s')] [∀ s e s', Decidable (C.Tr s e s')]
    (eventsC : List E_C) (statesC : List S_C) (statesA : List S_A)
    (c₀ : S_C) (a₀ : S_A) : Option (List E_C × List E_A) :=
  alg1DFSLoop r A C eventsC statesC statesA ∅ [(c₀, a₀, [], [])]

private theorem alg1DFSLoop_eq_none_sound [Fintype S_A] [Fintype E_A] [Fintype S_C] [Fintype E_C]
    [DecidableEq S_A] [DecidableEq E_A] [DecidableEq S_C] [DecidableEq E_C]
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    [∀ s e s', Decidable (A.Tr s e s')] [∀ s e s', Decidable (C.Tr s e s')]
    {eventsC : List E_C} {statesC : List S_C} {statesA : List S_A}
    (hev : ∀ e, e ∈ eventsC) (hstC : ∀ s, s ∈ statesC) (hstA : ∀ s, s ∈ statesA)
    (c₀ : S_C) (a₀ : S_A) (seen : Finset (S_C × S_A))
    (stack : List (S_C × S_A × List E_C × List E_A))
    (hinit : (c₀, a₀) ∈ seen ∨ ∃ t_c t_a, (c₀, a₀, t_c, t_a) ∈ stack)
    (hclosed : ∀ p ∈ seen,
      alg1PairOK r A C eventsC statesC p = true ∧
      ∀ q, CoupledStep r A C p q →
        q ∈ seen ∨ ∃ t_c t_a, (q.1, q.2, t_c, t_a) ∈ stack)
    (hres : alg1DFSLoop r A C eventsC statesC statesA seen stack = none) :
    CoupledFDCheck r A C c₀ a₀ := by
  match stack with
  | [] =>
    have h0 : (c₀, a₀) ∈ seen := by
      rcases hinit with h | ⟨_, _, h⟩
      · exact h
      · simp at h
    intro s_c s_a hreach
    have hmem : (s_c, s_a) ∈ seen := by
      have hgen : ∀ q, Relation.ReflTransGen (CoupledStep r A C) (c₀, a₀) q → q ∈ seen := by
        intro q hq
        induction hq with
        | refl => exact h0
        | tail _ hstep ihp =>
          rcases (hclosed _ ihp).2 _ hstep with h1 | ⟨_, _, h2⟩
          · exact h1
          · simp at h2
      exact hgen (s_c, s_a) hreach
    exact (alg1PairOK_eq_true_iff hev hstC (s_c, s_a)).mp (hclosed _ hmem).1
  | (s_c, s_a, t_c, t_a) :: rest =>
    rw [alg1DFSLoop] at hres
    by_cases hmem : (s_c, s_a) ∈ seen
    · simp only [hmem, ↓reduceDIte] at hres
      have hinit' : (c₀, a₀) ∈ seen ∨ ∃ t_c' t_a', (c₀, a₀, t_c', t_a') ∈ rest := by
        rcases hinit with h | ⟨tc', ta', h⟩
        · exact Or.inl h
        · rcases List.mem_cons.mp h with heq | hr
          · obtain ⟨rfl, rfl, _, _⟩ := Prod.mk.inj heq
            exact Or.inl hmem
          · exact Or.inr ⟨tc', ta', hr⟩
      have hclosed' : ∀ p ∈ seen,
          alg1PairOK r A C eventsC statesC p = true ∧
          ∀ q, CoupledStep r A C p q →
            q ∈ seen ∨ ∃ t_c' t_a', (q.1, q.2, t_c', t_a') ∈ rest := by
        intro p hp
        refine ⟨(hclosed p hp).1, fun q hq ↦ ?_⟩
        rcases (hclosed p hp).2 q hq with h1 | ⟨tc', ta', h2⟩
        · exact Or.inl h1
        · rcases List.mem_cons.mp h2 with heq | hr
          · obtain ⟨rfl, rfl, _, _⟩ := Prod.mk.inj heq
            exact Or.inl hmem
          · exact Or.inr ⟨tc', ta', hr⟩
      exact alg1DFSLoop_eq_none_sound hev hstC hstA c₀ a₀ seen rest hinit' hclosed' hres
    · simp only [hmem, ↓reduceDIte] at hres
      by_cases hok : alg1PairOK r A C eventsC statesC (s_c, s_a) = true
      · simp only [hok, ↓reduceIte] at hres
        let seen' := insert (s_c, s_a) seen
        let stack' := coupledSuccs r A C eventsC statesC statesA s_c s_a t_c t_a ++ rest
        have hinit' : (c₀, a₀) ∈ seen' ∨ ∃ t_c' t_a', (c₀, a₀, t_c', t_a') ∈ stack' := by
          rcases hinit with h | ⟨tc', ta', h⟩
          · exact Or.inl (Finset.mem_insert_of_mem h)
          · rcases List.mem_cons.mp h with heq | hr
            · obtain ⟨rfl, rfl, _, _⟩ := Prod.mk.inj heq
              exact Or.inl (Finset.mem_insert_self _ _)
            · exact Or.inr ⟨tc', ta', List.mem_append_right _ hr⟩
        have hclosed' : ∀ p ∈ seen',
            alg1PairOK r A C eventsC statesC p = true ∧
            ∀ q, CoupledStep r A C p q →
              q ∈ seen' ∨ ∃ t_c' t_a', (q.1, q.2, t_c', t_a') ∈ stack' := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp_seen
          · refine ⟨hok, fun q hq ↦ Or.inr ?_⟩
            obtain ⟨tc', ta', hmem'⟩ :=
              coupledSuccs_complete hev hstC hstA t_c t_a hq
            exact ⟨tc', ta', List.mem_append_left _ hmem'⟩
          · refine ⟨(hclosed p hp_seen).1, fun q hq ↦ ?_⟩
            rcases (hclosed p hp_seen).2 q hq with h1 | ⟨tc', ta', h2⟩
            · exact Or.inl (Finset.mem_insert_of_mem h1)
            · rcases List.mem_cons.mp h2 with heq | hr
              · obtain ⟨rfl, rfl, _, _⟩ := Prod.mk.inj heq
                exact Or.inl (Finset.mem_insert_self _ _)
              · exact Or.inr ⟨tc', ta', List.mem_append_right _ hr⟩
        exact alg1DFSLoop_eq_none_sound hev hstC hstA c₀ a₀ seen' stack' hinit' hclosed' hres
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hres
        cases hres
termination_by (Fintype.card (S_C × S_A) - seen.card, stack.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    have hlt : seen.card < (insert (s_c, s_a) seen).card :=
      Finset.card_lt_card (Finset.ssubset_insert hmem)
    have hle : (insert (s_c, s_a) seen).card ≤ Fintype.card (S_C × S_A) :=
      Finset.card_le_univ _
    omega

private theorem alg1DFSLoop_eq_some_sound [Fintype S_A] [Fintype E_A] [Fintype S_C] [Fintype E_C]
    [DecidableEq S_A] [DecidableEq E_A] [DecidableEq S_C] [DecidableEq E_C]
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    [∀ s e s', Decidable (A.Tr s e s')] [∀ s e s', Decidable (C.Tr s e s')]
    {eventsC : List E_C} {statesC : List S_C} {statesA : List S_A}
    (hev : ∀ e, e ∈ eventsC) (hstC : ∀ s, s ∈ statesC)
    (c₀ : S_C) (a₀ : S_A) (seen : Finset (S_C × S_A))
    (stack : List (S_C × S_A × List E_C × List E_A))
    (hstack : ∀ item ∈ stack,
      C.MTr c₀ item.2.2.1 item.1 ∧ A.MTr a₀ item.2.2.2 item.2.1 ∧
      item.2.2.2 = r.concealRename item.2.2.1 ∧
      (item.1, item.2.1) ∈ CoupledReachable r A C c₀ a₀)
    {t_c : List E_C} {t_a : List E_A}
    (hres : alg1DFSLoop r A C eventsC statesC statesA seen stack = some (t_c, t_a)) :
    t_a = r.concealRename t_c ∧ ∃ s_c s_a,
      C.MTr c₀ t_c s_c ∧ A.MTr a₀ t_a s_a ∧
      (s_c, s_a) ∈ CoupledReachable r A C c₀ a₀ ∧
      ¬ ((∀ e_c e_a s_c', r.eventMap e_c = some e_a → C.Tr s_c e_c s_c' →
            ∃ s_a', A.Tr s_a e_a s_a') ∧
          (s_c ∈ C.stable r.newEvents → r.absRefusal (C.refusal s_c) = A.refusal s_a) ∧
          (s_c ∉ C.stable r.newEvents → s_c ∉ C.divergence r.newEvents)) := by
  match stack with
  | [] => simp [alg1DFSLoop] at hres
  | (s_c, s_a, tc₀, ta₀) :: rest =>
    rw [alg1DFSLoop] at hres
    by_cases hmem : (s_c, s_a) ∈ seen
    · simp only [hmem, ↓reduceDIte] at hres
      exact alg1DFSLoop_eq_some_sound hev hstC c₀ a₀ seen rest
        (fun item hi ↦ hstack item (List.mem_cons_of_mem _ hi)) hres
    · simp only [hmem, ↓reduceDIte] at hres
      by_cases hok : alg1PairOK r A C eventsC statesC (s_c, s_a) = true
      · simp only [hok, ↓reduceIte] at hres
        refine alg1DFSLoop_eq_some_sound hev hstC c₀ a₀ (insert (s_c, s_a) seen)
          (coupledSuccs r A C eventsC statesC statesA s_c s_a tc₀ ta₀ ++ rest) ?_ hres
        intro item hi
        rcases List.mem_append.mp hi with hs | hr
        · obtain ⟨hmC, hmA, hteq, hreach⟩ := hstack (s_c, s_a, tc₀, ta₀) List.mem_cons_self
          exact coupledSuccs_sound hmC hmA hteq hreach hs
        · exact hstack item (List.mem_cons_of_mem _ hr)
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hres
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        obtain ⟨hmC, hmA, hteq, hreach⟩ := hstack (s_c, s_a, tc₀, ta₀) List.mem_cons_self
        refine ⟨hteq, s_c, s_a, hmC, hmA, hreach, fun hpair ↦ ?_⟩
        exact hok ((alg1PairOK_eq_true_iff hev hstC (s_c, s_a)).mpr hpair)
termination_by (Fintype.card (S_C × S_A) - seen.card, stack.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    have hlt : seen.card < (insert (s_c, s_a) seen).card :=
      Finset.card_lt_card (Finset.ssubset_insert hmem)
    have hle : (insert (s_c, s_a) seen).card ≤ Fintype.card (S_C × S_A) :=
      Finset.card_le_univ _
    omega

/-- **Equivalence of executable Algorithm 1 DFS and `CoupledFDCheck`** (`alg:algB`,
`main.tex:697-754`): `alg1DFS` returns `none` iff `CoupledFDCheck` holds. -/
theorem alg1DFS_eq_none_iff_coupledFDCheck [Fintype S_A] [Fintype E_A] [Fintype S_C] [Fintype E_C]
    [DecidableEq S_A] [DecidableEq E_A] [DecidableEq S_C] [DecidableEq E_C]
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    [∀ s e s', Decidable (A.Tr s e s')] [∀ s e s', Decidable (C.Tr s e s')]
    {eventsC : List E_C} {statesC : List S_C} {statesA : List S_A}
    (hev : ∀ e, e ∈ eventsC) (hstC : ∀ s, s ∈ statesC) (hstA : ∀ s, s ∈ statesA)
    (c₀ : S_C) (a₀ : S_A) :
    alg1DFS r A C eventsC statesC statesA c₀ a₀ = none ↔ CoupledFDCheck r A C c₀ a₀ := by
  constructor
  · intro hnone
    exact alg1DFSLoop_eq_none_sound hev hstC hstA c₀ a₀ ∅ [(c₀, a₀, [], [])]
      (Or.inr ⟨[], [], List.mem_cons_self⟩)
      (fun p hp ↦ absurd hp (Finset.notMem_empty p)) hnone
  · intro hchk
    by_contra hne
    cases hres : alg1DFS r A C eventsC statesC statesA c₀ a₀ with
    | none => exact hne hres
    | some cex =>
      obtain ⟨_, s_c, s_a, _, _, hreach, hbad⟩ :=
        alg1DFSLoop_eq_some_sound hev hstC c₀ a₀ ∅ [(c₀, a₀, [], [])]
          (fun item hi ↦ by
            simp only [List.mem_singleton] at hi
            subst hi
            exact ⟨.refl, .refl, r.concealRename_nil.symm, Relation.ReflTransGen.refl⟩)
          hres
      exact hbad (hchk s_c s_a hreach)

/-- **Soundness of `alg1DFS`** (`alg:algB`, `main.tex:697-754`): when `alg1DFS` returns `none`,
`A ⊑_t C`, `A ⊑_f C`, and no reachable state of `C` is divergent. -/
theorem alg1DFS_sound [Fintype S_A] [Fintype E_A] [Fintype S_C] [Fintype E_C]
    [DecidableEq S_A] [DecidableEq E_A] [DecidableEq S_C] [DecidableEq E_C]
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    [∀ s e s', Decidable (A.Tr s e s')] [∀ s e s', Decidable (C.Tr s e s')]
    {eventsC : List E_C} {statesC : List S_C} {statesA : List S_A}
    (hev : ∀ e, e ∈ eventsC) (hstC : ∀ s, s ∈ statesC) (hstA : ∀ s, s ∈ statesA)
    {c₀ : S_C} {a₀ : S_A} (hinitC : C.init = {c₀}) (hinitA : A.init = {a₀})
    (hres : alg1DFS r A C eventsC statesC statesA c₀ a₀ = none) :
    TraceRefines r A C ∧ FailureRefines r A C ∧
      ∀ s, C.CanReachInit s → s ∉ C.divergence r.newEvents :=
  coupledFDCheck_sound hinitC hinitA
    ((alg1DFS_eq_none_iff_coupledFDCheck hev hstC hstA c₀ a₀).mp hres)

/-- **Counterexample specification of `alg1DFS`** (`alg:algB`, `main.tex:680, 697-754`):
when `alg1DFS` returns `some (t_c, t_a)`, `(t_c, t_a)` is a valid concrete/abstract trace pair
reaching a coupled pair violating `CoupledFDCheck`; if `A` is deterministic with `A.init = {a₀}`
and `C.init = {c₀}`, this witnesses `¬ FailureDivergenceRefines r A C`. -/
theorem alg1DFS_counterexample_spec [Fintype S_A] [Fintype E_A] [Fintype S_C] [Fintype E_C]
    [DecidableEq S_A] [DecidableEq E_A] [DecidableEq S_C] [DecidableEq E_C]
    {r : EventMapping E_C E_A} {A : Machine S_A E_A} {C : Machine S_C E_C}
    [∀ s e s', Decidable (A.Tr s e s')] [∀ s e s', Decidable (C.Tr s e s')]
    {eventsC : List E_C} {statesC : List S_C} {statesA : List S_A}
    (hev : ∀ e, e ∈ eventsC) (hstC : ∀ s, s ∈ statesC)
    {c₀ : S_C} {a₀ : S_A} {t_c : List E_C} {t_a : List E_A}
    (hres : alg1DFS r A C eventsC statesC statesA c₀ a₀ = some (t_c, t_a)) :
    t_a = r.concealRename t_c ∧
    (∃ s_c s_a, C.MTr c₀ t_c s_c ∧ A.MTr a₀ t_a s_a ∧
      (s_c, s_a) ∈ CoupledReachable r A C c₀ a₀ ∧
      ¬ ((∀ e_c e_a s_c', r.eventMap e_c = some e_a → C.Tr s_c e_c s_c' →
            ∃ s_a', A.Tr s_a e_a s_a') ∧
          (s_c ∈ C.stable r.newEvents → r.absRefusal (C.refusal s_c) = A.refusal s_a) ∧
          (s_c ∉ C.stable r.newEvents → s_c ∉ C.divergence r.newEvents))) ∧
    (A.toLTS.Deterministic → C.init = {c₀} → A.init = {a₀} →
      ¬ FailureDivergenceRefines r A C) := by
  obtain ⟨hteq, s_c, s_a, hmC, hmA, hreach, hbad⟩ :=
    alg1DFSLoop_eq_some_sound hev hstC c₀ a₀ ∅ [(c₀, a₀, [], [])]
      (fun item hi ↦ by
        simp only [List.mem_singleton] at hi
        subst hi
        exact ⟨.refl, .refl, r.concealRename_nil.symm, Relation.ReflTransGen.refl⟩)
      hres
  refine ⟨hteq, ⟨s_c, s_a, hmC, hmA, hreach, hbad⟩, fun hdet hinitC hinitA hfd ↦ ?_⟩
  exact hbad (coupledFDCheck_complete hdet hinitC hinitA hfd s_c s_a hreach)

end Papers.arxiv_2505_19069
