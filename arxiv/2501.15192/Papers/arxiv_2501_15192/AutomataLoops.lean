module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A polynomial-time
   algorithm for the automatic Baire property", arXiv:2501.15192,
   https://arxiv.org/abs/2501.15192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Cslib.Computability.Languages.RegularLanguage
public import Papers.arxiv_2501_15192.CantorSpace
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation

/-!
# Deterministic Automata, Loops, and Loop-Completing Decomposition

Formalization of Section 2.1 of Ludwig Staiger, *A Polynomial-Time Algorithm for the Automatic
Baire Property* (`arXiv:2501.15192`), built directly on `Cslib.Automata.DA`,
`Cslib.Automata.DA.Muller`, `Cslib.Automata.DA.Buchi`, and `Cslib.ωLanguage`.

## Main definitions

* `Papers.arxiv_2501_15192.mullerLang`: Muller acceptance language `L(A, T)`.
* `Papers.arxiv_2501_15192.buchiLang`: Büchi acceptance language `L(A, T)`.
* `Papers.arxiv_2501_15192.IsMullerRegular`: regularity via a finite deterministic Muller
  automaton (Section 2.1).
* `Papers.arxiv_2501_15192.loopSet`: the set `LOOP_A` of loops (`Inf(A; ξ)`).
* `Papers.arxiv_2501_15192.reachLang`: `U_s = {w | δ(s₀, w) = s}`.
* `Papers.arxiv_2501_15192.loopCompleting`: `(s; Z)`-loop-completing words `V_{(s; Z)}`.

## Main results

* `Papers.arxiv_2501_15192.mem_loopSet_iff`: exact graph-theoretic characterization of
  `LOOP_A` (requiring paths to remain within `Z`).
* `Papers.arxiv_2501_15192.loop_characterization_requires_staying_in_Z`: counterexample
  showing why intermediate states must remain inside `Z` (Section 2.1, lines 162–167).
* `Papers.arxiv_2501_15192.mullerLang_boolOp`, `mullerLang_le_iff`: Lemma 1 (`l.boolop`).
* `Papers.arxiv_2501_15192.isPrefixFree_loopCompleting`, `isRegular_reachLang`,
  `isRegular_loopCompleting`, `pref_loopCompleting_omegaPow`: properties of `U_s` and
  `V_{(s; Z)}`.
* `Papers.arxiv_2501_15192.mullerLang_eq_iSup_decomp`: Lemma 2 (`l.decomp`).
* `Papers.arxiv_2501_15192.IsMullerRegular.isRegular`: every finite deterministic Muller
  language is `Cslib.ωLanguage.IsRegular`.
-/

public section

namespace Papers.arxiv_2501_15192

open Cslib Cslib.Automata Cslib.ωSequence Cslib.ωLanguage Set Filter
open scoped Computability

variable {S X : Type*}

/-! ### List-prefix helpers -/

private theorem take_eq_of_prefix {α : Type*} {u v : List α} (h : u <+: v) :
    v.take u.length = u := by
  rcases h with ⟨t, rfl⟩
  simp

private theorem prefix_append_iff' {α : Type*} {w u v : List α} :
    w <+: u ++ v ↔ w <+: u ∨ ∃ v', v' <+: v ∧ w = u ++ v' := by
  constructor
  · rintro ⟨t, ht⟩
    by_cases hlen : w.length ≤ u.length
    · refine Or.inl ⟨u.drop w.length, ?_⟩
      have htake : (w ++ t).take w.length = (u ++ v).take w.length :=
        congrArg (List.take w.length) ht
      rw [List.take_left, List.take_append_of_le_length hlen] at htake
      have htd := List.take_append_drop w.length u
      rwa [← htake] at htd
    · have hge : u.length ≤ w.length := by omega
      have htake : (w ++ t).take u.length = (u ++ v).take u.length :=
        congrArg (List.take u.length) ht
      rw [List.take_left, List.take_append_of_le_length hge] at htake
      refine Or.inr ⟨w.drop u.length, ⟨t, ?_⟩, ?_⟩
      · have hdrop : (w ++ t).drop u.length = (u ++ v).drop u.length :=
          congrArg (List.drop u.length) ht
        rw [List.drop_left, List.drop_append_of_le_length hge] at hdrop
        exact hdrop
      · have htd := List.take_append_drop u.length w
        rw [htake] at htd
        exact htd.symm
  · rintro (⟨t, rfl⟩ | ⟨v', ⟨t, rfl⟩, rfl⟩)
    · exact ⟨t ++ v, by rw [List.append_assoc]⟩
    · exact ⟨t, by rw [List.append_assoc]⟩

private theorem prefix_singleton_iff' {α : Type*} {w : List α} {x : α} :
    w <+: [x] ↔ w = [] ∨ w = [x] := by
  constructor
  · rintro ⟨t, ht⟩
    cases w with
    | nil => exact Or.inl rfl
    | cons a as =>
      simp only [List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨rfl, hnil⟩
      exact Or.inr (by simp [List.append_eq_nil_iff.mp hnil])
  · rintro (rfl | rfl)
    · exact List.nil_prefix
    · exact List.prefix_refl [x]

private theorem flts_mtr_cons {Q L : Type*} (f : FLTS Q L) (q : Q) (x : L) (xs : List L) :
    f.mtr q (x :: xs) = f.mtr (f.tr q x) xs := by
  have h := FLTS.mtr_append_eq (flts := f) (s := q) (μs1 := [x]) (μs2 := xs)
  have h1 : f.mtr q [x] = f.tr q x := by
    simpa [FLTS.mtr_nil_eq] using FLTS.mtr_concat_eq (flts := f) (s := q) (μs := []) (μ := x)
  simpa [h1] using h

/-! ### Basic run lemmas and Muller / Büchi acceptance -/

/-- The `ω`-language accepted by a deterministic automaton `A` with Muller table `T`. -/
def mullerLang (A : DA S X) (T : Set (Set S)) : ωLanguage X :=
  ωAcceptor.language (DA.Muller.mk A T)

theorem mem_mullerLang {A : DA S X} {T : Set (Set S)} {ξ : ωSequence X} :
    ξ ∈ mullerLang A T ↔ (A.run ξ).infOcc ∈ T :=
  Iff.rfl

theorem mullerLang_eq (M : DA.Muller S X) :
    mullerLang M.toDA M.accept = ωAcceptor.language M := by
  rfl

/-- The `ω`-language accepted by a deterministic automaton `A` with Büchi set `T`. -/
def buchiLang (A : DA S X) (T : Set S) : ωLanguage X :=
  ωAcceptor.language (DA.Buchi.mk A T)

theorem mem_buchiLang {A : DA S X} {T : Set S} {ξ : ωSequence X} :
    ξ ∈ buchiLang A T ↔ ∃ᶠ k in atTop, A.run ξ k ∈ T :=
  Iff.rfl

theorem buchiLang_eq (B : DA.Buchi S X) : buchiLang B.toDA B.accept = ωAcceptor.language B := by
  rfl

/-- For a finite state space, Büchi acceptance is equivalent to `Inf(A; ξ) ∩ T ≠ ∅`. -/
theorem mem_buchiLang_iff_infOcc [Finite S] {A : DA S X} {T : Set S} {ξ : ωSequence X} :
    ξ ∈ buchiLang A T ↔ ((A.run ξ).infOcc ∩ T).Nonempty := by
  rw [mem_buchiLang, frequently_in_finite_type]
  constructor
  · rintro ⟨s, hsT, hsInf⟩
    exact ⟨s, hsInf, hsT⟩
  · rintro ⟨s, hsInf, hsT⟩
    exact ⟨s, hsT, hsInf⟩

/-- An `ω`-language is Muller-regular (Section 2.1) if it is accepted by some finite
deterministic Muller automaton. -/
def IsMullerRegular (F : ωLanguage X) : Prop :=
  ∃ (S : Type) (_ : Finite S) (A : DA.Muller S X), ωAcceptor.language A = F

theorem isMullerRegular_iff {F : ωLanguage X} :
    IsMullerRegular F ↔
      ∃ (S : Type) (_ : Finite S) (A : DA.Muller S X), ωAcceptor.language A = F := by
  rfl

/-- Re-running from a shifted start state. -/
def shiftStart (A : DA S X) (s : S) : DA S X :=
  { toFLTS := A.toFLTS, start := s }

theorem shiftStart_start (A : DA S X) (s : S) : (shiftStart A s).start = s := by rfl

theorem shiftStart_mtr (A : DA S X) (s t : S) (w : List X) :
    (shiftStart A s).mtr t w = A.mtr t w := by rfl

theorem shiftStart_tr (A : DA S X) (s t : S) (x : X) :
    (shiftStart A s).tr t x = A.tr t x := by rfl

theorem mtr_extract_eq_run_add (A : DA S X) (ξ : ωSequence X) {m n : ℕ} (hmn : m ≤ n) :
    A.mtr (A.run ξ m) (ξ.extract m n) = A.run ξ n := by
  have h1 : A.mtr A.start (ξ.extract 0 m ++ ξ.extract m n) = A.run ξ n := by
    rw [append_extract_extract (Nat.zero_le m) hmn, DA.mtr_extract_eq_run]
  rw [FLTS.mtr_append_eq, DA.mtr_extract_eq_run] at h1
  exact h1

theorem run_append_left (A : DA S X) (w : List X) (η : ωSequence X) {k : ℕ}
    (hk : k ≤ w.length) : A.run (w ++ω η) k = A.mtr A.start (w.take k) := by
  rw [← DA.mtr_extract_eq_run, extract_eq_take, take_append_le hk]

theorem run_append_right (A : DA S X) (w : List X) (η : ωSequence X) (k : ℕ) :
    A.run (w ++ω η) (w.length + k) = (shiftStart A (A.mtr A.start w)).run η k := by
  induction k with
  | zero =>
    simpa [shiftStart] using run_append_left A w η le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, DA.run_succ, DA.run_succ, ih, get_append_right]
    rfl

theorem infOcc_append (A : DA S X) (w : List X) (η : ωSequence X) :
    (A.run (w ++ω η)).infOcc = ((shiftStart A (A.mtr A.start w)).run η).infOcc := by
  ext s
  simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop]
  constructor
  · intro h n
    obtain ⟨m, hm, hms⟩ := h (w.length + n)
    refine ⟨m - w.length, by omega, ?_⟩
    have hm_eq : w.length + (m - w.length) = m := by omega
    rw [← run_append_right, hm_eq]
    exact hms
  · intro h n
    obtain ⟨m, hm, hms⟩ := h n
    refine ⟨w.length + m, by omega, ?_⟩
    rw [run_append_right]
    exact hms

theorem mtr_cons (A : DA S X) (s : S) (x : X) (w : List X) :
    A.mtr s (x :: w) = A.mtr (A.tr s x) w :=
  flts_mtr_cons A.toFLTS s x w

/-- For a finite automaton, `Inf(A; ξ)` is always nonempty. -/
theorem infOcc_nonempty [Finite S] (A : DA S X) (ξ : ωSequence X) :
    ((A.run ξ).infOcc).Nonempty := by
  have hfreq : ∃ᶠ k in atTop, A.run ξ k ∈ (Set.univ : Set S) := by
    rw [Filter.frequently_atTop]
    exact fun n => ⟨n, le_rfl, trivial⟩
  obtain ⟨s, -, hs⟩ := frequently_in_finite_type.mp hfreq
  exact ⟨s, hs⟩

/-- For a finite automaton, every run eventually stays inside `Inf(A; ξ)`. -/
theorem eventually_run_mem_infOcc [Finite S] (A : DA S X) (ξ : ωSequence X) :
    ∃ N : ℕ, ∀ n ≥ N, A.run ξ n ∈ (A.run ξ).infOcc := by
  have hfin : ((A.run ξ).infOccᶜ : Set S).Finite := Set.toFinite _
  have hnot : ∀ s ∈ (A.run ξ).infOccᶜ, ∃ N : ℕ, ∀ n ≥ N, A.run ξ n ≠ s := by
    intro s hs
    simp only [Set.mem_compl_iff, ωSequence.infOcc, Set.mem_ofPred_eq,
      Filter.frequently_atTop, not_forall, not_exists, not_and] at hs
    exact hs
  choose f hf using hnot
  classical
  let finsetC := hfin.toFinset
  refine ⟨finsetC.sup (fun s => if hs : s ∈ (A.run ξ).infOccᶜ then f s hs else 0), fun n hn => ?_⟩
  by_contra hnotmem
  have hmem : A.run ξ n ∈ finsetC := hfin.mem_toFinset.mpr hnotmem
  have hle : f (A.run ξ n) hnotmem ≤
      finsetC.sup (fun s => if hs : s ∈ (A.run ξ).infOccᶜ then f s hs else 0) := by
    have hsup := Finset.le_sup (f := fun s => if hs : s ∈ (A.run ξ).infOccᶜ then f s hs else 0) hmem
    simpa [hnotmem] using hsup
  exact hf (A.run ξ n) hnotmem n (hle.trans hn) rfl

/-- Characterization of `Inf(A; ξ)` as the intersection over prefixes
(Section 2.1, lines 159–160). -/
theorem infOcc_eq_iInter_prefixes (A : DA S X) (ξ : ωSequence X) :
    (A.run ξ).infOcc = ⋂ n : ℕ, { s : S | ∃ m : ℕ, n < m ∧ A.mtr A.start (ξ.take m) = s } := by
  ext s
  simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Set.mem_iInter, Filter.frequently_atTop]
  constructor
  · intro h n
    obtain ⟨m, hm, hms⟩ := h (n + 1)
    refine ⟨m, by omega, ?_⟩
    rw [← extract_eq_take, DA.mtr_extract_eq_run]
    exact hms
  · intro h n
    obtain ⟨m, hm, hms⟩ := h n
    refine ⟨m, by omega, ?_⟩
    rw [← DA.mtr_extract_eq_run, extract_eq_take]
    exact hms

/-! ### Loops (`LOOP_A`) -/

/-- The set `LOOP_A = {Inf(A; ξ) | ξ ∈ X^ω}` of loops (essential sets) of an automaton `A`. -/
def loopSet (A : DA S X) : Set (Set S) :=
  { Z | ∃ ξ : ωSequence X, (A.run ξ).infOcc = Z }

theorem mem_loopSet {A : DA S X} {Z : Set S} :
    Z ∈ loopSet A ↔ ∃ ξ : ωSequence X, (A.run ξ).infOcc = Z :=
  Iff.rfl

/-- The set of states visited along the prefixes of `v` starting from `s`. -/
def visitedStates (A : DA S X) (s : S) (v : List X) : Set S :=
  { t : S | ∃ v' : List X, v' <+: v ∧ A.mtr s v' = t }

theorem mem_visitedStates {A : DA S X} {s t : S} {v : List X} :
    t ∈ visitedStates A s v ↔ ∃ v' : List X, v' <+: v ∧ A.mtr s v' = t :=
  Iff.rfl

theorem mem_visitedStates_self (A : DA S X) (s : S) (v : List X) :
    s ∈ visitedStates A s v :=
  ⟨[], List.nil_prefix, FLTS.mtr_nil_eq⟩

theorem mem_visitedStates_end (A : DA S X) (s : S) (v : List X) :
    A.mtr s v ∈ visitedStates A s v :=
  ⟨v, List.prefix_refl v, rfl⟩

theorem visitedStates_append (A : DA S X) (s : S) (u v : List X) :
    visitedStates A s (u ++ v) = visitedStates A s u ∪ visitedStates A (A.mtr s u) v := by
  ext t
  simp only [visitedStates, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [prefix_append_iff'] at hw
    rcases hw with hw | ⟨v', hv', rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨v', hv', (FLTS.mtr_append_eq).symm⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨v', hv', rfl⟩)
    · exact ⟨w, hw.trans (List.prefix_append u v), rfl⟩
    · rcases hv' with ⟨t', rfl⟩
      exact ⟨u ++ v', ⟨t', by rw [List.append_assoc]⟩, FLTS.mtr_append_eq⟩

theorem visitedStates_subset_of_prefix (A : DA S X) (s : S) {u v : List X} (h : u <+: v) :
    visitedStates A s u ⊆ visitedStates A s v := by
  rintro t ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans h, rfl⟩

/-- Infinite periodic repetition of a nonempty finite word `c`. -/
private def repeatWord (c : List X) (hc : c ≠ []) : ωSequence X :=
  ωSequence.mk fun n => c[n % c.length]'(Nat.mod_lt n (List.length_pos_of_ne_nil hc))

private theorem repeatWord_eq_append (c : List X) (hc : c ≠ []) :
    repeatWord c hc = c ++ω repeatWord c hc := by
  ext n
  by_cases h : n < c.length
  · rw [get_append_left n c _ h]
    change c[n % c.length]'(Nat.mod_lt n (List.length_pos_of_ne_nil hc)) = c[n]
    simp [Nat.mod_eq_of_lt h]
  · have hge : c.length ≤ n := by omega
    have hneq : n = c.length + (n - c.length) := by omega
    conv_rhs => rw [hneq]
    rw [get_append_right]
    change c[n % c.length]'(Nat.mod_lt n (List.length_pos_of_ne_nil hc)) =
      c[(n - c.length) % c.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hc))
    have hmod : n % c.length = (n - c.length) % c.length := by
      conv_lhs => rw [hneq]
      rw [Nat.add_mod_left]
    simp [hmod]

private theorem run_repeatWord (A : DA S X) (s : S) (c : List X) (hc : c ≠ [])
    (hloop : A.mtr s c = s) (n : ℕ) :
    (shiftStart A s).run (repeatWord c hc) n = A.mtr s (c.take (n % c.length)) := by
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc
  have hstep : ∀ q r : ℕ, r < c.length →
      (shiftStart A s).run (repeatWord c hc) (q * c.length + r) = A.mtr s (c.take r) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      rw [Nat.zero_mul, Nat.zero_add, repeatWord_eq_append c hc]
      exact run_append_left (shiftStart A s) c (repeatWord c hc) (Nat.le_of_lt hr)
    | succ q ih =>
      intro r hr
      have heq : (q + 1) * c.length + r = c.length + (q * c.length + r) := by ring
      rw [heq, repeatWord_eq_append c hc, run_append_right]
      have hshift : shiftStart (shiftStart A s) ((shiftStart A s).mtr (shiftStart A s).start c) =
          shiftStart A s := by
        simp [shiftStart, hloop]
      rw [hshift]
      exact ih r hr
  have hdiv : n = (n / c.length) * c.length + n % c.length := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n c.length).symm
  conv_lhs => rw [hdiv]
  exact hstep (n / c.length) (n % c.length) (Nat.mod_lt n hpos)

/-- Repeating a nonempty cycle `c` at `s` produces an infinite word whose `infOcc` is
exactly `visitedStates A s c`. -/
private theorem infOcc_repeatWord (A : DA S X) (s : S) (c : List X)
    (hc : c ≠ []) (hloop : A.mtr s c = s) :
    ((shiftStart A s).run (repeatWord c hc)).infOcc = visitedStates A s c := by
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc
  ext t
  simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop, visitedStates]
  constructor
  · intro h
    obtain ⟨n, -, hn⟩ := h 0
    rw [run_repeatWord A s c hc hloop n] at hn
    exact ⟨c.take (n % c.length), List.take_prefix _ _, hn⟩
  · rintro ⟨v', hv', rfl⟩
    intro N
    by_cases hlen : v'.length < c.length
    · refine ⟨(N / c.length + 1) * c.length + v'.length, ?_, ?_⟩
      · have hmod := Nat.div_add_mod N c.length
        have hlt := Nat.mod_lt N hpos
        nlinarith
      · rw [run_repeatWord A s c hc hloop]
        have hmod : ((N / c.length + 1) * c.length + v'.length) % c.length = v'.length := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlen]
        rw [hmod, take_eq_of_prefix hv']
    · have hveq : v' = c := by
        have hle := hv'.length_le
        have heq : v'.length = c.length := by omega
        have ht := take_eq_of_prefix hv'
        rw [heq, List.take_length] at ht
        exact ht.symm
      rw [hveq, hloop]
      refine ⟨(N + 1) * c.length, by nlinarith, ?_⟩
      rw [run_repeatWord A s c hc hloop, Nat.mul_mod_left]
      simp [FLTS.mtr_nil_eq]

/-- Helper: given a finite nonempty set `Z` strongly connected *within `Z`* by nonempty words,
there is a nonempty cycle from any `s ∈ Z` visiting precisely `Z`. -/
private theorem exists_cycle_visiting (A : DA S X) {Z : Set S} (hZfin : Z.Finite) {s : S}
    (hs : s ∈ Z)
    (hconn : ∀ a ∈ Z, ∀ b ∈ Z, ∃ w : List X, w ≠ [] ∧ A.mtr a w = b ∧
      ∀ w', w' <+: w → A.mtr a w' ∈ Z) :
    ∃ c : List X, c ≠ [] ∧ A.mtr s c = s ∧ visitedStates A s c = Z := by
  classical
  let L : List S := hZfin.toFinset.toList
  have hmemL : ∀ z, z ∈ L ↔ z ∈ Z := fun z => by simp [L]
  have hwalk : ∀ (targets : List S), (∀ z ∈ targets, z ∈ Z) →
      ∀ a ∈ Z, ∃ w : List X, A.mtr a w ∈ Z ∧ visitedStates A a w ⊆ Z ∧
        ∀ z ∈ targets, z ∈ visitedStates A a w := by
    intro targets
    induction targets with
    | nil =>
      intro _ a ha
      exact ⟨[], by simpa [FLTS.mtr_nil_eq] using ha,
        by rintro t ⟨v', hv', rfl⟩; simp [List.prefix_nil.mp hv', FLTS.mtr_nil_eq, ha],
        fun _ h => absurd h List.not_mem_nil⟩
    | cons z zs ih =>
      intro htz a ha
      have hz : z ∈ Z := htz z List.mem_cons_self
      obtain ⟨w₁, -, hw₁end, hw₁in⟩ := hconn a ha z hz
      obtain ⟨w₂, hw₂end, hw₂in, hw₂vis⟩ :=
        ih (fun y hy => htz y (List.mem_cons_of_mem z hy)) z hz
      refine ⟨w₁ ++ w₂, ?_, ?_, ?_⟩
      · rw [FLTS.mtr_append_eq, hw₁end]; exact hw₂end
      · rw [visitedStates_append, hw₁end]
        refine Set.union_subset ?_ hw₂in
        rintro t ⟨v', hv', rfl⟩
        exact hw₁in v' hv'
      · intro y hy
        rw [visitedStates_append, hw₁end]
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inl (hw₁end ▸ mem_visitedStates_end A a w₁)
        · exact Or.inr (hw₂vis y hy')
  obtain ⟨w₁, hw₁end, hw₁sub, hw₁vis⟩ := hwalk L (fun z hz => (hmemL z).mp hz) s hs
  obtain ⟨w₂, hw₂ne, hw₂end, hw₂in⟩ := hconn (A.mtr s w₁) hw₁end s hs
  refine ⟨w₁ ++ w₂, List.append_ne_nil_of_right_ne_nil w₁ hw₂ne, ?_, ?_⟩
  · rw [FLTS.mtr_append_eq, hw₂end]
  · apply Set.Subset.antisymm
    · rw [visitedStates_append]
      refine Set.union_subset hw₁sub ?_
      rintro t ⟨v', hv', rfl⟩
      exact hw₂in v' hv'
    · intro z hz
      rw [visitedStates_append]
      exact Or.inl (hw₁vis z ((hmemL z).mpr hz))

/-- **Exact characterization of `LOOP_A`** (repairing the prose omission in Section 2.1,
lines 162–167): for a finite deterministic automaton `A`, `Z ∈ LOOP_A` if and only if `Z` is
reachable from `s₀` and every pair `s, s' ∈ Z` is connected by a nonempty word whose
intermediate states all stay in `Z`. -/
theorem mem_loopSet_iff [Finite S] {A : DA S X} {Z : Set S} :
    Z ∈ loopSet A ↔
      (∃ u : List X, A.mtr A.start u ∈ Z) ∧
      (∀ s ∈ Z, ∀ s' ∈ Z, ∃ w : List X, w ≠ [] ∧ A.mtr s w = s' ∧
        ∀ w', w' <+: w → A.mtr s w' ∈ Z) := by
  constructor
  · rintro ⟨ξ, rfl⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ := infOcc_nonempty A ξ
      obtain ⟨k, -, hk⟩ := Filter.frequently_atTop.mp hz 0
      exact ⟨ξ.take k, by rw [← extract_eq_take, DA.mtr_extract_eq_run]; exact hk ▸ hz⟩
    · intro s hs s' hs'
      obtain ⟨N, hN⟩ := eventually_run_mem_infOcc A ξ
      obtain ⟨m, hmN, hms⟩ := Filter.frequently_atTop.mp hs N
      obtain ⟨n, hnm, hns'⟩ := Filter.frequently_atTop.mp hs' (m + 1)
      refine ⟨ξ.extract m n, ?_, ?_, ?_⟩
      · intro hnil
        have hlen := congrArg List.length hnil
        simp only [length_extract, List.length_nil] at hlen
        omega
      · rw [← hms, mtr_extract_eq_run_add A ξ (by omega)]
        exact hns'
      · intro w' hw'
        have hlen : w'.length ≤ n - m := by
          simpa [length_extract] using hw'.length_le
        have hweq : w' = ξ.extract m (m + w'.length) := by
          calc w' = (ξ.extract m n).take w'.length := (take_eq_of_prefix hw').symm
            _ = ξ.extract m (m + w'.length) := take_extract hlen
        rw [hweq, ← hms, mtr_extract_eq_run_add A ξ (Nat.le_add_right m w'.length)]
        exact hN (m + w'.length) (by omega)
  · rintro ⟨⟨u, hu⟩, hconn⟩
    obtain ⟨c, hcne, hcloop, hcvis⟩ :=
      exists_cycle_visiting A (Set.toFinite Z) hu hconn
    refine ⟨u ++ω repeatWord c hcne, ?_⟩
    rw [infOcc_append, infOcc_repeatWord A (A.mtr A.start u) c hcne hcloop, hcvis]

/-- Graph-theoretic characterization of `LOOP_A` via reachability, existence of an internal
edge in `Z`, and strong connectivity of the induced subgraph on `Z`. -/
theorem mem_loopSet_iff_induced [Finite S] {A : DA S X} {Z : Set S} :
    Z ∈ loopSet A ↔
      (∃ u : List X, A.mtr A.start u ∈ Z) ∧
      (∃ s ∈ Z, ∃ x : X, A.tr s x ∈ Z) ∧
      (∀ s ∈ Z, ∀ s' ∈ Z,
        Relation.ReflTransGen (fun a b => a ∈ Z ∧ b ∈ Z ∧ ∃ x : X, A.tr a x = b) s s') := by
  rw [mem_loopSet_iff]
  have hpath_to_rel : ∀ s w, (∀ w', w' <+: w → A.mtr s w' ∈ Z) →
      Relation.ReflTransGen (fun a b => a ∈ Z ∧ b ∈ Z ∧ ∃ x : X, A.tr a x = b) s (A.mtr s w) := by
    intro s w
    induction w generalizing s with
    | nil =>
      intro _
      rw [FLTS.mtr_nil_eq]
    | cons x xs ih =>
      intro hall
      have hsZ : s ∈ Z := by simpa [FLTS.mtr_nil_eq] using hall [] List.nil_prefix
      have htZ : A.tr s x ∈ Z := by
        have h1 := hall [x] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
        simpa [mtr_cons, FLTS.mtr_nil_eq] using h1
      rw [mtr_cons]
      refine Relation.ReflTransGen.head ⟨hsZ, htZ, x, rfl⟩ (ih (A.tr s x) fun w' hw' => ?_)
      have h2 := hall (x :: w') (List.cons_prefix_cons.mpr ⟨rfl, hw'⟩)
      simpa [mtr_cons] using h2
  have hrel_to_path : ∀ a b,
      Relation.ReflTransGen (fun u v => u ∈ Z ∧ v ∈ Z ∧ ∃ x : X, A.tr u x = v) a b →
      a ∈ Z → ∃ w : List X, A.mtr a w = b ∧ ∀ w', w' <+: w → A.mtr a w' ∈ Z := by
    intro a b hrel
    induction hrel with
    | refl =>
      intro ha
      exact ⟨[], FLTS.mtr_nil_eq, fun w' hw' => by
        rw [List.prefix_nil.mp hw', FLTS.mtr_nil_eq]; exact ha⟩
    | tail _ hstep ih =>
      intro ha
      obtain ⟨w, rfl, hwin⟩ := ih ha
      obtain ⟨hb, hc, x, rfl⟩ := hstep
      refine ⟨w ++ [x], FLTS.mtr_concat_eq, fun w' hw' => ?_⟩
      rw [prefix_append_iff'] at hw'
      rcases hw' with hw' | ⟨u, hu, rfl⟩
      · exact hwin w' hw'
      · rcases prefix_singleton_iff'.mp hu with rfl | rfl
        · simpa using hb
        · simpa [FLTS.mtr_concat_eq] using hc
  constructor
  · rintro ⟨hreach, hconn⟩
    obtain ⟨u, hu⟩ := hreach
    obtain ⟨w, hwne, -, hwin⟩ := hconn (A.mtr A.start u) hu (A.mtr A.start u) hu
    cases w with
    | nil => exact absurd rfl hwne
    | cons x xs =>
      have htx : A.tr (A.mtr A.start u) x ∈ Z := by
        have h1 := hwin [x] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
        simpa [mtr_cons, FLTS.mtr_nil_eq] using h1
      refine ⟨⟨u, hu⟩, ⟨A.mtr A.start u, hu, x, htx⟩, fun s hs s' hs' => ?_⟩
      obtain ⟨v, -, rfl, hvin⟩ := hconn s hs s' hs'
      exact hpath_to_rel s v hvin
  · rintro ⟨hreach, ⟨a₀, ha₀, x₀, htx₀⟩, hsc⟩
    refine ⟨hreach, fun s hs s' hs' => ?_⟩
    obtain ⟨w₁, hw₁, hw₁in⟩ := hrel_to_path s a₀ (hsc s hs a₀ ha₀) hs
    obtain ⟨w₂, hw₂, hw₂in⟩ := hrel_to_path (A.tr a₀ x₀) s' (hsc (A.tr a₀ x₀) htx₀ s' hs') htx₀
    refine ⟨w₁ ++ (x₀ :: w₂), by simp, ?_, ?_⟩
    · rw [FLTS.mtr_append_eq, hw₁, mtr_cons, hw₂]
    · intro w' hw'
      rw [prefix_append_iff'] at hw'
      rcases hw' with hw' | ⟨v', hv', rfl⟩
      · exact hw₁in w' hw'
      · cases v' with
        | nil => simpa [hw₁] using ha₀
        | cons y ys =>
          have ⟨hy, hys⟩ := List.cons_prefix_cons.mp hv'
          subst hy
          rw [FLTS.mtr_append_eq, hw₁, mtr_cons]
          exact hw₂in ys hys

/-- **Formalization note witness (Section 2.1, lines 162–167)**: the prose characterization of
`LOOP_A` in lines 162–167 omits the requirement that connecting paths stay inside `Z`. On the
3-state cycle `0 → 1 → 2 → 0` over `Fin 2`, `Z = {0, 2}` satisfies conditions (1) and (2)
literally, yet `Z ∉ LOOP_A`. -/
theorem loop_characterization_requires_staying_in_Z :
    ∃ (A : DA (Fin 3) (Fin 2)) (Z : Set (Fin 3)),
      (∃ u : List (Fin 2), A.mtr A.start u ∈ Z) ∧
      (∀ s ∈ Z, ∀ s' ∈ Z, ∃ w v : List (Fin 2),
        w ≠ [] ∧ v ≠ [] ∧ A.mtr s w = s' ∧ A.mtr s' v = s) ∧
      Z ∉ loopSet A := by
  let A : DA (Fin 3) (Fin 2) :=
    { tr := fun s _ => ⟨(s.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      start := 0 }
  let Z : Set (Fin 3) := {0, 2}
  have hstep : ∀ (s : Fin 3) (w : List (Fin 2)),
      A.mtr s w = ⟨(s.val + w.length) % 3, Nat.mod_lt _ (by decide)⟩ := by
    intro s w
    induction w generalizing s with
    | nil =>
      rw [FLTS.mtr_nil_eq]
      ext
      simp [Nat.mod_eq_of_lt s.isLt]
    | cons x xs ih =>
      rw [mtr_cons, ih]
      ext
      simp only [List.length_cons, A]
      omega
  refine ⟨A, Z, ⟨[], by simp [FLTS.mtr_nil_eq, Z, A]⟩, ?_, ?_⟩
  · intro s hs s' hs'
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
    · exact ⟨[0, 0, 0], [0, 0, 0], by decide, by decide,
        by rw [hstep]; decide, by rw [hstep]; decide⟩
    · exact ⟨[0, 0], [0], by decide, by decide,
        by rw [hstep]; decide, by rw [hstep]; decide⟩
    · exact ⟨[0], [0, 0], by decide, by decide,
        by rw [hstep]; decide, by rw [hstep]; decide⟩
    · exact ⟨[0, 0, 0], [0, 0, 0], by decide, by decide,
        by rw [hstep]; decide, by rw [hstep]; decide⟩
  · rintro ⟨ξ, hξ⟩
    have hrun : ∀ n : ℕ, A.run ξ n = ⟨n % 3, Nat.mod_lt _ (by decide)⟩ := by
      intro n
      rw [← DA.mtr_extract_eq_run, hstep]
      ext
      simp [A]
    have h1 : (1 : Fin 3) ∈ (A.run ξ).infOcc := by
      simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop]
      intro N
      refine ⟨3 * N + 1, by omega, ?_⟩
      rw [hrun]
      ext
      change (3 * N + 1) % 3 = 1
      omega
    rw [hξ] at h1
    simp [Z] at h1

/-! ### Lemma 1 (`l.boolop`): Boolean operations and inclusion on Muller languages -/

/-- **Lemma 1 (`l.boolop`, Boolean operations)**: for any binary Boolean set operation `op`,
`L(A, T) op L(A, T') = L(A, T op T')`. -/
theorem mullerLang_boolOp (A : DA S X) (T T' : Set (Set S)) (op : Prop → Prop → Prop) :
    ωLanguage.ofSet { ξ : ωSequence X | op (ξ ∈ mullerLang A T) (ξ ∈ mullerLang A T') } =
      mullerLang A { Z : Set S | op (Z ∈ T) (Z ∈ T') } := by
  apply ωLanguage.mem_ext
  intro ξ
  rfl

theorem mullerLang_sup (A : DA S X) (T T' : Set (Set S)) :
    mullerLang A T ⊔ mullerLang A T' = mullerLang A (T ∪ T') :=
  mullerLang_boolOp A T T' Or

theorem mullerLang_inf (A : DA S X) (T T' : Set (Set S)) :
    mullerLang A T ⊓ mullerLang A T' = mullerLang A (T ∩ T') :=
  mullerLang_boolOp A T T' And

theorem mullerLang_compl (A : DA S X) (T : Set (Set S)) :
    (mullerLang A T)ᶜ = mullerLang A Tᶜ := by
  apply ωLanguage.mem_ext
  intro ξ
  rfl

theorem mullerLang_sdiff (A : DA S X) (T T' : Set (Set S)) :
    (mullerLang A T \ mullerLang A T') = mullerLang A (T \ T') :=
  mullerLang_boolOp A T T' (fun p q => p ∧ ¬q)

theorem mullerLang_symmDiff (A : DA S X) (T T' : Set (Set S)) :
    symmDiff (mullerLang A T).toSet (mullerLang A T').toSet =
      (mullerLang A (symmDiff T T')).toSet := by
  ext ξ
  simp [Set.mem_symmDiff, ← mem_def, mem_mullerLang]

/-- **Lemma 1 (`l.boolop`, inclusion)**: `L(A, T) ⊆ L(A, T')` iff
`T ∩ LOOP_A ⊆ T' ∩ LOOP_A`. -/
theorem mullerLang_le_iff (A : DA S X) (T T' : Set (Set S)) :
    mullerLang A T ≤ mullerLang A T' ↔ T ∩ loopSet A ⊆ T' ∩ loopSet A := by
  constructor
  · rintro h Z ⟨hZT, ξ, rfl⟩
    exact ⟨h (show ξ ∈ mullerLang A T from hZT), ξ, rfl⟩
  · intro h ξ hξ
    exact (h ⟨hξ, ξ, rfl⟩).1

/-! ### `U_s`, `V_{(s; Z)}`, and Lemma 2 (`l.decomp`) -/

/-- The language `U_s = {w | δ(s₀, w) = s}` of finite words leading to state `s`. -/
def reachLang (A : DA S X) (s : S) : Language X :=
  { w : List X | A.mtr A.start w = s }

theorem mem_reachLang {A : DA S X} {s : S} {w : List X} :
    w ∈ reachLang A s ↔ A.mtr A.start w = s :=
  Iff.rfl

/-- The language `V_{(s; Z)}` of `(s; Z)`-loop-completing words. Condition (2) quantifies over
nonempty proper prefixes `v''` so that singleton loops `|Z| = 1` are handled properly. -/
def loopCompleting (A : DA S X) (s : S) (Z : Set S) : Language X :=
  { v : List X | v ≠ [] ∧ A.mtr s v = s ∧ visitedStates A s v = Z ∧
    ∀ v'' : List X, v'' ≠ [] → v'' <+: v → v'' ≠ v → A.mtr s v'' = s →
      visitedStates A s v'' ≠ Z }

theorem mem_loopCompleting {A : DA S X} {s : S} {Z : Set S} {v : List X} :
    v ∈ loopCompleting A s Z ↔ v ≠ [] ∧ A.mtr s v = s ∧ visitedStates A s v = Z ∧
      ∀ v'' : List X, v'' ≠ [] → v'' <+: v → v'' ≠ v → A.mtr s v'' = s →
        visitedStates A s v'' ≠ Z :=
  Iff.rfl

/-- **Formalization note witness (Section 2.1, lines 199–202)**: if condition (2) of
`(s; Z)`-loop-completing words allowed the empty proper prefix `v'' = []`, then for a
singleton loop `Z = {s}` no word could be `(s; {s})`-loop-completing, breaking Lemma 2 and
Theorem 4.1. -/
theorem loopCompleting_empty_prefix_singleton_counterexample :
    ∃ (A : DA (Fin 1) (Fin 2)) (s : Fin 1) (Z : Set (Fin 1)),
      Z ∈ loopSet A ∧ s ∈ Z ∧
      ∀ v : List (Fin 2), v ≠ [] →
        ¬ (A.mtr s v = s ∧ visitedStates A s v = Z ∧
          ∀ v'' : List (Fin 2), v'' <+: v → v'' ≠ v → A.mtr s v'' = s →
            visitedStates A s v'' ≠ Z) := by
  let A : DA (Fin 1) (Fin 2) := { tr := fun _ _ => 0, start := 0 }
  refine ⟨A, 0, {0}, ⟨ωSequence.const 0, ?_⟩, rfl, fun v hv h => ?_⟩
  · ext x
    fin_cases x
    simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop, Fin.isValue,
      Fin.zero_eta, Set.mem_singleton_iff, iff_true]
    intro n
    exact ⟨n, le_rfl, Subsingleton.elim _ _⟩
  · refine h.2.2 [] List.nil_prefix hv.symm FLTS.mtr_nil_eq ?_
    ext x
    fin_cases x
    simp [mem_visitedStates_self]

/-- `V_{(s; Z)}` is prefix-free. -/
theorem isPrefixFree_loopCompleting (A : DA S X) (s : S) (Z : Set S) :
    IsPrefixFree (loopCompleting A s Z) := by
  rw [isPrefixFree_iff]
  intro u hu v hv huv
  by_contra hne
  exact hv.2.2.2 u hu.1 huv hne hu.2.1 hu.2.2.1

/-- `U_s` is a regular language for every finite deterministic automaton `A`. -/
theorem isRegular_reachLang [Finite S] (A : DA S X) (s : S) :
    (reachLang A s).IsRegular := by
  rw [Language.IsRegular.iff_dfa]
  obtain ⟨S', ⟨e⟩⟩ := Small.equiv_small.{0} (α := S)
  have _ : Finite S' := Finite.of_equiv S e
  let f : FLTS S' X := { tr := fun q x => e (A.tr (e.symm q) x) }
  refine ⟨S', inferInstance, { toFLTS := f, start := e A.start, accept := {e s} }, ?_⟩
  have hmtr : ∀ (q : S) (w : List X), f.mtr (e q) w = e (A.mtr q w) := by
    intro q w
    induction w generalizing q with
    | nil => simp [FLTS.mtr_nil_eq]
    | cons x xs ih =>
      rw [flts_mtr_cons, mtr_cons]
      change f.mtr (e (A.tr (e.symm (e q)) x)) xs = _
      rw [Equiv.symm_apply_apply]
      exact ih (A.tr q x)
  ext w
  change f.mtr (e A.start) w ∈ ({e s} : Set S') ↔ A.mtr A.start w = s
  rw [hmtr, Set.mem_singleton_iff, e.apply_eq_iff_eq]

/-- State space for the finite DFA recognizing `V_{(s; Z)}`. -/
private inductive LoopCompState (S : Type*)
  | init
  | active (cur : S) (vis : Set S)
  | accept
  | dead

private instance instFiniteLoopCompState [Finite S] : Finite (LoopCompState S) := by
  let e : LoopCompState S ≃ Unit ⊕ Unit ⊕ Unit ⊕ (S × Set S) :=
    { toFun := fun
        | .init => Sum.inl ()
        | .accept => Sum.inr (Sum.inl ())
        | .dead => Sum.inr (Sum.inr (Sum.inl ()))
        | .active q v => Sum.inr (Sum.inr (Sum.inr (q, v)))
      invFun := fun
        | Sum.inl () => .init
        | Sum.inr (Sum.inl ()) => .accept
        | Sum.inr (Sum.inr (Sum.inl ())) => .dead
        | Sum.inr (Sum.inr (Sum.inr (q, v))) => .active q v
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨q, v⟩ <;> rfl }
  exact Finite.of_equiv _ e.symm

/-- `V_{(s; Z)}` is a regular language for every finite deterministic automaton `A`. -/
theorem isRegular_loopCompleting [Finite S] (A : DA S X) (s : S) (Z : Set S) :
    (loopCompleting A s Z).IsRegular := by
  classical
  let step : LoopCompState S → X → LoopCompState S := fun st x =>
    match st with
    | .init =>
      let t := A.tr s x
      let vis := ({s, t} : Set S)
      if t = s ∧ vis = Z then .accept else .active t vis
    | .active cur vis =>
      let t := A.tr cur x
      let vis' := insert t vis
      if t = s ∧ vis' = Z then .accept else .active t vis'
    | .accept => .dead
    | .dead => .dead
  let flts : FLTS (LoopCompState S) X := { tr := step }
  have hspec : ∀ w : List X, w ≠ [] →
      (flts.mtr .init w = .accept ↔ w ∈ loopCompleting A s Z) ∧
      (flts.mtr .init w = .dead ↔
        ∃ v'' : List X, v'' ≠ [] ∧ v'' <+: w ∧ v'' ≠ w ∧ A.mtr s v'' = s ∧
          visitedStates A s v'' = Z) ∧
      (∀ cur vis, flts.mtr .init w = .active cur vis →
        cur = A.mtr s w ∧ vis = visitedStates A s w ∧
        ¬(A.mtr s w = s ∧ visitedStates A s w = Z) ∧
        ∀ v'' : List X, v'' ≠ [] → v'' <+: w → v'' ≠ w → A.mtr s v'' = s →
          visitedStates A s v'' ≠ Z) ∧
      (flts.mtr .init w ≠ .init) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro h; exact absurd rfl h
    | append_singleton w x ih =>
      intro _
      have hconcat : flts.mtr .init (w ++ [x]) = step (flts.mtr .init w) x :=
        FLTS.mtr_concat_eq
      by_cases hw : w = []
      · subst hw
        have hvis : visitedStates A s [x] = ({s, A.tr s x} : Set S) := by
          ext t
          simp only [visitedStates, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨v', hv', rfl⟩
            rcases prefix_singleton_iff'.mp hv' with rfl | rfl
            · exact Or.inl (by rw [FLTS.mtr_nil_eq])
            · exact Or.inr (by rw [mtr_cons, FLTS.mtr_nil_eq])
          · rintro (rfl | rfl)
            · exact ⟨[], List.nil_prefix, FLTS.mtr_nil_eq⟩
            · exact ⟨[x], List.prefix_refl _, by rw [mtr_cons, FLTS.mtr_nil_eq]⟩
        have hmtr1 : A.mtr s [x] = A.tr s x := by rw [mtr_cons, FLTS.mtr_nil_eq]
        have hno_prop : ∀ v'' : List X, v'' ≠ [] → v'' <+: [x] → v'' ≠ [x] → False := by
          intro v'' hvne hvpref hvneq
          rcases prefix_singleton_iff'.mp hvpref with rfl | rfl
          · exact hvne rfl
          · exact hvneq rfl
        simp only [List.nil_append] at hconcat ⊢
        rw [hconcat, FLTS.mtr_nil_eq]
        dsimp only [step]
        split_ifs with hcond
        · refine ⟨?_, ?_, ?_, by simp⟩
          · constructor
            · intro _
              exact ⟨by simp, hmtr1.trans hcond.1, hvis.trans hcond.2,
                fun v'' h1 h2 h3 _ => absurd (hno_prop v'' h1 h2 h3) id⟩
            · intro _; rfl
          · constructor
            · intro h; cases h
            · rintro ⟨v'', h1, h2, h3, -, -⟩; exact absurd (hno_prop v'' h1 h2 h3) id
          · intro _ _ h; cases h
        · refine ⟨?_, ?_, ?_, by simp⟩
          · constructor
            · intro h; cases h
            · intro hmem; exact absurd ⟨hmtr1 ▸ hmem.2.1, hvis ▸ hmem.2.2.1⟩ hcond
          · constructor
            · intro h; cases h
            · rintro ⟨v'', h1, h2, h3, -, -⟩; exact absurd (hno_prop v'' h1 h2 h3) id
          · intro cur vis h
            cases h
            exact ⟨hmtr1.symm, hvis.symm,
              fun hc => hcond ⟨hmtr1 ▸ hc.1, hvis ▸ hc.2⟩,
              fun v'' h1 h2 h3 _ => absurd (hno_prop v'' h1 h2 h3) id⟩
      · obtain ⟨ihAcc, ihDead, ihAct, ihInit⟩ := ih hw
        have hvis_step : visitedStates A s (w ++ [x]) =
            insert (A.tr (A.mtr s w) x) (visitedStates A s w) := by
          rw [visitedStates_append]
          ext t
          simp only [Set.mem_union, Set.mem_insert_iff, visitedStates, Set.mem_ofPred_eq]
          constructor
          · rintro (h | ⟨v', hv', rfl⟩)
            · exact Or.inr h
            · rcases prefix_singleton_iff'.mp hv' with rfl | rfl
              · exact Or.inr ⟨w, List.prefix_refl w, by rw [FLTS.mtr_nil_eq]⟩
              · exact Or.inl (by rw [mtr_cons, FLTS.mtr_nil_eq])
          · rintro (rfl | h)
            · exact Or.inr ⟨[x], List.prefix_refl _, by rw [mtr_cons, FLTS.mtr_nil_eq]⟩
            · exact Or.inl h
        have hprop_iff : ∀ v'' : List X, v'' <+: w ++ [x] ∧ v'' ≠ w ++ [x] ↔ v'' <+: w := by
          intro v''
          constructor
          · rintro ⟨hp, hne⟩
            rw [prefix_append_iff'] at hp
            rcases hp with hp | ⟨u, hu, rfl⟩
            · exact hp
            · rcases prefix_singleton_iff'.mp hu with rfl | rfl
              · simp
              · exact absurd rfl hne
          · intro hp
            refine ⟨hp.trans (List.prefix_append w [x]), fun heq => ?_⟩
            have hle := hp.length_le
            have hlen := congrArg List.length heq
            simp only [List.length_append, List.length_singleton] at hlen
            omega
        cases hst : flts.mtr .init w with
        | init => exact absurd hst ihInit
        | dead =>
          obtain ⟨v'', hvne, hvpref, -, hvmtr, hvvis⟩ := ihDead.mp hst
          rw [hconcat, hst]
          dsimp only [step]
          have hvprop := (hprop_iff v'').mpr hvpref
          refine ⟨?_, ?_, ?_, by simp⟩
          · constructor
            · intro h; cases h
            · intro hmem; exact absurd hvvis (hmem.2.2.2 v'' hvne hvprop.1 hvprop.2 hvmtr)
          · constructor
            · intro _; exact ⟨v'', hvne, hvprop.1, hvprop.2, hvmtr, hvvis⟩
            · intro _; rfl
          · intro _ _ h; cases h
        | accept =>
          have hprev := ihAcc.mp hst
          rw [hconcat, hst]
          dsimp only [step]
          have hwprop := (hprop_iff w).mpr (List.prefix_refl w)
          refine ⟨?_, ?_, ?_, by simp⟩
          · constructor
            · intro h; cases h
            · intro hmem
              exact absurd hprev.2.2.1 (hmem.2.2.2 w hw hwprop.1 hwprop.2 hprev.2.1)
          · constructor
            · intro _; exact ⟨w, hw, hwprop.1, hwprop.2, hprev.2.1, hprev.2.2.1⟩
            · intro _; rfl
          · intro _ _ h; cases h
        | active cur vis =>
          obtain ⟨rfl, rfl, hnotw, hnoprev⟩ := ihAct cur vis hst
          rw [hconcat, hst]
          dsimp only [step]
          have hno_prop_all : ∀ v'' : List X, v'' ≠ [] → v'' <+: w ++ [x] → v'' ≠ w ++ [x] →
              A.mtr s v'' = s → visitedStates A s v'' ≠ Z := by
            intro v'' hvne hvpref hvneq hvmtr hvvis
            have hpw : v'' <+: w := (hprop_iff v'').mp ⟨hvpref, hvneq⟩
            by_cases hvw : v'' = w
            · subst hvw; exact hnotw ⟨hvmtr, hvvis⟩
            · exact hnoprev v'' hvne hpw hvw hvmtr hvvis
          split_ifs with hcond
          · refine ⟨?_, ?_, ?_, by simp⟩
            · constructor
              · intro _
                exact ⟨by simp, by rw [FLTS.mtr_concat_eq]; exact hcond.1,
                  hvis_step.trans hcond.2, hno_prop_all⟩
              · intro _; rfl
            · constructor
              · intro h; cases h
              · rintro ⟨v'', h1, h2, h3, h4, h5⟩; exact absurd h5 (hno_prop_all v'' h1 h2 h3 h4)
            · intro _ _ h; cases h
          · refine ⟨?_, ?_, ?_, by simp⟩
            · constructor
              · intro h; cases h
              · intro hmem
                exact absurd ⟨by simpa [FLTS.mtr_concat_eq] using hmem.2.1,
                  by simpa [hvis_step] using hmem.2.2.1⟩ hcond
            · constructor
              · intro h; cases h
              · rintro ⟨v'', h1, h2, h3, h4, h5⟩; exact absurd h5 (hno_prop_all v'' h1 h2 h3 h4)
            · intro cur' vis' h
              cases h
              exact ⟨(FLTS.mtr_concat_eq).symm, hvis_step.symm,
                fun hc => hcond ⟨by simpa [FLTS.mtr_concat_eq] using hc.1,
                  by simpa [hvis_step] using hc.2⟩,
                hno_prop_all⟩
  rw [Language.IsRegular.iff_dfa]
  obtain ⟨S', ⟨e⟩⟩ := Small.equiv_small.{0} (α := LoopCompState S)
  have _ : Finite S' := Finite.of_equiv (LoopCompState S) e
  let f : FLTS S' X := { tr := fun q x => e (step (e.symm q) x) }
  refine ⟨S', inferInstance, { toFLTS := f, start := e .init, accept := {e .accept} }, ?_⟩
  have hmtr : ∀ (q : LoopCompState S) (w : List X), f.mtr (e q) w = e (flts.mtr q w) := by
    intro q w
    induction w generalizing q with
    | nil => simp [FLTS.mtr_nil_eq]
    | cons x xs ih =>
      rw [flts_mtr_cons, flts_mtr_cons]
      change f.mtr (e (step (e.symm (e q)) x)) xs = _
      rw [Equiv.symm_apply_apply]
      exact ih (step q x)
  ext w
  change f.mtr (e .init) w ∈ ({e .accept} : Set S') ↔ w ∈ loopCompleting A s Z
  rw [hmtr, Set.mem_singleton_iff, e.apply_eq_iff_eq]
  by_cases hw : w = []
  · subst hw
    simp only [FLTS.mtr_nil_eq, reduceCtorEq, false_iff]
    intro hmem
    exact hmem.1 rfl
  · exact (hspec w hw).1

/-- Greedy factorization: any infinite word starting at `s` that stays inside `Z` and visits
every state in `Z` infinitely often lies in `V_{(s; Z)}^ω`. -/
theorem mem_loopCompleting_omegaPow_of_stay_and_infOcc [Finite S] [Inhabited X]
    {A : DA S X} {s : S} {Z : Set S} {η : ωSequence X}
    (hstay : ∀ k : ℕ, (shiftStart A s).run η k ∈ Z)
    (hinf : ((shiftStart A s).run η).infOcc = Z) :
    η ∈ (loopCompleting A s Z)^ω := by
  classical
  have hstep : ∀ ζ : ωSequence X,
      (∀ k : ℕ, (shiftStart A s).run ζ k ∈ Z) →
      ((shiftStart A s).run ζ).infOcc = Z →
      ∃ n : ℕ, 0 < n ∧ ζ.take n ∈ loopCompleting A s Z ∧
        (∀ k : ℕ, (shiftStart A s).run (ζ.drop n) k ∈ Z) ∧
        ((shiftStart A s).run (ζ.drop n)).infOcc = Z := by
    intro ζ hst hio
    have hZfin : Z.Finite := Set.toFinite Z
    have hall_hit : ∃ M : ℕ, ∀ z ∈ Z, ∃ k ≤ M, (shiftStart A s).run ζ k = z := by
      have hex : ∀ z ∈ Z, ∃ k : ℕ, (shiftStart A s).run ζ k = z := by
        intro z hz
        rw [← hio] at hz
        obtain ⟨k, -, hk⟩ := Filter.frequently_atTop.mp hz 0
        exact ⟨k, hk⟩
      choose g hg using hex
      refine ⟨hZfin.toFinset.sup (fun z => if hz : z ∈ Z then g z hz else 0), fun z hz => ?_⟩
      refine ⟨g z hz, ?_, hg z hz⟩
      have hsup := Finset.le_sup
        (f := fun z => if hz : z ∈ Z then g z hz else 0) (hZfin.mem_toFinset.mpr hz)
      simpa [hz] using hsup
    obtain ⟨M, hM⟩ := hall_hit
    have hsZ : s ∈ Z := by simpa [shiftStart] using hst 0
    have hsInf : s ∈ ((shiftStart A s).run ζ).infOcc := hio.symm ▸ hsZ
    obtain ⟨K, hKM, hKs⟩ := Filter.frequently_atTop.mp hsInf (M + 1)
    let P : ℕ → Prop := fun n =>
      0 < n ∧ A.mtr s (ζ.take n) = s ∧ visitedStates A s (ζ.take n) = Z
    have hexP : ∃ n, P n := by
      refine ⟨K, by omega, ?_, ?_⟩
      · simpa [shiftStart, extract_eq_take] using
          (DA.mtr_extract_eq_run (da := shiftStart A s) (xs := ζ) (n := K)).trans hKs
      · apply Set.Subset.antisymm
        · rintro t ⟨v', hv', rfl⟩
          have hlen : v'.length ≤ K := by simpa [length_take] using hv'.length_le
          have hveq : v' = ζ.take v'.length := by
            calc v' = (ζ.take K).take v'.length := (take_eq_of_prefix hv').symm
              _ = ζ.take v'.length := by rw [take_take, Nat.min_eq_right hlen]
          rw [hveq]
          have hr := DA.mtr_extract_eq_run (da := shiftStart A s) (xs := ζ) (n := v'.length)
          rw [extract_eq_take] at hr
          exact hr ▸ hst v'.length
        · intro z hz
          obtain ⟨k, hkM, hkz⟩ := hM z hz
          refine ⟨ζ.take k, take_prefix_take_left k K ζ (by omega), ?_⟩
          have hr := DA.mtr_extract_eq_run (da := shiftStart A s) (xs := ζ) (n := k)
          rw [extract_eq_take] at hr
          exact hr.trans hkz
    let n₀ := Nat.find hexP
    have hn₀ : P n₀ := Nat.find_spec hexP
    have hmin : ∀ m < n₀, ¬P m := fun m hm => Nat.find_min hexP hm
    have hshift0 : shiftStart (shiftStart A s)
        ((shiftStart A s).mtr (shiftStart A s).start (ζ.take n₀)) = shiftStart A s := by
      simp [shiftStart, hn₀.2.1]
    refine ⟨n₀, hn₀.1, ⟨?_, hn₀.2.1, hn₀.2.2, ?_⟩, ?_, ?_⟩
    · intro hnil
      have hlen := congrArg List.length hnil
      simp only [length_take, List.length_nil] at hlen
      omega
    · intro v'' hvne hvpref hvneq hvmtr hvvis
      have hlen_lt : v''.length < n₀ := by
        have hle : v''.length ≤ n₀ := by simpa [length_take] using hvpref.length_le
        by_contra hge
        have heq : v''.length = n₀ := by omega
        have ht := take_eq_of_prefix hvpref
        rw [heq, show (ζ.take n₀).take n₀ = ζ.take n₀ by
          rw [List.take_of_length_le (by simp)]] at ht
        exact hvneq ht.symm
      have hveq : v'' = ζ.take v''.length := by
        calc v'' = (ζ.take n₀).take v''.length := (take_eq_of_prefix hvpref).symm
          _ = ζ.take v''.length := by rw [take_take, Nat.min_eq_right (Nat.le_of_lt hlen_lt)]
      exact hmin v''.length hlen_lt ⟨List.length_pos_of_ne_nil hvne, hveq ▸ hvmtr, hveq ▸ hvvis⟩
    · intro k
      have hrun := run_append_right (shiftStart A s) (ζ.take n₀) (ζ.drop n₀) k
      rw [append_take_drop, length_take, hshift0] at hrun
      rw [← hrun]
      exact hst (n₀ + k)
    · have hinf' := infOcc_append (shiftStart A s) (ζ.take n₀) (ζ.drop n₀)
      rw [append_take_drop, hshift0] at hinf'
      exact hinf'.symm.trans hio
  let Pω : ωLanguage X := ωLanguage.ofSet
    { ζ | (∀ k : ℕ, (shiftStart A s).run ζ k ∈ Z) ∧ ((shiftStart A s).run ζ).infOcc = Z }
  have hcoind : Pω ≤ (loopCompleting A s Z - 1) * Pω := by
    rw [ωLanguage.le_def]
    intro ζ hζ
    obtain ⟨n, hn, hv, hst', hio'⟩ := hstep ζ hζ.1 hζ.2
    change ζ ∈ (loopCompleting A s Z - 1) * Pω
    rw [mem_hmul]
    refine ⟨ζ.take n, ⟨hv, ?_⟩, ζ.drop n, ⟨hst', hio'⟩, append_take_drop n ζ⟩
    intro hmem1
    have hnil : ζ.take n = [] := hmem1
    have hlen := congrArg List.length hnil
    simp only [length_take, List.length_nil] at hlen
    omega
  exact ωLanguage.omegaPow_coind hcoind ⟨hstay, hinf⟩

/-- Any element of `V_{(s; Z)}^ω` stays inside `Z` and has `infOcc = Z` when run from `s`. -/
theorem stay_and_infOcc_of_mem_loopCompleting_omegaPow [Inhabited X]
    {A : DA S X} {s : S} {Z : Set S} {η : ωSequence X}
    (hη : η ∈ (loopCompleting A s Z)^ω) :
    (∀ k : ℕ, (shiftStart A s).run η k ∈ Z) ∧ ((shiftStart A s).run η).infOcc = Z := by
  rw [omegaPow_seq_prop] at hη
  obtain ⟨f, hfmono, hf0, hfmem⟩ := hη
  have hrun_f : ∀ m : ℕ, (shiftStart A s).run η (f m) = s := by
    intro m
    induction m with
    | zero => rw [hf0, DA.run_zero]; rfl
    | succ m ih =>
      have hle : f m ≤ f (m + 1) := Nat.le_of_lt (hfmono (Nat.lt_succ_self m))
      have hm := mtr_extract_eq_run_add (shiftStart A s) η hle
      rw [ih] at hm
      exact hm.symm.trans (hfmem m).2.1
  have hstay : ∀ k : ℕ, (shiftStart A s).run η k ∈ Z := by
    intro k
    have hex : ∃ m : ℕ, k < f (m + 1) := by
      refine ⟨k, lt_of_le_of_lt (hfmono.id_le k) (hfmono (Nat.lt_succ_self k))⟩
    obtain ⟨m, hm_eq⟩ : ∃ m, Nat.find hex = m := ⟨Nat.find hex, rfl⟩
    have hlt : k < f (m + 1) := hm_eq ▸ Nat.find_spec hex
    have hge : f m ≤ k := by
      cases m with
      | zero => rw [hf0]; exact Nat.zero_le k
      | succ m' =>
        have hnot : ¬(k < f (m' + 1)) := Nat.find_min hex (hm_eq ▸ Nat.lt_succ_self m')
        omega
    have hpref : η.extract (f m) k <+: η.extract (f m) (f (m + 1)) :=
      ⟨η.extract k (f (m + 1)), append_extract_extract hge (Nat.le_of_lt hlt)⟩
    have hvis : A.mtr s (η.extract (f m) k) ∈ Z := by
      rw [← (hfmem m).2.2.1]
      exact ⟨η.extract (f m) k, hpref, rfl⟩
    have hm := mtr_extract_eq_run_add (shiftStart A s) η hge
    rw [hrun_f m] at hm
    exact hm ▸ hvis
  refine ⟨hstay, ?_⟩
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨k, -, rfl⟩ := Filter.frequently_atTop.mp hz 0
    exact hstay k
  · intro z hz
    simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop]
    intro N
    have hvis : z ∈ visitedStates A s (η.extract (f N) (f (N + 1))) :=
      (hfmem N).2.2.1.symm ▸ hz
    obtain ⟨v', hvpref, hvmtr⟩ := hvis
    have hlen : v'.length ≤ f (N + 1) - f N := by
      simpa [length_extract] using hvpref.length_le
    have hveq : v' = η.extract (f N) (f N + v'.length) := by
      calc v' = (η.extract (f N) (f (N + 1))).take v'.length := (take_eq_of_prefix hvpref).symm
        _ = η.extract (f N) (f N + v'.length) := take_extract hlen
    refine ⟨f N + v'.length, le_trans (hfmono.id_le N) (Nat.le_add_right _ _), ?_⟩
    have hm := mtr_extract_eq_run_add (shiftStart A s) η (Nat.le_add_right (f N) v'.length)
    rw [hrun_f N, ← hveq] at hm
    exact hm.symm.trans hvmtr

/-- Prefix language of `V_{(s; Z)}^ω` for `Z ∈ LOOP_A` and `s ∈ Z` (Section 2.1, line 210):
`pref (V_{(s; Z)}^ω) = {w | ∀ w' ⊑ w, δ(s, w') ∈ Z}`. -/
theorem pref_loopCompleting_omegaPow [Finite S] [Inhabited X] {A : DA S X} {s : S} {Z : Set S}
    (hZ : Z ∈ loopSet A) :
    pref ((loopCompleting A s Z)^ω) =
      { w : List X | ∀ w' : List X, w' <+: w → A.mtr s w' ∈ Z } := by
  ext w
  rw [mem_pref_iff_exists_append]
  constructor
  · rintro ⟨η, hη⟩ w' hw'
    obtain ⟨hstay, -⟩ := stay_and_infOcc_of_mem_loopCompleting_omegaPow hη
    have hlen : w'.length ≤ w.length := hw'.length_le
    have hrun := run_append_left (shiftStart A s) w η hlen
    rw [take_eq_of_prefix hw'] at hrun
    exact hrun ▸ hstay w'.length
  · intro hstay_w
    have hconn := (mem_loopSet_iff.mp hZ).2
    have hsw : A.mtr s w ∈ Z := hstay_w w (List.prefix_refl w)
    obtain ⟨c, hcne, hcloop, hcvis⟩ :=
      exists_cycle_visiting A (Set.toFinite Z) hsw hconn
    let ζ : ωSequence X := repeatWord c hcne
    refine ⟨ζ, mem_loopCompleting_omegaPow_of_stay_and_infOcc ?_ ?_⟩
    · intro k
      by_cases hk : k ≤ w.length
      · rw [run_append_left (shiftStart A s) w ζ hk]
        exact hstay_w (w.take k) (List.take_prefix k w)
      · have hge : w.length ≤ k := by omega
        have hk_eq : k = w.length + (k - w.length) := by omega
        rw [hk_eq, run_append_right]
        have hshift : shiftStart (shiftStart A s)
            ((shiftStart A s).mtr (shiftStart A s).start w) = shiftStart A (A.mtr s w) := rfl
        rw [hshift, run_repeatWord A (A.mtr s w) c hcne hcloop]
        rw [← hcvis]
        exact ⟨c.take ((k - w.length) % c.length), List.take_prefix _ _, rfl⟩
    · rw [infOcc_append]
      exact (infOcc_repeatWord A (A.mtr s w) c hcne hcloop).trans hcvis

/-- **Lemma 2 (`l.decomp`, Eq. (1))**: For a finite deterministic automaton `A` and table `T`,
`L(A, T) = ⋃_{Z ∈ T} ⋃_{s ∈ Z} U_s · V_{(s; Z)}^ω`. -/
theorem mullerLang_eq_iSup_decomp [Finite S] [Inhabited X] (A : DA S X) (T : Set (Set S)) :
    mullerLang A T =
      ⨆ Z ∈ T, ⨆ s ∈ Z, reachLang A s * (loopCompleting A s Z)^ω := by
  apply ωLanguage.mem_ext
  intro ξ
  simp only [mem_mullerLang, ωLanguage.mem_iSup, mem_hmul]
  constructor
  · intro hξ
    let Z := (A.run ξ).infOcc
    obtain ⟨N, hN⟩ := eventually_run_mem_infOcc A ξ
    let u := ξ.take N
    let s := A.run ξ N
    have hsZ : s ∈ Z := hN N le_rfl
    have hu : u ∈ reachLang A s := by
      change A.mtr A.start (ξ.take N) = A.run ξ N
      rw [← extract_eq_take, DA.mtr_extract_eq_run]
    refine ⟨Z, hξ, s, hsZ, u, hu, ξ.drop N, ?_, append_take_drop N ξ⟩
    refine mem_loopCompleting_omegaPow_of_stay_and_infOcc ?_ ?_
    · intro k
      have hrun := run_append_right A u (ξ.drop N) k
      rw [append_take_drop, length_take] at hrun
      have hshift : shiftStart A (A.mtr A.start u) = shiftStart A s := by
        simp [shiftStart, show A.mtr A.start u = s from hu]
      rw [hshift] at hrun
      rw [← hrun]
      exact hN (N + k) (Nat.le_add_right N k)
    · have hio := infOcc_append A u (ξ.drop N)
      rw [append_take_drop] at hio
      have hshift : shiftStart A (A.mtr A.start u) = shiftStart A s := by
        simp [shiftStart, show A.mtr A.start u = s from hu]
      rw [hshift] at hio
      exact hio.symm
  · rintro ⟨Z, hZT, s, -, u, hu, η, hη, rfl⟩
    obtain ⟨-, hinf⟩ := stay_and_infOcc_of_mem_loopCompleting_omegaPow hη
    rw [infOcc_append]
    have hshift : shiftStart A (A.mtr A.start u) = shiftStart A s := by
      simp [shiftStart, show A.mtr A.start u = s from hu]
    rw [hshift, hinf]
    exact hZT

/-- Every finite deterministic Muller automaton language is `Cslib.ωLanguage.IsRegular`
(forward bridge from Staiger's Muller regularity to `Cslib.ωLanguage.IsRegular`, via Lemma 2). -/
theorem IsMullerRegular.isRegular [Inhabited X] {F : ωLanguage X} (hF : IsMullerRegular F) :
    F.IsRegular := by
  obtain ⟨S, _, M, rfl⟩ := hF
  change (mullerLang M.toDA M.accept).IsRegular
  rw [mullerLang_eq_iSup_decomp]
  refine ωLanguage.IsRegular.iSup fun Z _ => ωLanguage.IsRegular.iSup fun s _ => ?_
  exact ωLanguage.IsRegular.hmul (isRegular_reachLang M.toDA s)
    (ωLanguage.IsRegular.omegaPow (isRegular_loopCompleting M.toDA s Z))

end Papers.arxiv_2501_15192
