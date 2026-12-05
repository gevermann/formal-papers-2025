module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "On
   Repetitive Finite Automata with Translucent Words", arXiv:2507.15315,
   https://arxiv.org/abs/2507.15315, DOI: https://doi.org/10.4204/EPTCS.422.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.NFA
public import Papers.arxiv_2507_15315.Defs
public import Papers.arxiv_2507_15315.ReadAll

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Computability.DFA
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Regular Sublanguages, Semi-Linearity, `L_lin`, `L_{eq2}`, and `L_∨`

Formalizes Proposition `PropRegSubLAng`, Corollary `CorSemiLin`, Proposition `PropLlin`, and the
`NFAwtl`/`DFAwtl` constructions for `L_{eq2}` and `L_∨` from Section 1 of František Mráz and
Friedrich Otto, *On Repetitive Finite Automata with Translucent Words* (`arXiv:2507.15315`),
unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2507_15315.propRegSubLang`: Proposition `PropRegSubLAng` (`main.tex:365-369`).
* `Papers.arxiv_2507_15315.isSemilinearLanguage_of_isRegular`: Parikh's theorem for regular
  languages via `Cslib.Language.IsRegular.iff_regex` and Mathlib's `IsSemilinearSet`.
* `Papers.arxiv_2507_15315.corSemiLin`: Corollary `CorSemiLin` (`main.tex:375-378`).
* `Papers.arxiv_2507_15315.propLlin`: Proposition `PropLlin` (`main.tex:384-386`).
* `Papers.arxiv_2507_15315.langEq2_mem_classDFAwtl` and
  `Papers.arxiv_2507_15315.langVee_mem_classNFAwtl` (`main.tex:389, 398, 651`).
-/

public section

namespace Papers.arxiv_2507_15315

open scoped Computability Pointwise

universe u v

/-! ### Proposition `PropRegSubLAng`: letter-equivalent regular sublanguage -/

/-- The underlying ordinary `NFA` of an `RNFAwtw` obtained by ignoring translucency sets (reading
strictly from left to right). -/
def toLeftToRightNFA {Q : Type u} {α : Type v} (A : RNFAwtw Q α) : NFA α Q where
  step q a := A.delta q a
  start := A.init
  accept := { q | A.sentinel q = .accept }

/-- Effectively construct from a non-repetitive `NFAwtw` `A` an ordinary `NFA` accepting a regular
sublanguage of `L(A)` that is letter-equivalent to `L(A)` (`main.tex:365-369`). -/
def regularSubNFA {Q : Type u} {α : Type v} (A : RNFAwtw Q α) :
    NFA α (Q ⊕ CleanState A) :=
  toLeftToRightNFA (readAllNFAwtw A)

private theorem steps_of_nfa_evalFrom {Q : Type u} {α : Type v} (A : RNFAwtw Q α) :
    ∀ (w : List α) (q q' : Q), q' ∈ (toLeftToRightNFA A).evalFrom {q} w →
      A.Steps (.state q w) (.state q' []) := by
  intro w
  induction w with
  | nil =>
    intro q q' hq'
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hq'
    subst hq'
    exact A.steps_refl _
  | cons ch w' ih =>
    intro q q' hq'
    rw [NFA.evalFrom_cons] at hq'
    have hstepSet : (toLeftToRightNFA A).stepSet {q} ch = A.delta q ch := by
      ext r; simp [NFA.stepSet, toLeftToRightNFA]
    rw [hstepSet] at hq'
    rw [NFA.mem_evalFrom_iff_exists] at hq'
    rcases hq' with ⟨q₁, hq₁, hq'⟩
    have h1 : A.Step (.state q (ch :: w')) (.state q₁ w') :=
      RNFAwtw.Step.read (u := []) (a := ch) (v := w') rfl (Language.nil_mem_kstar _) hq₁
    exact A.steps_head h1 (ih q₁ q' hq')

private theorem toLeftToRightNFA_accepts_le {Q : Type u} {α : Type v} (A : RNFAwtw Q α) :
    (toLeftToRightNFA A).accepts ≤ A.language := by
  intro w hw
  change w ∈ (toLeftToRightNFA A).accepts at hw
  rw [NFA.mem_accepts] at hw
  rcases hw with ⟨q_acc, hacc, hmem⟩
  rw [NFA.mem_evalFrom_iff_exists] at hmem
  rcases hmem with ⟨q₀, hq₀, hrun⟩
  change w ∈ A.language
  rw [RNFAwtw.mem_language_iff]
  refine ⟨q₀, hq₀, A.steps_trans (steps_of_nfa_evalFrom A w q₀ q_acc hrun) ?_⟩
  exact A.steps_single (RNFAwtw.Step.acceptSentinel (Language.nil_mem_kstar _) hacc)

private theorem exists_perm_mem_nfa_of_steps {Q : Type u} {α : Type v} {A : RNFAwtw Q α}
    (hnr : A.IsNonRepetitive) (hae : A.AcceptsOnlyEmpty) :
    ∀ {n : ℕ} {q : Q} {w : List α}, A.StepsN n (.state q w) .accept →
      ∃ w' : List α, w.Perm w' ∧ ∃ q_acc ∈ (toLeftToRightNFA A).accept,
        q_acc ∈ (toLeftToRightNFA A).evalFrom {q} w' := by
  intro n
  induction n with
  | zero =>
    intro q w h
    rw [RNFAwtw.stepsN_zero_iff] at h
    cases h
  | succ n ih =>
    intro q w h
    rw [RNFAwtw.stepsN_succ_iff] at h
    rcases h with ⟨cfg, hstep, hn⟩
    cases hstep with
    | @read _ q₁ _ u v ch hw hu hq₁ =>
      obtain ⟨w', hperm, q_acc, hacc, heval⟩ := ih hn
      refine ⟨ch :: w', ?_, q_acc, hacc, ?_⟩
      · rw [hw]
        exact (List.perm_middle (l₁ := u) (a := ch) (l₂ := v)).trans (hperm.cons ch)
      · rw [NFA.evalFrom_cons]
        have hstepSet : (toLeftToRightNFA A).stepSet {q} ch = A.delta q ch := by
          ext r; simp [NFA.stepSet, toLeftToRightNFA]
        rw [hstepSet, NFA.mem_evalFrom_iff_exists]
        exact ⟨q₁, hq₁, heval⟩
    | rejectRead _ _ _ _ =>
      cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨n, hn⟩)
    | acceptSentinel hw hacc =>
      have hnil : w = [] := (RNFAwtw.acceptsOnlyEmpty_iff A).mp hae q w
        (RNFAwtw.Step.acceptSentinel hw hacc)
      subst hnil
      exact ⟨[], List.Perm.refl [], q, hacc, by simp⟩
    | rejectSentinel _ _ =>
      cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨n, hn⟩)
    | gotoSentinel _ hgoto _ =>
      rcases (RNFAwtw.isNonRepetitive_iff A).mp hnr q with hs | hs <;> simp [hs] at hgoto

theorem regularSubNFA_accepts_isRegular {Q : Type u} {α : Type v} [Finite Q] (A : RNFAwtw Q α) :
    (regularSubNFA A).accepts.IsRegular := by
  classical
  have : Fintype (Q ⊕ CleanState A) := Fintype.ofFinite _
  let e : Q ⊕ CleanState A ≃ Fin (Fintype.card (Q ⊕ CleanState A)) := Fintype.equivFin _
  let M : NFA α (Fin (Fintype.card (Q ⊕ CleanState A))) := {
    step q ch := e '' (regularSubNFA A).step (e.symm q) ch
    start := e '' (regularSubNFA A).start
    accept := e '' (regularSubNFA A).accept
  }
  have heval : ∀ w S, M.evalFrom (e '' S) w = e '' (regularSubNFA A).evalFrom S w := by
    intro w
    induction w with
    | nil => intro S; simp
    | cons ch w' ih =>
      intro S
      rw [NFA.evalFrom_cons, NFA.evalFrom_cons, ← ih]
      congr 1
      ext y
      simp only [NFA.mem_stepSet, Set.mem_image, M]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩
        rw [Equiv.symm_apply_apply] at ht
        exact ⟨t, ⟨s, hs, ht⟩, rfl⟩
      · rintro ⟨t, ⟨s, hs, ht⟩, rfl⟩
        exact ⟨e s, ⟨s, hs, rfl⟩, ⟨t, by simpa using ht, rfl⟩⟩
  have hacc : M.accepts = (regularSubNFA A).accepts := by
    ext w
    simp only [NFA.mem_accepts, M, heval, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, ⟨q', hq', heq⟩⟩
      have : q' = q := e.injective heq
      subst this
      exact ⟨q', hq, hq'⟩
    · rintro ⟨q, hq, hq'⟩
      exact ⟨e q, ⟨q, hq, rfl⟩, ⟨q, hq', rfl⟩⟩
  rw [← hacc]
  exact ⟨Set (Fin (Fintype.card (Q ⊕ CleanState A))), inferInstance, M.toDFA, M.toDFA_correct⟩

/-- **Proposition `PropRegSubLAng`** (`main.tex:365-369`, citing `[otto271]`): for any
non-repetitive `NFAwtw` `A` with finitely many states, the effectively constructed NFA
`regularSubNFA A` accepts a regular sublanguage `R ⊆ L(A)` that is letter-equivalent to `L(A)`. -/
theorem propRegSubLang {Q : Type u} {α : Type v} [Finite Q] [DecidableEq α]
    (A : RNFAwtw Q α) (hnr : A.IsNonRepetitive) :
    (regularSubNFA A).accepts.IsRegular ∧
    (regularSubNFA A).accepts ≤ A.language ∧
    LetterEquiv (regularSubNFA A).accepts A.language := by
  have hlang : (readAllNFAwtw A).language = A.language := readAllNFAwtw_language hnr
  have hsub : (regularSubNFA A).accepts ≤ A.language := by
    rw [← hlang]
    exact toLeftToRightNFA_accepts_le (readAllNFAwtw A)
  refine ⟨regularSubNFA_accepts_isRegular A, hsub, ?_⟩
  rw [letterEquiv_iff]
  apply Set.Subset.antisymm
  · intro v hv
    rcases (mem_parikhImage_iff).mp hv with ⟨w, hw, rfl⟩
    exact (mem_parikhImage_iff).mpr ⟨w, hsub hw, rfl⟩
  · intro v hv
    rcases (mem_parikhImage_iff).mp hv with ⟨w, hw, rfl⟩
    rw [← hlang, RNFAwtw.mem_language_iff] at hw
    rcases hw with ⟨q₀, hq₀, hst⟩
    rw [RNFAwtw.steps_iff_exists_stepsN] at hst
    rcases hst with ⟨n, hn⟩
    obtain ⟨w', hperm, q_acc, hacc, heval⟩ :=
      exists_perm_mem_nfa_of_steps (readAllNFAwtw_isNonRepetitive A)
        (readAllNFAwtw_acceptsOnlyEmpty A) hn
    rw [mem_parikhImage_iff]
    refine ⟨w', ?_, (parikh_eq_of_perm hperm).symm⟩
    rw [NFA.mem_accepts]
    refine ⟨q_acc, hacc, ?_⟩
    exact (NFA.mem_evalFrom_iff_exists).mpr ⟨q₀, hq₀, heval⟩

/-! ### Parikh's theorem for regular languages and Corollary `CorSemiLin` -/

private theorem parikhImage_zero {α : Type v} [DecidableEq α] :
    parikhImage (0 : Language α) = ∅ := by
  ext v; simp [mem_parikhImage_iff, Language.notMem_zero]

private theorem parikhImage_one {α : Type v} [DecidableEq α] :
    parikhImage (1 : Language α) = {0} := by
  ext v
  simp only [mem_parikhImage_iff, Language.mem_one, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl, rfl⟩; exact parikh_nil
  · rintro rfl; exact ⟨[], rfl, parikh_nil⟩

private theorem parikhImage_singleton_char {α : Type v} [DecidableEq α] (ch : α) :
    parikhImage ({[ch]} : Language α) = {Pi.single ch 1} := by
  ext v
  simp only [mem_parikhImage_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have : w = [ch] := hw
    subst this
    exact parikh_singleton ch
  · rintro rfl
    exact ⟨[ch], rfl, parikh_singleton ch⟩

private theorem parikhImage_add {α : Type v} [DecidableEq α] (L₁ L₂ : Language α) :
    parikhImage (L₁ + L₂) = parikhImage L₁ ∪ parikhImage L₂ := by
  ext v
  simp only [mem_parikhImage_iff, Language.mem_add, Set.mem_union]
  constructor
  · rintro ⟨w, hw | hw, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨w, hw, rfl⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ⟨w, Or.inl hw, rfl⟩
    · exact ⟨w, Or.inr hw, rfl⟩

private theorem parikhImage_mul {α : Type v} [DecidableEq α] (L₁ L₂ : Language α) :
    parikhImage (L₁ * L₂) = parikhImage L₁ + parikhImage L₂ := by
  ext v
  simp only [mem_parikhImage_iff, Language.mem_mul, Set.mem_add]
  constructor
  · rintro ⟨w, ⟨u, hu, u', hu', rfl⟩, rfl⟩
    exact ⟨parikh u, ⟨u, hu, rfl⟩, parikh u', ⟨u', hu', rfl⟩, (parikh_append u u').symm⟩
  · rintro ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rcases hv₁ with ⟨u, hu, rfl⟩
    rcases hv₂ with ⟨u', hu', rfl⟩
    exact ⟨u ++ u', ⟨u, hu, u', hu', rfl⟩, parikh_append u u'⟩

private theorem parikhImage_kstar {α : Type v} [DecidableEq α] (L : Language α) :
    parikhImage (L∗) = (AddSubmonoid.closure (parikhImage L) : Set (α → ℕ)) := by
  ext v
  simp only [mem_parikhImage_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Language.mem_kstar] at hw
    rcases hw with ⟨S, rfl, hS⟩
    induction S with
    | nil =>
      rw [List.flatten_nil, parikh_nil]
      exact zero_mem _
    | cons x S' ih =>
      rw [List.flatten_cons, parikh_append]
      exact add_mem
        (AddSubmonoid.subset_closure ((mem_parikhImage_iff).mpr ⟨x, hS x List.mem_cons_self, rfl⟩))
        (ih fun y hy ↦ hS y (List.mem_cons_of_mem x hy))
  · intro hv
    induction hv using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases (mem_parikhImage_iff).mp hx with ⟨w, hw, rfl⟩
      exact ⟨w, mem_kstar_of_mem hw, rfl⟩
    | zero =>
      exact ⟨[], Language.nil_mem_kstar L, parikh_nil⟩
    | add x y _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨u, hu, rfl⟩
      rcases ih₂ with ⟨u', hu', rfl⟩
      exact ⟨u ++ u', append_mem_kstar hu hu', parikh_append u u'⟩

private theorem isSemilinearLanguage_regex {α : Type v} [DecidableEq α]
    (r : RegularExpression α) : IsSemilinearLanguage r.matches' := by
  rw [isSemilinearLanguage_iff]
  induction r with
  | zero =>
    rw [RegularExpression.zero_def, RegularExpression.matches'_zero, parikhImage_zero]
    exact IsSemilinearSet.empty
  | epsilon =>
    rw [RegularExpression.one_def, RegularExpression.matches'_epsilon, parikhImage_one]
    exact IsSemilinearSet.singleton 0
  | char ch =>
    rw [RegularExpression.matches'_char, parikhImage_singleton_char]
    exact IsSemilinearSet.singleton _
  | plus P Q ihP ihQ =>
    rw [RegularExpression.plus_def, RegularExpression.matches'_add, parikhImage_add]
    exact ihP.union ihQ
  | comp P Q ihP ihQ =>
    rw [RegularExpression.comp_def, RegularExpression.matches'_mul, parikhImage_mul]
    exact ihP.add ihQ
  | star P ihP =>
    rw [RegularExpression.matches'_star, parikhImage_kstar]
    exact ihP.closure

/-- Parikh's theorem for regular languages: every regular language over a finite alphabet is
semi-linear. -/
theorem isSemilinearLanguage_of_isRegular {α : Type v} [Finite α] [DecidableEq α]
    {L : Language α} (hreg : L.IsRegular) : IsSemilinearLanguage L := by
  obtain ⟨r, rfl⟩ := Cslib.Language.IsRegular.iff_regex.mp hreg
  exact isSemilinearLanguage_regex r

/-- **Corollary `CorSemiLin`** (`main.tex:375-378`, citing `[otto271]`): every language accepted by
a non-repetitive `NFAwtw` over a finite alphabet is semi-linear. -/
theorem corSemiLin {α : Type v} [Finite α] [DecidableEq α] {L : Language α}
    (hL : L ∈ ClassNFAwtw α) : IsSemilinearLanguage L := by
  rcases (mem_classNFAwtw_iff).mp hL with ⟨Q, hQ, A, hnr, rfl⟩
  obtain ⟨hreg, _, heq⟩ := propRegSubLang A hnr
  rw [isSemilinearLanguage_iff, ← (letterEquiv_iff).mp heq]
  exact (isSemilinearLanguage_iff).mp (isSemilinearLanguage_of_isRegular hreg)

/-! ### Proposition `PropLlin`: `L_lin ∉ L(NFAwtw)` (and `L_{2lin} ∉ L(NFAwtw)`) -/

private theorem dfa_eval_append {α σ : Type*} (M : DFA α σ) (u v : List α) :
    M.eval (u ++ v) = M.evalFrom (M.eval u) v :=
  M.evalFrom_of_append M.start u v

private theorem not_isRegular_of_anbn_family {S : Set ℕ} (hinf : S.Infinite)
    (L : Language BinChar)
    (hL : ∀ w, w ∈ L ↔ ∃ n ∈ S, w = List.replicate n .a ++ List.replicate n .b) :
    ¬ L.IsRegular := by
  rintro ⟨Q, hQ, M, hM⟩
  have hne : ∃ i j : ℕ, i < j ∧ i ∈ S ∧ j ∈ S ∧
      M.eval (List.replicate i .a) = M.eval (List.replicate j .a) := by
    obtain ⟨f, hfinj, hfmem⟩ : ∃ f : Fin (Fintype.card Q + 1) → ℕ,
        Function.Injective f ∧ ∀ k, f k ∈ S := by
      obtain ⟨T, hTS, hTcard⟩ := hinf.exists_subset_card_eq (Fintype.card Q + 1)
      let e := T.equivFinOfCardEq hTcard
      refine ⟨fun k ↦ (e.symm k).1, ?_, fun k ↦ hTS (e.symm k).2⟩
      intro k₁ k₂ h
      exact e.symm.injective (Subtype.ext h)
    obtain ⟨k₁, k₂, hne_k, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (f := fun k ↦ M.eval (List.replicate (f k) .a)) (by simp)
    have hfne : f k₁ ≠ f k₂ := fun h ↦ hne_k (hfinj h)
    rcases lt_or_gt_of_ne hfne with hlt | hlt
    · exact ⟨f k₁, f k₂, hlt, hfmem k₁, hfmem k₂, hst⟩
    · exact ⟨f k₂, f k₁, hlt, hfmem k₂, hfmem k₁, hst.symm⟩
  rcases hne with ⟨i, j, hij, hiS, _, hst⟩
  have hi_mem : List.replicate i .a ++ List.replicate i .b ∈ M.accepts := by
    rw [hM, hL]
    exact ⟨i, hiS, rfl⟩
  have hj_mem : List.replicate j .a ++ List.replicate i .b ∈ M.accepts := by
    rw [DFA.mem_accepts, dfa_eval_append] at hi_mem ⊢
    rwa [← hst]
  rw [hM, hL] at hj_mem
  rcases hj_mem with ⟨n, _, heq⟩
  have hca := congrArg (List.count BinChar.a) heq
  have hcb := congrArg (List.count BinChar.b) heq
  simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
    show (BinChar.a == BinChar.b) = false by rfl,
    show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true] at hca hcb
  omega

private theorem not_mem_classNFAwtw_of_anbn_family {S : Set ℕ} (hinf : S.Infinite)
    (L : Language BinChar)
    (hL : ∀ w, w ∈ L ↔ ∃ n ∈ S, w = List.replicate n .a ++ List.replicate n .b) :
    L ∉ ClassNFAwtw BinChar := by
  intro hmem
  rcases (mem_classNFAwtw_iff).mp hmem with ⟨Q, hQ, A, hnr, hA⟩
  obtain ⟨hreg, hsub, heq⟩ := propRegSubLang A hnr
  rw [hA] at hsub heq
  have hRL : (regularSubNFA A).accepts = L := by
    apply le_antisymm hsub
    intro w hw
    have hp : parikh w ∈ parikhImage (regularSubNFA A).accepts := by
      rw [(letterEquiv_iff).mp heq, mem_parikhImage_iff]
      exact ⟨w, hw, rfl⟩
    rcases (mem_parikhImage_iff).mp hp with ⟨w', hw', hpw⟩
    have hw'L : w' ∈ L := hsub hw'
    rcases (hL w).mp hw with ⟨n, _, rfl⟩
    rcases (hL w').mp hw'L with ⟨m, _, rfl⟩
    have hcnt : (List.replicate m BinChar.a ++ List.replicate m BinChar.b).count BinChar.a =
        (List.replicate n BinChar.a ++ List.replicate n BinChar.b).count BinChar.a := by
      simpa [parikh_apply] using congrFun hpw BinChar.a
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
      show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true, add_zero] at hcnt
    subst hcnt
    exact hw'
  rw [hRL] at hreg
  exact not_isRegular_of_anbn_family hinf L hL hreg

/-- **Proposition `PropLlin`** (`main.tex:384-386`, citing `[otto271]`): the deterministic linear
language `L_lin = { a^n b^n | n ≥ 0 }` is not accepted by any `NFAwtw`. -/
theorem propLlin : langLinZero ∉ ClassNFAwtw BinChar :=
  not_mem_classNFAwtw_of_anbn_family Set.infinite_univ langLinZero fun w ↦ by
    simp [mem_langLinZero_iff]

/-- The positive-exponent variant `{ a^n b^n | n ≥ 1 }` (`main.tex:463`) is likewise not accepted
by any `NFAwtw`. -/
theorem propLlin_pos : langLin ∉ ClassNFAwtw BinChar := by
  have hinf : ({ n : ℕ | 1 ≤ n }).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ n + 1)
      (fun _ _ h ↦ by dsimp at h; omega) (fun n ↦ by dsimp; omega)
  exact not_mem_classNFAwtw_of_anbn_family hinf langLin fun w ↦ by
    simp [mem_langLin_iff]

/-- As remarked at `main.tex:503-508`, `L_{2lin} = { a^{2n} b^{2n} | n ≥ 1 }` is not accepted by any
`NFAwtw`. -/
theorem lang2Lin_notMem_classNFAwtw : lang2Lin ∉ ClassNFAwtw BinChar := by
  have hinf : ({ m : ℕ | ∃ n, 1 ≤ n ∧ m = 2 * n }).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n ↦ 2 * (n + 1)) ?_ ?_
    · intro x y h; dsimp at h; omega
    · intro n; exact ⟨n + 1, by omega, rfl⟩
  refine not_mem_classNFAwtw_of_anbn_family hinf lang2Lin fun w ↦ ?_
  rw [mem_lang2Lin_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact ⟨2 * n, ⟨n, hn, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, rfl⟩

/-! ### `L_{eq2} ∈ L(DFAwtl)` and `L_∨ ∈ L(NFAwtl)` (`main.tex:389, 398, 651`) -/

private theorem exists_first_mem {α : Type*} {x : α} {l : List α} (h : x ∈ l) :
    ∃ u v, l = u ++ x :: v ∧ x ∉ u := by
  classical
  induction l with
  | nil => cases h
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy; exact ⟨[], ys, rfl, by simp⟩
    · rcases List.mem_cons.mp h with rfl | hys
      · exact absurd rfl hxy
      · rcases ih hys with ⟨u, v, rfl, hno⟩
        exact ⟨y :: u, v, rfl, fun hm ↦ by
          rcases List.mem_cons.mp hm with rfl | hu
          · exact hxy rfl
          · exact hno hu⟩

/-- States of the 3-state `DFAwtl` accepting `L_{eq2} = { w ∈ {a, b}* | |w|_a = |w|_b }`. -/
inductive Eq2State : Type where
  /-- Balanced state (accepts `[]`; reads `a` to `needB`, reads `b` to `needA`). -/
  | bal : Eq2State
  /-- Needs a `b` (skips `a`). -/
  | needB : Eq2State
  /-- Needs an `a` (skips `b`). -/
  | needA : Eq2State
deriving DecidableEq

/-- `Fintype` instance for `Eq2State`. -/
instance instFintypeEq2State : Fintype Eq2State where
  elems := {.bal, .needB, .needA}
  complete x := by cases x <;> simp

/-- 3-state `DFAwtl` accepting `L_{eq2}`. -/
def automatonEq2 : RNFAwtw Eq2State BinChar where
  init := {.bal}
  tau
    | .bal => 0
    | .needB => {[.a]}
    | .needA => {[.b]}
  delta
    | .bal, .a => {.needB}
    | .bal, .b => {.needA}
    | .needB, .b => {.bal}
    | .needA, .a => {.bal}
    | _, _ => ∅
  sentinel
    | .bal => .accept
    | _ => .reject
  tau_finite
    | .bal => Set.finite_empty
    | .needB => Set.finite_singleton _
    | .needA => Set.finite_singleton _
  tau_prefixCode
    | .bal => IsPrefixCode.empty
    | .needB => IsPrefixCode.singleton (List.cons_ne_nil _ _)
    | .needA => IsPrefixCode.singleton (List.cons_ne_nil _ _)
  tau_disjoint_readable q u hu ch hne := by
    cases q with
    | bal => exact hu.elim
    | needB =>
      have hu' : u = [.a] := hu; subst hu'
      cases ch <;> simp at hne ⊢
    | needA =>
      have hu' : u = [.b] := hu; subst hu'
      cases ch <;> simp at hne ⊢

private theorem mem_kstar_singleton_char {α : Type v} {ch : α} {u : List α} :
    u ∈ ({[ch]} : Language α)∗ ↔ ∀ x ∈ u, x = ch := by
  constructor
  · intro hu x hx
    rw [Language.mem_kstar] at hu
    rcases hu with ⟨S, rfl, hS⟩
    rcases List.mem_flatten.mp hx with ⟨y, hyS, hxy⟩
    have hy : y = [ch] := hS y hyS
    subst hy
    exact List.mem_singleton.mp hxy
  · intro h
    induction u with
    | nil => exact Language.nil_mem_kstar _
    | cons x r ih =>
      have hxa : x = ch := h x List.mem_cons_self
      subst hxa
      exact append_mem_kstar (mem_kstar_of_mem rfl)
        (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

private theorem automatonEq2_language : automatonEq2.language = langEq2 := by
  have hiff : ∀ n w, w.length ≤ n →
      (automatonEq2.Steps (.state .bal w) .accept ↔ w.count .a = w.count .b) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw0
      exact ⟨fun _ ↦ rfl, fun _ ↦ automatonEq2.steps_single
        (RNFAwtw.Step.acceptSentinel (Language.nil_mem_kstar _) rfl)⟩
    | succ n ih =>
      intro w hw
      cases w with
      | nil =>
        exact ⟨fun _ ↦ rfl, fun _ ↦ automatonEq2.steps_single
          (RNFAwtw.Step.acceptSentinel (Language.nil_mem_kstar _) rfl)⟩
      | cons ch rest =>
        constructor
        · intro hst
          rw [RNFAwtw.steps_iff_exists_stepsN] at hst
          rcases hst with ⟨m, hm⟩
          cases m with
          | zero => rw [RNFAwtw.stepsN_zero_iff] at hm; cases hm
          | succ m₁ =>
            rw [RNFAwtw.stepsN_succ_iff] at hm
            rcases hm with ⟨cfg1, hstep1, hm₁⟩
            cases hstep1 with
            | @read _ q₁ _ u₁ v₁ d₁ hw₁ hu₁ hq₁ =>
              have hu₁0 : u₁ = [] := by
                have : automatonEq2.tau .bal = 0 := rfl
                rw [this, kstar_zero_eq_one, Language.mem_one] at hu₁
                exact hu₁
              subst hu₁0
              rw [List.nil_append] at hw₁ hm₁
              cases d₁ with
              | a =>
                have hq₁eq : q₁ = .needB := hq₁; subst hq₁eq
                cases m₁ with
                | zero => rw [RNFAwtw.stepsN_zero_iff] at hm₁; cases hm₁
                | succ m₂ =>
                  rw [RNFAwtw.stepsN_succ_iff] at hm₁
                  rcases hm₁ with ⟨cfg2, hstep2, hm₂⟩
                  cases hstep2 with
                  | @read _ q₂ _ u₂ v₂ d₂ hw₂ hu₂ hq₂ =>
                    cases d₂ with
                    | a => simp [automatonEq2] at hq₂
                    | b =>
                      have hq₂eq : q₂ = .bal := hq₂; subst hq₂eq
                      have hlen : (u₂ ++ v₂).length ≤ n := by
                        have : (ch :: rest).length = (u₂ ++ v₂).length + 2 := by
                          rw [hw₁, hw₂]; simp [List.length_append]; omega
                        omega
                      have hbal := (ih (u₂ ++ v₂) hlen).mp
                        ((automatonEq2.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
                      rw [hw₁, hw₂]
                      simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte,
                        show (BinChar.a == BinChar.b) = false by rfl,
                        show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true] at hbal ⊢
                      omega
                  | rejectRead _ _ _ _ =>
                    cases (automatonEq2.steps_from_reject_iff).mp
                      ((automatonEq2.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
                  | acceptSentinel _ hacc => simp [automatonEq2] at hacc
                  | rejectSentinel _ _ =>
                    cases (automatonEq2.steps_from_reject_iff).mp
                      ((automatonEq2.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
                  | gotoSentinel _ hgoto _ => simp [automatonEq2] at hgoto
              | b =>
                have hq₁eq : q₁ = .needA := hq₁; subst hq₁eq
                cases m₁ with
                | zero => rw [RNFAwtw.stepsN_zero_iff] at hm₁; cases hm₁
                | succ m₂ =>
                  rw [RNFAwtw.stepsN_succ_iff] at hm₁
                  rcases hm₁ with ⟨cfg2, hstep2, hm₂⟩
                  cases hstep2 with
                  | @read _ q₂ _ u₂ v₂ d₂ hw₂ hu₂ hq₂ =>
                    cases d₂ with
                    | b => simp [automatonEq2] at hq₂
                    | a =>
                      have hq₂eq : q₂ = .bal := hq₂; subst hq₂eq
                      have hlen : (u₂ ++ v₂).length ≤ n := by
                        have : (ch :: rest).length = (u₂ ++ v₂).length + 2 := by
                          rw [hw₁, hw₂]; simp [List.length_append]; omega
                        omega
                      have hbal := (ih (u₂ ++ v₂) hlen).mp
                        ((automatonEq2.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
                      rw [hw₁, hw₂]
                      simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte,
                        show (BinChar.a == BinChar.b) = false by rfl,
                        show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true] at hbal ⊢
                      omega
                  | rejectRead _ _ _ _ =>
                    cases (automatonEq2.steps_from_reject_iff).mp
                      ((automatonEq2.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
                  | acceptSentinel _ hacc => simp [automatonEq2] at hacc
                  | rejectSentinel _ _ =>
                    cases (automatonEq2.steps_from_reject_iff).mp
                      ((automatonEq2.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
                  | gotoSentinel _ hgoto _ => simp [automatonEq2] at hgoto
            | rejectRead _ _ _ _ =>
              cases (automatonEq2.steps_from_reject_iff).mp
                ((automatonEq2.steps_iff_exists_stepsN).mpr ⟨m₁, hm₁⟩)
            | acceptSentinel hw0 _ =>
              have : automatonEq2.tau .bal = 0 := rfl
              rw [this, kstar_zero_eq_one, Language.mem_one] at hw0
              cases hw0
            | rejectSentinel _ hrej => simp [automatonEq2] at hrej
            | gotoSentinel _ hgoto _ => simp [automatonEq2] at hgoto
        · intro hcnt
          cases ch with
          | a =>
            have hbpos : 0 < rest.count .b := by
              simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
                show (BinChar.a == BinChar.b) = false by rfl, Bool.false_eq_true] at hcnt
              omega
            obtain ⟨u, v, rfl, hno⟩ := exists_first_mem (List.count_pos_iff.mp hbpos)
            have hu_a : u ∈ (automatonEq2.tau .needB)∗ :=
              mem_kstar_singleton_char.mpr fun z hz ↦ by
                cases z with
                | a => rfl
                | b => exact absurd hz hno
            have hlen : (u ++ v).length ≤ n := by simp at hw ⊢; omega
            have hbal : (u ++ v).count .a = (u ++ v).count .b := by
              simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte,
                show (BinChar.a == BinChar.b) = false by rfl,
                show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true] at hcnt ⊢
              omega
            refine automatonEq2.steps_head
              (RNFAwtw.Step.read (u := []) (a := .a) rfl (Language.nil_mem_kstar _) rfl) ?_
            exact automatonEq2.steps_head
              (RNFAwtw.Step.read (u := u) (a := .b) rfl hu_a rfl) ((ih _ hlen).mpr hbal)
          | b =>
            have hapos : 0 < rest.count .a := by
              simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
                show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true] at hcnt
              omega
            obtain ⟨u, v, rfl, hno⟩ := exists_first_mem (List.count_pos_iff.mp hapos)
            have hu_b : u ∈ (automatonEq2.tau .needA)∗ :=
              mem_kstar_singleton_char.mpr fun z hz ↦ by
                cases z with
                | b => rfl
                | a => exact absurd hz hno
            have hlen : (u ++ v).length ≤ n := by simp at hw ⊢; omega
            have hbal : (u ++ v).count .a = (u ++ v).count .b := by
              simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte,
                show (BinChar.a == BinChar.b) = false by rfl,
                show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true] at hcnt ⊢
              omega
            refine automatonEq2.steps_head
              (RNFAwtw.Step.read (u := []) (a := .b) rfl (Language.nil_mem_kstar _) rfl) ?_
            exact automatonEq2.steps_head
              (RNFAwtw.Step.read (u := u) (a := .a) rfl hu_b rfl) ((ih _ hlen).mpr hbal)
  ext w
  rw [RNFAwtw.mem_language_iff, mem_langEq2_iff]
  constructor
  · rintro ⟨q₀, hq₀, hst⟩
    have : q₀ = .bal := hq₀; subst this
    exact (hiff w.length w le_rfl).mp hst
  · intro hw
    exact ⟨.bal, rfl, (hiff w.length w le_rfl).mpr hw⟩

/-- `L_{eq2} = { w ∈ {a, b}* | |w|_a = |w|_b } ∈ L(DFAwtl)` (`main.tex:389`). -/
theorem langEq2_mem_classDFAwtl : langEq2 ∈ ClassDFAwtl BinChar := by
  rw [mem_classDFAwtl_iff]
  refine ⟨Eq2State, inferInstance, automatonEq2, ?_, automatonEq2_language⟩
  rw [RNFAwtw.isDFAwtl_iff, RNFAwtw.isNFAwtl_iff, RNFAwtw.isNonRepetitive_iff,
    RNFAwtw.isLenRestricted_iff, RNFAwtw.isDeterministic_iff]
  refine ⟨⟨?_, ?_⟩, ⟨.bal, rfl, fun _ h ↦ h⟩, ?_, ?_⟩
  · rintro (q | q | q)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  · intro q u hu
    cases q with
    | bal => exact hu.elim
    | needB => have : u = [.a] := hu; subst this; simp
    | needA => have : u = [.b] := hu; subst this; simp
  · intro q ch
    cases q <;> cases ch <;> simp [automatonEq2, Set.subsingleton_singleton]
  · intro q S hS
    cases q <;> simp [automatonEq2] at hS

/-- States of the 4-state `DFAwtl` accepting `{ w ∈ {a, b}* | |w|_b = 2 * |w|_a }`. -/
inductive DoubleBState : Type where
  /-- Balanced state: accepts `[]`; reads `a` to `need2B` or `b` to `sawB`. -/
  | bal : DoubleBState
  /-- Needs two `b`s (skips `a`). -/
  | need2B : DoubleBState
  /-- Needs one `b` (skips `a`). -/
  | need1B : DoubleBState
  /-- Saw one `b`, needs one `a` and one `b` (skips `b`, reads `a` to `need1B`). -/
  | sawB : DoubleBState
deriving DecidableEq

/-- `Fintype` instance for `DoubleBState`. -/
instance instFintypeDoubleBState : Fintype DoubleBState where
  elems := {.bal, .need2B, .need1B, .sawB}
  complete x := by cases x <;> simp

/-- 4-state `DFAwtl` accepting `{ w ∈ {a, b}* | |w|_b = 2 * |w|_a }`. -/
def automatonDoubleB : RNFAwtw DoubleBState BinChar where
  init := {.bal}
  tau
    | .bal => 0
    | .need2B => {[.a]}
    | .need1B => {[.a]}
    | .sawB => {[.b]}
  delta
    | .bal, .a => {.need2B}
    | .bal, .b => {.sawB}
    | .need2B, .b => {.need1B}
    | .need1B, .b => {.bal}
    | .sawB, .a => {.need1B}
    | _, _ => ∅
  sentinel
    | .bal => .accept
    | _ => .reject
  tau_finite
    | .bal => Set.finite_empty
    | .need2B => Set.finite_singleton _
    | .need1B => Set.finite_singleton _
    | .sawB => Set.finite_singleton _
  tau_prefixCode
    | .bal => IsPrefixCode.empty
    | .need2B => IsPrefixCode.singleton (List.cons_ne_nil _ _)
    | .need1B => IsPrefixCode.singleton (List.cons_ne_nil _ _)
    | .sawB => IsPrefixCode.singleton (List.cons_ne_nil _ _)
  tau_disjoint_readable q u hu ch hne := by
    cases q with
    | bal => exact hu.elim
    | need2B => have hu' : u = [.a] := hu; subst hu'; cases ch <;> simp at hne ⊢
    | need1B => have hu' : u = [.a] := hu; subst hu'; cases ch <;> simp at hne ⊢
    | sawB => have hu' : u = [.b] := hu; subst hu'; cases ch <;> simp at hne ⊢

private theorem automatonDoubleB_language :
    automatonDoubleB.language = ({ w | w.count .b = 2 * w.count .a } : Language BinChar) := by
  have hiff : ∀ n w, w.length ≤ n →
      (automatonDoubleB.Steps (.state .bal w) .accept ↔ w.count .b = 2 * w.count .a) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw0
      exact ⟨fun _ ↦ rfl, fun _ ↦ automatonDoubleB.steps_single
        (RNFAwtw.Step.acceptSentinel (Language.nil_mem_kstar _) rfl)⟩
    | succ n ih =>
      intro w hw
      cases w with
      | nil =>
        exact ⟨fun _ ↦ rfl, fun _ ↦ automatonDoubleB.steps_single
          (RNFAwtw.Step.acceptSentinel (Language.nil_mem_kstar _) rfl)⟩
      | cons ch rest =>
        constructor
        · intro hst
          rw [RNFAwtw.steps_iff_exists_stepsN] at hst
          rcases hst with ⟨m, hm⟩
          cases m with
          | zero => rw [RNFAwtw.stepsN_zero_iff] at hm; cases hm
          | succ m₁ =>
            rw [RNFAwtw.stepsN_succ_iff] at hm
            rcases hm with ⟨cfg1, hstep1, hm₁⟩
            cases hstep1 with
            | @read _ q₁ _ u₁ v₁ d₁ hw₁ hu₁ hq₁ =>
              have hu₁0 : u₁ = [] := by
                have : automatonDoubleB.tau .bal = 0 := rfl
                rw [this, kstar_zero_eq_one, Language.mem_one] at hu₁
                exact hu₁
              subst hu₁0
              rw [List.nil_append] at hw₁ hm₁
              cases d₁ with
              | a =>
                have hq₁eq : q₁ = .need2B := hq₁; subst hq₁eq
                cases m₁ with
                | zero => rw [RNFAwtw.stepsN_zero_iff] at hm₁; cases hm₁
                | succ m₂ =>
                  rw [RNFAwtw.stepsN_succ_iff] at hm₁
                  rcases hm₁ with ⟨cfg2, hstep2, hm₂⟩
                  cases hstep2 with
                  | @read _ q₂ _ u₂ v₂ d₂ hw₂ hu₂ hq₂ =>
                    cases d₂ with
                    | a => simp [automatonDoubleB] at hq₂
                    | b =>
                      have hq₂eq : q₂ = .need1B := hq₂; subst hq₂eq
                      cases m₂ with
                      | zero => rw [RNFAwtw.stepsN_zero_iff] at hm₂; cases hm₂
                      | succ m₃ =>
                        rw [RNFAwtw.stepsN_succ_iff] at hm₂
                        rcases hm₂ with ⟨cfg3, hstep3, hm₃⟩
                        cases hstep3 with
                        | @read _ q₃ _ u₃ v₃ d₃ hw₃ hu₃ hq₃ =>
                          cases d₃ with
                          | a => simp [automatonDoubleB] at hq₃
                          | b =>
                            have hq₃eq : q₃ = .bal := hq₃; subst hq₃eq
                            have hlen : (u₃ ++ v₃).length ≤ n := by
                              have : (ch :: rest).length = (u₃ ++ v₃).length + 3 := by
                                rw [hw₁, hw₂]; simp only [List.length_cons, List.length_append]
                                have h3 := congrArg List.length hw₃
                                simp only [List.length_append, List.length_cons] at h3
                                omega
                              omega
                            have hbal := (ih (u₃ ++ v₃) hlen).mp
                              ((automatonDoubleB.steps_iff_exists_stepsN).mpr ⟨m₃, hm₃⟩)
                            have hca := congrArg (List.count BinChar.a) hw₃
                            have hcb := congrArg (List.count BinChar.b) hw₃
                            rw [hw₁, hw₂]
                            simp only [List.count_cons, List.count_append, beq_self_eq_true,
                              ↓reduceIte, show (BinChar.a == BinChar.b) = false by rfl,
                              show (BinChar.b == BinChar.a) = false by rfl,
                              Bool.false_eq_true] at hbal hca hcb ⊢
                            omega
                        | rejectRead _ _ _ _ =>
                          cases (automatonDoubleB.steps_from_reject_iff).mp
                            ((automatonDoubleB.steps_iff_exists_stepsN).mpr ⟨m₃, hm₃⟩)
                        | acceptSentinel _ hacc => simp [automatonDoubleB] at hacc
                        | rejectSentinel _ _ =>
                          cases (automatonDoubleB.steps_from_reject_iff).mp
                            ((automatonDoubleB.steps_iff_exists_stepsN).mpr ⟨m₃, hm₃⟩)
                        | gotoSentinel _ hgoto _ => simp [automatonDoubleB] at hgoto
                  | rejectRead _ _ _ _ =>
                    cases (automatonDoubleB.steps_from_reject_iff).mp
                      ((automatonDoubleB.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
                  | acceptSentinel _ hacc => simp [automatonDoubleB] at hacc
                  | rejectSentinel _ _ =>
                    cases (automatonDoubleB.steps_from_reject_iff).mp
                      ((automatonDoubleB.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
                  | gotoSentinel _ hgoto _ => simp [automatonDoubleB] at hgoto
              | b =>
                have hq₁eq : q₁ = .sawB := hq₁; subst hq₁eq
                cases m₁ with
                | zero => rw [RNFAwtw.stepsN_zero_iff] at hm₁; cases hm₁
                | succ m₂ =>
                  rw [RNFAwtw.stepsN_succ_iff] at hm₁
                  rcases hm₁ with ⟨cfg2, hstep2, hm₂⟩
                  cases hstep2 with
                  | @read _ q₂ _ u₂ v₂ d₂ hw₂ hu₂ hq₂ =>
                    cases d₂ with
                    | b => simp [automatonDoubleB] at hq₂
                    | a =>
                      have hq₂eq : q₂ = .need1B := hq₂; subst hq₂eq
                      cases m₂ with
                      | zero => rw [RNFAwtw.stepsN_zero_iff] at hm₂; cases hm₂
                      | succ m₃ =>
                        rw [RNFAwtw.stepsN_succ_iff] at hm₂
                        rcases hm₂ with ⟨cfg3, hstep3, hm₃⟩
                        cases hstep3 with
                        | @read _ q₃ _ u₃ v₃ d₃ hw₃ hu₃ hq₃ =>
                          cases d₃ with
                          | a => simp [automatonDoubleB] at hq₃
                          | b =>
                            have hq₃eq : q₃ = .bal := hq₃; subst hq₃eq
                            have hlen : (u₃ ++ v₃).length ≤ n := by
                              have : (ch :: rest).length = (u₃ ++ v₃).length + 3 := by
                                rw [hw₁, hw₂]; simp only [List.length_cons, List.length_append]
                                have h3 := congrArg List.length hw₃
                                simp only [List.length_append, List.length_cons] at h3
                                omega
                              omega
                            have hbal := (ih (u₃ ++ v₃) hlen).mp
                              ((automatonDoubleB.steps_iff_exists_stepsN).mpr ⟨m₃, hm₃⟩)
                            have hca := congrArg (List.count BinChar.a) hw₃
                            have hcb := congrArg (List.count BinChar.b) hw₃
                            rw [hw₁, hw₂]
                            simp only [List.count_cons, List.count_append, beq_self_eq_true,
                              ↓reduceIte, show (BinChar.a == BinChar.b) = false by rfl,
                              show (BinChar.b == BinChar.a) = false by rfl,
                              Bool.false_eq_true] at hbal hca hcb ⊢
                            omega
                        | rejectRead _ _ _ _ =>
                          cases (automatonDoubleB.steps_from_reject_iff).mp
                            ((automatonDoubleB.steps_iff_exists_stepsN).mpr ⟨m₃, hm₃⟩)
                        | acceptSentinel _ hacc => simp [automatonDoubleB] at hacc
                        | rejectSentinel _ _ =>
                          cases (automatonDoubleB.steps_from_reject_iff).mp
                            ((automatonDoubleB.steps_iff_exists_stepsN).mpr ⟨m₃, hm₃⟩)
                        | gotoSentinel _ hgoto _ => simp [automatonDoubleB] at hgoto
                  | rejectRead _ _ _ _ =>
                    cases (automatonDoubleB.steps_from_reject_iff).mp
                      ((automatonDoubleB.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
                  | acceptSentinel _ hacc => simp [automatonDoubleB] at hacc
                  | rejectSentinel _ _ =>
                    cases (automatonDoubleB.steps_from_reject_iff).mp
                      ((automatonDoubleB.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
                  | gotoSentinel _ hgoto _ => simp [automatonDoubleB] at hgoto
            | rejectRead _ _ _ _ =>
              cases (automatonDoubleB.steps_from_reject_iff).mp
                ((automatonDoubleB.steps_iff_exists_stepsN).mpr ⟨m₁, hm₁⟩)
            | acceptSentinel hw0 _ =>
              have : automatonDoubleB.tau .bal = 0 := rfl
              rw [this, kstar_zero_eq_one, Language.mem_one] at hw0
              cases hw0
            | rejectSentinel _ hrej => simp [automatonDoubleB] at hrej
            | gotoSentinel _ hgoto _ => simp [automatonDoubleB] at hgoto
        · intro hcnt
          cases ch with
          | a =>
            have hbpos1 : 0 < rest.count .b := by
              simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
                show (BinChar.a == BinChar.b) = false by rfl, Bool.false_eq_true] at hcnt
              omega
            obtain ⟨u₁, v₁, rfl, hno₁⟩ := exists_first_mem (List.count_pos_iff.mp hbpos1)
            have hu₁_a : u₁ ∈ (automatonDoubleB.tau .need2B)∗ :=
              mem_kstar_singleton_char.mpr fun z hz ↦ by
                cases z with
                | a => rfl
                | b => exact absurd hz hno₁
            have hbpos2 : 0 < (u₁ ++ v₁).count .b := by
              simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte,
                show (BinChar.a == BinChar.b) = false by rfl,
                show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true] at hcnt ⊢
              omega
            obtain ⟨u₂, v₂, hu₂v₂, hno₂⟩ := exists_first_mem (List.count_pos_iff.mp hbpos2)
            have hu₂_a : u₂ ∈ (automatonDoubleB.tau .need1B)∗ :=
              mem_kstar_singleton_char.mpr fun z hz ↦ by
                cases z with
                | a => rfl
                | b => exact absurd hz hno₂
            have hlen : (u₂ ++ v₂).length ≤ n := by
              have h3 := congrArg List.length hu₂v₂
              simp only [List.length_append, List.length_cons] at hw h3 ⊢
              omega
            have hbal : (u₂ ++ v₂).count .b = 2 * (u₂ ++ v₂).count .a := by
              have hca := congrArg (List.count BinChar.a) hu₂v₂
              have hcb := congrArg (List.count BinChar.b) hu₂v₂
              simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte,
                show (BinChar.a == BinChar.b) = false by rfl,
                show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true] at hcnt hca hcb ⊢
              omega
            refine automatonDoubleB.steps_head
              (RNFAwtw.Step.read (u := []) (a := .a) rfl (Language.nil_mem_kstar _) rfl) ?_
            refine automatonDoubleB.steps_head
              (RNFAwtw.Step.read (u := u₁) (a := .b) rfl hu₁_a rfl) ?_
            exact automatonDoubleB.steps_head
              (RNFAwtw.Step.read (u := u₂) (a := .b) hu₂v₂ hu₂_a rfl) ((ih _ hlen).mpr hbal)
          | b =>
            have hapos : 0 < rest.count .a := by
              simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
                show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true] at hcnt
              omega
            obtain ⟨u₁, v₁, rfl, hno₁⟩ := exists_first_mem (List.count_pos_iff.mp hapos)
            have hu₁_b : u₁ ∈ (automatonDoubleB.tau .sawB)∗ :=
              mem_kstar_singleton_char.mpr fun z hz ↦ by
                cases z with
                | b => rfl
                | a => exact absurd hz hno₁
            have hbpos2 : 0 < (u₁ ++ v₁).count .b := by
              simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte,
                show (BinChar.a == BinChar.b) = false by rfl,
                show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true] at hcnt ⊢
              omega
            obtain ⟨u₂, v₂, hu₂v₂, hno₂⟩ := exists_first_mem (List.count_pos_iff.mp hbpos2)
            have hu₂_a : u₂ ∈ (automatonDoubleB.tau .need1B)∗ :=
              mem_kstar_singleton_char.mpr fun z hz ↦ by
                cases z with
                | a => rfl
                | b => exact absurd hz hno₂
            have hlen : (u₂ ++ v₂).length ≤ n := by
              have h3 := congrArg List.length hu₂v₂
              simp only [List.length_append, List.length_cons] at hw h3 ⊢
              omega
            have hbal : (u₂ ++ v₂).count .b = 2 * (u₂ ++ v₂).count .a := by
              have hca := congrArg (List.count BinChar.a) hu₂v₂
              have hcb := congrArg (List.count BinChar.b) hu₂v₂
              simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte,
                show (BinChar.a == BinChar.b) = false by rfl,
                show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true] at hcnt hca hcb ⊢
              omega
            refine automatonDoubleB.steps_head
              (RNFAwtw.Step.read (u := []) (a := .b) rfl (Language.nil_mem_kstar _) rfl) ?_
            refine automatonDoubleB.steps_head
              (RNFAwtw.Step.read (u := u₁) (a := .a) rfl hu₁_b rfl) ?_
            exact automatonDoubleB.steps_head
              (RNFAwtw.Step.read (u := u₂) (a := .b) hu₂v₂ hu₂_a rfl) ((ih _ hlen).mpr hbal)
  ext w
  rw [RNFAwtw.mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, hst⟩
    have : q₀ = .bal := hq₀; subst this
    exact (hiff w.length w le_rfl).mp hst
  · intro hw
    exact ⟨.bal, rfl, (hiff w.length w le_rfl).mpr hw⟩

/-- `L_∨ ∈ L(NFAwtl)` (`main.tex:398, 651`), hence also `L_∨ ∈ L(NFAwtw)` and
`L_∨ ∈ L(RNFAwtw)`. -/
theorem langVee_mem_classNFAwtl : langVee ∈ ClassNFAwtl BinChar := by
  rw [mem_classNFAwtl_iff]
  refine ⟨Eq2State ⊕ DoubleBState, inferInstance, automatonEq2.union automatonDoubleB, ?_, ?_⟩
  · rw [RNFAwtw.isNFAwtl_iff]
    have hnr1 : automatonEq2.IsNonRepetitive := by
      rw [RNFAwtw.isNonRepetitive_iff]
      rintro (q | q | q) <;> simp [automatonEq2]
    have hnr2 : automatonDoubleB.IsNonRepetitive := by
      rw [RNFAwtw.isNonRepetitive_iff]
      rintro (q | q | q | q) <;> simp [automatonDoubleB]
    have hlen1 : automatonEq2.IsLenRestricted 1 := by
      rw [RNFAwtw.isLenRestricted_iff]
      intro q u hu
      cases q with
      | bal => exact hu.elim
      | needB => have : u = [.a] := hu; subst this; simp
      | needA => have : u = [.b] := hu; subst this; simp
    have hlen2 : automatonDoubleB.IsLenRestricted 1 := by
      rw [RNFAwtw.isLenRestricted_iff]
      intro q u hu
      cases q with
      | bal => exact hu.elim
      | need2B => have : u = [.a] := hu; subst this; simp
      | need1B => have : u = [.a] := hu; subst this; simp
      | sawB => have : u = [.b] := hu; subst this; simp
    exact ⟨automatonEq2.union_isNonRepetitive hnr1 hnr2,
      automatonEq2.union_isLenRestricted hlen1 hlen2⟩
  · rw [RNFAwtw.language_union]
    ext w
    rw [Language.mem_add, automatonEq2_language, automatonDoubleB_language, mem_langEq2_iff,
      mem_langVee_iff]
    constructor
    · rintro (h | h)
      · exact ⟨w.count .a, rfl, Or.inl h.symm⟩
      · exact ⟨w.count .a, rfl, Or.inr h⟩
    · rintro ⟨n, rfl, h | h⟩
      · exact Or.inl h.symm
      · exact Or.inr h

end Papers.arxiv_2507_15315
