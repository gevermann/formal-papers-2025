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

public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax
public import Papers.arxiv_2507_15733.MazurkiewiczTrace
import Mathlib.Tactic.Linarith

/-!
# Trace-Pushdown Systems, Loop-Connectedness, and the Reduction to `𝒮(𝒫)`

This module formalizes Sections 2.2 and 2.3 of Dietrich Kuske,
*The theory of reachability in trace-pushdown systems* (`arXiv:2507.15733`,
`main.tex`, lines 302–721): pushdown systems over Mazurkiewicz
trace monoids, trace-pushdown systems (tPDS, `def:cpds`), saturated and loop-connected tPDS
(`Def-loop-connected`), the loop-invariance lemma (`main.tex` lines 514–549), the first-order
structures `ConfGraph(𝒫)` and `𝒮(𝒫)`, Lemma `L-reduction` (`main.tex` lines 642–683), and the
companion monadic second-order translation remark (`main.tex` lines 685–694).

## Main definitions

* `PushdownSystem`: a pushdown system `𝒫 = (Q, Σ, D, Δ)` over a dependence alphabet `(Σ, D)`.
* `PushdownSystem.Conf`, `PushdownSystem.Step`, `PushdownSystem.Reach`,
  `PushdownSystem.stepRel`, `PushdownSystem.reachRel`: configurations, one-step transitions, and
  reachability relations.
* `PushdownSystem.IsTPDS`: trace-pushdown systems satisfying conditions (P1) and (P2)
  (`def:cpds`, `main.tex` lines 359–372).
* `PushdownSystem.IsSaturated`, `PushdownSystem.IsLoopConnected`: saturated and loop-connected
  tPDS (`Def-loop-connected`, `main.tex` lines 478–501).
* `confGraphLang`, `traceStructLang`: the first-order languages of `ConfGraph(𝒫)` and `𝒮(𝒫)`.
* `PushdownSystem.translateFormulaList`, `PushdownSystem.translateFormula`: the computable
  first-order formula translation from `ConfGraph(𝒫)` to `𝒮(𝒫)` (`L-reduction`).
* `ConfMSOFormula`, `TraceMSOFormula`, `PushdownSystem.translateMSOFormula`: monadic
  second-order formulas and their translation (`main.tex` lines 685–694).

## Main results

* `PushdownSystem.IsTPDS.loop_depOf_eq_and_suffix_nil`: loop-invariance showing `D(aᵢ) = D(a₀)`
  and `vᵢ = ε` along any loop in a tPDS (`main.tex` lines 514–549).
* `PushdownSystem.realize_translateFormulaList`, `PushdownSystem.realize_translateFormula`,
  `PushdownSystem.realize_translateSentence`: **Lemma `L-reduction`** (`main.tex` lines 642–683).
* `PushdownSystem.realize_translateMSOFormula`, `PushdownSystem.realize_translateMSOSentence`:
  MSO translation remark (`main.tex` lines 685–694).
-/

public section

namespace Papers.arxiv_2507_15733

universe u v w

/-- A *pushdown system* over a dependence alphabet is a tuple `𝒫 = (Q, Σ, D, Δ)` where `Q` is the
type of control states, `D` is a dependence alphabet on `α`, and
`transitions ⊆ Q × α × List α × Q` is a finite set of transitions (`main.tex` lines 307–311). -/
@[ext]
structure PushdownSystem (Q : Type u) (α : Type v) where
  /-- The dependence alphabet `(Σ, D)` of the pushdown store. -/
  D : DependenceAlphabet α
  /-- The finite set `Δ ⊆ Q × Σ × Σ* × Q` of transitions. -/
  transitions : Finset (Q × α × List α × Q)

namespace PushdownSystem

variable {Q : Type u} {α : Type v} (P : PushdownSystem Q α)

/-- The set of configurations `Conf(𝒫) = Q × 𝕄` (`main.tex` line 313). -/
abbrev Conf : Type max u v := Q × P.D.TraceMonoid

/-- The one-step transition relation `(p, s) ⊢ (q, t)`: there exist `(p, a, w, q) ∈ Δ` and a trace
`x ∈ 𝕄` such that `s = x · [a]` and `t = x · [w]` (`main.tex` lines 314–321). -/
def Step (c₁ c₂ : P.Conf) : Prop :=
  ∃ a w, (c₁.1, a, w, c₂.1) ∈ P.transitions ∧
    ∃ x : P.D.TraceMonoid, c₁.2 = x * P.D.toTrace [a] ∧ c₂.2 = x * P.D.toTrace w

/-- The reachability relation `⊢*`, reflexive-transitive closure of `⊢` (`main.tex` line 322). -/
def Reach : P.Conf → P.Conf → Prop := Relation.ReflTransGen P.Step

/-- For `p, q ∈ Q`, `step_{p,q} = {(s, t) ∈ 𝕄² | (p, s) ⊢ (q, t)}` (`main.tex` line 621). -/
def stepRel (p q : Q) : Set (P.D.TraceMonoid × P.D.TraceMonoid) :=
  {st | P.Step (p, st.1) (q, st.2)}

/-- For `p, q ∈ Q`, `reach_{p,q} = {(s, t) ∈ 𝕄² | (p, s) ⊢* (q, t)}` (`main.tex` line 324). -/
def reachRel (p q : Q) : Set (P.D.TraceMonoid × P.D.TraceMonoid) :=
  {st | P.Reach (p, st.1) (q, st.2)}

/-- Characterization of `P.Step`. -/
theorem step_iff {p q : Q} {s t : P.D.TraceMonoid} :
    P.Step (p, s) (q, t) ↔
      ∃ a w, (p, a, w, q) ∈ P.transitions ∧
        ∃ x : P.D.TraceMonoid, s = x * P.D.toTrace [a] ∧ t = x * P.D.toTrace w := by
  rfl

/-- Membership in `P.stepRel p q`. -/
theorem mem_stepRel {p q : Q} {s t : P.D.TraceMonoid} :
    (s, t) ∈ P.stepRel p q ↔ P.Step (p, s) (q, t) := by
  rfl

/-- Membership in `P.reachRel p q`. -/
theorem mem_reachRel {p q : Q} {s t : P.D.TraceMonoid} :
    (s, t) ∈ P.reachRel p q ↔ P.Reach (p, s) (q, t) := by
  rfl

/-- Reflexivity of `P.Reach`. -/
theorem reach_refl (c : P.Conf) : P.Reach c c :=
  Relation.ReflTransGen.refl

/-- Single-step inclusion into `P.Reach`. -/
theorem reach_single {c₁ c₂ : P.Conf} (h : P.Step c₁ c₂) : P.Reach c₁ c₂ :=
  Relation.ReflTransGen.single h

/-- Transitivity of `P.Reach`. -/
theorem reach_trans {c₁ c₂ c₃ : P.Conf} (h₁ : P.Reach c₁ c₂) (h₂ : P.Reach c₂ c₃) :
    P.Reach c₁ c₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Induction principle for `P.Reach`. -/
theorem reach_ind {c₁ : P.Conf} {motive : P.Conf → Prop}
    (refl : motive c₁)
    (tail : ∀ {c₂ c₃}, P.Reach c₁ c₂ → P.Step c₂ c₃ → motive c₂ → motive c₃)
    {c₂ : P.Conf} (h : P.Reach c₁ c₂) : motive c₂ := by
  induction h with
  | refl => exact refl
  | tail h1 h2 ih => exact tail h1 h2 ih

/-- Left-multiplication preserves one-step transitions. -/
theorem step_mul_left {p q : Q} {s t : P.D.TraceMonoid} (z : P.D.TraceMonoid)
    (h : P.Step (p, s) (q, t)) : P.Step (p, z * s) (q, z * t) := by
  obtain ⟨a, w, htr, x, rfl, rfl⟩ := h
  exact ⟨a, w, htr, z * x, by rw [mul_assoc], by rw [mul_assoc]⟩

/-- Left-multiplication preserves reachability. -/
theorem reach_mul_left {p q : Q} {s t : P.D.TraceMonoid} (z : P.D.TraceMonoid)
    (h : P.Reach (p, s) (q, t)) : P.Reach (p, z * s) (q, z * t) := by
  suffices ∀ c₁ c₂, P.Reach c₁ c₂ → P.Reach (c₁.1, z * c₁.2) (c₂.1, z * c₂.2) from
    this (p, s) (q, t) h
  intro c₁ c₂ hreach
  induction hreach with
  | refl => exact P.reach_refl _
  | tail _ hstep ih => exact P.reach_trans ih (P.reach_single (P.step_mul_left z hstep))

/-- No configuration with empty pushdown can take a transition step. -/
theorem not_step_one {p q : Q} {t : P.D.TraceMonoid} : ¬ P.Step (p, 1) (q, t) := by
  rintro ⟨a, _, _, x, hx, _⟩
  have hlen := congrArg P.D.traceLength hx
  simp [P.D.traceLength_mul] at hlen

/-- No non-reflexive transition can start from the empty pushdown. -/
theorem reach_one_left {p q : Q} {t : P.D.TraceMonoid} (h : P.Reach (p, 1) (q, t)) :
    p = q ∧ t = 1 := by
  suffices ∀ c₁ c₂, P.Reach c₁ c₂ → c₁.2 = 1 → c₁ = c₂ by
    have heq := this (p, 1) (q, t) h rfl
    exact ⟨congrArg Prod.fst heq, (congrArg Prod.snd heq).symm⟩
  intro c₁ c₂ hreach
  induction hreach with
  | refl => intro _; rfl
  | @tail c₂ c₃ _ hstep ih =>
    intro h1
    have h12 := ih h1
    rw [← h12] at hstep
    rcases c₁ with ⟨p₁, s₁⟩
    rcases c₃ with ⟨p₃, s₃⟩
    simp only at h1
    subst h1
    exact False.elim (P.not_step_one hstep)

/-- A *trace-pushdown system* (tPDS) satisfies conditions (P1) and (P2) (`def:cpds`,
`main.tex` lines 359–372). -/
structure IsTPDS : Prop where
  /-- (P1): whenever `p --a|w--> q ∈ Δ`, `D(w) ⊆ D(a)`. -/
  dep_subset : ∀ {p a w q}, (p, a, w, q) ∈ P.transitions → P.D.depWord w ⊆ P.D.depOf a
  /-- (P2): transitions reading independent letters commute via an intermediate state. -/
  commute : ∀ {p a v q b w r},
    (p, a, v, q) ∈ P.transitions → (q, b, w, r) ∈ P.transitions → P.D.indep a b →
      ∃ q', (p, b, w, q') ∈ P.transitions ∧ (q', a, v, r) ∈ P.transitions

/-- A tPDS is *saturated* if `p --a|ubv--> q --b|ε--> r` with `b ∥ v` implies `p --a|uv--> r`
(`Def-loop-connected (1)`, `main.tex` lines 481–487). -/
def IsSaturated : Prop :=
  ∀ p q r a b u v,
    (p, a, u ++ b :: v, q) ∈ P.transitions →
    (q, b, [], r) ∈ P.transitions →
    (∀ c ∈ v, P.D.indep b c) →
    (p, a, u ++ v, r) ∈ P.transitions

/-- A tPDS is *loop-connected* if it is saturated and every cyclic transition chain
`p₀ --a₀|u₁a₁v₁--> p₁ ... --a_{n-1}|u_n a_n v_n--> p_n` with `aᵢ ∥ vᵢ` and `(p₀, a₀) = (p_n, a_n)`
satisfies that `alph(u₁ ⋯ u_n)` is connected in `(Σ, D)` (`Def-loop-connected (2)`,
`main.tex` lines 489–500). -/
def IsLoopConnected : Prop :=
  P.IsSaturated ∧
    ∀ (n : ℕ) (p : Fin (n + 1) → Q) (a : Fin (n + 1) → α) (u v : Fin n → List α),
      p 0 = p (Fin.last n) →
      a 0 = a (Fin.last n) →
      (∀ i : Fin n,
        (p i.castSucc, a i.castSucc, u i ++ a i.succ :: v i, p i.succ) ∈ P.transitions ∧
        ∀ c ∈ v i, P.D.indep (a i.succ) c) →
      P.D.IsConnected (DependenceAlphabet.wordAlph (List.ofFn u).flatten)

/-- Characterization of `P.IsSaturated`. -/
theorem isSaturated_iff :
    P.IsSaturated ↔
      ∀ p q r a b u v,
        (p, a, u ++ b :: v, q) ∈ P.transitions →
        (q, b, [], r) ∈ P.transitions →
        (∀ c ∈ v, P.D.indep b c) →
        (p, a, u ++ v, r) ∈ P.transitions := by
  rfl

/-- Characterization of `P.IsLoopConnected`. -/
theorem isLoopConnected_iff :
    P.IsLoopConnected ↔
      P.IsSaturated ∧
        ∀ (n : ℕ) (p : Fin (n + 1) → Q) (a : Fin (n + 1) → α) (u v : Fin n → List α),
          p 0 = p (Fin.last n) →
          a 0 = a (Fin.last n) →
          (∀ i : Fin n,
            (p i.castSucc, a i.castSucc, u i ++ a i.succ :: v i, p i.succ) ∈ P.transitions ∧
            ∀ c ∈ v i, P.D.indep (a i.succ) c) →
          P.D.IsConnected (DependenceAlphabet.wordAlph (List.ofFn u).flatten) := by
  rfl

namespace IsTPDS

variable {P}

/-- From (P1), every letter `b` occurring in the written word `w` satisfies `D(b) ⊆ D(a)`. -/
theorem depOf_subset_of_mem (hP : P.IsTPDS) {p a w q b}
    (htr : (p, a, w, q) ∈ P.transitions) (hb : b ∈ w) :
    P.D.depOf b ⊆ P.D.depOf a := by
  intro c hc
  rw [P.D.mem_depOf] at hc
  exact hP.dep_subset htr (P.D.mem_depWord.mpr ⟨b, hb, hc⟩)

/-- From (P1), every letter `b` occurring in `w` is dependent on the read letter `a`. -/
theorem rel_of_mem_write (hP : P.IsTPDS) {p a w q b}
    (htr : (p, a, w, q) ∈ P.transitions) (hb : b ∈ w) :
    P.D.rel a b :=
  P.D.mem_depOf.mp (hP.depOf_subset_of_mem htr hb (P.D.self_mem_depOf b))

/-- If `a ∥ b` and `p --a|v--> q`, then `b` is independent of every letter written in `v`. -/
theorem indep_of_mem_write (hP : P.IsTPDS) {p a v q b c}
    (htr : (p, a, v, q) ∈ P.transitions) (hab : P.D.indep a b) (hc : c ∈ v) :
    P.D.indep b c := by
  rw [P.D.indep_iff_not_rel]
  intro hbc
  have hba : P.D.rel a b :=
    P.D.mem_depOf.mp (hP.depOf_subset_of_mem htr hc (P.D.mem_depOf.mpr (P.D.symm hbc)))
  exact hab.not_rel hba

/-- If `a ∥ b`, then every letter written by a transition reading `a` is independent of every
letter written by a transition reading `b`. -/
theorem indep_of_mem_writes (hP : P.IsTPDS) {p₁ a v q₁ p₂ b w q₂ c d}
    (h₁ : (p₁, a, v, q₁) ∈ P.transitions) (h₂ : (p₂, b, w, q₂) ∈ P.transitions)
    (hab : P.D.indep a b) (hc : c ∈ v) (hd : d ∈ w) : P.D.indep c d := by
  rw [P.D.indep_iff_not_rel]
  intro hcd
  have had : P.D.rel a d :=
    P.D.mem_depOf.mp (hP.depOf_subset_of_mem h₁ hc (P.D.mem_depOf.mpr hcd))
  have hba : P.D.rel b a :=
    P.D.mem_depOf.mp (hP.depOf_subset_of_mem h₂ hd (P.D.mem_depOf.mpr (P.D.symm had)))
  exact hab.not_rel (P.D.symm hba)

/-- One-step transitions never increase the dependence neighborhood `D(alph(s))`. -/
theorem depSet_traceAlph_step (hP : P.IsTPDS) {p q : Q} {s t : P.D.TraceMonoid}
    (h : P.Step (p, s) (q, t)) :
    P.D.depSet (P.D.traceAlph t) ⊆ P.D.depSet (P.D.traceAlph s) := by
  obtain ⟨a, w, htr, x, rfl, rfl⟩ := h
  intro c hc
  obtain ⟨b, hb, hbc⟩ := P.D.mem_depSet.mp hc
  rw [P.D.traceAlph_mul, Set.mem_union] at hb
  rw [P.D.mem_depSet]
  rcases hb with hbx | hbw
  · exact ⟨b, by rw [P.D.traceAlph_mul]; exact Or.inl hbx, hbc⟩
  · rw [P.D.mem_traceAlph_toTrace] at hbw
    have hac : P.D.rel a c :=
      P.D.mem_depOf.mp (hP.depOf_subset_of_mem htr hbw (P.D.mem_depOf.mpr hbc))
    refine ⟨a, ?_, hac⟩
    rw [P.D.traceAlph_mul]
    exact Or.inr (by rw [P.D.mem_traceAlph_toTrace]; simp)

/-- Reachability never increases the dependence neighborhood `D(alph(s))`. -/
theorem depSet_traceAlph_reach (hP : P.IsTPDS) {p q : Q} {s t : P.D.TraceMonoid}
    (h : P.Reach (p, s) (q, t)) :
    P.D.depSet (P.D.traceAlph t) ⊆ P.D.depSet (P.D.traceAlph s) := by
  suffices ∀ c₁ c₂, P.Reach c₁ c₂ →
      P.D.depSet (P.D.traceAlph c₂.2) ⊆ P.D.depSet (P.D.traceAlph c₁.2) from
    this (p, s) (q, t) h
  intro c₁ c₂ hreach
  induction hreach with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih => exact Set.Subset.trans (hP.depSet_traceAlph_step hstep) ih

/-- **Loop-invariance lemma** (`main.tex` lines 514–549): in any tPDS, along a loop
`p₀ --a₀|u₁a₁v₁--> p₁ ... --a_{n-1}|u_n a_n v_n--> p_n` with `aᵢ ∥ vᵢ` and `a₀ = a_n`, all read
letters are twins (`D(aᵢ) = D(a₀)`) and all right suffixes vanish (`vᵢ = []`). -/
theorem loop_depOf_eq_and_suffix_nil (hP : P.IsTPDS) {n : ℕ}
    (p : Fin (n + 1) → Q) (a : Fin (n + 1) → α) (u v : Fin n → List α)
    (ha : a 0 = a (Fin.last n))
    (hchain : ∀ i : Fin n,
      (p i.castSucc, a i.castSucc, u i ++ a i.succ :: v i, p i.succ) ∈ P.transitions ∧
      ∀ c ∈ v i, P.D.indep (a i.succ) c) :
    (∀ i : Fin (n + 1), P.D.depOf (a i) = P.D.depOf (a 0)) ∧
      (∀ i : Fin n, v i = []) := by
  have hstep_sub : ∀ k (hk : k < n),
      P.D.depOf (a ⟨k + 1, by omega⟩) ⊆ P.D.depOf (a ⟨k, by omega⟩) := by
    intro k hk
    have htr := (hchain ⟨k, hk⟩).1
    exact hP.depOf_subset_of_mem htr (by simp)
  have hmono : ∀ i j : Fin (n + 1), i ≤ j → P.D.depOf (a j) ⊆ P.D.depOf (a i) := by
    intro i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    change i ≤ j at hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih =>
      exact Set.Subset.trans (hstep_sub (i + d) (by omega)) (ih (by omega) (by omega))
  have hdep_eq : ∀ i : Fin (n + 1), P.D.depOf (a i) = P.D.depOf (a 0) := by
    intro i
    apply Set.Subset.antisymm
    · exact hmono 0 i (Fin.zero_le i)
    · rw [ha]
      exact hmono i (Fin.last n) (Fin.le_last i)
  refine ⟨hdep_eq, fun i => ?_⟩
  cases hvi : v i with
  | nil => rfl
  | cons b bs =>
    have hb_mem : b ∈ u i ++ a i.succ :: v i := by rw [hvi]; simp
    have hrel_prev : P.D.rel (a i.castSucc) b := hP.rel_of_mem_write (hchain i).1 hb_mem
    have hrel_next : P.D.rel (a i.succ) b := by
      have hb_in : b ∈ P.D.depOf (a i.castSucc) := P.D.mem_depOf.mpr hrel_prev
      rw [hdep_eq i.castSucc, ← hdep_eq i.succ] at hb_in
      exact P.D.mem_depOf.mp hb_in
    have hind : P.D.indep (a i.succ) b := (hchain i).2 b (by rw [hvi]; simp)
    exact False.elim (hind.not_rel hrel_next)

/-- A loop in a tPDS induces the reachability step
`(p₀, x · [a₀]) ⊢* (p_n, x · [u₁ ⋯ u_n] · [a_n])` (`main.tex` lines 536–544). -/
theorem loop_reach (hP : P.IsTPDS) {n : ℕ}
    (p : Fin (n + 1) → Q) (a : Fin (n + 1) → α) (u v : Fin n → List α)
    (ha : a 0 = a (Fin.last n))
    (hchain : ∀ i : Fin n,
      (p i.castSucc, a i.castSucc, u i ++ a i.succ :: v i, p i.succ) ∈ P.transitions ∧
      ∀ c ∈ v i, P.D.indep (a i.succ) c)
    (x : P.D.TraceMonoid) :
    P.Reach (p 0, x * P.D.toTrace [a 0])
      (p (Fin.last n), x * P.D.toTrace (List.ofFn u).flatten * P.D.toTrace [a (Fin.last n)]) := by
  have hvnil := (hP.loop_depOf_eq_and_suffix_nil p a u v ha hchain).2
  suffices ∀ k (hk : k ≤ n),
      P.Reach (p 0, x * P.D.toTrace [a 0])
        (p ⟨k, by omega⟩,
          x * P.D.toTrace ((List.ofFn u).take k).flatten * P.D.toTrace [a ⟨k, by omega⟩]) by
    have hfin : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
    simpa [List.take_of_length_le, hfin] using this n (le_refl n)
  intro k
  induction k with
  | zero =>
    intro _
    simpa using P.reach_refl (p 0, x * P.D.toTrace [a 0])
  | succ k ih =>
    intro hk
    have hklt : k < n := hk
    have hprev := ih (Nat.le_of_lt hk)
    have htr := (hchain ⟨k, hklt⟩).1
    rw [hvnil ⟨k, hklt⟩] at htr
    have htake : (List.ofFn u).take (k + 1) = (List.ofFn u).take k ++ [u ⟨k, hklt⟩] := by
      rw [List.take_add_one, List.getElem?_ofFn]
      simp [hklt]
    have hstep :
        P.Step
          (p ⟨k, by omega⟩,
            x * P.D.toTrace ((List.ofFn u).take k).flatten * P.D.toTrace [a ⟨k, by omega⟩])
          (p ⟨k + 1, by omega⟩,
            x * P.D.toTrace ((List.ofFn u).take (k + 1)).flatten *
              P.D.toTrace [a ⟨k + 1, by omega⟩]) := by
      refine ⟨a ⟨k, by omega⟩, u ⟨k, hklt⟩ ++ [a ⟨k + 1, by omega⟩], htr,
        x * P.D.toTrace ((List.ofFn u).take k).flatten, rfl, ?_⟩
      simp only [htake, List.flatten_append, List.flatten_singleton, P.D.toTrace_append, mul_assoc]
    exact P.reach_trans hprev (P.reach_single hstep)

end IsTPDS

/-! ### First-order structures `ConfGraph(𝒫)` and `𝒮(𝒫)` and Lemma `L-reduction` -/

/-- Binary relation symbols of `ConfGraph(𝒫)`: one-step `⊢` and reachability `⊢*`. -/
inductive ConfGraphRel2 : Type
  /-- The one-step transition relation `⊢`. -/
  | step
  /-- The reachability relation `⊢*`. -/
  | reach
  deriving DecidableEq

/-- The first-order language of the configuration graph with reachability
`ConfGraph(𝒫) = (Q × 𝕄, ⊢, ⊢*, (state_p)_{p ∈ Q}, (c)_{c ∈ Q × 𝕄})` (`main.tex` lines 327–338). -/
@[expose]
def confGraphLang (P : PushdownSystem Q α) : FirstOrder.Language.{max u v, u} where
  Functions
    | 0 => P.Conf
    | _ + 1 => PEmpty
  Relations
    | 1 => Q
    | 2 => ULift.{u} ConfGraphRel2
    | _ => PEmpty

/-- Canonical `(confGraphLang P).Structure` on `P.Conf = Q × 𝕄` (`main.tex` lines 327–338). -/
instance instConfGraphStructure (P : PushdownSystem Q α) :
    (confGraphLang P).Structure P.Conf where
  funMap := @fun n f _ =>
    match n, f with
    | 0, c => c
    | _ + 1, f => PEmpty.elim f
  RelMap := @fun n r v =>
    match n, r with
    | 1, p => (v 0).1 = p
    | 2, ⟨.step⟩ => P.Step (v 0) (v 1)
    | 2, ⟨.reach⟩ => P.Reach (v 0) (v 1)
    | 0, r => PEmpty.elim r
    | _ + 3, r => PEmpty.elim r

/-- Binary relation symbols of `𝒮(𝒫)`: `step_{p,q}` and `reach_{p,q}` for `p, q ∈ Q`. -/
inductive TraceStructRel2 (Q : Type u) : Type u
  /-- The one-step relation `step_{p,q}`. -/
  | step (p q : Q)
  /-- The reachability relation `reach_{p,q}`. -/
  | reach (p q : Q)
  deriving DecidableEq

/-- The first-order language of the trace structure
`𝒮(𝒫) = (𝕄, (step_{p,q}, reach_{p,q})_{p,q ∈ Q}, (t)_{t ∈ 𝕄})` (`main.tex` lines 617–632). -/
@[expose]
def traceStructLang (P : PushdownSystem Q α) : FirstOrder.Language.{v, u} where
  Functions
    | 0 => P.D.TraceMonoid
    | _ + 1 => PEmpty
  Relations
    | 2 => TraceStructRel2 Q
    | _ => PEmpty

/-- Canonical `(traceStructLang P).Structure` on `P.D.TraceMonoid` (`main.tex` lines 617–632). -/
instance instTraceStructStructure (P : PushdownSystem Q α) :
    (traceStructLang P).Structure P.D.TraceMonoid where
  funMap := @fun n f _ =>
    match n, f with
    | 0, t => t
    | _ + 1, f => PEmpty.elim f
  RelMap := @fun n r v =>
    match n, r with
    | 2, .step p q => (v 0, v 1) ∈ P.stepRel p q
    | 2, .reach p q => (v 0, v 1) ∈ P.reachRel p q
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | _ + 3, r => PEmpty.elim r

/-- Control state associated with a term in `confGraphLang P` given state assignments `ps` (for
free variables) and `qs` (for bound variables). -/
def termState {β : Type w} {n : ℕ} (ps : β → Q) (qs : Fin n → Q) :
    (confGraphLang P).Term (β ⊕ Fin n) → Q
  | .var (.inl b) => ps b
  | .var (.inr k) => qs k
  | .func (l := 0) c _ => c.1
  | .func (l := _ + 1) f _ => PEmpty.elim f

/-- Trace term in `traceStructLang P` obtained from a term in `confGraphLang P` by projecting
configuration constants `(p, t)` to trace constants `t`. -/
def termToTraceTerm {β : Type w} {n : ℕ} :
    (confGraphLang P).Term (β ⊕ Fin n) → (traceStructLang P).Term (β ⊕ Fin n)
  | .var x => .var x
  | .func (l := 0) c _ => .func (l := 0) c.2 Fin.elim0
  | .func (l := _ + 1) f _ => PEmpty.elim f

/-- Realization of a `confGraphLang P` term splits into its state component (`termState`) and
the realization of `termToTraceTerm`. -/
theorem realize_confTerm {β : Type w} {n : ℕ} (ps : β → Q) (qs : Fin n → Q)
    (v : β → P.D.TraceMonoid) (xs : Fin n → P.D.TraceMonoid)
    (t : (confGraphLang P).Term (β ⊕ Fin n)) :
    t.realize (Sum.elim (fun b => (ps b, v b)) (fun k => (qs k, xs k))) =
      (P.termState ps qs t, (P.termToTraceTerm t).realize (Sum.elim v xs)) := by
  cases t with
  | var x => cases x <;> rfl
  | @func l f ts =>
    cases l with
    | zero => rfl
    | succ l' => exact PEmpty.elim f

/-- Computable translation of a bounded formula of `ConfGraph(𝒫)` into a bounded formula of
`𝒮(𝒫)` given an explicit enumeration `states : List Q` of all control states (`L-reduction`,
`main.tex` lines 642–683). -/
def translateFormulaList [DecidableEq Q] (states : List Q) {β : Type w} :
    ∀ {n : ℕ}, (β → Q) → (Fin n → Q) →
      (confGraphLang P).BoundedFormula β n → (traceStructLang P).BoundedFormula β n
  | _, _, _, .falsum => .falsum
  | _, ps, qs, .equal t₁ t₂ =>
    if P.termState ps qs t₁ = P.termState ps qs t₂ then
      .equal (P.termToTraceTerm t₁) (P.termToTraceTerm t₂)
    else .falsum
  | _, ps, qs, .rel (l := 1) p ts =>
    let p' : Q := p
    if P.termState ps qs (ts 0) = p' then ⊤ else ⊥
  | _, ps, qs, .rel (l := 2) ⟨.step⟩ ts =>
    .rel (l := 2) (.step (P.termState ps qs (ts 0)) (P.termState ps qs (ts 1)))
      (fun i => P.termToTraceTerm (ts i))
  | _, ps, qs, .rel (l := 2) ⟨.reach⟩ ts =>
    .rel (l := 2) (.reach (P.termState ps qs (ts 0)) (P.termState ps qs (ts 1)))
      (fun i => P.termToTraceTerm (ts i))
  | _, _, _, .rel (l := 0) r _ => PEmpty.elim r
  | _, _, _, .rel (l := _ + 3) r _ => PEmpty.elim r
  | _, ps, qs, .imp φ ψ =>
    (translateFormulaList states ps qs φ).imp (translateFormulaList states ps qs ψ)
  | _, ps, qs, .all φ =>
    (states.map fun q => (translateFormulaList states ps (Fin.snoc qs q) φ).all).foldr
      (· ⊓ ·) ⊤

private theorem snoc_pair {α β : Type*} {n : ℕ}
    (f : Fin n → α) (g : Fin n → β) (a : α) (b : β) :
    (fun k => (Fin.snoc (α := fun _ => α) f a k, Fin.snoc (α := fun _ => β) g b k)) =
      Fin.snoc (α := fun _ => α × β) (fun k => (f k, g k)) (a, b) := by
  funext k
  refine Fin.lastCases ?_ ?_ k <;> simp

/-- **Lemma `L-reduction` (computable list version)** (`main.tex` lines 642–683): whenever `states`
contains all elements of `Q`, `ConfGraph(𝒫) ⊨ φ((ps, v), (qs, xs))` iff
`𝒮(𝒫) ⊨ translateFormulaList states ps qs φ (v, xs)`. -/
theorem realize_translateFormulaList [DecidableEq Q] {states : List Q}
    (hstates : ∀ q : Q, q ∈ states) {β : Type w} {n : ℕ}
    (φ : (confGraphLang P).BoundedFormula β n)
    (ps : β → Q) (qs : Fin n → Q)
    (v : β → P.D.TraceMonoid) (xs : Fin n → P.D.TraceMonoid) :
    φ.Realize (fun b => (ps b, v b)) (fun k => (qs k, xs k)) ↔
      (P.translateFormulaList states ps qs φ).Realize v xs := by
  induction φ with
  | falsum => simp [translateFormulaList, FirstOrder.Language.BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [translateFormulaList]
    by_cases hst : P.termState ps qs t₁ = P.termState ps qs t₂
    · simp only [hst, ↓reduceIte, FirstOrder.Language.BoundedFormula.Realize,
        P.realize_confTerm, Prod.ext_iff, true_and]
    · simp only [hst, ↓reduceIte, FirstOrder.Language.BoundedFormula.Realize,
        P.realize_confTerm, Prod.ext_iff, false_and]
  | @rel n l r ts =>
    match l, r with
    | 0, r => exact PEmpty.elim r
    | 1, p =>
      simp only [translateFormulaList]
      split_ifs with hst
      · simp [hst, FirstOrder.Language.BoundedFormula.Realize,
          FirstOrder.Language.Structure.RelMap, P.realize_confTerm]
        rfl
      · simp [hst, FirstOrder.Language.BoundedFormula.Realize,
          FirstOrder.Language.Structure.RelMap, P.realize_confTerm]
    | 2, ⟨.step⟩ =>
      simp only [translateFormulaList, FirstOrder.Language.BoundedFormula.Realize,
        FirstOrder.Language.Structure.RelMap, P.realize_confTerm, P.mem_stepRel]
    | 2, ⟨.reach⟩ =>
      simp only [translateFormulaList, FirstOrder.Language.BoundedFormula.Realize,
        FirstOrder.Language.Structure.RelMap, P.realize_confTerm, P.mem_reachRel]
    | _ + 3, r => exact PEmpty.elim r
  | imp φ ψ ihφ ihψ =>
    simp only [translateFormulaList, FirstOrder.Language.BoundedFormula.realize_imp,
      ihφ qs xs, ihψ qs xs]
  | all φ ih =>
    simp only [translateFormulaList, FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_foldr_inf, List.mem_map]
    constructor
    · intro h ψ ⟨q, _, hψ⟩
      subst hψ
      rw [FirstOrder.Language.BoundedFormula.realize_all]
      intro t
      exact (ih (Fin.snoc qs q) (Fin.snoc xs t)).mp (snoc_pair qs xs q t ▸ h (q, t))
    · intro h ⟨q, t⟩
      have hq := h _ ⟨q, hstates q, rfl⟩
      rw [FirstOrder.Language.BoundedFormula.realize_all] at hq
      exact snoc_pair qs xs q t ▸ (ih (Fin.snoc qs q) (Fin.snoc xs t)).mpr (hq t)

/-- Canonical `[Fintype Q]` version of the formula translation from `ConfGraph(𝒫)` to `𝒮(𝒫)`
(`L-reduction`, `main.tex` lines 642–683). -/
noncomputable def translateFormula [Fintype Q] [DecidableEq Q] {β : Type w} :
    ∀ {n : ℕ}, (β → Q) → (Fin n → Q) →
      (confGraphLang P).BoundedFormula β n → (traceStructLang P).BoundedFormula β n
  | _, _, _, .falsum => .falsum
  | _, ps, qs, .equal t₁ t₂ =>
    if P.termState ps qs t₁ = P.termState ps qs t₂ then
      .equal (P.termToTraceTerm t₁) (P.termToTraceTerm t₂)
    else .falsum
  | _, ps, qs, .rel (l := 1) p ts =>
    let p' : Q := p
    if P.termState ps qs (ts 0) = p' then ⊤ else ⊥
  | _, ps, qs, .rel (l := 2) ⟨.step⟩ ts =>
    .rel (l := 2) (.step (P.termState ps qs (ts 0)) (P.termState ps qs (ts 1)))
      (fun i => P.termToTraceTerm (ts i))
  | _, ps, qs, .rel (l := 2) ⟨.reach⟩ ts =>
    .rel (l := 2) (.reach (P.termState ps qs (ts 0)) (P.termState ps qs (ts 1)))
      (fun i => P.termToTraceTerm (ts i))
  | _, _, _, .rel (l := 0) r _ => PEmpty.elim r
  | _, _, _, .rel (l := _ + 3) r _ => PEmpty.elim r
  | _, ps, qs, .imp φ ψ =>
    (translateFormula ps qs φ).imp (translateFormula ps qs ψ)
  | _, ps, qs, .all φ =>
    FirstOrder.Language.BoundedFormula.iInf fun q : Q =>
      (translateFormula ps (Fin.snoc qs q) φ).all

/-- **Lemma `L-reduction`** (`main.tex` lines 642–683): for every formula `φ` in `confGraphLang P`
and state assignment `(ps, qs)`, `ConfGraph(𝒫) ⊨ φ((ps, v), (qs, xs))` iff
`𝒮(𝒫) ⊨ translateFormula ps qs φ (v, xs)`. -/
theorem realize_translateFormula [Fintype Q] [DecidableEq Q] {β : Type w} {n : ℕ}
    (φ : (confGraphLang P).BoundedFormula β n)
    (ps : β → Q) (qs : Fin n → Q)
    (v : β → P.D.TraceMonoid) (xs : Fin n → P.D.TraceMonoid) :
    φ.Realize (fun b => (ps b, v b)) (fun k => (qs k, xs k)) ↔
      (P.translateFormula ps qs φ).Realize v xs := by
  induction φ with
  | falsum => simp [translateFormula, FirstOrder.Language.BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [translateFormula]
    by_cases hst : P.termState ps qs t₁ = P.termState ps qs t₂
    · simp only [hst, ↓reduceIte, FirstOrder.Language.BoundedFormula.Realize,
        P.realize_confTerm, Prod.ext_iff, true_and]
    · simp only [hst, ↓reduceIte, FirstOrder.Language.BoundedFormula.Realize,
        P.realize_confTerm, Prod.ext_iff, false_and]
  | @rel n l r ts =>
    match l, r with
    | 0, r => exact PEmpty.elim r
    | 1, p =>
      simp only [translateFormula]
      split_ifs with hst
      · simp [hst, FirstOrder.Language.BoundedFormula.Realize,
          FirstOrder.Language.Structure.RelMap, P.realize_confTerm]
        rfl
      · simp [hst, FirstOrder.Language.BoundedFormula.Realize,
          FirstOrder.Language.Structure.RelMap, P.realize_confTerm]
    | 2, ⟨.step⟩ =>
      simp only [translateFormula, FirstOrder.Language.BoundedFormula.Realize,
        FirstOrder.Language.Structure.RelMap, P.realize_confTerm, P.mem_stepRel]
    | 2, ⟨.reach⟩ =>
      simp only [translateFormula, FirstOrder.Language.BoundedFormula.Realize,
        FirstOrder.Language.Structure.RelMap, P.realize_confTerm, P.mem_reachRel]
    | _ + 3, r => exact PEmpty.elim r
  | imp φ ψ ihφ ihψ =>
    simp only [translateFormula, FirstOrder.Language.BoundedFormula.realize_imp,
      ihφ qs xs, ihψ qs xs]
  | all φ ih =>
    simp only [translateFormula, FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_iInf]
    constructor
    · intro h q t
      exact (ih (Fin.snoc qs q) (Fin.snoc xs t)).mp (snoc_pair qs xs q t ▸ h (q, t))
    · intro h ⟨q, t⟩
      exact snoc_pair qs xs q t ▸ (ih (Fin.snoc qs q) (Fin.snoc xs t)).mpr (h q t)

/-- Sentence specialization of `translateFormulaList`. -/
def translateSentenceList [DecidableEq Q] (states : List Q)
    (φ : (confGraphLang P).Sentence) : (traceStructLang P).Sentence :=
  P.translateFormulaList states Empty.elim Fin.elim0 φ

/-- Sentence-level equivalence for `translateSentenceList`. -/
theorem realize_translateSentenceList [DecidableEq Q] {states : List Q}
    (hstates : ∀ q : Q, q ∈ states) (φ : (confGraphLang P).Sentence) :
    P.Conf ⊨ φ ↔ P.D.TraceMonoid ⊨ P.translateSentenceList states φ := by
  have h := P.realize_translateFormulaList hstates φ Empty.elim Fin.elim0 Empty.elim Fin.elim0
  have h1 : (fun b : Empty => (Empty.elim b, Empty.elim b)) =
      (default : Empty → P.Conf) := funext fun b => Empty.elim b
  have h2 : (fun k : Fin 0 => (Fin.elim0 k, Fin.elim0 k)) =
      (default : Fin 0 → P.Conf) := funext fun k => Fin.elim0 k
  have h3 : (Empty.elim : Empty → P.D.TraceMonoid) = default := funext fun b => Empty.elim b
  have h4 : (Fin.elim0 : Fin 0 → P.D.TraceMonoid) = default := funext fun k => Fin.elim0 k
  rw [h1, h2, h3, h4] at h
  exact h

/-- Canonical `[Fintype Q]` sentence translation from `ConfGraph(𝒫)` to `𝒮(𝒫)`. -/
noncomputable def translateSentence [Fintype Q] [DecidableEq Q]
    (φ : (confGraphLang P).Sentence) : (traceStructLang P).Sentence :=
  P.translateFormula Empty.elim Fin.elim0 φ

/-- Canonical `[Fintype Q]` sentence-level equivalence (`L-reduction` for sentences). -/
theorem realize_translateSentence [Fintype Q] [DecidableEq Q]
    (φ : (confGraphLang P).Sentence) :
    P.Conf ⊨ φ ↔ P.D.TraceMonoid ⊨ P.translateSentence φ := by
  have h := P.realize_translateFormula φ Empty.elim Fin.elim0 Empty.elim Fin.elim0
  have h1 : (fun b : Empty => (Empty.elim b, Empty.elim b)) =
      (default : Empty → P.Conf) := funext fun b => Empty.elim b
  have h2 : (fun k : Fin 0 => (Fin.elim0 k, Fin.elim0 k)) =
      (default : Fin 0 → P.Conf) := funext fun k => Fin.elim0 k
  have h3 : (Empty.elim : Empty → P.D.TraceMonoid) = default := funext fun b => Empty.elim b
  have h4 : (Fin.elim0 : Fin 0 → P.D.TraceMonoid) = default := funext fun k => Fin.elim0 k
  rw [h1, h2, h3, h4] at h
  exact h

/-! ### Monadic Second-Order Logic and the MSO Translation Remark (`main.tex` lines 685–694) -/

/-- Terms in the MSO language of `ConfGraph(𝒫)` with `n` first-order variables. -/
inductive ConfMSOTerm (P : PushdownSystem Q α) (n : ℕ) : Type max u v
  /-- First-order variable `xᵢ`. -/
  | var (i : Fin n)
  /-- Constant configuration `c ∈ Q × 𝕄`. -/
  | const (c : P.Conf)

/-- Terms in the MSO language of `𝒮(𝒫)` with `n` first-order variables. -/
inductive TraceMSOTerm (P : PushdownSystem Q α) (n : ℕ) : Type v
  /-- First-order variable `xᵢ`. -/
  | var (i : Fin n)
  /-- Constant trace `t ∈ 𝕄`. -/
  | const (t : P.D.TraceMonoid)

/-- Monadic second-order formulas over `ConfGraph(𝒫)` with `n` first-order variables and `m`
monadic second-order set variables (`main.tex` lines 599–614 and 685–694). -/
inductive ConfMSOFormula (P : PushdownSystem Q α) : ℕ → ℕ → Type max u v
  /-- Falsum `⊥`. -/
  | falsum {n m} : ConfMSOFormula P n m
  /-- Equality `t₁ = t₂`. -/
  | equal {n m} (t₁ t₂ : ConfMSOTerm P n) : ConfMSOFormula P n m
  /-- Set membership `t ∈ Xⱼ`. -/
  | mem {n m} (t : ConfMSOTerm P n) (X : Fin m) : ConfMSOFormula P n m
  /-- State predicate `state_p(t)`. -/
  | state {n m} (p : Q) (t : ConfMSOTerm P n) : ConfMSOFormula P n m
  /-- One-step transition `t₁ ⊢ t₂`. -/
  | step {n m} (t₁ t₂ : ConfMSOTerm P n) : ConfMSOFormula P n m
  /-- Reachability `t₁ ⊢* t₂`. -/
  | reach {n m} (t₁ t₂ : ConfMSOTerm P n) : ConfMSOFormula P n m
  /-- Implication `φ → ψ`. -/
  | imp {n m} (φ ψ : ConfMSOFormula P n m) : ConfMSOFormula P n m
  /-- First-order universal quantification `∀ x, φ`. -/
  | allFO {n m} (φ : ConfMSOFormula P (n + 1) m) : ConfMSOFormula P n m
  /-- Monadic second-order universal quantification `∀ X, φ`. -/
  | allSO {n m} (φ : ConfMSOFormula P n (m + 1)) : ConfMSOFormula P n m

/-- Monadic second-order formulas over `𝒮(𝒫)` with `n` first-order variables and `m` monadic
second-order set variables (`main.tex` lines 685–694). -/
inductive TraceMSOFormula (P : PushdownSystem Q α) : ℕ → ℕ → Type max u v
  /-- Falsum `⊥`. -/
  | falsum {n m} : TraceMSOFormula P n m
  /-- Equality `t₁ = t₂`. -/
  | equal {n m} (t₁ t₂ : TraceMSOTerm P n) : TraceMSOFormula P n m
  /-- Set membership `t ∈ Xⱼ`. -/
  | mem {n m} (t : TraceMSOTerm P n) (X : Fin m) : TraceMSOFormula P n m
  /-- One-step relation `step_{p,q}(t₁, t₂)`. -/
  | step {n m} (p q : Q) (t₁ t₂ : TraceMSOTerm P n) : TraceMSOFormula P n m
  /-- Reachability relation `reach_{p,q}(t₁, t₂)`. -/
  | reach {n m} (p q : Q) (t₁ t₂ : TraceMSOTerm P n) : TraceMSOFormula P n m
  /-- Implication `φ → ψ`. -/
  | imp {n m} (φ ψ : TraceMSOFormula P n m) : TraceMSOFormula P n m
  /-- First-order universal quantification `∀ x, φ`. -/
  | allFO {n m} (φ : TraceMSOFormula P (n + 1) m) : TraceMSOFormula P n m
  /-- Monadic second-order universal quantification `∀ X, φ`. -/
  | allSO {n m} (φ : TraceMSOFormula P n (m + 1)) : TraceMSOFormula P n m

/-- Evaluation of a `ConfMSOTerm`. -/
@[expose] def ConfMSOTerm.eval {P : PushdownSystem Q α} {n : ℕ} (xs : Fin n → P.Conf) :
    ConfMSOTerm P n → P.Conf
  | .var i => xs i
  | .const c => c

/-- Evaluation of a variable `ConfMSOTerm`. -/
theorem ConfMSOTerm.eval_var {P : PushdownSystem Q α} {n : ℕ} (xs : Fin n → P.Conf) (i : Fin n) :
    (ConfMSOTerm.var (P := P) i).eval xs = xs i := rfl

/-- Evaluation of a constant `ConfMSOTerm`. -/
theorem ConfMSOTerm.eval_const {P : PushdownSystem Q α} {n : ℕ} (xs : Fin n → P.Conf) (c : P.Conf) :
    (ConfMSOTerm.const (P := P) c).eval xs = c := rfl

/-- Evaluation of a `TraceMSOTerm`. -/
@[expose] def TraceMSOTerm.eval {P : PushdownSystem Q α} {n : ℕ} (xs : Fin n → P.D.TraceMonoid) :
    TraceMSOTerm P n → P.D.TraceMonoid
  | .var i => xs i
  | .const t => t

/-- Evaluation of a variable `TraceMSOTerm`. -/
theorem TraceMSOTerm.eval_var {P : PushdownSystem Q α} {n : ℕ} (xs : Fin n → P.D.TraceMonoid)
    (i : Fin n) :
    (TraceMSOTerm.var (P := P) i).eval xs = xs i := rfl

/-- Evaluation of a constant `TraceMSOTerm`. -/
theorem TraceMSOTerm.eval_const {P : PushdownSystem Q α} {n : ℕ} (xs : Fin n → P.D.TraceMonoid)
    (t : P.D.TraceMonoid) :
    (TraceMSOTerm.const (P := P) t).eval xs = t := rfl

/-- Tarski semantics of `ConfMSOFormula` in `ConfGraph(𝒫)`. -/
@[expose] def ConfMSOFormula.Realize {P : PushdownSystem Q α} :
    ∀ {n m : ℕ}, ConfMSOFormula P n m → (Fin n → P.Conf) → (Fin m → Set P.Conf) → Prop
  | _, _, .falsum, _, _ => False
  | _, _, .equal t₁ t₂, xs, _ => t₁.eval xs = t₂.eval xs
  | _, _, .mem t X, xs, Xs => t.eval xs ∈ Xs X
  | _, _, .state p t, xs, _ => (t.eval xs).1 = p
  | _, _, .step t₁ t₂, xs, _ => P.Step (t₁.eval xs) (t₂.eval xs)
  | _, _, .reach t₁ t₂, xs, _ => P.Reach (t₁.eval xs) (t₂.eval xs)
  | _, _, .imp φ ψ, xs, Xs => φ.Realize xs Xs → ψ.Realize xs Xs
  | _, _, .allFO φ, xs, Xs => ∀ c : P.Conf, φ.Realize (Fin.snoc xs c) Xs
  | _, _, .allSO φ, xs, Xs => ∀ S : Set P.Conf, φ.Realize xs (Fin.snoc Xs S)

theorem ConfMSOFormula.realize_falsum {P : PushdownSystem Q α} {n m : ℕ}
    (xs : Fin n → P.Conf) (Xs : Fin m → Set P.Conf) :
    (ConfMSOFormula.falsum (P := P)).Realize xs Xs ↔ False := Iff.rfl

theorem ConfMSOFormula.realize_equal {P : PushdownSystem Q α} {n m : ℕ}
    (t₁ t₂ : ConfMSOTerm P n) (xs : Fin n → P.Conf) (Xs : Fin m → Set P.Conf) :
    (ConfMSOFormula.equal t₁ t₂).Realize xs Xs ↔ t₁.eval xs = t₂.eval xs := Iff.rfl

theorem ConfMSOFormula.realize_mem {P : PushdownSystem Q α} {n m : ℕ}
    (t : ConfMSOTerm P n) (X : Fin m) (xs : Fin n → P.Conf) (Xs : Fin m → Set P.Conf) :
    (ConfMSOFormula.mem t X).Realize xs Xs ↔ t.eval xs ∈ Xs X := Iff.rfl

theorem ConfMSOFormula.realize_state {P : PushdownSystem Q α} {n m : ℕ}
    (p : Q) (t : ConfMSOTerm P n) (xs : Fin n → P.Conf) (Xs : Fin m → Set P.Conf) :
    (ConfMSOFormula.state p t).Realize xs Xs ↔ (t.eval xs).1 = p := Iff.rfl

theorem ConfMSOFormula.realize_step {P : PushdownSystem Q α} {n m : ℕ}
    (t₁ t₂ : ConfMSOTerm P n) (xs : Fin n → P.Conf) (Xs : Fin m → Set P.Conf) :
    (ConfMSOFormula.step t₁ t₂).Realize xs Xs ↔ P.Step (t₁.eval xs) (t₂.eval xs) := Iff.rfl

theorem ConfMSOFormula.realize_reach {P : PushdownSystem Q α} {n m : ℕ}
    (t₁ t₂ : ConfMSOTerm P n) (xs : Fin n → P.Conf) (Xs : Fin m → Set P.Conf) :
    (ConfMSOFormula.reach t₁ t₂).Realize xs Xs ↔ P.Reach (t₁.eval xs) (t₂.eval xs) := Iff.rfl

theorem ConfMSOFormula.realize_imp {P : PushdownSystem Q α} {n m : ℕ}
    (φ ψ : ConfMSOFormula P n m) (xs : Fin n → P.Conf) (Xs : Fin m → Set P.Conf) :
    (ConfMSOFormula.imp φ ψ).Realize xs Xs ↔ (φ.Realize xs Xs → ψ.Realize xs Xs) := Iff.rfl

theorem ConfMSOFormula.realize_allFO {P : PushdownSystem Q α} {n m : ℕ}
    (φ : ConfMSOFormula P (n + 1) m) (xs : Fin n → P.Conf) (Xs : Fin m → Set P.Conf) :
    (ConfMSOFormula.allFO φ).Realize xs Xs ↔ ∀ c : P.Conf, φ.Realize (Fin.snoc xs c) Xs := Iff.rfl

theorem ConfMSOFormula.realize_allSO {P : PushdownSystem Q α} {n m : ℕ}
    (φ : ConfMSOFormula P n (m + 1)) (xs : Fin n → P.Conf) (Xs : Fin m → Set P.Conf) :
    (ConfMSOFormula.allSO φ).Realize xs Xs ↔ ∀ S : Set P.Conf, φ.Realize xs (Fin.snoc Xs S) :=
  Iff.rfl

/-- Tarski semantics of `TraceMSOFormula` in `𝒮(𝒫)`. -/
@[expose] def TraceMSOFormula.Realize {P : PushdownSystem Q α} :
    ∀ {n m : ℕ}, TraceMSOFormula P n m →
      (Fin n → P.D.TraceMonoid) → (Fin m → Set P.D.TraceMonoid) → Prop
  | _, _, .falsum, _, _ => False
  | _, _, .equal t₁ t₂, xs, _ => t₁.eval xs = t₂.eval xs
  | _, _, .mem t X, xs, Xs => t.eval xs ∈ Xs X
  | _, _, .step p q t₁ t₂, xs, _ => (t₁.eval xs, t₂.eval xs) ∈ P.stepRel p q
  | _, _, .reach p q t₁ t₂, xs, _ => (t₁.eval xs, t₂.eval xs) ∈ P.reachRel p q
  | _, _, .imp φ ψ, xs, Xs => φ.Realize xs Xs → ψ.Realize xs Xs
  | _, _, .allFO φ, xs, Xs => ∀ t : P.D.TraceMonoid, φ.Realize (Fin.snoc xs t) Xs
  | _, _, .allSO φ, xs, Xs => ∀ S : Set P.D.TraceMonoid, φ.Realize xs (Fin.snoc Xs S)

theorem TraceMSOFormula.realize_falsum {P : PushdownSystem Q α} {n m : ℕ}
    (xs : Fin n → P.D.TraceMonoid) (Xs : Fin m → Set P.D.TraceMonoid) :
    (TraceMSOFormula.falsum (P := P)).Realize xs Xs ↔ False := Iff.rfl

theorem TraceMSOFormula.realize_equal {P : PushdownSystem Q α} {n m : ℕ}
    (t₁ t₂ : TraceMSOTerm P n) (xs : Fin n → P.D.TraceMonoid)
    (Xs : Fin m → Set P.D.TraceMonoid) :
    (TraceMSOFormula.equal t₁ t₂).Realize xs Xs ↔ t₁.eval xs = t₂.eval xs := Iff.rfl

theorem TraceMSOFormula.realize_mem {P : PushdownSystem Q α} {n m : ℕ}
    (t : TraceMSOTerm P n) (X : Fin m) (xs : Fin n → P.D.TraceMonoid)
    (Xs : Fin m → Set P.D.TraceMonoid) :
    (TraceMSOFormula.mem t X).Realize xs Xs ↔ t.eval xs ∈ Xs X := Iff.rfl

theorem TraceMSOFormula.realize_step {P : PushdownSystem Q α} {n m : ℕ}
    (p q : Q) (t₁ t₂ : TraceMSOTerm P n) (xs : Fin n → P.D.TraceMonoid)
    (Xs : Fin m → Set P.D.TraceMonoid) :
    (TraceMSOFormula.step p q t₁ t₂).Realize xs Xs ↔ (t₁.eval xs, t₂.eval xs) ∈ P.stepRel p q :=
  Iff.rfl

theorem TraceMSOFormula.realize_reach {P : PushdownSystem Q α} {n m : ℕ}
    (p q : Q) (t₁ t₂ : TraceMSOTerm P n) (xs : Fin n → P.D.TraceMonoid)
    (Xs : Fin m → Set P.D.TraceMonoid) :
    (TraceMSOFormula.reach p q t₁ t₂).Realize xs Xs ↔ (t₁.eval xs, t₂.eval xs) ∈ P.reachRel p q :=
  Iff.rfl

theorem TraceMSOFormula.realize_imp {P : PushdownSystem Q α} {n m : ℕ}
    (φ ψ : TraceMSOFormula P n m) (xs : Fin n → P.D.TraceMonoid)
    (Xs : Fin m → Set P.D.TraceMonoid) :
    (TraceMSOFormula.imp φ ψ).Realize xs Xs ↔ (φ.Realize xs Xs → ψ.Realize xs Xs) := Iff.rfl

theorem TraceMSOFormula.realize_allFO {P : PushdownSystem Q α} {n m : ℕ}
    (φ : TraceMSOFormula P (n + 1) m) (xs : Fin n → P.D.TraceMonoid)
    (Xs : Fin m → Set P.D.TraceMonoid) :
    (TraceMSOFormula.allFO φ).Realize xs Xs ↔
      ∀ t : P.D.TraceMonoid, φ.Realize (Fin.snoc xs t) Xs := Iff.rfl

theorem TraceMSOFormula.realize_allSO {P : PushdownSystem Q α} {n m : ℕ}
    (φ : TraceMSOFormula P n (m + 1)) (xs : Fin n → P.D.TraceMonoid)
    (Xs : Fin m → Set P.D.TraceMonoid) :
    (TraceMSOFormula.allSO φ).Realize xs Xs ↔
      ∀ S : Set P.D.TraceMonoid, φ.Realize xs (Fin.snoc Xs S) := Iff.rfl

/-- Boolean truth formula `⊤ = ⊥ → ⊥` in `TraceMSOFormula`. -/
def TraceMSOFormula.top {P : PushdownSystem Q α} {n m : ℕ} : TraceMSOFormula P n m :=
  .imp .falsum .falsum

/-- Negation `¬ φ = φ → ⊥` in `TraceMSOFormula`. -/
def TraceMSOFormula.not {P : PushdownSystem Q α} {n m : ℕ}
    (φ : TraceMSOFormula P n m) : TraceMSOFormula P n m :=
  .imp φ .falsum

/-- Conjunction `φ ∧ ψ` in `TraceMSOFormula`. -/
def TraceMSOFormula.and {P : PushdownSystem Q α} {n m : ℕ}
    (φ ψ : TraceMSOFormula P n m) : TraceMSOFormula P n m :=
  (φ.imp ψ.not).not

/-- Bind `k` monadic second-order universal quantifiers in `TraceMSOFormula`. -/
def TraceMSOFormula.allSON {P : PushdownSystem Q α} {n m : ℕ} :
    ∀ k : ℕ, TraceMSOFormula P n (m + k) → TraceMSOFormula P n m
  | 0, φ => φ
  | k + 1, φ => TraceMSOFormula.allSON k (.allSO φ)

/-- Semantics of `TraceMSOFormula.allSON`. -/
theorem TraceMSOFormula.realize_allSON {P : PushdownSystem Q α} {n m : ℕ} :
    ∀ (k : ℕ) (φ : TraceMSOFormula P n (m + k))
      (xs : Fin n → P.D.TraceMonoid) (Xs : Fin m → Set P.D.TraceMonoid),
      (φ.allSON k).Realize xs Xs ↔
        ∀ Ys : Fin k → Set P.D.TraceMonoid, φ.Realize xs (Fin.append Xs Ys)
  | 0, φ, xs, Xs => by
    simp only [allSON]
    constructor
    · intro h Ys
      have heq : Fin.append Xs Ys = Xs := by
        funext i; exact Fin.append_left Xs Ys i
      simpa [heq] using h
    · intro h
      have heq : Fin.append Xs Fin.elim0 = Xs := by
        funext i; exact Fin.append_left Xs Fin.elim0 i
      simpa [heq] using h Fin.elim0
  | k + 1, φ, xs, Xs => by
    simp only [allSON, realize_allSON k (.allSO φ) xs Xs, TraceMSOFormula.Realize]
    have hsnoc_app : ∀ (Ys : Fin k → Set P.D.TraceMonoid) (S : Set P.D.TraceMonoid),
        Fin.snoc (Fin.append Xs Ys) S = Fin.append Xs (Fin.snoc Ys S) := by
      intro Ys S
      funext i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]
        have hlast : (Fin.last (m + k) : Fin (m + (k + 1))) = Fin.natAdd m (Fin.last k) :=
          Fin.ext rfl
        change S = Fin.append Xs (Fin.snoc Ys S) (Fin.last (m + k))
        rw [hlast, Fin.append_right, Fin.snoc_last]
      · intro j
        rw [Fin.snoc_castSucc]
        by_cases hj : j.val < m
        · have h1 : j = Fin.castAdd k ⟨j.val, hj⟩ := Fin.ext rfl
          have h2 : (j.castSucc : Fin (m + (k + 1))) = Fin.castAdd (k + 1) ⟨j.val, hj⟩ :=
            Fin.ext rfl
          rw [h2, Fin.append_left]
          exact (congrArg (Fin.append Xs Ys) h1).trans (Fin.append_left Xs Ys _)
        · have hjlt : j.val < m + k := j.isLt
          have hlt : j.val - m < k := by omega
          have h1 : j = Fin.natAdd m ⟨j.val - m, hlt⟩ := Fin.ext (by simp; omega)
          have h2 : (j.castSucc : Fin (m + (k + 1))) =
              Fin.natAdd m (Fin.castSucc ⟨j.val - m, hlt⟩) := Fin.ext (by simp; omega)
          rw [h2, Fin.append_right, Fin.snoc_castSucc]
          exact (congrArg (Fin.append Xs Ys) h1).trans (Fin.append_right Xs Ys _)
    constructor
    · intro h Ys
      have hY : Fin.snoc (Fin.init Ys) (Ys (Fin.last k)) = Ys := Fin.snoc_init_self Ys
      rw [← hY, ← hsnoc_app]
      exact h (Fin.init Ys) (Ys (Fin.last k))
    · intro h Ys S
      rw [hsnoc_app]
      exact h (Fin.snoc Ys S)

/-- Control state of a `ConfMSOTerm`. -/
def ConfMSOTerm.state {P : PushdownSystem Q α} {n : ℕ} (qs : Fin n → Q) :
    ConfMSOTerm P n → Q
  | .var i => qs i
  | .const c => c.1

/-- Trace projection of a `ConfMSOTerm`. -/
def ConfMSOTerm.toTraceTerm {P : PushdownSystem Q α} {n : ℕ} :
    ConfMSOTerm P n → TraceMSOTerm P n
  | .var i => .var i
  | .const c => .const c.2

private theorem ConfMSOTerm.eval_pair {P : PushdownSystem Q α} {n : ℕ}
    (qs : Fin n → Q) (xs : Fin n → P.D.TraceMonoid) (t : ConfMSOTerm P n) :
    t.eval (fun i => (qs i, xs i)) = (t.state qs, t.toTraceTerm.eval xs) := by
  cases t <;> rfl

/-- Translation of `ConfMSOFormula P n m` to `TraceMSOFormula P n (k * m)` given an equivalence
`eQ : Q ≃ Fin k` (`main.tex` lines 685–694). Each monadic set variable `Xⱼ ⊆ Q × 𝕄` is split into
`k` trace-set variables `(X_{j, p})_{p ∈ Q}` indexed by `k * j + eQ p`. -/
def translateMSOFormula [DecidableEq Q] {k : ℕ} (eQ : Q ≃ Fin k) :
    ∀ {n m : ℕ}, (Fin n → Q) → ConfMSOFormula P n m → TraceMSOFormula P n (k * m)
  | _, _, _, .falsum => .falsum
  | _, _, qs, .equal t₁ t₂ =>
    if t₁.state qs = t₂.state qs then
      .equal t₁.toTraceTerm t₂.toTraceTerm
    else .falsum
  | _, _, qs, .mem t X =>
    .mem t.toTraceTerm ⟨k * X.val + (eQ (t.state qs)).val, by
      have hX := X.isLt
      have hq := (eQ (t.state qs)).isLt
      nlinarith⟩
  | _, _, qs, .state p t =>
    if t.state qs = p then .top else .falsum
  | _, _, qs, .step t₁ t₂ =>
    .step (t₁.state qs) (t₂.state qs) t₁.toTraceTerm t₂.toTraceTerm
  | _, _, qs, .reach t₁ t₂ =>
    .reach (t₁.state qs) (t₂.state qs) t₁.toTraceTerm t₂.toTraceTerm
  | _, _, qs, .imp φ ψ =>
    .imp (translateMSOFormula eQ qs φ) (translateMSOFormula eQ qs ψ)
  | _, _, qs, .allFO φ =>
    ((List.finRange k).map fun i =>
      .allFO (translateMSOFormula eQ (Fin.snoc qs (eQ.symm i)) φ)).foldr
      TraceMSOFormula.and TraceMSOFormula.top
  | _, _, qs, .allSO φ =>
    TraceMSOFormula.allSON k (translateMSOFormula eQ qs φ)

private theorem realize_foldr_and {P : PushdownSystem Q α} {n m : ℕ}
    (l : List (TraceMSOFormula P n m))
    (xs : Fin n → P.D.TraceMonoid) (Xs : Fin m → Set P.D.TraceMonoid) :
    (l.foldr TraceMSOFormula.and TraceMSOFormula.top).Realize xs Xs ↔
      ∀ φ ∈ l, φ.Realize xs Xs := by
  induction l with
  | nil => simp [TraceMSOFormula.top, TraceMSOFormula.Realize]
  | cons φ rest ih =>
    simp only [List.foldr_cons, TraceMSOFormula.and, TraceMSOFormula.not,
      TraceMSOFormula.Realize, List.mem_cons, forall_eq_or_imp, ih]
    tauto

/-- **MSO translation remark** (`main.tex` lines 685–694): `ConfGraph(𝒫)`'s MSO formulas reduce
faithfully to `𝒮(𝒫)`'s MSO formulas by splitting each set variable `X ⊆ Q × 𝕄` into its slices
`X_p = {t | (p, t) ∈ X}` for `p ∈ Q`. -/
theorem realize_translateMSOFormula [DecidableEq Q] {k : ℕ} (eQ : Q ≃ Fin k) {n m : ℕ}
    (φ : ConfMSOFormula P n m) (qs : Fin n → Q)
    (xs : Fin n → P.D.TraceMonoid) (Xs : Fin m → Set P.Conf) :
    φ.Realize (fun i => (qs i, xs i)) Xs ↔
      (P.translateMSOFormula eQ qs φ).Realize xs
        (fun idx : Fin (k * m) =>
          {t | (eQ.symm ⟨idx.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk => by
              have hlt := idx.isLt; simp [hk] at hlt)⟩, t) ∈
            Xs ⟨idx.val / k, Nat.div_lt_of_lt_mul idx.isLt⟩}) := by
  induction φ with
  | falsum => simp [translateMSOFormula, ConfMSOFormula.Realize, TraceMSOFormula.Realize]
  | equal t₁ t₂ =>
    simp only [translateMSOFormula, ConfMSOFormula.Realize, ConfMSOTerm.eval_pair, Prod.ext_iff]
    by_cases h : t₁.state qs = t₂.state qs
    · simp [h, TraceMSOFormula.Realize]
    · simp [h, TraceMSOFormula.Realize]
  | mem t X =>
    simp only [translateMSOFormula, ConfMSOFormula.Realize, TraceMSOFormula.Realize,
      ConfMSOTerm.eval_pair, Set.mem_ofPred_eq]
    have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by
      have hlt := (eQ (t.state qs)).isLt; omega
    have hmod : (k * X.val + (eQ (t.state qs)).val) % k = (eQ (t.state qs)).val := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (eQ (t.state qs)).isLt]
    have hdiv : (k * X.val + (eQ (t.state qs)).val) / k = X.val := by
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt (eQ (t.state qs)).isLt, add_zero]
    have hfin2 : ∀ h, (⟨(k * X.val + (eQ (t.state qs)).val) / k, h⟩ : Fin _) = X :=
      fun _ => Fin.ext hdiv
    simp [hfin2, Nat.mod_eq_of_lt (eQ _).isLt]
  | state p t =>
    simp only [translateMSOFormula, ConfMSOFormula.Realize, ConfMSOTerm.eval_pair]
    by_cases h : t.state qs = p
    · simp [h, TraceMSOFormula.top, TraceMSOFormula.Realize]
    · simp [h, TraceMSOFormula.Realize]
  | step t₁ t₂ =>
    simp only [translateMSOFormula, ConfMSOFormula.Realize, TraceMSOFormula.Realize,
      ConfMSOTerm.eval_pair, P.mem_stepRel]
  | reach t₁ t₂ =>
    simp only [translateMSOFormula, ConfMSOFormula.Realize, TraceMSOFormula.Realize,
      ConfMSOTerm.eval_pair, P.mem_reachRel]
  | imp φ ψ ihφ ihψ =>
    simp only [translateMSOFormula, ConfMSOFormula.Realize, TraceMSOFormula.Realize,
      ihφ qs xs Xs, ihψ qs xs Xs]
  | allFO φ ih =>
    simp only [translateMSOFormula, ConfMSOFormula.Realize, realize_foldr_and, List.mem_map]
    constructor
    · intro h ψ ⟨i, _, hψ⟩
      subst hψ
      intro t
      exact (ih (Fin.snoc qs (eQ.symm i)) (Fin.snoc xs t) Xs).mp
        (snoc_pair qs xs (eQ.symm i) t ▸ h (eQ.symm i, t))
    · intro h ⟨q, t⟩
      have hq := h _ ⟨eQ q, List.mem_finRange _, rfl⟩ t
      rw [Equiv.symm_apply_apply] at hq
      exact snoc_pair qs xs q t ▸ (ih (Fin.snoc qs q) (Fin.snoc xs t) Xs).mpr hq
  | @allSO n m φ ih =>
    simp only [translateMSOFormula, ConfMSOFormula.Realize, TraceMSOFormula.realize_allSON]
    have hsplit : ∀ (S : Set P.Conf),
        (fun idx : Fin (k * (m + 1)) =>
          {t | (eQ.symm ⟨idx.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk => by
              have hlt := idx.isLt; simp [hk] at hlt)⟩, t) ∈
            Fin.snoc (α := fun _ => Set P.Conf) Xs S
              ⟨idx.val / k, Nat.div_lt_of_lt_mul idx.isLt⟩}) =
        Fin.append
          (fun idx : Fin (k * m) =>
            {t | (eQ.symm ⟨idx.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk => by
                have hlt := idx.isLt; simp [hk] at hlt)⟩, t) ∈
              Xs ⟨idx.val / k, Nat.div_lt_of_lt_mul idx.isLt⟩})
          (fun i : Fin k => {t | (eQ.symm i, t) ∈ S}) := by
      intro S
      funext idx
      by_cases hlt : idx.val < k * m
      · have hidx : idx = Fin.castAdd k ⟨idx.val, hlt⟩ := Fin.ext rfl
        have hdiv : idx.val / k < m := Nat.div_lt_of_lt_mul hlt
        have hcast : (⟨idx.val / k, Nat.div_lt_of_lt_mul idx.isLt⟩ : Fin (m + 1)) =
            Fin.castSucc ⟨idx.val / k, hdiv⟩ := Fin.ext rfl
        rw [hidx, Fin.append_left]
        simp only [Fin.val_castAdd]
        rw [hcast, Fin.snoc_castSucc]
      · have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by
          have := idx.isLt; simp [h0] at this
        have hge : k * m ≤ idx.val := not_lt.mp hlt
        have hlt_idx : idx.val < k * m + k :=
          lt_of_lt_of_eq idx.isLt (by rw [Nat.mul_add, mul_one])
        have hlt2 : idx.val - k * m < k := by omega
        have hidx : idx = Fin.natAdd (k * m) ⟨idx.val - k * m, hlt2⟩ :=
          Fin.ext (by simp; omega)
        have hdiv : idx.val / k = m := by
          have h1 : m ≤ idx.val / k := (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hge)
          have h2 : idx.val / k < m + 1 := Nat.div_lt_of_lt_mul idx.isLt
          omega
        have hcast' : ∀ h, (⟨(k * m + (idx.val - k * m)) / k, h⟩ : Fin (m + 1)) = Fin.last m :=
          fun _ => Fin.ext (by simp only [Fin.val_last]; rw [Nat.add_sub_cancel' hge, hdiv])
        rw [hidx, Fin.append_right]
        simp only [Fin.val_natAdd]
        rw [hcast', Fin.snoc_last]
        ext t
        simp [Nat.mod_eq_of_lt hlt2]
    constructor
    · intro h Ys
      let S : Set P.Conf := {c | c.2 ∈ Ys (eQ c.1)}
      have hYs : (fun i : Fin k => {t | (eQ.symm i, t) ∈ S}) = Ys := by
        funext i; ext t; simp [S]
      rw [← hYs, ← hsplit S]
      exact (ih qs xs (Fin.snoc Xs S)).mp (h S)
    · intro h S
      rw [ih qs xs (Fin.snoc Xs S), hsplit S]
      exact h (fun i => {t | (eQ.symm i, t) ∈ S})

/-- Sentence-level MSO translation equivalence (`main.tex` lines 685–694). -/
theorem realize_translateMSOSentence [DecidableEq Q] {k : ℕ} (eQ : Q ≃ Fin k)
    (φ : ConfMSOFormula P 0 0) :
    φ.Realize Fin.elim0 Fin.elim0 ↔
      (P.translateMSOFormula eQ Fin.elim0 φ).Realize Fin.elim0 Fin.elim0 := by
  have h := P.realize_translateMSOFormula eQ φ Fin.elim0 Fin.elim0 Fin.elim0
  have h1 : (fun i : Fin 0 => (Fin.elim0 i, Fin.elim0 i)) = (Fin.elim0 : Fin 0 → P.Conf) :=
    funext fun i => Fin.elim0 i
  have h2 : (fun idx : Fin (k * 0) =>
      {t | (eQ.symm ⟨idx.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk => by
          have hlt := idx.isLt; simp [hk] at hlt)⟩, t) ∈
        (Fin.elim0 : Fin 0 → Set P.Conf) ⟨idx.val / k, Nat.div_lt_of_lt_mul idx.isLt⟩}) =
      (Fin.elim0 : Fin (k * 0) → Set P.D.TraceMonoid) :=
    funext fun idx => absurd idx.isLt (by simp)
  rw [h1, h2] at h
  exact h

end PushdownSystem

end Papers.arxiv_2507_15733
