module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fort, David Nowak, Vlad Rusu,
   "Pleasant Imperative Program Proofs with GallinaC", arXiv:2509.13019,
   https://arxiv.org/abs/2509.13019, DOI: https://doi.org/10.4204/EPTCS.427.2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.OmegaCompletePartialOrder

/-!
# GallinaC Program Monad and Unbounded `while` Loop

Formalization of Section 3 (`sec:lang`, `main.tex:212-249, 291-296, 336-342`) of
Frédéric Fort, David Nowak, and Vlad Rusu, *Pleasant Imperative Program Proofs with GallinaC*
(`arXiv:2509.13019`, DOI `10.4204/EPTCS.427.2`).

## Main definitions

- `Program S A`: the GallinaC program monad `S → Part (Option (A × S))` combining state `S`,
  runtime failure (`Part.some Option.none`), successful termination
  (`Part.some (Option.some (a, s'))`), and non-termination (`Part.none`), equipped with
  Mathlib's pointwise `OmegaCompletePartialOrder`.
- `ret`, `bind`, `seq`, `fail`, `loop`, `ifProg`: core monadic combinators.
- `whileF`, `whileStep`, `whileIter`, `whileProg`: the `while` functional and its least fixed
  point constructed via Kleene's fixed-point theorem (`OmegaCompletePartialOrder.fixedPoints`).
- `kleeneLfp`: Kleene least fixed point for any `ω`-Scott-continuous endomorphism on a pointed
  `ω`-CPO (instantiated for `Program S A` and function-table semantics).

## Main results

- Monad laws (`bind_ret_left`, `bind_ret_right`, `bind_assoc`) and strictness
  (`bind_fail_left`, `bind_loop_left`).
- `ωScottContinuous_whileStep` and `ωScottContinuous_whileF`: `ω`-Scott continuity of the
  `while` functional.
- `whileProg_eq_unfold` and `whileProg_le_prefixedPoint`: fixed-point unfolding equation and
  leastness of `whileProg`.
- `whileProg_mem_iff_exists_iter` and `whileProg_eq_none_iff`: exact finite-iteration
  characterization of termination and divergence.
- `whileProg_true_loop` and `whileProg_terminating_measure`: concrete divergence witness
  confirming Turing-completeness and well-founded termination principle.
-/

public section

namespace Papers.arxiv_2509_13019

open OmegaCompletePartialOrder

universe u v w

/-- The GallinaC program monad (`main.tex:217-230, 336-342`): maps an input state `s : S` to a
partial computation (`Part`) returning either non-termination (`Part.none`), runtime failure
(`Part.some Option.none`), or a successful result and updated state
(`Part.some (Option.some (a, s'))`). -/
public abbrev Program (S : Type u) (A : Type v) : Type (max u v) :=
  S → Part (Option (A × S))

/-- Return a pure value without modifying the state (`ret`). -/
@[expose]
public def ret {S : Type u} {A : Type v} (a : A) : Program S A :=
  fun s ↦ Part.some (Option.some (a, s))

/-- Immediate runtime failure (`fail`, `main.tex:294`). -/
@[expose]
public def fail {S : Type u} {A : Type v} : Program S A :=
  fun _ ↦ Part.some Option.none

/-- Non-terminating computation (`loop`, `main.tex:294`), the least element `⊥` of the
`ω`-CPO `Program S A`. -/
@[expose]
public def loop {S : Type u} {A : Type v} : Program S A :=
  fun _ ↦ Part.none

/-- Monadic bind (`do x <- m; f x`, `main.tex:293`) propagating non-termination and failure. -/
@[expose]
public def bind {S : Type u} {A : Type v} {B : Type w}
    (m : Program S A) (f : A → Program S B) : Program S B :=
  fun s ↦ (m s).bind fun r ↦
    match r with
    | Option.none => Part.some Option.none
    | Option.some (a, s') => f a s'

/-- Discarding sequential composition (`m₁ ;; m₂`, `main.tex:295`). -/
@[expose]
public def seq {S : Type u} {A : Type v} {B : Type w}
    (m₁ : Program S A) (m₂ : Program S B) : Program S B :=
  bind m₁ (fun _ ↦ m₂)

/-- Monadic conditional (`If cond then t else e`, `main.tex:238`). -/
@[expose]
public def ifProg {S : Type u} {A : Type v}
    (cond : Program S Bool) (t e : Program S A) : Program S A :=
  bind cond (fun b ↦ if b then t else e)

/-- Evaluating `ret a` on state `s` returns `a` with `s` unchanged. -/
theorem ret_eval {S : Type u} {A : Type v} (a : A) (s : S) :
    ret a s = Part.some (Option.some (a, s)) := rfl

/-- Evaluating `fail` on state `s` yields runtime failure `Part.some Option.none`. -/
theorem fail_eval {S : Type u} {A : Type v} (s : S) :
    (fail : Program S A) s = Part.some Option.none := rfl

/-- Evaluating `loop` on state `s` diverges (`Part.none`). -/
theorem loop_eval {S : Type u} {A : Type v} (s : S) :
    (loop : Program S A) s = Part.none := rfl

/-- Evaluating `bind m f` on state `s`. -/
theorem bind_eval {S : Type u} {A : Type v} {B : Type w}
    (m : Program S A) (f : A → Program S B) (s : S) :
    bind m f s = (m s).bind (fun r ↦
      match r with
      | Option.none => Part.some Option.none
      | Option.some (a, s') => f a s') := rfl

/-- `seq m₁ m₂` is `bind m₁ (fun _ ↦ m₂)`. -/
theorem seq_eq_bind {S : Type u} {A : Type v} {B : Type w}
    (m₁ : Program S A) (m₂ : Program S B) :
    seq m₁ m₂ = bind m₁ (fun _ ↦ m₂) := rfl

/-- `ifProg cond t e` is `bind cond (fun b ↦ if b then t else e)`. -/
theorem ifProg_eq_bind {S : Type u} {A : Type v}
    (cond : Program S Bool) (t e : Program S A) :
    ifProg cond t e = bind cond (fun b ↦ if b then t else e) := rfl

/-- Membership characterization for `ret`. -/
@[simp]
theorem mem_ret_iff {S : Type u} {A : Type v} (a : A) (s : S) (r : Option (A × S)) :
    r ∈ ret a s ↔ r = Option.some (a, s) := by
  simp [ret]

/-- Membership characterization for `fail`. -/
@[simp]
theorem mem_fail_iff {S : Type u} {A : Type v} (s : S) (r : Option (A × S)) :
    r ∈ (fail : Program S A) s ↔ r = Option.none := by
  simp [fail]

/-- `loop` produces no terminating outcome. -/
@[simp]
theorem not_mem_loop {S : Type u} {A : Type v} (s : S) (r : Option (A × S)) :
    r ∉ (loop : Program S A) s := by
  simp [loop]

/-- `loop` is the bottom element of the `ω`-CPO `Program S A`. -/
theorem loop_le {S : Type u} {A : Type v} (p : Program S A) : loop ≤ p :=
  fun _ _ h ↦ False.elim h.1

/-- Left identity law for `Program`. -/
@[simp]
theorem bind_ret_left {S : Type u} {A : Type v} {B : Type w}
    (a : A) (f : A → Program S B) :
    bind (ret a) f = f a := by
  funext s
  simp [bind, ret]

/-- Right identity law for `Program`. -/
@[simp]
theorem bind_ret_right {S : Type u} {A : Type v} (m : Program S A) :
    bind m ret = m := by
  funext s
  apply Part.ext
  intro r
  simp only [bind, ret, Part.mem_bind_iff]
  constructor
  · rintro ⟨r₀, hr₀, hr⟩
    cases r₀ with
    | none =>
      simp only [Part.mem_some_iff] at hr
      simpa [hr] using hr₀
    | some p =>
      rcases p with ⟨a, s'⟩
      simp only [Part.mem_some_iff] at hr
      simpa [hr] using hr₀
  · intro hr
    refine ⟨r, hr, ?_⟩
    cases r with
    | none => simp
    | some p =>
      rcases p with ⟨a, s'⟩
      simp

/-- Associativity law for `Program`. -/
theorem bind_assoc {S : Type u} {A : Type v} {B : Type w} {C : Type*}
    (m : Program S A) (f : A → Program S B) (g : B → Program S C) :
    bind (bind m f) g = bind m (fun a ↦ bind (f a) g) := by
  funext s
  apply Part.ext
  intro r
  simp only [bind, Part.mem_bind_iff]
  constructor
  · rintro ⟨r₁, ⟨r₀, hr₀, hr₁⟩, hr⟩
    refine ⟨r₀, hr₀, ?_⟩
    cases r₀ with
    | none =>
      simp only [Part.mem_some_iff] at hr₁
      subst hr₁
      simpa using hr
    | some p =>
      rcases p with ⟨a, s'⟩
      simp only [Part.mem_bind_iff]
      exact ⟨r₁, hr₁, hr⟩
  · rintro ⟨r₀, hr₀, hr⟩
    cases r₀ with
    | none =>
      simp only [Part.mem_some_iff] at hr
      refine ⟨Option.none, ⟨Option.none, hr₀, by simp⟩, ?_⟩
      simp [hr]
    | some p =>
      rcases p with ⟨a, s'⟩
      simp only [Part.mem_bind_iff] at hr
      rcases hr with ⟨r₁, hr₁, hr₂⟩
      exact ⟨r₁, ⟨Option.some (a, s'), hr₀, hr₁⟩, hr₂⟩

/-- Failure is a left zero for `bind`. -/
@[simp]
theorem bind_fail_left {S : Type u} {A : Type v} {B : Type w} (f : A → Program S B) :
    bind fail f = fail := by
  funext s
  simp [bind, fail]

/-- Non-termination is a left zero for `bind`. -/
@[simp]
theorem bind_loop_left {S : Type u} {A : Type v} {B : Type w} (f : A → Program S B) :
    bind loop f = loop := by
  funext s
  simp [bind, loop]

/-- Left identity for `seq` on `ret`. -/
@[simp]
theorem seq_ret_left {S : Type u} {A : Type v} {B : Type w} (a : A) (m : Program S B) :
    seq (ret a) m = m :=
  bind_ret_left a (fun _ ↦ m)

/-- Failure is a left zero for `seq`. -/
@[simp]
theorem seq_fail_left {S : Type u} {A : Type v} {B : Type w} (m : Program S B) :
    seq (fail : Program S A) m = fail :=
  bind_fail_left (fun _ ↦ m)

/-- Non-termination is a left zero for `seq`. -/
@[simp]
theorem seq_loop_left {S : Type u} {A : Type v} {B : Type w} (m : Program S B) :
    seq (loop : Program S A) m = loop :=
  bind_loop_left (fun _ ↦ m)

/-- Evaluating `ifProg` on a pure boolean condition `ret true`. -/
@[simp]
theorem ifProg_ret_true {S : Type u} {A : Type v} (t e : Program S A) :
    ifProg (ret true) t e = t := by
  simp [ifProg]

/-- Evaluating `ifProg` on a pure boolean condition `ret false`. -/
@[simp]
theorem ifProg_ret_false {S : Type u} {A : Type v} (t e : Program S A) :
    ifProg (ret false) t e = e := by
  simp [ifProg]

/-- Membership characterization for `bind`. -/
theorem mem_bind_iff {S : Type u} {A : Type v} {B : Type w}
    {m : Program S A} {f : A → Program S B} {s : S} {r : Option (B × S)} :
    r ∈ bind m f s ↔
      (r = Option.none ∧ Option.none ∈ m s) ∨
      (∃ a s', Option.some (a, s') ∈ m s ∧ r ∈ f a s') := by
  simp only [bind, Part.mem_bind_iff]
  constructor
  · rintro ⟨r₀, hr₀, hr⟩
    cases r₀ with
    | none =>
      simp only [Part.mem_some_iff] at hr
      exact Or.inl ⟨hr, hr₀⟩
    | some p =>
      rcases p with ⟨a, s'⟩
      exact Or.inr ⟨a, s', hr₀, hr⟩
  · rintro (⟨rfl, hnone⟩ | ⟨a, s', hsome, hr⟩)
    · exact ⟨Option.none, hnone, Part.mem_some _⟩
    · exact ⟨Option.some (a, s'), hsome, hr⟩

/-- `bind` is `ω`-Scott-continuous in both arguments when composed with continuous maps. -/
theorem ωScottContinuous_bind {α : Type*} [OmegaCompletePartialOrder α]
    {S : Type u} {A : Type v} {B : Type w}
    {m : α → Program S A} {f : α → A → Program S B}
    (hm : ωScottContinuous m) (hf : ωScottContinuous f) :
    ωScottContinuous (fun x ↦ bind (m x) (f x)) := by
  have hmono : Monotone (fun x ↦ bind (m x) (f x)) := by
    intro x y hxy s r hr
    rw [mem_bind_iff] at hr ⊢
    rcases hr with ⟨rfl, hnone⟩ | ⟨a, s', hsome, hr'⟩
    · exact Or.inl ⟨rfl, hm.monotone hxy s Option.none hnone⟩
    · exact Or.inr ⟨a, s', hm.monotone hxy s _ hsome, hf.monotone hxy a s' r hr'⟩
  refine ωScottContinuous.of_monotone_map_ωSup ⟨hmono, fun c ↦ ?_⟩
  funext s
  apply Part.ext
  intro r
  simp only [Pi.ωSup_apply, Part.mem_ωSup, mem_bind_iff]
  constructor
  · rintro (⟨rfl, hnone⟩ | ⟨a, s', hsome, hr'⟩)
    · rw [hm.map_ωSup c] at hnone
      simp only [Pi.ωSup_apply, Part.mem_ωSup] at hnone
      rcases hnone with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      change Part.some Option.none = bind (m (c n)) (f (c n)) s
      symm
      rw [Part.eq_some_iff, mem_bind_iff]
      exact Or.inl ⟨rfl, Part.eq_some_iff.mp hn.symm⟩
    · rw [hm.map_ωSup c] at hsome
      rw [hf.map_ωSup c] at hr'
      simp only [Pi.ωSup_apply, Part.mem_ωSup] at hsome hr'
      rcases hsome with ⟨i, hi⟩
      rcases hr' with ⟨j, hj⟩
      refine ⟨max i j, ?_⟩
      change Part.some r = bind (m (c (max i j))) (f (c (max i j))) s
      symm
      rw [Part.eq_some_iff, mem_bind_iff]
      have hi' : Option.some (a, s') ∈ m (c (max i j)) s :=
        hm.monotone (c.monotone (le_max_left i j)) s _ (Part.eq_some_iff.mp hi.symm)
      have hj' : r ∈ f (c (max i j)) a s' :=
        hf.monotone (c.monotone (le_max_right i j)) a s' r (Part.eq_some_iff.mp hj.symm)
      exact Or.inr ⟨a, s', hi', hj'⟩
  · rintro ⟨n, hn⟩
    have hn' : r ∈ bind (m (c n)) (f (c n)) s := Part.eq_some_iff.mp hn.symm
    rw [mem_bind_iff] at hn'
    rcases hn' with ⟨rfl, hnone⟩ | ⟨a, s', hsome, hr'⟩
    · refine Or.inl ⟨rfl, ?_⟩
      exact hm.monotone (le_ωSup c n) s Option.none hnone
    · exact Or.inr ⟨a, s', hm.monotone (le_ωSup c n) s _ hsome,
        hf.monotone (le_ωSup c n) a s' r hr'⟩

/-- `bind m` is `ω`-Scott-continuous in its continuation argument. -/
theorem ωScottContinuous_bind_right {S : Type u} {A : Type v} {B : Type w}
    (m : Program S A) :
    ωScottContinuous (fun f : A → Program S B ↦ bind m f) :=
  ωScottContinuous_bind ωScottContinuous.const ωScottContinuous.id

/-- `bind · f` is `ω`-Scott-continuous in its first argument. -/
theorem ωScottContinuous_bind_left {S : Type u} {A : Type v} {B : Type w}
    (f : A → Program S B) :
    ωScottContinuous (fun m : Program S A ↦ bind m f) :=
  ωScottContinuous_bind ωScottContinuous.id ωScottContinuous.const

/-- `seq m₁` is `ω`-Scott-continuous in its second argument. -/
theorem ωScottContinuous_seq_right {S : Type u} {A : Type v} {B : Type w}
    (m₁ : Program S A) :
    ωScottContinuous (fun m₂ : Program S B ↦ seq m₁ m₂) := by
  have hconst : ωScottContinuous (fun (m₂ : Program S B) (_ : A) ↦ m₂) :=
    ωScottContinuous.of_apply₂ fun _ ↦ ωScottContinuous.id
  exact ωScottContinuous_bind ωScottContinuous.const hconst

/-- `ifProg` is `ω`-Scott-continuous when its condition and branches vary continuously. -/
theorem ωScottContinuous_ifProg {α : Type*} [OmegaCompletePartialOrder α]
    {S : Type u} {A : Type v}
    {cond : α → Program S Bool} {t e : α → Program S A}
    (hc : ωScottContinuous cond) (ht : ωScottContinuous t) (he : ωScottContinuous e) :
    ωScottContinuous (fun x ↦ ifProg (cond x) (t x) (e x)) := by
  refine ωScottContinuous_bind hc ?_
  apply ωScottContinuous.of_apply₂
  intro b
  cases b
  · exact he
  · exact ht

/-- Kleene's least fixed point for an `ω`-Scott-continuous endomorphism `F : α → α` above a least
element `bot` (`main.tex:244-248`), directly using Mathlib's
`OmegaCompletePartialOrder.fixedPoints`. -/
noncomputable def kleeneLfp {α : Type*} [OmegaCompletePartialOrder α]
    (bot : α) (hbot : ∀ x, bot ≤ x) (F : α → α) (hF : ωScottContinuous F) : α :=
  ωSup (fixedPoints.iterateChain (ContinuousHom.ofFun F hF).toOrderHom bot (hbot (F bot)))

/-- Characterization of `kleeneLfp` as the `ωSup` of its Kleene iteration chain. -/
theorem kleeneLfp_eq_ωSup {α : Type*} [OmegaCompletePartialOrder α]
    (bot : α) (hbot : ∀ x, bot ≤ x) (F : α → α) (hF : ωScottContinuous F) :
    kleeneLfp bot hbot F hF =
      ωSup (fixedPoints.iterateChain (ContinuousHom.ofFun F hF).toOrderHom bot (hbot (F bot))) :=
  by rfl

/-- Kleene's fixed-point theorem: `kleeneLfp` is a fixed point of `F`. -/
theorem kleeneLfp_eq {α : Type*} [OmegaCompletePartialOrder α]
    (bot : α) (hbot : ∀ x, bot ≤ x) (F : α → α) (hF : ωScottContinuous F) :
    F (kleeneLfp bot hbot F hF) = kleeneLfp bot hbot F hF :=
  fixedPoints.ωSup_iterate_mem_fixedPoint (ContinuousHom.ofFun F hF) bot (hbot (F bot))

/-- Kleene's fixed-point theorem: `kleeneLfp` is below every prefixed point `a` with `F a ≤ a`. -/
theorem kleeneLfp_le_prefixedPoint {α : Type*} [OmegaCompletePartialOrder α]
    (bot : α) (hbot : ∀ x, bot ≤ x) (F : α → α) (hF : ωScottContinuous F)
    {a : α} (ha : F a ≤ a) :
    kleeneLfp bot hbot F hF ≤ a :=
  fixedPoints.ωSup_iterate_le_prefixedPoint (ContinuousHom.ofFun F hF) bot (hbot (F bot))
    ha (hbot a)

/-- The `while` functional `whileF` from Section 3 (`main.tex:234-239`), replacing the unguarded
recursive call with a higher-order parameter `W`. -/
@[expose]
public def whileF {S : Type u} (cond : Program S Bool)
    (W : Program S Unit → Program S Unit) (body : Program S Unit) : Program S Unit :=
  ifProg cond (seq body (W body)) (ret ())

/-- Single-body `while` step operator `w ↦ ifProg cond (seq body w) (ret ())`. -/
@[expose]
public def whileStep {S : Type u} (cond : Program S Bool) (body : Program S Unit)
    (w : Program S Unit) : Program S Unit :=
  ifProg cond (seq body w) (ret ())

/-- Expanding one step of `whileStep`. -/
theorem whileStep_eq {S : Type u} (cond : Program S Bool) (body w : Program S Unit) :
    whileStep cond body w = ifProg cond (seq body w) (ret ()) := rfl

/-- The single-body `while` step operator is `ω`-Scott-continuous. -/
theorem ωScottContinuous_whileStep {S : Type u}
    (cond : Program S Bool) (body : Program S Unit) :
    ωScottContinuous (whileStep cond body) :=
  ωScottContinuous_ifProg ωScottContinuous.const
    (ωScottContinuous_seq_right body) ωScottContinuous.const

/-- The higher-order `whileF` functional (`main.tex:234-239`) is `ω`-Scott-continuous. -/
theorem ωScottContinuous_whileF {S : Type u} (cond : Program S Bool) :
    ωScottContinuous (whileF cond) := by
  apply ωScottContinuous.of_apply₂
  intro body
  exact ωScottContinuous_ifProg ωScottContinuous.const
    ((ωScottContinuous_seq_right body).comp (ωScottContinuous.apply body))
    ωScottContinuous.const

/-- Finite `n`-step Kleene approximation of `whileProg cond body`. -/
public def whileIter {S : Type u} (cond : Program S Bool) (body : Program S Unit) :
    ℕ → Program S Unit
  | 0 => loop
  | n + 1 => whileStep cond body (whileIter cond body n)

@[simp]
theorem whileIter_zero {S : Type u} (cond : Program S Bool) (body : Program S Unit) :
    whileIter cond body 0 = loop := by rfl

@[simp]
theorem whileIter_succ {S : Type u} (cond : Program S Bool) (body : Program S Unit) (n : ℕ) :
    whileIter cond body (n + 1) = whileStep cond body (whileIter cond body n) := by rfl

/-- `whileIter` agrees with iterating `whileStep` from `loop`. -/
theorem whileIter_eq_iterate {S : Type u} (cond : Program S Bool) (body : Program S Unit)
    (n : ℕ) :
    whileIter cond body n = (whileStep cond body)^[n] loop := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [whileIter, ih, Function.iterate_succ_apply']

/-- `whileIter` also agrees with iterating the higher-order `whileF` from `fun _ ↦ loop`. -/
theorem whileIter_eq_whileF_iterate {S : Type u} (cond : Program S Bool) (body : Program S Unit)
    (n : ℕ) :
    whileIter cond body n = ((whileF cond)^[n] (fun _ ↦ loop)) body := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [whileIter, ih, Function.iterate_succ_apply']
    rfl

/-- Unbounded GallinaC `while` loop (`main.tex:243-248`), defined via Kleene's least fixed point
of the `ω`-Scott-continuous functional `whileF`. -/
public noncomputable def whileProg {S : Type u}
    (cond : Program S Bool) (body : Program S Unit) : Program S Unit :=
  kleeneLfp (fun _ ↦ loop) (fun _ _ ↦ loop_le _) (whileF cond) (ωScottContinuous_whileF cond) body

/-- `whileProg cond body` equals the Kleene least fixed point of `whileStep cond body`. -/
theorem whileProg_eq_kleeneLfp_whileStep {S : Type u}
    (cond : Program S Bool) (body : Program S Unit) :
    whileProg cond body =
      kleeneLfp loop loop_le (whileStep cond body) (ωScottContinuous_whileStep cond body) := by
  funext s
  apply Part.ext
  intro r
  simp only [whileProg, kleeneLfp, Pi.ωSup_apply, Part.mem_ωSup]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change Part.some r = ((whileF cond)^[n] (fun _ ↦ loop)) body s at hn
    change Part.some r = ((whileStep cond body)^[n] loop) s
    rw [← whileIter_eq_whileF_iterate] at hn
    rw [← whileIter_eq_iterate]
    exact hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change Part.some r = ((whileStep cond body)^[n] loop) s at hn
    change Part.some r = ((whileF cond)^[n] (fun _ ↦ loop)) body s
    rw [← whileIter_eq_iterate] at hn
    rw [← whileIter_eq_whileF_iterate]
    exact hn

/-- Fixed-point unfolding equation for `whileProg` (`main.tex:234-248`):
`whileProg cond body = ifProg cond (seq body (whileProg cond body)) (ret ())`. -/
theorem whileProg_eq_unfold {S : Type u}
    (cond : Program S Bool) (body : Program S Unit) :
    whileProg cond body = ifProg cond (seq body (whileProg cond body)) (ret ()) := by
  have hfix := kleeneLfp_eq (fun _ ↦ loop) (fun _ _ ↦ loop_le _)
    (whileF cond) (ωScottContinuous_whileF cond)
  have hbody := congr_fun hfix body
  exact hbody.symm

/-- Leastness of `whileProg`: any prefixed point `w` satisfying `whileStep cond body w ≤ w` lies
above `whileProg cond body`. -/
theorem whileProg_le_prefixedPoint {S : Type u}
    (cond : Program S Bool) (body : Program S Unit)
    {w : Program S Unit} (hw : whileStep cond body w ≤ w) :
    whileProg cond body ≤ w := by
  rw [whileProg_eq_kleeneLfp_whileStep]
  exact kleeneLfp_le_prefixedPoint loop loop_le (whileStep cond body)
    (ωScottContinuous_whileStep cond body) hw

/-- Membership characterization of `whileProg`: an outcome `r` is produced by `whileProg cond body`
on state `s` if and only if it is produced by some finite `n`-iteration approximation. -/
theorem whileProg_mem_iff_exists_iter {S : Type u}
    (cond : Program S Bool) (body : Program S Unit)
    (s : S) (r : Option (Unit × S)) :
    r ∈ whileProg cond body s ↔ ∃ n : ℕ, r ∈ whileIter cond body n s := by
  rw [whileProg_eq_kleeneLfp_whileStep]
  simp only [kleeneLfp, Pi.ωSup_apply, Part.mem_ωSup]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change Part.some r = ((whileStep cond body)^[n] loop) s at hn
    rw [← whileIter_eq_iterate] at hn
    exact Part.eq_some_iff.mp hn.symm
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change Part.some r = ((whileStep cond body)^[n] loop) s
    rw [← whileIter_eq_iterate]
    exact (Part.eq_some_iff.mpr hn).symm

/-- Divergence characterization of `whileProg`: the loop diverges from `s` if and only if every
finite iteration approximation diverges from `s`. -/
theorem whileProg_eq_none_iff {S : Type u}
    (cond : Program S Bool) (body : Program S Unit) (s : S) :
    whileProg cond body s = Part.none ↔ ∀ n : ℕ, whileIter cond body n s = Part.none := by
  simp only [Part.eq_none_iff, whileProg_mem_iff_exists_iter]
  constructor
  · intro h n r hr
    exact h r ⟨n, hr⟩
  · intro h r ⟨n, hr⟩
    exact h n r hr

/-- Non-termination witness: `while (ret true) {{ ret () }}` diverges (`= loop`), demonstrating
genuine unbounded recursion without fuel (`main.tex:208-210`). -/
theorem whileProg_true_loop {S : Type u} :
    whileProg (S := S) (ret true) (ret ()) = loop := by
  funext s
  change whileProg (ret true) (ret ()) s = Part.none
  rw [whileProg_eq_none_iff]
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [whileIter, whileStep, ifProg, seq, ih]

/-- Immediate exit witness: `while (ret false) {{ body }}` returns unit immediately. -/
theorem whileProg_false_ret {S : Type u} (body : Program S Unit) :
    whileProg (ret false) body = ret () := by
  rw [whileProg_eq_unfold, ifProg_ret_false]

/-- Termination principle for `whileProg` via a strictly decreasing natural-number variant
`measure : S → ℕ`. -/
theorem whileProg_terminating_measure {S : Type u}
    (cond : Program S Bool) (body : Program S Unit)
    (inv : S → Prop) (measure : S → ℕ)
    (hstep : ∀ s, inv s →
      (∃ s', Option.some (false, s') ∈ cond s ∧ inv s') ∨
      (∃ s₁ s₂, Option.some (true, s₁) ∈ cond s ∧
        Option.some ((), s₂) ∈ body s₁ ∧
        inv s₂ ∧ measure s₂ < measure s)) :
    ∀ s, inv s → ∃ s', Option.some ((), s') ∈ whileProg cond body s ∧ inv s' := by
  intro s hs
  suffices ∀ m s, measure s ≤ m → inv s →
      ∃ s', Option.some ((), s') ∈ whileProg cond body s ∧ inv s' from
    this (measure s) s le_rfl hs
  intro m
  induction m with
  | zero =>
    intro s hm hs
    rcases hstep s hs with ⟨s', hcf, hs'⟩ | ⟨s₁, s₂, _, _, _, hlt⟩
    · refine ⟨s', ?_, hs'⟩
      rw [whileProg_eq_unfold, ifProg, mem_bind_iff]
      exact Or.inr ⟨false, s', hcf, Part.mem_some _⟩
    · omega
  | succ m ih =>
    intro s hm hs
    rcases hstep s hs with ⟨s', hcf, hs'⟩ | ⟨s₁, s₂, hct, hb, hs₂, hlt⟩
    · refine ⟨s', ?_, hs'⟩
      rw [whileProg_eq_unfold, ifProg, mem_bind_iff]
      exact Or.inr ⟨false, s', hcf, Part.mem_some _⟩
    · obtain ⟨s', htail, hs'⟩ := ih s₂ (by omega) hs₂
      refine ⟨s', ?_, hs'⟩
      rw [whileProg_eq_unfold, ifProg, mem_bind_iff]
      refine Or.inr ⟨true, s₁, hct, ?_⟩
      simp only [ite_true, seq, mem_bind_iff]
      exact Or.inr ⟨(), s₂, hb, htail⟩

end Papers.arxiv_2509_13019
