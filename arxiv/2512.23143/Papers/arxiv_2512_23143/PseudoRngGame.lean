module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Evans Hedges, "$x$ Plays Pokemon, for
   Almost-Every $x$", arXiv:2512.23143 (v1), https://arxiv.org/abs/2512.23143. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_23143/README.md.
-/

public import Papers.arxiv_2512_23143.SynchronizingGame

/-!
# Deterministic Games with Finite-State Pseudorandom Number Generators

This module formalizes the finite-state pseudorandom number generator (pRNG) reduction described
in Sections 1 and 2 of C. Evans Hedges, *$x$ Plays Pokémon, for Almost-Every $x$*
(`arXiv:2512.23143v1`):

1. **Product automaton with embedded pRNG state**: `withPrng` embeds a deterministic pRNG
   `(S, next, out)` into the state space of a game `M : DFA (α × ρ) V`, producing a deterministic
   automaton on `V × S`.
2. **Quotient collapse and quadratic synchronizing bound**: collapsing the winning slice
   `{vWin} × S` to a single sink state reduces a finite-state pRNG win-reducible game
   (`IsPrngWinReducible`) to Theorem `exists_synchronizing_word_le_pred_sq`, giving a button word
   of length at most `(|V| * |S|)^2` that drives every joint state `(v, s)` to first coordinate
   `vWin` (`exists_prng_synchronizing_word_le_sq`).
3. **Disjunctive and almost-every winning with pRNG**: every base-`b` disjunctive (and hence
   every absolutely disjunctive, and Lebesgue almost every) real number wins every finite
   win-reducible pRNG game from every initial game state and seed (`disjunctiveInBase_wins_prng`,
   `disjunctive_wins_prng`, `ae_wins_prng_game`).
4. **Non-vacuity witness**: a concrete 3-state, 2-button game driven by a cyclic 2-state
   linear-congruential-style pRNG, verifying joint intended-domain satisfiability.

## Main declarations

* `Papers.arxiv_2512_23143.withPrng`,
  `Papers.arxiv_2512_23143.withPrng_step`,
  `Papers.arxiv_2512_23143.withPrng_evalFrom_indep`,
  `Papers.arxiv_2512_23143.withPrng_evalFrom_fst_of_isSink`.
* `Papers.arxiv_2512_23143.IsPrngWinReducible`,
  `Papers.arxiv_2512_23143.exists_prng_synchronizing_word_le_sq`,
  `Papers.arxiv_2512_23143.disjunctiveInBase_wins_prng`,
  `Papers.arxiv_2512_23143.disjunctive_wins_prng`,
  `Papers.arxiv_2512_23143.ae_wins_prng_game`.

## Source correspondence

* `plays_pokemon.tex` (`arXiv:2512.23143v1`):
  * Section 1 (line 82) and Section 2 (lines 88–90) — `withPrng`, `IsPrngWinReducible`,
    `exists_prng_synchronizing_word_le_sq`, `disjunctiveInBase_wins_prng`,
    `disjunctive_wins_prng`, `ae_wins_prng_game`.
-/

@[expose] public section

namespace Papers.arxiv_2512_23143

open PaperLib

/-! ### Product automaton and quotient reduction for finite-state pRNG games -/

section PseudoRngGames

variable {α ρ V S : Type*}

/-- Embed a deterministic pseudorandom number generator `(S, next, out)` into the state space of a
game `M : DFA (α × ρ) V`, producing a deterministic automaton on the product state space `V × S`.
-/
def withPrng (M : DFA (α × ρ) V) (next : S → S) (out : S → ρ) (s₀ : S) : DFA α (V × S) where
  step vs a := (M.step vs.1 (a, out vs.2), next vs.2)
  start := (M.start, s₀)
  accept := M.accept ×ˢ Set.univ

/-- Definitional transition formula for `withPrng`. -/
@[simp]
theorem withPrng_step (M : DFA (α × ρ) V) (next : S → S) (out : S → ρ) (s₀ : S)
    (v : V) (s : S) (a : α) :
    (withPrng M next out s₀).step (v, s) a = (M.step v (a, out s), next s) :=
  rfl

/-- The `evalFrom` trajectory of `withPrng` is independent of the default initial seed `s₀`. -/
theorem withPrng_evalFrom_indep (M : DFA (α × ρ) V) (next : S → S) (out : S → ρ)
    (s₀ s₁ : S) (vs : V × S) (w : List α) :
    (withPrng M next out s₀).evalFrom vs w = (withPrng M next out s₁).evalFrom vs w := by
  induction w generalizing vs with
  | nil => rfl
  | cons a w ih =>
    simp only [DFA.evalFrom_cons]
    exact ih (M.step vs.1 (a, out vs.2), next vs.2)

/-- Once the game coordinate of a pRNG-augmented game reaches a sink state `vWin`, it remains at
`vWin` under any further sequence of inputs. -/
theorem withPrng_evalFrom_fst_of_isSink (M : DFA (α × ρ) V) (next : S → S) (out : S → ρ)
    (s₀ : S) {vWin : V} (hsink : IsSink M vWin) (s : S) (w : List α) :
    ((withPrng M next out s₀).evalFrom (vWin, s) w).1 = vWin := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [DFA.evalFrom_cons, withPrng_step, hsink.step_eq (a, out s)]
    exact ih (next s)

/-- A game `M` paired with a deterministic pRNG `(next, out)` is *win-reducible* to `vWin` if `vWin`
is a sink of `M` and from every joint state `(v, s)` there is a button sequence reaching first
coordinate `vWin`. -/
def IsPrngWinReducible (M : DFA (α × ρ) V) (next : S → S) (out : S → ρ) (vWin : V) : Prop :=
  IsSink M vWin ∧
    ∀ (v : V) (s : S), ∃ w : List α, ((withPrng M next out s).evalFrom (v, s) w).1 = vWin

/-- Definitional expansion of `IsPrngWinReducible`. -/
theorem isPrngWinReducible_def (M : DFA (α × ρ) V) (next : S → S) (out : S → ρ) (vWin : V) :
    IsPrngWinReducible M next out vWin =
      (IsSink M vWin ∧
        ∀ (v : V) (s : S), ∃ w : List α, ((withPrng M next out s).evalFrom (v, s) w).1 = vWin) :=
  rfl

/-- Characterization of `IsPrngWinReducible`. -/
@[grind =]
theorem isPrngWinReducible_iff {M : DFA (α × ρ) V} {next : S → S} {out : S → ρ} {vWin : V} :
    IsPrngWinReducible M next out vWin ↔
      IsSink M vWin ∧
        ∀ (v : V) (s : S), ∃ w : List α, ((withPrng M next out s).evalFrom (v, s) w).1 = vWin :=
  Iff.rfl

private def prngCollapseDFA [DecidableEq V] (M : DFA (α × ρ) V) (next : S → S) (out : S → ρ)
    (vWin : V) : DFA α (Option ({v : V // v ≠ vWin} × S)) where
  step q a :=
    match q with
    | none => none
    | some (v, s) =>
      let v' := M.step v.1 (a, out s)
      if hv' : v' = vWin then none else some (⟨v', hv'⟩, next s)
  start := none
  accept := {none}

private lemma prngCollapseDFA_evalFrom_eq_none_iff [DecidableEq V] (M : DFA (α × ρ) V)
    (next : S → S) (out : S → ρ) {vWin : V} (hsink : IsSink M vWin) (s₀ : S) :
    ∀ (w : List α) (v : V) (s : S),
      (prngCollapseDFA M next out vWin).evalFrom
          (if hv : v = vWin then none else some (⟨v, hv⟩, s)) w = none ↔
        ((withPrng M next out s₀).evalFrom (v, s) w).1 = vWin := by
  intro w
  induction w with
  | nil =>
    intro v s
    by_cases hv : v = vWin <;> simp [hv]
  | cons a w ih =>
    intro v s
    by_cases hv : v = vWin
    · subst hv
      have hnone : IsSink (prngCollapseDFA M next out v) none := fun _ ↦ rfl
      simp only [↓reduceDIte, hnone.evalFrom_eq, DFA.evalFrom_cons, withPrng_step,
        hsink.step_eq (a, out s), withPrng_evalFrom_fst_of_isSink M next out s₀ hsink]
    · simp only [hv, ↓reduceDIte, DFA.evalFrom_cons, withPrng_step]
      exact ih (M.step v (a, out s)) (next s)

/-- Collapsing all winning pRNG states `{vWin} × S` to a single sink state yields a quadratic-length
button word synchronizing every joint state `(v, s)` to the winning game state `vWin`. -/
theorem exists_prng_synchronizing_word_le_sq [Fintype V] [Fintype S] (M : DFA (α × ρ) V)
    (next : S → S) (out : S → ρ) {vWin : V} (hwin : IsPrngWinReducible M next out vWin) (s₀ : S) :
    ∃ w : List α,
      (∀ (v : V) (s : S), ((withPrng M next out s₀).evalFrom (v, s) w).1 = vWin) ∧
      w.length ≤ (Fintype.card V * Fintype.card S) ^ 2 := by
  classical
  let Q := prngCollapseDFA M next out vWin
  have hQ_win : IsWinReducible Q none := by
    refine ⟨fun _ ↦ rfl, fun q ↦ ?_⟩
    cases q with
    | none => exact ⟨[], rfl⟩
    | some p =>
      obtain ⟨w, hw⟩ := hwin.2 p.1.1 p.2
      rw [withPrng_evalFrom_indep M next out p.2 s₀] at hw
      refine ⟨w, ?_⟩
      have hiff := prngCollapseDFA_evalFrom_eq_none_iff M next out hwin.1 s₀ w p.1.1 p.2
      simp only [p.1.2, ↓reduceDIte] at hiff
      exact hiff.mpr hw
  obtain ⟨w, hw_sync, hw_len⟩ := exists_synchronizing_word_le_pred_sq Q hQ_win
  refine ⟨w, fun v s ↦ ?_, ?_⟩
  · exact (prngCollapseDFA_evalFrom_eq_none_iff M next out hwin.1 s₀ w v s).mp
      (isSynchronizingTo_iff.mp hw_sync _)
  · have hsubcard : Fintype.card {v : V // v ≠ vWin} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hQcard : Fintype.card (Option ({v : V // v ≠ vWin} × S)) - 1 =
        (Fintype.card V - 1) * Fintype.card S := by
      simp [Fintype.card_option, Fintype.card_prod, hsubcard]
    rw [hQcard] at hw_len
    refine hw_len.trans (Nat.pow_le_pow_left ?_ 2)
    exact Nat.mul_le_mul_right (Fintype.card S) (Nat.sub_le (Fintype.card V) 1)

/-- Every base-`b` disjunctive real number wins every finite win-reducible game equipped with a
finite-state deterministic pRNG from every initial game state and seed. -/
theorem disjunctiveInBase_wins_prng {b : ℕ} [NeZero b] [Finite V] [Finite S]
    (M : DFA (Fin b × ρ) V) (next : S → S) (out : S → ρ) {vWin : V}
    (hwin : IsPrngWinReducible M next out vWin) {x : ℝ} (hx : Real.IsDisjunctiveInBase b x)
    (v₀ : V) (s₀ : S) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ((withPrng M next out s₀).evalFrom (v₀, s₀)
        (List.infPrefix (Real.digits (Int.fract x) b) m)).1 = vWin := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨W, hW, _⟩ := exists_prng_synchronizing_word_le_sq M next out hwin s₀
  obtain ⟨i, hi⟩ :=
    List.isFactorOfInf_iff.mp ((Real.isDisjunctiveInBase_iff_isFactorOfInf.mp hx).2 W)
  refine ⟨i + W.length, fun m hm ↦ ?_⟩
  have hsplit : m = (i + W.length) + (m - (i + W.length)) := (Nat.add_sub_of_le hm).symm
  rw [hsplit, List.infPrefix_add, DFA.evalFrom_of_append, List.infPrefix_add, hi,
    DFA.evalFrom_of_append]
  set st :=
    (withPrng M next out s₀).evalFrom (v₀, s₀) (List.infPrefix (Real.digits (Int.fract x) b) i)
  set st' := (withPrng M next out s₀).evalFrom st W
  have hfst : st'.1 = vWin := hW st.1 st.2
  have hpair : st' = (vWin, st'.2) := Prod.ext hfst rfl
  rw [hpair]
  exact withPrng_evalFrom_fst_of_isSink M next out s₀ hwin.1 st'.2 _

/-- Every absolutely disjunctive real number wins every finite win-reducible game equipped with a
finite-state deterministic pRNG from every initial game state and seed. -/
theorem disjunctive_wins_prng {b : ℕ} [NeZero b] (hb : 2 ≤ b) [Finite V] [Finite S]
    (M : DFA (Fin b × ρ) V) (next : S → S) (out : S → ρ) {vWin : V}
    (hwin : IsPrngWinReducible M next out vWin) {x : ℝ} (hx : Real.IsDisjunctive x)
    (v₀ : V) (s₀ : S) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ((withPrng M next out s₀).evalFrom (v₀, s₀)
        (List.infPrefix (Real.digits (Int.fract x) b) m)).1 = vWin :=
  disjunctiveInBase_wins_prng M next out hwin (hx.isDisjunctiveInBase hb) v₀ s₀

/-- For any fixed finite win-reducible game with a finite-state deterministic pRNG (`b ≥ 2`),
Lebesgue almost every real number wins the game from every initial state and seed. -/
theorem ae_wins_prng_game {b : ℕ} [NeZero b] (hb : 2 ≤ b) [Finite V] [Finite S]
    (M : DFA (Fin b × ρ) V) (next : S → S) (out : S → ρ) {vWin : V}
    (hwin : IsPrngWinReducible M next out vWin) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume,
      ∀ (v₀ : V) (s₀ : S),
        ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
          ((withPrng M next out s₀).evalFrom (v₀, s₀)
            (List.infPrefix (Real.digits (Int.fract x) b) m)).1 = vWin :=
  (Real.ae_isDisjunctiveInBase hb).mono fun _ hx v₀ s₀ ↦
    disjunctiveInBase_wins_prng M next out hwin hx v₀ s₀

end PseudoRngGames

/-! ### Intended-domain non-vacuity witness for finite-state pRNG games -/

section PseudoRngWitnesses

/-- A concrete 3-state, 2-button game with a Boolean RNG input: state `0` advances to `1` on
`(1, true)`, state `1` wins to `2` on `(0, false)`, and state `2` is the winning sink. -/
def examplePrngBaseGame : DFA (Fin 2 × Bool) (Fin 3) where
  step v ar :=
    match v.1, ar.1.1, ar.2 with
    | 0, 1, true => 1
    | 1, 0, false => 2
    | 2, _, _ => 2
    | _, _, _ => 0
  start := 0
  accept := {2}

/-- A 2-state cyclic pRNG (`s ↦ !s`) emitting its current state. -/
def togglePrngNext : Bool → Bool := Bool.not

/-- `examplePrngBaseGame` paired with the cyclic pRNG `togglePrngNext` is win-reducible to `2`. -/
theorem examplePrngBaseGame_isPrngWinReducible :
    IsPrngWinReducible examplePrngBaseGame togglePrngNext id 2 := by
  refine ⟨fun ar ↦ ?_, fun v s ↦ ?_⟩
  · rcases ar with ⟨a, r⟩
    fin_cases a <;> cases r <;> rfl
  · fin_cases v <;> cases s
    · exact ⟨[0, 1, 0], rfl⟩
    · exact ⟨[1, 0], rfl⟩
    · exact ⟨[0], rfl⟩
    · exact ⟨[0, 0, 1, 0], rfl⟩
    · exact ⟨[], rfl⟩
    · exact ⟨[], rfl⟩

/-- Joint intended-domain non-vacuity witness: there exists a disjunctive real number that wins
`examplePrngBaseGame` under the cyclic pRNG `togglePrngNext` from every initial state and seed. -/
theorem exists_disjunctive_wins_examplePrngBaseGame :
    ∃ x : ℝ, Real.IsDisjunctive x ∧
      ∀ (v₀ : Fin 3) (s₀ : Bool),
        ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
          ((withPrng examplePrngBaseGame togglePrngNext id s₀).evalFrom (v₀, s₀)
            (List.infPrefix (Real.digits (Int.fract x) 2) m)).1 = 2 := by
  obtain ⟨x, hx⟩ := Real.exists_isDisjunctive
  exact ⟨x, hx, disjunctive_wins_prng le_rfl examplePrngBaseGame togglePrngNext id
    examplePrngBaseGame_isPrngWinReducible hx⟩

end PseudoRngWitnesses

end Papers.arxiv_2512_23143
