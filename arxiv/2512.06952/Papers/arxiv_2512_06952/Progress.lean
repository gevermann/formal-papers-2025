module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, Corey Thuro,
   "Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities",
   arXiv:2512.06952 (v1), https://arxiv.org/abs/2512.06952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06952.Syntax

/-!
# Progress, Normalization, Canonical Forms, and the Feasibility Modality

Formalization of the progress and normalization theorem (`thm:progress`), canonical forms for
closed terms, and the graded feasibility modality laws (`sec:box`) for the recursion-free
simply-typed calculus of Mannucci and Thuro, *Resource-Bounded Type Theory: Compositional Cost
Analysis via Graded Modalities* (`arXiv:2512.06952v1`).

## Main declarations

- `Papers.arxiv_2512_06952.liftEnv`, `Papers.arxiv_2512_06952.consEnv`,
  `Papers.arxiv_2512_06952.substEnv`: simultaneous de Bruijn substitution environment
  operations with `@[simp]` equations on all twelve `Term` constructors, `substEnv_id`, and
  `subst0_substEnv_liftEnv`.
- `Papers.arxiv_2512_06952.RedVal`, `Papers.arxiv_2512_06952.redVal_isValue`,
  `Papers.arxiv_2512_06952.Red`, `Papers.arxiv_2512_06952.SubstRed`,
  `Papers.arxiv_2512_06952.fundamental_reducible`: Tait logical relation for big-step
  normalization of well-typed terms in the recursion-free calculus.
- `Papers.arxiv_2512_06952.eval_of_hasType`,
  `Papers.arxiv_2512_06952.eval_of_hasTypeWithin`,
  `Papers.arxiv_2512_06952.progress`, `Papers.arxiv_2512_06952.progress_within`, and
  `canonical_forms_{bool,nat,prod,arr,box}`: normalization, progress, and syntactic canonical
  value shapes for closed well-typed terms.
- `Papers.arxiv_2512_06952.box_counit`, `Papers.arxiv_2512_06952.eval_box_counit`,
  `Papers.arxiv_2512_06952.box_monotone`, `Papers.arxiv_2512_06952.box_promote`, and
  `Papers.arxiv_2512_06952.no_unconditional_box_promotion`: typing and operational laws for the
  graded feasibility modality `□_s A` together with a counterexample showing promotion requires
  `b ≤ s`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2512.06952v1`):
- Section 3.4: proved unconditionally via Tait reducibility (`RedVal`,
  `Red`, `fundamental_reducible`, `progress`, `progress_within`, and `canonical_forms_*`).
- Section 3.5: `box_counit`, `eval_box_counit`, `box_monotone`,
  `box_promote`, internal arrow forms `box_counit_arr` / `box_monotone_arr`, and
  `no_unconditional_box_promotion`.

## Formalization Notes

None for the progress theorem or the feasibility modality laws. (See
`Papers/arxiv_2512_06952/README.md` (`## Formalization Notes`) for counterexamples to the
unguarded substitution and preservation statements in Section 3.4.)
-/

@[expose] public section

namespace Papers.arxiv_2512_06952

universe u

section SimultaneousSubstitution

/-- Lift a simultaneous de Bruijn substitution `σ : ℕ → Term L` under one lambda binder. -/
def liftEnv {L : Type u} (σ : ℕ → Term L) : ℕ → Term L
  | 0 => .var 0
  | n + 1 => shift 1 0 (σ n)

/-- Value of `liftEnv σ` at index `0`. -/
@[simp]
theorem liftEnv_zero {L : Type u} (σ : ℕ → Term L) : liftEnv σ 0 = .var 0 :=
  rfl

/-- Value of `liftEnv σ` at successor index `n + 1`. -/
@[simp]
theorem liftEnv_succ {L : Type u} (σ : ℕ → Term L) (n : ℕ) :
    liftEnv σ (n + 1) = shift 1 0 (σ n) :=
  rfl

/-- Prepend a term `u` at index `0` to a simultaneous de Bruijn substitution `σ`. -/
def consEnv {L : Type u} (u : Term L) (σ : ℕ → Term L) : ℕ → Term L
  | 0 => u
  | n + 1 => σ n

/-- Value of `consEnv u σ` at index `0`. -/
@[simp]
theorem consEnv_zero {L : Type u} (u : Term L) (σ : ℕ → Term L) :
    consEnv u σ 0 = u :=
  rfl

/-- Value of `consEnv u σ` at successor index `n + 1`. -/
@[simp]
theorem consEnv_succ {L : Type u} (u : Term L) (σ : ℕ → Term L) (n : ℕ) :
    consEnv u σ (n + 1) = σ n :=
  rfl

/-- Simultaneous capture-avoiding de Bruijn substitution applying `σ : ℕ → Term L` to all free
variables of a term. -/
def substEnv {L : Type u} (σ : ℕ → Term L) : Term L → Term L
  | .var idx => σ idx
  | .tt => .tt
  | .ff => .ff
  | .natLit n => .natLit n
  | .lam dom body => .lam dom (substEnv (liftEnv σ) body)
  | .app fn arg => .app (substEnv σ fn) (substEnv σ arg)
  | .pair t₁ t₂ => .pair (substEnv σ t₁) (substEnv σ t₂)
  | .fst t => .fst (substEnv σ t)
  | .snd t => .snd (substEnv σ t)
  | .ite cnd thn els => .ite (substEnv σ cnd) (substEnv σ thn) (substEnv σ els)
  | .box grade body => .box grade (substEnv σ body)
  | .unbox body => .unbox (substEnv σ body)

/-- Simultaneous substitution on a variable index `idx`. -/
@[simp]
theorem substEnv_var {L : Type u} (σ : ℕ → Term L) (idx : ℕ) :
    substEnv σ (.var idx) = σ idx :=
  rfl

/-- Simultaneous substitution on `.tt`. -/
@[simp]
theorem substEnv_tt {L : Type u} (σ : ℕ → Term L) :
    substEnv σ .tt = .tt :=
  rfl

/-- Simultaneous substitution on `.ff`. -/
@[simp]
theorem substEnv_ff {L : Type u} (σ : ℕ → Term L) :
    substEnv σ .ff = .ff :=
  rfl

/-- Simultaneous substitution on a natural-number literal. -/
@[simp]
theorem substEnv_natLit {L : Type u} (σ : ℕ → Term L) (n : ℕ) :
    substEnv σ (.natLit n) = .natLit n :=
  rfl

/-- Simultaneous substitution under a lambda lifts the environment by one binder. -/
@[simp]
theorem substEnv_lam {L : Type u} (σ : ℕ → Term L) (dom : Ty L) (body : Term L) :
    substEnv σ (.lam dom body) = .lam dom (substEnv (liftEnv σ) body) :=
  rfl

/-- Simultaneous substitution distributes over function application. -/
@[simp]
theorem substEnv_app {L : Type u} (σ : ℕ → Term L) (fn arg : Term L) :
    substEnv σ (.app fn arg) = .app (substEnv σ fn) (substEnv σ arg) :=
  rfl

/-- Simultaneous substitution distributes over pairs. -/
@[simp]
theorem substEnv_pair {L : Type u} (σ : ℕ → Term L) (t₁ t₂ : Term L) :
    substEnv σ (.pair t₁ t₂) = .pair (substEnv σ t₁) (substEnv σ t₂) :=
  rfl

/-- Simultaneous substitution distributes over first projection. -/
@[simp]
theorem substEnv_fst {L : Type u} (σ : ℕ → Term L) (t : Term L) :
    substEnv σ (.fst t) = .fst (substEnv σ t) :=
  rfl

/-- Simultaneous substitution distributes over second projection. -/
@[simp]
theorem substEnv_snd {L : Type u} (σ : ℕ → Term L) (t : Term L) :
    substEnv σ (.snd t) = .snd (substEnv σ t) :=
  rfl

/-- Simultaneous substitution distributes over conditionals. -/
@[simp]
theorem substEnv_ite {L : Type u} (σ : ℕ → Term L) (cnd thn els : Term L) :
    substEnv σ (.ite cnd thn els) =
      .ite (substEnv σ cnd) (substEnv σ thn) (substEnv σ els) :=
  rfl

/-- Simultaneous substitution distributes over graded boxes. -/
@[simp]
theorem substEnv_box {L : Type u} (σ : ℕ → Term L) (grade : L) (body : Term L) :
    substEnv σ (.box grade body) = .box grade (substEnv σ body) :=
  rfl

/-- Simultaneous substitution distributes over unboxing. -/
@[simp]
theorem substEnv_unbox {L : Type u} (σ : ℕ → Term L) (body : Term L) :
    substEnv σ (.unbox body) = .unbox (substEnv σ body) :=
  rfl

/-- Pointwise equal substitution environments act identically under `substEnv`. -/
theorem substEnv_ext {L : Type u} {σ₁ σ₂ : ℕ → Term L} (h : ∀ i, σ₁ i = σ₂ i)
    (t : Term L) : substEnv σ₁ t = substEnv σ₂ t := by
  induction t generalizing σ₁ σ₂ with
  | var idx => exact h idx
  | tt | ff | natLit => rfl
  | lam dom body ih =>
      simp only [substEnv_lam]
      congr 1
      apply ih
      rintro (_ | n)
      · rfl
      · simp only [liftEnv_succ, h n]
  | app _ _ ihf iha => simp only [substEnv_app, ihf h, iha h]
  | pair _ _ ih₁ ih₂ => simp only [substEnv_pair, ih₁ h, ih₂ h]
  | fst _ ih => simp only [substEnv_fst, ih h]
  | snd _ ih => simp only [substEnv_snd, ih h]
  | ite _ _ _ ihc iht ihe => simp only [substEnv_ite, ihc h, iht h, ihe h]
  | box _ _ ih => simp only [substEnv_box, ih h]
  | unbox _ ih => simp only [substEnv_unbox, ih h]

/-- Lifting the identity variable substitution `.var` leaves every index unchanged. -/
theorem liftEnv_var_id {L : Type u} (i : ℕ) :
    liftEnv (Term.var : ℕ → Term L) i = .var i := by
  cases i <;> simp

/-- Simultaneous substitution by the variable identity `.var` leaves every term unchanged. -/
@[simp]
theorem substEnv_id {L : Type u} (t : Term L) : substEnv .var t = t := by
  induction t with
  | var _ | tt | ff | natLit => rfl
  | lam dom body ih =>
      simp only [substEnv_lam]
      congr 1
      rw [substEnv_ext (fun i => liftEnv_var_id i) body]
      exact ih
  | app _ _ ihf iha => simp only [substEnv_app, ihf, iha]
  | pair _ _ ih₁ ih₂ => simp only [substEnv_pair, ih₁, ih₂]
  | fst _ ih => simp only [substEnv_fst, ih]
  | snd _ ih => simp only [substEnv_snd, ih]
  | ite _ _ _ ihc iht ihe => simp only [substEnv_ite, ihc, iht, ihe]
  | box _ _ ih => simp only [substEnv_box, ih]
  | unbox _ ih => simp only [substEnv_unbox, ih]

private def liftN {L : Type u} (k : ℕ) (σ : ℕ → Term L) : ℕ → Term L :=
  fun i => if i < k then .var i else shift k 0 (σ (i - k))

private theorem liftN_zero {L : Type u} (σ : ℕ → Term L) (i : ℕ) :
    liftN 0 σ i = σ i := by
  simp only [liftN, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shift_zero]

private theorem liftN_one {L : Type u} (σ : ℕ → Term L) (i : ℕ) :
    liftN 1 σ i = liftEnv σ i := by
  cases i with
  | zero => simp [liftN]
  | succ j => simp [liftN]

private theorem liftEnv_liftN {L : Type u} (k : ℕ) (σ : ℕ → Term L) (i : ℕ) :
    liftEnv (liftN k σ) i = liftN (k + 1) σ i := by
  cases i with
  | zero => simp [liftN]
  | succ j =>
      simp only [liftEnv_succ, liftN]
      split_ifs with h1 h2 h2
      · simp [shift_var]
      · omega
      · omega
      · rw [shift_add]
        have hj : j + 1 - (k + 1) = j - k := by omega
        rw [hj]

private theorem subst_substEnv_liftN {L : Type u} (k : ℕ) (u : Term L) (σ : ℕ → Term L)
    (body : Term L) :
    subst k u (substEnv (liftN (k + 1) σ) body) = substEnv (liftN k (consEnv u σ)) body := by
  induction body generalizing k with
  | var idx =>
      simp only [substEnv_var, liftN]
      by_cases hlt : idx < k
      · have hlt1 : idx < k + 1 := by omega
        simp [hlt, hlt1]
      · by_cases heq : idx = k
        · subst heq
          have hlt1 : idx < idx + 1 := Nat.lt_succ_self idx
          simp [hlt1]
        · have hgt : k < idx := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
          have hlt1 : ¬ idx < k + 1 := by omega
          simp only [hlt1, hlt, ↓reduceIte]
          have hcancel := subst_shift_cancel_of_le k k 0 u (σ (idx - (k + 1)))
            (Nat.zero_le k) (by omega)
          have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
          rw [hcancel, hsub, consEnv_succ]
  | tt | ff | natLit => rfl
  | lam dom inner ih =>
      simp only [substEnv_lam, subst_lam]
      congr 1
      rw [substEnv_ext (liftEnv_liftN (k + 1) σ) inner, ih (k + 1)]
      exact substEnv_ext (fun i => (liftEnv_liftN k (consEnv u σ) i).symm) inner
  | app fn arg ihf iha => simp only [substEnv_app, subst_app, ihf k, iha k]
  | pair t₁ t₂ ih₁ ih₂ => simp only [substEnv_pair, subst_pair, ih₁ k, ih₂ k]
  | fst t ih => simp only [substEnv_fst, subst_fst, ih k]
  | snd t ih => simp only [substEnv_snd, subst_snd, ih k]
  | ite cnd thn els ihc iht ihe =>
      simp only [substEnv_ite, subst_ite, ihc k, iht k, ihe k]
  | box grade inner ih => simp only [substEnv_box, subst_box, ih k]
  | unbox inner ih => simp only [substEnv_unbox, subst_unbox, ih k]

/-- Top-level single-variable substitution after applying a lifted simultaneous substitution
equals simultaneous substitution with the extended environment `consEnv u σ`. -/
theorem subst0_substEnv_liftEnv {L : Type u} (u : Term L) (σ : ℕ → Term L) (body : Term L) :
    subst0 u (substEnv (liftEnv σ) body) = substEnv (consEnv u σ) body := by
  rw [subst0_def]
  rw [substEnv_ext (fun i => (liftN_one σ i).symm) body]
  rw [subst_substEnv_liftN 0 u σ body]
  exact substEnv_ext (liftN_zero (consEnv u σ)) body

end SimultaneousSubstitution

section TaitReducibility

/-- Tait reducibility predicate on values, defined by structural recursion on `Ty L`. Arrow
reducibility captures normalization of beta-redexes under reducible arguments, and graded box
reducibility tracks inner grades `s' ≤ s` to respect the `(Monotone)` typing rule. -/
def RedVal {L : Type u} [ResourceLattice L] (δ : CostParams L) : Ty L → Term L → Prop
  | .bool => fun v => v = .tt ∨ v = .ff
  | .nat => fun v => ∃ n, v = .natLit n
  | .prod A B => fun v => ∃ v₁ v₂, v = .pair v₁ v₂ ∧ RedVal δ A v₁ ∧ RedVal δ B v₂
  | .box s A => fun v => ∃ s' v', s' ≤ s ∧ v = .box s' v' ∧ RedVal δ A v'
  | .arr A B => fun v =>
      ∃ dom body, v = .lam dom body ∧
        ∀ u, RedVal δ A u → ∃ w k, Eval δ (subst0 u body) w k ∧ RedVal δ B w

/-- Characterization of `RedVal` at `.bool`. -/
@[simp]
theorem redVal_bool {L : Type u} [ResourceLattice L] (δ : CostParams L) (v : Term L) :
    RedVal δ .bool v ↔ v = .tt ∨ v = .ff :=
  Iff.rfl

/-- Characterization of `RedVal` at `.nat`. -/
@[simp]
theorem redVal_nat {L : Type u} [ResourceLattice L] (δ : CostParams L) (v : Term L) :
    RedVal δ .nat v ↔ ∃ n, v = .natLit n :=
  Iff.rfl

/-- Characterization of `RedVal` at `.prod A B`. -/
@[simp]
theorem redVal_prod {L : Type u} [ResourceLattice L] (δ : CostParams L) (A B : Ty L)
    (v : Term L) :
    RedVal δ (.prod A B) v ↔ ∃ v₁ v₂, v = .pair v₁ v₂ ∧ RedVal δ A v₁ ∧ RedVal δ B v₂ :=
  Iff.rfl

/-- Characterization of `RedVal` at `.box s A`. -/
@[simp]
theorem redVal_box {L : Type u} [ResourceLattice L] (δ : CostParams L) (s : L) (A : Ty L)
    (v : Term L) :
    RedVal δ (.box s A) v ↔ ∃ s' v', s' ≤ s ∧ v = .box s' v' ∧ RedVal δ A v' :=
  Iff.rfl

/-- Characterization of `RedVal` at `.arr A B`. -/
@[simp]
theorem redVal_arr {L : Type u} [ResourceLattice L] (δ : CostParams L) (A B : Ty L)
    (v : Term L) :
    RedVal δ (.arr A B) v ↔
      ∃ dom body, v = .lam dom body ∧
        ∀ u, RedVal δ A u → ∃ w k, Eval δ (subst0 u body) w k ∧ RedVal δ B w :=
  Iff.rfl

/-- Every reducible value is a syntactic value. -/
theorem redVal_isValue {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {A : Ty L} {v : Term L} (hv : RedVal δ A v) : IsValue v := by
  induction A generalizing v with
  | bool =>
      rw [redVal_bool] at hv
      rcases hv with rfl | rfl <;> simp
  | nat =>
      rw [redVal_nat] at hv
      obtain ⟨n, rfl⟩ := hv
      simp
  | prod A B ihA ihB =>
      rw [redVal_prod] at hv
      obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := hv
      exact .pair (ihA h₁) (ihB h₂)
  | arr A B _ _ =>
      rw [redVal_arr] at hv
      obtain ⟨dom, body, rfl, _⟩ := hv
      exact .lam dom body
  | box s A ihA =>
      rw [redVal_box] at hv
      obtain ⟨s', v', _, rfl, h⟩ := hv
      exact .box s' (ihA h)

/-- Value reducibility at a graded box type is monotone in the grade. -/
theorem redVal_box_mono {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {s₁ s₂ : L} {A : Ty L} {v : Term L} (hv : RedVal δ (.box s₁ A) v) (hs : s₁ ≤ s₂) :
    RedVal δ (.box s₂ A) v := by
  rw [redVal_box] at hv ⊢
  obtain ⟨s', v', hs', rfl, hv'⟩ := hv
  exact ⟨s', v', hs'.trans hs, rfl, hv'⟩

/-- Tait reducibility for arbitrary closed terms: `t` evaluates under `Eval` to a reducible value
at type `A`. -/
def Red {L : Type u} [ResourceLattice L] (δ : CostParams L) (A : Ty L) (t : Term L) : Prop :=
  ∃ v k, Eval δ t v k ∧ RedVal δ A v

/-- Unfolding lemma for `Red`. -/
theorem red_def {L : Type u} [ResourceLattice L] {δ : CostParams L} {A : Ty L} {t : Term L} :
    Red δ A t = (∃ v k, Eval δ t v k ∧ RedVal δ A v) :=
  rfl

/-- Characterization of `Red`. -/
@[simp]
theorem red_iff {L : Type u} [ResourceLattice L] {δ : CostParams L} {A : Ty L} {t : Term L} :
    Red δ A t ↔ ∃ v k, Eval δ t v k ∧ RedVal δ A v :=
  Iff.rfl

/-- Any reducible value is reducible as a term (evaluating to itself at cost `⊥`). -/
theorem red_of_redVal {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {A : Ty L} {v : Term L} (hv : RedVal δ A v) : Red δ A v :=
  ⟨v, ⊥, .val (redVal_isValue hv), hv⟩

/-- Term reducibility at a graded box type is monotone in the grade. -/
theorem red_box_mono {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {s₁ s₂ : L} {A : Ty L} {t : Term L} (ht : Red δ (.box s₁ A) t) (hs : s₁ ≤ s₂) :
    Red δ (.box s₂ A) t := by
  obtain ⟨v, k, he, hv⟩ := ht
  exact ⟨v, k, he, redVal_box_mono hv hs⟩

/-- Reducibility of a simultaneous substitution environment `σ` relative to a typing context
`Γ`. -/
def SubstRed {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (Γ : List (Ty L)) (σ : ℕ → Term L) : Prop :=
  ∀ idx A, Γ[idx]? = some A → RedVal δ A (σ idx)

/-- Unfolding lemma for `SubstRed`. -/
theorem substRed_def {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {σ : ℕ → Term L} :
    SubstRed δ Γ σ = (∀ idx A, Γ[idx]? = some A → RedVal δ A (σ idx)) :=
  rfl

/-- Characterization of `SubstRed`. -/
@[simp]
theorem substRed_iff {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {σ : ℕ → Term L} :
    SubstRed δ Γ σ ↔ ∀ idx A, Γ[idx]? = some A → RedVal δ A (σ idx) :=
  Iff.rfl

/-- Every substitution environment is reducible on the empty context `[]`. -/
theorem substRed_nil {L : Type u} [ResourceLattice L] (δ : CostParams L) (σ : ℕ → Term L) :
    SubstRed δ [] σ := by
  intro idx A hget
  simp at hget

/-- Extending a reducible substitution environment `σ` for `Γ` by a reducible value `u` of type
`A` yields a reducible substitution environment for `A :: Γ`. -/
theorem substRed_cons {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {σ : ℕ → Term L} {A : Ty L} {u : Term L}
    (hσ : SubstRed δ Γ σ) (hu : RedVal δ A u) :
    SubstRed δ (A :: Γ) (consEnv u σ) := by
  intro idx B hget
  cases idx with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact hu
  | succ n =>
      simp only [List.getElem?_cons_succ] at hget
      exact hσ n B hget

/-- Fundamental theorem of Tait reducibility: closing a well-typed term `Γ ⊢_{r; b} t : A`
with any reducible environment `σ` for `Γ` yields a reducible closed term at type `A`. -/
theorem fundamental_reducible {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {t : Term L} {A : Ty L}
    (ht : HasType δ Γ r b t A) {σ : ℕ → Term L} (hσ : SubstRed δ Γ σ) :
    Red δ A (substEnv σ t) := by
  induction ht generalizing σ with
  | @var Γ' r' idx' A' hget =>
      simpa [substEnv_var] using red_of_redVal (hσ idx' A' hget)
  | tt =>
      exact ⟨.tt, ⊥, .val .tt, Or.inl rfl⟩
  | ff =>
      exact ⟨.ff, ⊥, .val .ff, Or.inr rfl⟩
  | natLit n =>
      exact ⟨.natLit n, ⊥, .val (.natLit n), n, rfl⟩
  | @lam Γ' r' b' A' B' body _ ih =>
      refine ⟨.lam A' (substEnv (liftEnv σ) body), ⊥, .val (.lam _ _), ?_⟩
      rw [redVal_arr]
      refine ⟨A', substEnv (liftEnv σ) body, rfl, ?_⟩
      intro u hu
      obtain ⟨w, k, hew, hwk⟩ := ih (substRed_cons hσ hu)
      rw [← subst0_substEnv_liftEnv] at hew
      exact ⟨w, k, hew, hwk⟩
  | @app Γ' r' bf ba f a A' B' _ _ ihf iha =>
      obtain ⟨vf, kf, hef, hvf⟩ := ihf hσ
      rw [redVal_arr] at hvf
      obtain ⟨dom, body, rfl, hfun⟩ := hvf
      obtain ⟨va, ka, hea, hva⟩ := iha hσ
      obtain ⟨w, kb, heb, hvw⟩ := hfun va hva
      exact ⟨w, kf + ka + δ.appCost + kb, .app hef hea heb, hvw⟩
  | pair _ _ ih₁ ih₂ =>
      obtain ⟨v₁, k₁, he₁, hv₁⟩ := ih₁ hσ
      obtain ⟨v₂, k₂, he₂, hv₂⟩ := ih₂ hσ
      exact ⟨.pair v₁ v₂, k₁ + k₂, .pair he₁ he₂, v₁, v₂, rfl, hv₁, hv₂⟩
  | fst _ ih =>
      obtain ⟨v, k, he, hv⟩ := ih hσ
      rw [redVal_prod] at hv
      obtain ⟨v₁, v₂, rfl, hv₁, _⟩ := hv
      exact ⟨v₁, k + δ.projCost, .fst he, hv₁⟩
  | snd _ ih =>
      obtain ⟨v, k, he, hv⟩ := ih hσ
      rw [redVal_prod] at hv
      obtain ⟨v₁, v₂, rfl, _, hv₂⟩ := hv
      exact ⟨v₂, k + δ.projCost, .snd he, hv₂⟩
  | ite _ _ _ ihc iht ihe =>
      obtain ⟨vc, kc, hec, hvc⟩ := ihc hσ
      rw [redVal_bool] at hvc
      rcases hvc with rfl | rfl
      · obtain ⟨vt, kt, het, hvt⟩ := iht hσ
        exact ⟨vt, kc + kt + δ.ifCost, .iteT hec het, hvt⟩
      · obtain ⟨ve, ke, hee, hve⟩ := ihe hσ
        exact ⟨ve, kc + ke + δ.ifCost, .iteF hec hee, hve⟩
  | @box Γ' r' b' s t' A' _ _ ih =>
      obtain ⟨v, k, he, hv⟩ := ih hσ
      exact ⟨.box s v, k, .box he, s, v, le_rfl, rfl, hv⟩
  | unbox _ ih =>
      obtain ⟨v, k, he, hv⟩ := ih hσ
      rw [redVal_box] at hv
      obtain ⟨s', v', _, rfl, hv'⟩ := hv
      exact ⟨v', k + δ.unboxCost, .unbox he, hv'⟩
  | monotone _ hs ih =>
      exact red_box_mono (ih hσ) hs

end TaitReducibility

section ProgressAndCanonicalForms

/-- Strong normalization for closed well-typed terms: every closed term `∅ ⊢_{r; b} t : A`
evaluates to a value with some operational cost `k`. -/
theorem eval_of_hasType {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t : Term L} {A : Ty L}
    (ht : HasType δ [] r b t A) :
    ∃ v k, Eval δ t v k := by
  have hred := fundamental_reducible ht (substRed_nil δ Term.var)
  rw [substEnv_id] at hred
  obtain ⟨v, k, he, _⟩ := hred
  exact ⟨v, k, he⟩

/-- Strong normalization for budget-checked closed terms `HasTypeWithin δ [] r b t A`. -/
theorem eval_of_hasTypeWithin {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t : Term L} {A : Ty L}
    (ht : HasTypeWithin δ [] r b t A) :
    ∃ v k, Eval δ t v k :=
  eval_of_hasType ((hasTypeWithin_iff).mp ht).1

/-- Progress for the recursion-free calculus: every closed well-typed term `∅ ⊢_{r; b} t : A`
is either already a syntactic value or evaluates under `Eval` to a value. -/
theorem progress {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t : Term L} {A : Ty L}
    (ht : HasType δ [] r b t A) :
    IsValue t ∨ ∃ v k, Eval δ t v k :=
  if hv : IsValue t then Or.inl hv else Or.inr (eval_of_hasType ht)

/-- Progress for budget-checked closed terms `HasTypeWithin δ [] r b t A`. -/
theorem progress_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t : Term L} {A : Ty L}
    (ht : HasTypeWithin δ [] r b t A) :
    IsValue t ∨ ∃ v k, Eval δ t v k :=
  progress ((hasTypeWithin_iff).mp ht).1

/-- Canonical forms for Booleans: every closed term typed at `.bool` evaluates to either `.tt`
or `.ff`. -/
theorem canonical_forms_bool {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t : Term L}
    (ht : HasType δ [] r b t .bool) :
    ∃ v k, Eval δ t v k ∧ (v = .tt ∨ v = .ff) := by
  have hred := fundamental_reducible ht (substRed_nil δ Term.var)
  rw [substEnv_id] at hred
  obtain ⟨v, k, he, hv⟩ := hred
  rw [redVal_bool] at hv
  exact ⟨v, k, he, hv⟩

/-- Canonical forms for natural numbers: every closed term typed at `.nat` evaluates to a
natural-number literal `.natLit n`. -/
theorem canonical_forms_nat {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t : Term L}
    (ht : HasType δ [] r b t .nat) :
    ∃ n k, Eval δ t (.natLit n) k := by
  have hred := fundamental_reducible ht (substRed_nil δ Term.var)
  rw [substEnv_id] at hred
  obtain ⟨v, k, he, hv⟩ := hred
  rw [redVal_nat] at hv
  obtain ⟨n, rfl⟩ := hv
  exact ⟨n, k, he⟩

/-- Canonical forms for products: every closed term typed at `.prod A B` evaluates to a pair
of syntactic values `.pair v₁ v₂`. -/
theorem canonical_forms_prod {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t : Term L} {A B : Ty L}
    (ht : HasType δ [] r b t (.prod A B)) :
    ∃ v₁ v₂ k, Eval δ t (.pair v₁ v₂) k ∧ IsValue v₁ ∧ IsValue v₂ := by
  have hred := fundamental_reducible ht (substRed_nil δ Term.var)
  rw [substEnv_id] at hred
  obtain ⟨v, k, he, hv⟩ := hred
  rw [redVal_prod] at hv
  obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ := hv
  exact ⟨v₁, v₂, k, he, redVal_isValue hv₁, redVal_isValue hv₂⟩

/-- Canonical forms for functions: every closed term typed at `.arr A B` evaluates to a lambda
abstraction `.lam dom body`. -/
theorem canonical_forms_arr {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t : Term L} {A B : Ty L}
    (ht : HasType δ [] r b t (.arr A B)) :
    ∃ dom body k, Eval δ t (.lam dom body) k := by
  have hred := fundamental_reducible ht (substRed_nil δ Term.var)
  rw [substEnv_id] at hred
  obtain ⟨v, k, he, hv⟩ := hred
  rw [redVal_arr] at hv
  obtain ⟨dom, body, rfl, _⟩ := hv
  exact ⟨dom, body, k, he⟩

/-- Canonical forms for graded feasibility boxes: every closed term typed at `.box s A`
evaluates to a boxed syntactic value `.box s' v'` with `s' ≤ s`. -/
theorem canonical_forms_box {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b s : L} {t : Term L} {A : Ty L}
    (ht : HasType δ [] r b t (.box s A)) :
    ∃ s' v' k, s' ≤ s ∧ Eval δ t (.box s' v') k ∧ IsValue v' := by
  have hred := fundamental_reducible ht (substRed_nil δ Term.var)
  rw [substEnv_id] at hred
  obtain ⟨v, k, he, hv⟩ := hred
  rw [redVal_box] at hv
  obtain ⟨s', v', hs', rfl, hv'⟩ := hv
  exact ⟨s', v', k, hs', he, redVal_isValue hv'⟩

end ProgressAndCanonicalForms

section FeasibilityModality

/-- Typing counit law for the graded feasibility modality: unboxing a computation of type
`□_s A` yields a computation of type `A` while adding `δ.unboxCost` to its synthesized bound. -/
theorem box_counit {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b s : L} {t : Term L} {A : Ty L}
    (ht : HasType δ Γ r b t (.box s A)) :
    HasType δ Γ r (b + δ.unboxCost) (.unbox t) A :=
  .unbox ht

/-- Operational counit law for the graded feasibility modality: evaluating `unbox t` executes
`t` to a boxed value `box_{s'}(v)` and extracts `v` while charging `δ.unboxCost`. -/
theorem eval_box_counit {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {s' : L} {t v : Term L} {k : L}
    (he : Eval δ t (.box s' v) k) :
    Eval δ (.unbox t) v (k + δ.unboxCost) :=
  .unbox he

/-- Budget-checked typing counit law for the graded feasibility modality when `b + δ.unboxCost`
fits within the resource budget `r`. -/
theorem box_counit_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b s : L} {t : Term L} {A : Ty L}
    (ht : HasTypeWithin δ Γ r b t (.box s A)) (hbd : b + δ.unboxCost ≤ r) :
    HasTypeWithin δ Γ r (b + δ.unboxCost) (.unbox t) A :=
  (hasTypeWithin_iff).mpr ⟨box_counit ((hasTypeWithin_iff).mp ht).1, hbd⟩

/-- Monotonicity law for the graded feasibility modality: any term certified at grade `s₁` is
also certified at any larger grade `s₁ ≤ s₂` with the same synthesized bound. -/
theorem box_monotone {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b s₁ s₂ : L} {t : Term L} {A : Ty L}
    (ht : HasType δ Γ r b t (.box s₁ A)) (hs : s₁ ≤ s₂) :
    HasType δ Γ r b t (.box s₂ A) :=
  .monotone ht hs

/-- Budget-checked monotonicity law for the graded feasibility modality. -/
theorem box_monotone_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b s₁ s₂ : L} {t : Term L} {A : Ty L}
    (ht : HasTypeWithin δ Γ r b t (.box s₁ A)) (hs : s₁ ≤ s₂) :
    HasTypeWithin δ Γ r b t (.box s₂ A) :=
  (hasTypeWithin_iff).mpr
    ⟨box_monotone ((hasTypeWithin_iff).mp ht).1 hs, ((hasTypeWithin_iff).mp ht).2⟩

/-- Cost-aware promotion law for the graded feasibility modality: boxing `t : A` at grade `s`
is valid provided its synthesized bound `b` satisfies `b ≤ s`. -/
theorem box_promote {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b s : L} {t : Term L} {A : Ty L}
    (ht : HasType δ Γ r b t A) (hbs : b ≤ s) :
    HasType δ Γ r b (.box s t) (.box s A) :=
  .box ht hbs

/-- Budget-checked cost-aware promotion law for the graded feasibility modality. -/
theorem box_promote_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b s : L} {t : Term L} {A : Ty L}
    (ht : HasTypeWithin δ Γ r b t A) (hbs : b ≤ s) :
    HasTypeWithin δ Γ r b (.box s t) (.box s A) :=
  (hasTypeWithin_iff).mpr
    ⟨box_promote ((hasTypeWithin_iff).mp ht).1 hbs, ((hasTypeWithin_iff).mp ht).2⟩

/-- Internal arrow form of the feasibility modality counit `□_s A → A` with latent body bound
`δ.unboxCost`. -/
theorem box_counit_arr {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (Γ : List (Ty L)) (r s : L) (A : Ty L) :
    HasType δ Γ r δ.unboxCost (.lam (.box s A) (.unbox (.var 0))) (.arr (.box s A) A) := by
  have hvar : HasType δ (.box s A :: Γ) r ⊥ (.var 0) (.box s A) := .var rfl
  have hunbox : HasType δ (.box s A :: Γ) r (⊥ + δ.unboxCost) (.unbox (.var 0)) A :=
    box_counit hvar
  rw [bot_add'] at hunbox
  exact .lam hunbox

/-- Internal arrow form of the feasibility modality monotonicity law `□_{s₁} A → □_{s₂} A`
for `s₁ ≤ s₂` at latent bound `⊥`. -/
theorem box_monotone_arr {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (Γ : List (Ty L)) (r : L) {s₁ s₂ : L} (A : Ty L) (hs : s₁ ≤ s₂) :
    HasType δ Γ r ⊥ (.lam (.box s₁ A) (.var 0)) (.arr (.box s₁ A) (.box s₂ A)) := by
  have hvar : HasType δ (.box s₁ A :: Γ) r ⊥ (.var 0) (.box s₁ A) := .var rfl
  exact .lam (box_monotone hvar hs)

private theorem timeCostParams_ifCost : timeCostParams.ifCost = 1 := rfl

private theorem multiDimCostParams_ifCost :
    multiDimCostParams.ifCost = (1, 0, 1) := rfl

private theorem multiDimCostParams_unboxCost :
    multiDimCostParams.unboxCost = (1, 0, 0) := rfl

/-- Counterexample confirming the absence of unconditional box promotion `A → □_s A`: over `ℕ`
with `timeCostParams`, `t = if tt then tt else ff` is well-typed within budget `10` at bound `1`,
yet `box_0(t)` cannot be typed at `□_0 Bool` with bound `1` because promotion requires `1 ≤ 0`. -/
theorem no_unconditional_box_promotion :
    let t : Term ℕ := .ite .tt .tt .ff
    HasTypeWithin timeCostParams [] 10 1 t .bool ∧
      ¬ HasType timeCostParams [] 10 1 (.box 0 t) (.box 0 .bool) := by
  intro t
  have ht : HasType timeCostParams [] 10 1 t .bool := by
    simpa [t, timeCostParams_ifCost, nat_bot_eq_zero] using
      (HasType.ite (δ := timeCostParams) (Γ := []) (r := 10) .tt .tt .ff)
  refine ⟨(hasTypeWithin_iff).mpr ⟨ht, by decide⟩, ?_⟩
  intro hbox
  obtain ⟨_, _, _, _, hbs, _⟩ := hasType_box_inv hbox
  omega

/-- Strengthened counterexample to unconditional box promotion over `ℕ` with `timeCostParams`:
for every budget `r ≥ 1` and every candidate bound `b'`, `t = if tt then tt else ff` is
well-typed within budget `r` at bound `1`, whereas `box_0(t)` cannot be typed at `□_0 Bool`
with any bound `b'`. -/
theorem no_unconditional_box_promotion_general (r b' : ℕ) :
    let t : Term ℕ := .ite .tt .tt .ff
    (1 ≤ r → HasTypeWithin timeCostParams [] r 1 t .bool) ∧
      ¬ HasType timeCostParams [] r b' (.box 0 t) (.box 0 .bool) := by
  intro t
  refine ⟨fun hr => ?_, fun hbox => ?_⟩
  · have ht : HasType timeCostParams [] r 1 t .bool := by
      simpa [t, timeCostParams_ifCost, nat_bot_eq_zero] using
        (HasType.ite (δ := timeCostParams) (Γ := []) (r := r) .tt .tt .ff)
    exact (hasTypeWithin_iff).mpr ⟨ht, hr⟩
  · obtain ⟨_, _, hEq, _, hbs, hite⟩ := hasType_box_inv hbox
    cases hEq
    obtain ⟨_, _, _, _, _, hb, _⟩ := hasType_ite_inv hite
    rw [timeCostParams_ifCost] at hb
    omega

/-- Concrete benchmark witness over `MultiDimResource` (`ℕ × ℕ × ℕ`) combining `box_promote`,
`box_monotone`, `box_counit`, `progress`, and `canonical_forms_bool` on a conditional term inside
a feasibility modality box. -/
theorem progress_multiDim_witness :
    let t : Term MultiDimResource := .unbox (.box (1, 0, 1) (.ite .tt .tt .ff))
    HasTypeWithin multiDimCostParams [] (3, 1, 1) (2, 0, 1) t .bool ∧
      ∃ k, Eval multiDimCostParams t .tt k := by
  intro t
  have hite :
      HasType multiDimCostParams [] (3, 1, 1) (1, 0, 1) (.ite .tt .tt .ff) .bool := by
    simpa [multiDimCostParams_ifCost, multiDimResource_bot_eq_zero] using
      (HasType.ite (δ := multiDimCostParams) (Γ := []) (r := (3, 1, 1)) .tt .tt .ff)
  have hbox₁ :
      HasType multiDimCostParams [] (3, 1, 1) (1, 0, 1)
        (.box (1, 0, 1) (.ite .tt .tt .ff)) (.box (1, 0, 1) .bool) :=
    box_promote hite le_rfl
  have hbox₂ :
      HasType multiDimCostParams [] (3, 1, 1) (1, 0, 1)
        (.box (1, 0, 1) (.ite .tt .tt .ff)) (.box (2, 1, 1) .bool) :=
    box_monotone hbox₁ (by rw [multiDimResource_le_iff]; decide)
  have hunbox : HasType multiDimCostParams [] (3, 1, 1) (2, 0, 1) t .bool := by
    simpa [t, multiDimCostParams_unboxCost, multiDimResource_add] using box_counit hbox₂
  refine ⟨(hasTypeWithin_iff).mpr ⟨hunbox, by rw [multiDimResource_le_iff]; decide⟩, ?_⟩
  obtain ⟨v, k, he, _⟩ := canonical_forms_bool hunbox
  have he_tt : Eval multiDimCostParams t .tt (2, 0, 1) := by
    have hcond : Eval multiDimCostParams (.ite .tt .tt .ff) .tt (1, 0, 1) := by
      simpa [multiDimCostParams_ifCost, multiDimResource_bot_eq_zero] using
        (Eval.iteT (δ := multiDimCostParams) (.val .tt) (.val .tt))
    simpa [t, multiDimCostParams_unboxCost, multiDimResource_add] using
      (Eval.unbox (.box hcond) (s := (1, 0, 1)))
  obtain ⟨rfl, _⟩ := determinism he he_tt
  exact ⟨k, he⟩

end FeasibilityModality

end Papers.arxiv_2512_06952
