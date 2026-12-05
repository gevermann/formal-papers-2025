module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Guilloud, Clément Pit-Claudel,
   "Verified and Optimized Implementation of Orthologic Proof Search", arXiv:2501.09418,
   https://arxiv.org/abs/2501.09418. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09418.Pointers

/-!
# Orthologic-Based Boolean Solver, Benchmark Family, and Verified Reflection Examples

This module formalizes Section 7 (`sect:ocaml`, orthologic-accelerated DPLL Boolean validity
solver `oltauto` and normalization identity `test_tauto02_0`), Section 8 (`sect:bench`,
parametric swap-equality benchmark family), and concrete reflection certifications of every
example in Guilloud and Pit-Claudel (`arXiv:2501.09418`) using kernel reduction (no
`native_decide`).

## Main definitions

- `Papers.arxiv_2501_09418.Term.vars`, `Term.substBool`: Variable extraction and Boolean
  constant substitution (`topTerm`/`botTerm`) for branching.
- `Papers.arxiv_2501_09418.olTauto`: Verified DPLL-style Boolean validity solver combining
  orthologic early-exit (`decideOL_withPointers`) with variable branching (`sect:ocaml`).
- `Papers.arxiv_2501_09418.swapFamilyLHS`, `swapFamilyRHS`: Parametric family of orthologic
  equalities `(x₁ ∨ x₂) ∧ ... ∧ (x_{n-1} ∨ x_n) = (x₂ ∨ x₁) ∧ ... ∧ (x_n ∨ x_{n-1})`
  from Section 8 (`sect:bench`).

## Main results

- `Papers.arxiv_2501_09418.olTauto_iff_valid`: Soundness and completeness of `olTauto`
  with respect to classical Boolean validity (`sect:ocaml`).
- `Papers.arxiv_2501_09418.swapFamily_eval_eq`: Universal ortholattice equality for every
  instance of the Section 8 benchmark family.
- `Papers.arxiv_2501_09418.example_intro_bool`, `example_reflection_bool`,
  `test_tauto02_0_norm_eq`: Reflection-certified examples from Sections 1, 4, 7.
- `Papers.arxiv_2501_09418.ortholattice_nonvacuous`: Joint intended-domain non-vacuity
  witness on the non-Boolean ortholattice `MO₂`.
-/

public section

namespace Papers.arxiv_2501_09418

/-! ### Orthologic-Accelerated DPLL Boolean Validity Solver (`olTauto`, Section 7) -/

/-- List of variable indices occurring in a term `t`. -/
@[expose]
def Term.vars : Term → List ℕ
  | .var n => [n]
  | .meet a b => a.vars ++ b.vars
  | .join a b => a.vars ++ b.vars
  | .not a => a.vars

/-- Substitute every occurrence of variable `x` in `t` with `topTerm` (`b = true`) or
`botTerm` (`b = false`). -/
@[expose]
def Term.substBool (x : ℕ) (b : Bool) : Term → Term
  | .var n => if n == x then (if b then topTerm else botTerm) else .var n
  | .meet s t => .meet (s.substBool x b) (t.substBool x b)
  | .join s t => .join (s.substBool x b) (t.substBool x b)
  | .not s => .not (s.substBool x b)

private theorem eval_topTerm_bool (v : ℕ → Bool) : topTerm.eval v = true := by
  change (v 0 || !(v 0)) = true
  cases v 0 <;> rfl

private theorem eval_botTerm_bool (v : ℕ → Bool) : botTerm.eval v = false := by
  change (v 0 && !(v 0)) = false
  cases v 0 <;> rfl

/-- Updating a Boolean valuation at `x` agrees with `Term.substBool x b`. -/
theorem Term.eval_substBool (x : ℕ) (b : Bool) (t : Term) (v : ℕ → Bool) :
    (t.substBool x b).eval v = t.eval (fun n ↦ if n == x then b else v n) := by
  induction t with
  | var n =>
    simp only [substBool, eval_var]
    cases hnx : (n == x)
    · rfl
    · cases b
      · exact eval_botTerm_bool v
      · exact eval_topTerm_bool v
  | meet s u ihs ihu => simp only [substBool, eval_meet, ihs, ihu]
  | join s u ihs ihu => simp only [substBool, eval_join, ihs, ihu]
  | not s ihs => simp only [substBool, eval_not, ihs]

/-- Semantic variable-dependency predicate: `t.eval` over `Bool` depends only on variables
in `xs`. -/
def Term.DependsOnlyOn (xs : List ℕ) (t : Term) : Prop :=
  ∀ v₁ v₂ : ℕ → Bool, (∀ n ∈ xs, v₁ n = v₂ n) → t.eval v₁ = t.eval v₂

/-- Every term depends only on its syntactic variable list `t.vars`. -/
theorem Term.dependsOnlyOn_vars (t : Term) : t.DependsOnlyOn t.vars := by
  induction t with
  | var n =>
    intro v₁ v₂ h
    exact h n (List.mem_cons_self)
  | meet s u ihs ihu =>
    intro v₁ v₂ h
    simp only [eval_meet]
    rw [ihs v₁ v₂ (fun n hn ↦ h n (List.mem_append_left _ hn)),
      ihu v₁ v₂ (fun n hn ↦ h n (List.mem_append_right _ hn))]
  | join s u ihs ihu =>
    intro v₁ v₂ h
    simp only [eval_join]
    rw [ihs v₁ v₂ (fun n hn ↦ h n (List.mem_append_left _ hn)),
      ihu v₁ v₂ (fun n hn ↦ h n (List.mem_append_right _ hn))]
  | not s ihs =>
    intro v₁ v₂ h
    simp only [eval_not]
    rw [ihs v₁ v₂ h]

private theorem Term.dependsOnlyOn_substBool {x : ℕ} {xs : List ℕ} {t : Term}
    (h : t.DependsOnlyOn (x :: xs)) (b : Bool) : (t.substBool x b).DependsOnlyOn xs := by
  intro v₁ v₂ hagree
  rw [eval_substBool, eval_substBool]
  apply h
  intro n hn
  rcases List.mem_cons.mp hn with rfl | hmem
  · simp
  · by_cases hnx : n = x
    · subst hnx; simp
    · have hbeq : (n == x) = false := beq_false_of_ne hnx
      simp [hbeq, hagree n hmem]

/-- Recursive orthologic-accelerated DPLL loop (`sect:ocaml`, `oltauto`):
checks orthologic validity via `decideOL_withPointers` first; if that does not suffice,
branches on the next variable `x` by substituting `true` and `false`. -/
@[expose]
def olTautoAux (olFuel : ℕ) (vars : List ℕ) (t : Term) : Bool :=
  if decideOL_withPointers olFuel .N (.R t) then
    true
  else
    match vars with
    | [] => t.eval (fun _ ↦ false)
    | x :: rest =>
      olTautoAux olFuel rest (t.substBool x true) &&
      olTautoAux olFuel rest (t.substBool x false)

/-- Complete orthologic-accelerated Boolean validity solver (`sect:ocaml`, `oltauto`). -/
@[expose]
def olTauto (olFuel : ℕ) (t : Term) : Bool :=
  olTautoAux olFuel t.vars t

private theorem olTautoAux_iff_valid (olFuel : ℕ) (vars : List ℕ) (t : Term)
    (hdep : t.DependsOnlyOn vars) :
    olTautoAux olFuel vars t = true ↔ ∀ v : ℕ → Bool, t.eval v = true := by
  induction vars generalizing t with
  | nil =>
    unfold olTautoAux
    split
    · rename_i hol
      constructor
      · intro _ v
        rcases decideOL_withPointers_correct olFuel .N (.R t) hol with ⟨p⟩
        have hle : (AnTerm.N).evalL v ≤ (AnTerm.R t).evalR v := (p.sound).eval_le v
        exact le_antisymm le_top hle
      · intro _; rfl
    · constructor
      · intro h0 v
        rw [hdep v (fun _ ↦ false) (fun _ hn ↦ by cases hn)]
        exact h0
      · intro hall
        exact hall (fun _ ↦ false)
  | cons x rest ih =>
    unfold olTautoAux
    split
    · rename_i hol
      constructor
      · intro _ v
        rcases decideOL_withPointers_correct olFuel .N (.R t) hol with ⟨p⟩
        have hle : (AnTerm.N).evalL v ≤ (AnTerm.R t).evalR v := (p.sound).eval_le v
        exact le_antisymm le_top hle
      · intro _; rfl
    · simp only [Bool.and_eq_true]
      rw [ih (t.substBool x true) (Term.dependsOnlyOn_substBool hdep true),
        ih (t.substBool x false) (Term.dependsOnlyOn_substBool hdep false)]
      constructor
      · rintro ⟨ht, hf⟩ v
        have hupd : ∀ b, v x = b → (fun n ↦ if n == x then b else v n) = v := by
          intro b hbx
          funext n
          by_cases hnx : n = x
          · subst hnx; simp [hbx]
          · simp [beq_false_of_ne hnx]
        cases hvx : v x with
        | true =>
          have h1 := ht v
          rw [Term.eval_substBool, hupd true hvx] at h1
          exact h1
        | false =>
          have h2 := hf v
          rw [Term.eval_substBool, hupd false hvx] at h2
          exact h2
      · intro hall
        exact
          ⟨fun v ↦ by rw [Term.eval_substBool]; exact hall _,
           fun v ↦ by rw [Term.eval_substBool]; exact hall _⟩

/-- Soundness and completeness of the orthologic-accelerated Boolean validity solver
`olTauto` (`sect:ocaml`): `olTauto olFuel t = true` iff `t` is a classical tautology. -/
theorem olTauto_iff_valid (olFuel : ℕ) (t : Term) :
    olTauto olFuel t = true ↔ ∀ v : ℕ → Bool, t.eval v = true :=
  olTautoAux_iff_valid olFuel t.vars t (Term.dependsOnlyOn_vars t)

/-! ### Section 8 Parametric Benchmark Family (`sect:bench`) -/

/-- Left-hand side of the Section 8 benchmark equality family (`sect:bench`):
`(x₀ ∪ x₁) ∩ (x₂ ∪ x₃) ∩ ... ∩ (x_{2k} ∪ x_{2k+1})`. -/
@[expose]
def swapFamilyLHS : ℕ → Term
  | 0 => .join (.var 0) (.var 1)
  | k + 1 => .meet (swapFamilyLHS k) (.join (.var (2 * (k + 1))) (.var (2 * (k + 1) + 1)))

/-- Right-hand side of the Section 8 benchmark equality family (`sect:bench`):
`(x₁ ∪ x₀) ∩ (x₃ ∪ x₂) ∩ ... ∩ (x_{2k+1} ∪ x_{2k})`. -/
@[expose]
def swapFamilyRHS : ℕ → Term
  | 0 => .join (.var 1) (.var 0)
  | k + 1 => .meet (swapFamilyRHS k) (.join (.var (2 * (k + 1) + 1)) (.var (2 * (k + 1))))

/-- Every instance `k` of the Section 8 benchmark family is mutually provable in `OLProof`. -/
theorem swapFamily_provable (k : ℕ) :
    Nonempty (OLProof (.L (swapFamilyLHS k), .R (swapFamilyRHS k))) ∧
    Nonempty (OLProof (.L (swapFamilyRHS k), .R (swapFamilyLHS k))) := by
  induction k with
  | zero =>
    exact
      ⟨⟨.leftOr (.rightOr2 (.hyp 0)) (.rightOr1 (.hyp 1))⟩,
       ⟨.leftOr (.rightOr2 (.hyp 1)) (.rightOr1 (.hyp 0))⟩⟩
  | succ k ih =>
    rcases ih with ⟨⟨p1⟩, ⟨p2⟩⟩
    exact
      ⟨⟨.rightAnd (.leftAnd1 p1)
          (.leftAnd2 (.leftOr (.rightOr2 (.hyp _)) (.rightOr1 (.hyp _))))⟩,
       ⟨.rightAnd (.leftAnd1 p2)
          (.leftAnd2 (.leftOr (.rightOr2 (.hyp _)) (.rightOr1 (.hyp _))))⟩⟩

/-- Universal ortholattice equality for every `k : ℕ` in the Section 8 benchmark family
(`sect:bench`). -/
theorem swapFamily_eval_eq (k : ℕ) {α : Type*} [Ortholattice α] (v : ℕ → α) :
    (swapFamilyLHS k).eval v = (swapFamilyRHS k).eval v := by
  rcases swapFamily_provable k with ⟨⟨p1⟩, ⟨p2⟩⟩
  exact OLProof.sound_eq p1 p2 v

/-- Reflection certification of the Section 8 benchmark family at `k = 2` (6 variables)
via the pointer-memoized procedure `decideOL_withPointers`. -/
theorem swapFamily_two_certified {α : Type*} [Ortholattice α] (v : ℕ → α) :
    (swapFamilyLHS 2).eval v = (swapFamilyRHS 2).eval v :=
  eval_eq_of_decideOL_withPointers (fuel := 7) (by decide +kernel) (by decide +kernel) v

/-! ### Reflection Certifications of Paper Examples (Sections 1, 4, 7) -/

/-- Introduction example (`arXiv:2501.09418`, Section 1):
`(x ⊓ y) ⊔ xᶜ ⊔ yᶜ = ⊤` holds in every ortholattice, certified via `decideOL_withPointers`. -/
theorem example_intro_ortholattice {α : Type*} [Ortholattice α] (x y : α) :
    ⊤ = ((x ⊓ y) ⊔ xᶜ) ⊔ yᶜ := by
  let t : Term := .join (.join (.meet (.var 0) (.var 1)) (.not (.var 0))) (.not (.var 1))
  have hdec : decideOL_withPointers 7 .N (.R t) = true := by decide +kernel
  rcases decideOL_withPointers_correct 7 .N (.R t) hdec with ⟨p⟩
  let v : ℕ → α := fun n ↦ if n = 0 then x else y
  have hle : (⊤ : α) ≤ t.eval v := (p.sound).eval_le v
  exact (le_antisymm le_top hle).symm

/-- Introduction Boolean example (`arXiv:2501.09418`, Section 1):
`true = (((a && b) || !a) || !b)`. -/
theorem example_intro_bool (a b : Bool) : true = (((a && b) || !a) || !b) :=
  example_intro_ortholattice a b

/-- Section 4 Reflection example (`sect:tactic`):
`x ⊓ xᶜ = yᶜ ⊓ (x ⊓ y)` holds in every ortholattice, certified by reflection via
`decideOL_withPointers`. -/
theorem example_reflection_ortholattice {α : Type*} [Ortholattice α] (x y : α) :
    x ⊓ xᶜ = yᶜ ⊓ (x ⊓ y) := by
  let s : Term := .meet (.var 0) (.not (.var 0))
  let t : Term := .meet (.not (.var 1)) (.meet (.var 0) (.var 1))
  let v : ℕ → α := fun n ↦ if n = 0 then x else y
  exact eval_eq_of_decideOL_withPointers (fuel := 9) (s := s) (t := t)
    (by decide +kernel) (by decide +kernel) v

/-- Section 4 Reflection Boolean example (`sect:tactic`):
`a && !a = !b && (a && b)`. -/
theorem example_reflection_bool (a b : Bool) : (a && !a) = (!b && (a && b)) :=
  example_reflection_ortholattice a b

/-- Section 7 `test_tauto02_0` normalization equivalence (`sect:ocaml`):
the input formula of `test_tauto02_0` is equivalent in every ortholattice to its
orthologic normal form `((x1ᶜ ⊔ x0ᶜ) ⊓ (x0 ⊔ x1)) ⊓ (x0 ⊔ x1ᶜ)`, certified by reflection via
`decideOL_opti`. -/
theorem test_tauto02_0_norm_eq {α : Type*} [Ortholattice α] (x0 x1 : α) :
    ((((x0ᶜ ⊓ x0ᶜ) ⊔ (x0 ⊓ x1) ⊔ (x0 ⊓ x1ᶜ) ⊔ (x0ᶜ ⊓ x0ᶜ)) ⊓
      ((x1 ⊓ x0) ⊔ (x0ᶜ ⊓ x1) ⊔ (x0ᶜ ⊓ x1ᶜ) ⊔ (x0ᶜ ⊓ x1)))ᶜ) =
    (((x1ᶜ ⊔ x0ᶜ) ⊓ (x0 ⊔ x1)) ⊓ (x0 ⊔ x1ᶜ)) := by
  let x : Term := .var 0
  let y : Term := .var 1
  let lhs : Term :=
    .not (.meet
      (.join (.join (.join (.meet (.not x) (.not x)) (.meet x y)) (.meet x (.not y)))
        (.meet (.not x) (.not x)))
      (.join (.join (.join (.meet y x) (.meet (.not x) y)) (.meet (.not x) (.not y)))
        (.meet (.not x) y)))
  let rhs : Term :=
    .meet (.meet (.join (.not y) (.not x)) (.join x y)) (.join x (.not y))
  let v : ℕ → α := fun n ↦ if n = 0 then x0 else x1
  exact eval_eq_of_decideOL_opti (fuel := 11) (s := lhs) (t := rhs)
    (by decide +kernel) (by decide +kernel) v

/-- Classical distributivity is NOT provable in orthologic (`not_olProof_distrib`), yet its
material implication is certified classically valid by `olTauto`. -/
theorem distrib_classical_tauto :
    ∀ a b c : Bool, (!(a && (b || c)) || ((a && b) || (a && c))) = true := by
  let t : Term :=
    .join (.not (.meet (.var 0) (.join (.var 1) (.var 2))))
      (.join (.meet (.var 0) (.var 1)) (.meet (.var 0) (.var 2)))
  have hdec : olTauto 2 t = true := by decide +kernel
  have hall := (olTauto_iff_valid 2 t).mp hdec
  intro a b c
  exact hall (fun n ↦ match n with | 0 => a | 1 => b | _ => c)

/-- Joint intended-domain non-vacuity witness: there exists a genuinely non-Boolean,
non-distributive `Ortholattice` (`MO₂`) satisfying all 17 variety laws of Table 1 on which
every reflection theorem holds while classical distributivity fails. -/
theorem ortholattice_nonvacuous :
    ∃ (α : Type) (_ : Ortholattice α) (a b : α),
      a ⊓ (b ⊔ bᶜ) ≠ (a ⊓ b) ⊔ (a ⊓ bᶜ) ∧
      a ⊓ aᶜ = bᶜ ⊓ (a ⊓ b) :=
  ⟨MO2, inferInstance, MO2.a, MO2.b, MO2.not_distributive,
    example_reflection_ortholattice MO2.a MO2.b⟩

end Papers.arxiv_2501_09418
