module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexader V. Gheorghiu, Tao Gu, "On the
   Logical Content of Knowledge Bases", arXiv:2503.05355, https://arxiv.org/abs/2503.05355.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.SetNotation
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Knowledge Bases as Atomic Systems

This module formalizes Section 2 of *On the Logical Content of Knowledge Bases*
(`arXiv:2503.05355`, `main.tex`, lines 156–255).

## Main definitions

- `AtomicRule`: $n$th-level atomic natural deduction rules (Definition `def:atomicrule`,
  `main.tex:177-193`), with level predicate `AtomicRule.HasLevel` and level monotonicity
  (`main.tex:195`).
- `AtomicSystem`: sets of atomic rules (`main.tex:197-199`).
- `AtomicDerivation` and `Derives`: inductive natural deduction derivations and derivability
  $\Gamma \vdash_{\mathscr{A}} C$ in an atomic system (`main.tex:203-227`).
- `Basis` and `BaseExtends`: bases $\mathfrak{B}$ and base-extension
  $\mathscr{Y} \supseteq_{\mathfrak{B}} \mathscr{X}$ (`main.tex:232-243`), together with the
  canonical bases `basis1` ($\mathfrak{B}_1$), `basis2` ($\mathfrak{B}_2$), and
  `basisOmega` ($\mathfrak{B}_\omega$) (`main.tex:246-250`).
- `reduceToBasis2`: fresh-atom reduction of an arbitrary atomic system in $\mathfrak{B}_\omega$ to
  an equivalent second-level atomic system in $\mathfrak{B}_2$ (`main.tex:252`).

## Main results

- `AtomicRule.hasLevel_zero_iff`, `AtomicRule.hasLevel_one_iff`,
  `AtomicRule.hasLevel_add_two_iff`, and `AtomicRule.hasLevel_mono`: exact level
  characterizations and monotonicity across rule levels.
- `Derives.derives_iff_nonempty_derivation`, `Derives.derives_iff_union`,
  `Derives.of_admissible`, and `Derives.exists_finite`: equivalence with explicit derivation
  trees, deduction/union, rule admissibility cut, and compactness.
- `reduceToBasis2_mem_basis2` and `derives_reduceToBasis2_iff`: every atomic system in
  $\mathfrak{B}_\omega$ is conservatively simulated by a second-level atomic system in
  $\mathfrak{B}_2$ over an extended atom supply (`main.tex:252`).
- `aristotle_mortal_socrates` and `alice_older_than_bob`: worked examples from Sections 1 and 2
  (`main.tex:100-115`, `main.tex:160-169`).
-/

public section

universe u

namespace Papers.arxiv_2503_05355

/-- An atomic natural deduction rule of arbitrary finite level (Definition `def:atomicrule`,
`main.tex:177-193`). Each premise `(Σ, P)` carries a finite list `Σ` of discharged lower-level
atomic rules and a premise atom `P`, and `conclusion` is the concluding atom `C`. -/
inductive AtomicRule (Atom : Type u) : Type u where
  /-- Construct an atomic rule from its list of `(discharged rules, atom)` premises and
  conclusion. -/
  | mk (premises : List (List (AtomicRule Atom) × Atom)) (conclusion : Atom) : AtomicRule Atom

namespace AtomicRule

variable {Atom : Type u}

/-- The list of `(discharged rules, premise atom)` pairs of an atomic rule. -/
def premises : AtomicRule Atom → List (List (AtomicRule Atom) × Atom)
  | .mk ps _ => ps

/-- The concluding atom of an atomic rule. -/
def conclusion : AtomicRule Atom → Atom
  | .mk _ c => c

@[simp]
theorem premises_mk (ps : List (List (AtomicRule Atom) × Atom)) (c : Atom) :
    (AtomicRule.mk ps c).premises = ps := by
  simp [premises]

@[simp]
theorem conclusion_mk (ps : List (List (AtomicRule Atom) × Atom)) (c : Atom) :
    (AtomicRule.mk ps c).conclusion = c := by
  simp [conclusion]

@[ext]
theorem ext {r₁ r₂ : AtomicRule Atom}
    (hp : r₁.premises = r₂.premises) (hc : r₁.conclusion = r₂.conclusion) : r₁ = r₂ := by
  cases r₁; cases r₂
  simp only [premises_mk, conclusion_mk] at hp hc
  subst hp; subst hc; rfl

/-- Construct a zeroth-level atomic rule concluding `c` with no premises (`main.tex:180-183`). -/
def zeroth (c : Atom) : AtomicRule Atom := .mk [] c

/-- Construct a first-level atomic rule concluding `c` from atoms `ps` (`main.tex:184-187`). -/
def first (ps : List Atom) (c : Atom) : AtomicRule Atom := .mk (ps.map fun p ↦ ([], p)) c

@[simp]
theorem premises_zeroth (c : Atom) : (zeroth c).premises = [] := by
  simp [zeroth]

@[simp]
theorem conclusion_zeroth (c : Atom) : (zeroth c).conclusion = c := by
  simp [zeroth]

/-- Definitional expansion of `zeroth` into `AtomicRule.mk`. -/
theorem zeroth_eq_mk (c : Atom) : zeroth c = .mk [] c := by
  simp [zeroth]

@[simp]
theorem premises_first (ps : List Atom) (c : Atom) :
    (first ps c).premises = ps.map fun p ↦ ([], p) := by
  simp [first]

@[simp]
theorem conclusion_first (ps : List Atom) (c : Atom) : (first ps c).conclusion = c := by
  simp [first]

/-- Definitional expansion of `first` into `AtomicRule.mk`. -/
theorem first_eq_mk (ps : List Atom) (c : Atom) :
    first ps c = .mk (ps.map fun p ↦ ([], p)) c := by
  simp [first]

/-- The constructor `zeroth` is injective on atoms. -/
theorem zeroth_injective : Function.Injective (zeroth (Atom := Atom)) := by
  intro a b h
  have := congrArg conclusion h
  simpa using this

mutual
  private def levelAux : AtomicRule Atom → ℕ
    | .mk [] _ => 0
    | .mk (p :: ps) _ => max 1 (premiseListLevelAux (p :: ps))

  private def premiseListLevelAux : List (List (AtomicRule Atom) × Atom) → ℕ
    | [] => 0
    | (ds, _) :: ps => max (ruleListLevelAux ds) (premiseListLevelAux ps)

  private def ruleListLevelAux : List (AtomicRule Atom) → ℕ
    | [] => 0
    | r :: rs => max (levelAux r + 2) (ruleListLevelAux rs)
end

/-- The minimum level `n` of an atomic rule: `0` if it has no premises, `1` if it has premises
all with empty discharge lists, and `2 + max {r.level}` otherwise (`main.tex:177-195`). -/
def level (r : AtomicRule Atom) : ℕ := levelAux r

@[simp]
theorem level_zeroth (c : Atom) : (zeroth c).level = 0 := by
  simp [zeroth, level, levelAux]

private theorem ruleListLevelAux_le_iff (n : ℕ) (rs : List (AtomicRule Atom)) :
    ruleListLevelAux rs ≤ n ↔ ∀ r ∈ rs, levelAux r + 2 ≤ n := by
  induction rs with
  | nil => simp [ruleListLevelAux]
  | cons r rs ih =>
    simp [ruleListLevelAux, ih]

private theorem premiseListLevelAux_le_iff (n : ℕ) (ps : List (List (AtomicRule Atom) × Atom)) :
    premiseListLevelAux ps ≤ n ↔ ∀ p ∈ ps, ∀ r ∈ p.1, levelAux r + 2 ≤ n := by
  induction ps with
  | nil => simp [premiseListLevelAux]
  | cons p ps ih =>
    rcases p with ⟨ds, a⟩
    simp [premiseListLevelAux, ruleListLevelAux_le_iff, ih]

/-- Predicate stating that an atomic rule counts as an `n`th-level atomic rule
(Definition `def:atomicrule`, `main.tex:177-195`). -/
def HasLevel (n : ℕ) (r : AtomicRule Atom) : Prop := r.level ≤ n

/-- An `m`th-level atomic rule also counts as an `n`th-level atomic rule for any `n ≥ m`
(`main.tex:195`). -/
theorem hasLevel_mono {m n : ℕ} (h : m ≤ n) {r : AtomicRule Atom} (hr : r.HasLevel m) :
    r.HasLevel n :=
  le_trans hr h

/-- A rule is zeroth-level iff it has no premises (`main.tex:180-183`). -/
theorem hasLevel_zero_iff (r : AtomicRule Atom) :
    r.HasLevel 0 ↔ r.premises = [] := by
  rcases r with ⟨ps, c⟩
  cases ps with
  | nil => simp [HasLevel, level, levelAux]
  | cons p ps =>
    simp only [HasLevel, level, levelAux, premises_mk, reduceCtorEq, iff_false]
    omega

/-- A rule is first-level iff every premise has an empty discharge list (`main.tex:184-187`). -/
theorem hasLevel_one_iff (r : AtomicRule Atom) :
    r.HasLevel 1 ↔ ∀ p ∈ r.premises, p.1 = [] := by
  rcases r with ⟨ps, c⟩
  cases ps with
  | nil => simp [HasLevel, level, levelAux]
  | cons p ps =>
    simp only [HasLevel, level, levelAux, premises_mk, max_le_iff, le_refl, true_and,
      premiseListLevelAux_le_iff]
    constructor
    · intro h q hq
      cases hq1 : q.1 with
      | nil => rfl
      | cons s ss =>
        have hle := h q hq s (by simp [hq1])
        omega
    · intro h q hq s hs
      rw [h q hq] at hs
      cases hs

/-- A rule is `(n + 2)`th-level iff every discharged rule in every premise is `n`th-level
(`main.tex:188-192`). -/
theorem hasLevel_add_two_iff (n : ℕ) (r : AtomicRule Atom) :
    r.HasLevel (n + 2) ↔ ∀ p ∈ r.premises, ∀ s ∈ p.1, s.HasLevel n := by
  rcases r with ⟨ps, c⟩
  cases ps with
  | nil => simp [HasLevel, level, levelAux]
  | cons p ps =>
    simp only [HasLevel, level, levelAux, premises_mk, max_le_iff, premiseListLevelAux_le_iff]
    constructor
    · intro ⟨_, h⟩ q hq s hs
      have hle := h q hq s hs
      change levelAux s ≤ n
      omega
    · intro h
      refine ⟨by omega, fun q hq s hs ↦ ?_⟩
      have hle : levelAux s ≤ n := h q hq s hs
      omega

/-- Every zeroth-level rule counts as an `n`th-level rule for all `n`. -/
theorem hasLevel_zeroth (n : ℕ) (c : Atom) : (zeroth c).HasLevel n := by
  simp [HasLevel]

/-- Every first-level rule constructed by `first` counts as a first-level rule. -/
theorem hasLevel_first (ps : List Atom) (c : Atom) : (first ps c).HasLevel 1 := by
  rw [hasLevel_one_iff]
  intro p hp
  simp only [premises_first, List.mem_map] at hp
  rcases hp with ⟨a, _, rfl⟩
  rfl

/-- Every discharged subrule in a premise has strictly smaller level than the enclosing rule. -/
theorem level_lt_of_mem_premise {r s : AtomicRule Atom} {p : List (AtomicRule Atom) × Atom}
    (hp : p ∈ r.premises) (hs : s ∈ p.1) : s.level + 2 ≤ r.level := by
  rcases r with ⟨ps, c⟩
  cases ps with
  | nil => cases hp
  | cons q qs =>
    have hle : premiseListLevelAux (q :: qs) ≤ levelAux (.mk (q :: qs) c) :=
      le_max_right 1 _
    exact (premiseListLevelAux_le_iff _ _).mp hle p hp s hs

/-- An induction principle for `AtomicRule` along the strict sub-rule relation. -/
theorem recOnSubrule {motive : AtomicRule Atom → Prop}
    (step : ∀ (ps : List (List (AtomicRule Atom) × Atom)) (c : Atom),
      (∀ p ∈ ps, ∀ s ∈ p.1, motive s) → motive (.mk ps c)) :
    ∀ r : AtomicRule Atom, motive r := by
  intro r
  induction h : r.level using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    rcases r with ⟨ps, c⟩
    apply step ps c
    intro p hp s hs
    have hlt : s.level + 2 ≤ (AtomicRule.mk ps c).level := level_lt_of_mem_premise hp hs
    exact ih s.level (by omega) s rfl

end AtomicRule

/-- An atomic system is a set of atomic rules (Definition "Atomic System", `main.tex:197-199`). -/
abbrev AtomicSystem (Atom : Type u) := Set (AtomicRule Atom)

/-- An inductive natural deduction derivation tree in an atomic system `A` from a set of open rule
hypotheses `Γ` to an atom `c` (Definition "Derivation in an Atomic System", `main.tex:203-227`).
Each step applies a rule `r ∈ A ∪ Γ`, providing a sub-derivation for each premise `(Σ, P)` under
the extended hypotheses `Γ ∪ Σ`. -/
inductive AtomicDerivation {Atom : Type u} (A : AtomicSystem Atom) :
    Set (AtomicRule Atom) → Atom → Type u where
  /-- Apply an atomic rule from `A` or open hypotheses `Γ`, discharging each premise's `p.1`. -/
  | step {Γ : Set (AtomicRule Atom)} (r : AtomicRule Atom)
      (hr : r ∈ A ∨ r ∈ Γ)
      (sub : ∀ p ∈ r.premises, AtomicDerivation A (Γ ∪ {s | s ∈ p.1}) p.2) :
      AtomicDerivation A Γ r.conclusion

/-- Derivability `Γ ⊢_A c`: an atom `c` is derivable from hypotheses `Γ` in atomic system `A` iff
there exists an `A`-derivation from `Γ` to `c` (`main.tex:226`). -/
inductive Derives {Atom : Type u} (A : AtomicSystem Atom) :
    Set (AtomicRule Atom) → Atom → Prop where
  /-- Apply a rule `r ∈ A ∪ Γ` once every premise `(Σ, P)` is derivable from `Γ ∪ Σ`. -/
  | step {Γ : Set (AtomicRule Atom)} (r : AtomicRule Atom)
      (hr : r ∈ A ∨ r ∈ Γ)
      (hprems : ∀ p ∈ r.premises, Derives A (Γ ∪ {s | s ∈ p.1}) p.2) :
      Derives A Γ r.conclusion

namespace Derives

variable {Atom : Type u}

/-- `Derives A Γ c` holds iff there exists an inductive derivation tree `AtomicDerivation A Γ c`
(`main.tex:226`). -/
theorem derives_iff_nonempty_derivation {A : AtomicSystem Atom} {Γ : Set (AtomicRule Atom)}
    {c : Atom} :
    Derives A Γ c ↔ Nonempty (AtomicDerivation A Γ c) := by
  constructor
  · intro h
    classical
    induction h with
    | step r hr _ ih =>
      exact ⟨AtomicDerivation.step r hr fun p hp ↦ Classical.choice (ih p hp)⟩
  · rintro ⟨d⟩
    induction d with
    | step r hr _ ih => exact Derives.step r hr ih

/-- Base case: a zeroth-level rule in `A` directly derives its conclusion (`main.tex:206`). -/
theorem of_zeroth {A : AtomicSystem Atom} {Γ : Set (AtomicRule Atom)} {c : Atom}
    (hc : AtomicRule.zeroth c ∈ A) : Derives A Γ c :=
  Derives.step (AtomicRule.zeroth c) (Or.inl hc) (by simp)

/-- Open atomic hypothesis: if the zeroth-level rule for `c` is in `Γ`, then `Γ ⊢_A c`. -/
theorem of_hyp {A : AtomicSystem Atom} {Γ : Set (AtomicRule Atom)} {c : Atom}
    (hc : AtomicRule.zeroth c ∈ Γ) : Derives A Γ c :=
  Derives.step (AtomicRule.zeroth c) (Or.inr hc) (by simp)

/-- Weakening with respect to both the atomic system and open hypotheses. -/
theorem mono {A B : AtomicSystem Atom} {Γ Δ : Set (AtomicRule Atom)} {c : Atom}
    (hAB : A ⊆ B) (hΓΔ : Γ ⊆ Δ) (h : Derives A Γ c) : Derives B Δ c := by
  induction h generalizing Δ with
  | step r hr _ ih =>
    refine Derives.step r ?_ (fun p hp ↦ ih p hp (Set.union_subset_union_left _ hΓΔ))
    exact hr.elim (fun hA ↦ Or.inl (hAB hA)) (fun hΓ ↦ Or.inr (hΓΔ hΓ))

/-- Weakening with respect to the atomic system (`A ⊆ B`). -/
theorem mono_system {A B : AtomicSystem Atom} {Γ : Set (AtomicRule Atom)} {c : Atom}
    (hAB : A ⊆ B) (h : Derives A Γ c) : Derives B Γ c :=
  mono hAB Set.Subset.rfl h

/-- Weakening with respect to the hypothesis set (`Γ ⊆ Δ`). -/
theorem mono_ctx {A : AtomicSystem Atom} {Γ Δ : Set (AtomicRule Atom)} {c : Atom}
    (hΓΔ : Γ ⊆ Δ) (h : Derives A Γ c) : Derives A Δ c :=
  mono Set.Subset.rfl hΓΔ h

/-- First-level rule step with per-premise hypotheses `Γ_i` (`main.tex:207-215`). -/
theorem of_first {A : AtomicSystem Atom} {ps : List Atom} {c : Atom}
    {Γs : Atom → Set (AtomicRule Atom)}
    (hr : AtomicRule.first ps c ∈ A)
    (hprems : ∀ p ∈ ps, Derives A (Γs p) p) :
    Derives A (⋃ p ∈ ps, Γs p) c := by
  refine Derives.step (AtomicRule.first ps c) (Or.inl hr) ?_
  intro q hq
  simp only [AtomicRule.premises_first, List.mem_map] at hq
  rcases hq with ⟨p, hp, rfl⟩
  refine mono_ctx ?_ (hprems p hp)
  intro s hs
  exact Or.inl (Set.mem_iUnion₂.mpr ⟨p, hp, hs⟩)

/-- Higher-level rule step with per-premise hypotheses `Γ_i ∪ Σ_i` (`main.tex:216-225`). -/
theorem of_higher {A : AtomicSystem Atom} {r : AtomicRule Atom}
    {Γs : (List (AtomicRule Atom) × Atom) → Set (AtomicRule Atom)}
    (hr : r ∈ A)
    (hprems : ∀ p ∈ r.premises, Derives A (Γs p ∪ {s | s ∈ p.1}) p.2) :
    Derives A (⋃ p ∈ r.premises, Γs p) r.conclusion := by
  refine Derives.step r (Or.inl hr) ?_
  intro p hp
  refine mono_ctx ?_ (hprems p hp)
  intro s hs
  rcases hs with hΓ | hD
  · exact Or.inl (Set.mem_iUnion₂.mpr ⟨p, hp, hΓ⟩)
  · exact Or.inr hD

/-- Open hypotheses `Γ` behave identically to rules added to the atomic system `A`. -/
theorem derives_union_iff {A Γ Δ : AtomicSystem Atom} {c : Atom} :
    Derives (A ∪ Γ) Δ c ↔ Derives A (Γ ∪ Δ) c := by
  constructor
  · intro h
    induction h with
    | step r hr _ ih =>
      refine Derives.step r ?_ (fun p hp ↦ ?_)
      · rcases hr with (hA | hΓ) | hΔ
        · exact Or.inl hA
        · exact Or.inr (Or.inl hΓ)
        · exact Or.inr (Or.inr hΔ)
      · rw [Set.union_assoc]
        exact ih p hp
  · intro h
    have hgen : ∀ {Θ : Set (AtomicRule Atom)} {c : Atom},
        Derives A Θ c → ∀ Δ, Θ = Γ ∪ Δ → Derives (A ∪ Γ) Δ c := by
      intro Θ c hd
      induction hd with
      | step r hr _ ih =>
        intro Δ hΘ
        subst hΘ
        refine Derives.step r ?_ (fun p hp ↦ ?_)
        · rcases hr with hA | (hΓ | hΔ)
          · exact Or.inl (Or.inl hA)
          · exact Or.inl (Or.inr hΓ)
          · exact Or.inr hΔ
        · exact ih p hp (Δ ∪ {s | s ∈ p.1}) (by rw [Set.union_assoc])
    exact hgen h Δ rfl

/-- Equivalence between derivability from hypotheses `Γ` in `A` and closed derivability in
`A ∪ Γ`. -/
theorem derives_iff_union {A Γ : AtomicSystem Atom} {c : Atom} :
    Derives A Γ c ↔ Derives (A ∪ Γ) ∅ c := by
  rw [derives_union_iff, Set.union_empty]

/-- Rule admissibility (cut): if every rule `r ∈ B` is admissible across all hypothesis extensions
of `A`, then any atom derivable in `A ∪ B` is already derivable in `A`. -/
theorem of_admissible {A B : AtomicSystem Atom}
    (hadm : ∀ r ∈ B, ∀ Δ : Set (AtomicRule Atom),
      (∀ p ∈ r.premises, Derives A (Δ ∪ {s | s ∈ p.1}) p.2) → Derives A Δ r.conclusion)
    {Γ : Set (AtomicRule Atom)} {c : Atom} (h : Derives (A ∪ B) Γ c) :
    Derives A Γ c := by
  induction h with
  | step r hr _ ih =>
    rcases hr with (hA | hB) | hΓ
    · exact Derives.step r (Or.inl hA) ih
    · exact hadm r hB _ ih
    · exact Derives.step r (Or.inr hΓ) ih

/-- Compactness of atomic derivations: every derivation uses only finitely many rules from `A`. -/
theorem exists_finite {A : AtomicSystem Atom} {Γ : Set (AtomicRule Atom)} {c : Atom}
    (h : Derives A Γ c) :
    ∃ F : Set (AtomicRule Atom), F.Finite ∧ F ⊆ A ∧ Derives F Γ c := by
  classical
  induction h with
  | @step Γ' r hr _ ih =>
    have hex : ∀ p : {p // p ∈ r.premises},
        ∃ F : Set (AtomicRule Atom),
          F.Finite ∧ F ⊆ A ∧ Derives F (Γ' ∪ {s | s ∈ p.1.1}) p.1.2 :=
      fun p ↦ ih p.1 p.2
    choose F hFfin hFsub hFder using hex
    let Fsub : Set (AtomicRule Atom) := ⋃ p : {p // p ∈ r.premises}, F p
    have hFsub_fin : Fsub.Finite := by
      have : Finite {p // p ∈ r.premises} := Finite.of_fintype _
      exact Set.finite_iUnion hFfin
    have hFsub_sub : Fsub ⊆ A := Set.iUnion_subset hFsub
    rcases hr with hA | hΓ
    · refine ⟨insert r Fsub, hFsub_fin.insert r, Set.insert_subset hA hFsub_sub, ?_⟩
      refine Derives.step r (Or.inl (Set.mem_insert r Fsub)) fun p hp ↦ ?_
      exact mono_system ((Set.subset_iUnion F ⟨p, hp⟩).trans (Set.subset_insert r Fsub))
        (hFder ⟨p, hp⟩)
    · refine ⟨Fsub, hFsub_fin, hFsub_sub, ?_⟩
      refine Derives.step r (Or.inr hΓ) fun p hp ↦ ?_
      exact mono_system (Set.subset_iUnion F ⟨p, hp⟩) (hFder ⟨p, hp⟩)

/-- Every closed derivation in a first-level system stays inside any set of atoms closed under all
rules of the system. -/
theorem mem_of_closed_basis1 {A : AtomicSystem Atom}
    (hA : ∀ r ∈ A, r.HasLevel 1) {S : Set Atom}
    (hclosed : ∀ r ∈ A, (∀ p ∈ r.premises, p.2 ∈ S) → r.conclusion ∈ S)
    {c : Atom} (h : Derives A ∅ c) : c ∈ S := by
  have hgen : ∀ {Γ : Set (AtomicRule Atom)} {c : Atom},
      Derives A Γ c → Γ = ∅ → c ∈ S := by
    intro Γ c hd
    induction hd with
    | step r hr _ ih =>
      intro hΓ
      subst hΓ
      rcases hr with hrA | hrEmpty
      · apply hclosed r hrA
        intro p hp
        have hp1 : p.1 = [] := (AtomicRule.hasLevel_one_iff r).mp (hA r hrA) p hp
        apply ih p hp
        simp [hp1]
      · cases hrEmpty
  exact hgen h rfl

end Derives

/-- A basis is a set of atomic systems (Definition "Basis", `main.tex:232-234`). -/
abbrev Basis (Atom : Type u) := Set (AtomicSystem Atom)

/-- Base-extension $\mathscr{Y} \supseteq_{\mathfrak{B}} \mathscr{X}$ relative to a basis
$\mathfrak{B}$ (Definition "Base-extension", `main.tex:236-243`). -/
structure BaseExtends {Atom : Type u} (𝔖 : Basis Atom) (X Y : AtomicSystem Atom) : Prop where
  /-- The base `X` belongs to the basis `𝔖`. -/
  left_mem : X ∈ 𝔖
  /-- The extension `Y` belongs to the basis `𝔖`. -/
  right_mem : Y ∈ 𝔖
  /-- Every rule of `X` belongs to `Y`. -/
  subset : X ⊆ Y

/-- Characterization of `BaseExtends`. -/
theorem baseExtends_iff {Atom : Type u} {𝔖 : Basis Atom} {X Y : AtomicSystem Atom} :
    BaseExtends 𝔖 X Y ↔ X ∈ 𝔖 ∧ Y ∈ 𝔖 ∧ X ⊆ Y :=
  ⟨fun h ↦ ⟨h.left_mem, h.right_mem, h.subset⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Reflexivity of base-extension on bases in `𝔖`. -/
theorem BaseExtends.refl {Atom : Type u} {𝔖 : Basis Atom} {X : AtomicSystem Atom}
    (hX : X ∈ 𝔖) : BaseExtends 𝔖 X X :=
  ⟨hX, hX, Set.Subset.rfl⟩

/-- Transitivity of base-extension. -/
theorem BaseExtends.trans {Atom : Type u} {𝔖 : Basis Atom} {X Y Z : AtomicSystem Atom}
    (hXY : BaseExtends 𝔖 X Y) (hYZ : BaseExtends 𝔖 Y Z) : BaseExtends 𝔖 X Z :=
  ⟨hXY.left_mem, hYZ.right_mem, hXY.subset.trans hYZ.subset⟩

/-- Antisymmetry of base-extension. -/
theorem BaseExtends.antisymm {Atom : Type u} {𝔖 : Basis Atom} {X Y : AtomicSystem Atom}
    (hXY : BaseExtends 𝔖 X Y) (hYX : BaseExtends 𝔖 Y X) : X = Y :=
  Set.Subset.antisymm hXY.subset hYX.subset

/-- The basis $\mathfrak{B}_1$ of zeroth- and first-level atomic systems (`main.tex:247`). -/
def basis1 (Atom : Type u) : Basis Atom :=
  {A | ∀ r ∈ A, r.HasLevel 1}

/-- The basis $\mathfrak{B}_2$ of zeroth-, first-, and second-level atomic systems
(`main.tex:248`). -/
def basis2 (Atom : Type u) : Basis Atom :=
  {A | ∀ r ∈ A, r.HasLevel 2}

/-- The basis $\mathfrak{B}_\omega$ comprising all atomic systems (`main.tex:249`). -/
def basisOmega (Atom : Type u) : Basis Atom := Set.univ

/-- Membership characterization for `basis1`. -/
theorem mem_basis1_iff {Atom : Type u} {A : AtomicSystem Atom} :
    A ∈ basis1 Atom ↔ ∀ r ∈ A, r.HasLevel 1 := Iff.rfl

/-- Membership characterization for `basis2`. -/
theorem mem_basis2_iff {Atom : Type u} {A : AtomicSystem Atom} :
    A ∈ basis2 Atom ↔ ∀ r ∈ A, r.HasLevel 2 := Iff.rfl

@[simp]
theorem mem_basisOmega {Atom : Type u} (A : AtomicSystem Atom) :
    A ∈ basisOmega Atom := trivial

/-- The empty atomic system belongs to `basis1`. -/
theorem empty_mem_basis1 {Atom : Type u} : (∅ : AtomicSystem Atom) ∈ basis1 Atom := by
  intro r hr; cases hr

/-- The empty atomic system belongs to `basis2`. -/
theorem empty_mem_basis2 {Atom : Type u} : (∅ : AtomicSystem Atom) ∈ basis2 Atom := by
  intro r hr; cases hr

/-- Every first-level atomic system is also a second-level atomic system. -/
theorem basis1_subset_basis2 {Atom : Type u} : basis1 Atom ⊆ basis2 Atom :=
  fun _ hA r hr ↦ AtomicRule.hasLevel_mono (by omega) (hA r hr)

/-- Every second-level atomic system belongs to `basisOmega`. -/
theorem basis2_subset_basisOmega {Atom : Type u} : basis2 Atom ⊆ basisOmega Atom :=
  Set.subset_univ _

/-- `basis1` is closed under union. -/
theorem union_mem_basis1 {Atom : Type u} {A B : AtomicSystem Atom}
    (hA : A ∈ basis1 Atom) (hB : B ∈ basis1 Atom) : A ∪ B ∈ basis1 Atom := by
  intro r hr
  exact hr.elim (hA r) (hB r)

/-- `basis2` is closed under union. -/
theorem union_mem_basis2 {Atom : Type u} {A B : AtomicSystem Atom}
    (hA : A ∈ basis2 Atom) (hB : B ∈ basis2 Atom) : A ∪ B ∈ basis2 Atom := by
  intro r hr
  exact hr.elim (hA r) (hB r)

/-- Adding a zeroth-level rule preserves membership in `basis1`. -/
theorem insert_zeroth_mem_basis1 {Atom : Type u} {A : AtomicSystem Atom}
    (hA : A ∈ basis1 Atom) (p : Atom) :
    insert (AtomicRule.zeroth p) A ∈ basis1 Atom := by
  intro r hr
  rcases hr with rfl | hrA
  · exact AtomicRule.hasLevel_zeroth 1 p
  · exact hA r hrA

/-- Adding a zeroth-level rule preserves membership in `basis2`. -/
theorem insert_zeroth_mem_basis2 {Atom : Type u} {A : AtomicSystem Atom}
    (hA : A ∈ basis2 Atom) (p : Atom) :
    insert (AtomicRule.zeroth p) A ∈ basis2 Atom := by
  intro r hr
  rcases hr with rfl | hrA
  · exact AtomicRule.hasLevel_zeroth 2 p
  · exact hA r hrA

/-! ### Reduction from $\mathfrak{B}_\omega$ to $\mathfrak{B}_2$ (`main.tex:252`) -/

/-- The second-level activation rule associated with an arbitrary atomic rule `r` over the
extended atom type `Atom ⊕ AtomicRule Atom`: from the fresh code atom `Sum.inr r` and
premise derivations discharging the fresh code atoms of each `p.1`, conclude `Sum.inl r.conclusion`.
-/
def activationRule {Atom : Type u} (r : AtomicRule Atom) :
    AtomicRule (Atom ⊕ AtomicRule Atom) :=
  .mk (([], Sum.inr r) ::
    r.premises.map fun p ↦ (p.1.map fun s ↦ AtomicRule.zeroth (Sum.inr s), Sum.inl p.2))
    (Sum.inl r.conclusion)

/-- Every activation rule is a second-level atomic rule. -/
theorem activationRule_hasLevel_two {Atom : Type u} (r : AtomicRule Atom) :
    (activationRule r).HasLevel 2 := by
  rw [AtomicRule.hasLevel_add_two_iff 0]
  intro p hp s hs
  simp only [activationRule, AtomicRule.premises_mk, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨q, _, rfl⟩
  · cases hs
  · simp only [List.mem_map] at hs
    rcases hs with ⟨t, _, rfl⟩
    exact AtomicRule.hasLevel_zeroth 0 (Sum.inr t)

/-- Given an arbitrary atomic system `B ∈ basisOmega Atom`, construct a second-level atomic system
`reduceToBasis2 B ∈ basis2 (Atom ⊕ AtomicRule Atom)` using a fresh atom `Sum.inr r` for each rule
`r` (`main.tex:252`, citing Stafford et al.). -/
def reduceToBasis2 {Atom : Type u} (B : AtomicSystem Atom) :
    AtomicSystem (Atom ⊕ AtomicRule Atom) :=
  {AtomicRule.zeroth (Sum.inr r) | r ∈ B} ∪ Set.range activationRule

/-- `reduceToBasis2 B` always belongs to the second-level basis $\mathfrak{B}_2$
(`main.tex:252`). -/
theorem reduceToBasis2_mem_basis2 {Atom : Type u} (B : AtomicSystem Atom) :
    reduceToBasis2 B ∈ basis2 (Atom ⊕ AtomicRule Atom) := by
  intro r hr
  rcases hr with ⟨s, _, rfl⟩ | ⟨s, rfl⟩
  · exact AtomicRule.hasLevel_zeroth 2 (Sum.inr s)
  · exact activationRule_hasLevel_two s

private theorem derives_reduceToBasis2_mp {Atom : Type u} {B Γ : AtomicSystem Atom} {c : Atom}
    (h : Derives B Γ c) :
    Derives (reduceToBasis2 B) ((fun s ↦ AtomicRule.zeroth (Sum.inr s)) '' Γ) (Sum.inl c) := by
  induction h with
  | step r hr _ ih =>
    refine Derives.step (activationRule r) (Or.inl (Or.inr ⟨r, rfl⟩)) ?_
    intro p hp
    simp only [activationRule, AtomicRule.premises_mk, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · rcases hr with hB | hΓ
      · exact Derives.of_zeroth (Or.inl ⟨r, hB, rfl⟩)
      · exact Derives.of_hyp (Or.inl ⟨r, hΓ, rfl⟩)
    · refine Derives.mono_ctx ?_ (ih q hq)
      intro x hx
      rcases hx with ⟨s, hs, rfl⟩
      rcases hs with hsΓ | hsq
      · exact Or.inl ⟨s, hsΓ, rfl⟩
      · exact Or.inr (List.mem_map.mpr ⟨s, hsq, rfl⟩)

private theorem derives_reduceToBasis2_mpr {Atom : Type u} {B : AtomicSystem Atom}
    {Δ : Set (AtomicRule (Atom ⊕ AtomicRule Atom))} {x : Atom ⊕ AtomicRule Atom}
    (h : Derives (reduceToBasis2 B) Δ x) :
    ∀ Γ : Set (AtomicRule Atom),
      Δ = (fun s ↦ AtomicRule.zeroth (Sum.inr s)) '' Γ →
      Sum.elim (Derives B Γ) (fun r ↦ r ∈ B ∨ r ∈ Γ) x := by
  induction h with
  | step r' hr' _ ih =>
    intro Γ hΔ
    subst hΔ
    rcases hr' with (⟨s, hsB, rfl⟩ | ⟨s, rfl⟩) | ⟨s, hsΓ, rfl⟩
    · rw [AtomicRule.conclusion_zeroth]
      exact Or.inl hsB
    · have hact : s ∈ B ∨ s ∈ Γ :=
        ih ([], Sum.inr s) (by simp [activationRule]) Γ (by simp)
      change Derives B Γ s.conclusion
      refine Derives.step s hact fun q hq ↦ ?_
      exact ih (q.1.map fun t ↦ AtomicRule.zeroth (Sum.inr t), Sum.inl q.2)
        (by
          simp only [activationRule, AtomicRule.premises_mk, List.mem_cons, List.mem_map]
          exact Or.inr ⟨q, hq, rfl⟩)
        (Γ ∪ {t | t ∈ q.1})
        (by
          ext y
          simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
          constructor
          · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
            · exact ⟨t, Or.inl ht, rfl⟩
            · exact ⟨t, Or.inr ht, rfl⟩
          · rintro ⟨t, (ht | ht), rfl⟩
            · exact Or.inl ⟨t, ht, rfl⟩
            · exact Or.inr ⟨t, ht, rfl⟩)
    · rw [AtomicRule.conclusion_zeroth]
      exact Or.inr hsΓ

/-- Conservative simulation of $\mathfrak{B}_\omega$ by $\mathfrak{B}_2$ (`main.tex:252`):
for every atomic system `B ∈ basisOmega Atom` and every atom `p : Atom` in the original language,
`p` is derivable in `B` iff `Sum.inl p` is derivable in the second-level system
`reduceToBasis2 B ∈ basis2 (Atom ⊕ AtomicRule Atom)`. -/
theorem derives_reduceToBasis2_iff {Atom : Type u} (B : AtomicSystem Atom) (p : Atom) :
    Derives (reduceToBasis2 B) ∅ (Sum.inl p) ↔ Derives B ∅ p := by
  constructor
  · intro h
    exact derives_reduceToBasis2_mpr h ∅ (by simp)
  · intro h
    have h' := derives_reduceToBasis2_mp h
    simpa using h'

/-! ### Worked Examples from Sections 1 and 2 (`main.tex:100-115`, `main.tex:160-169`) -/

/-- Atomic propositions for the Aristotle syllogism example (`main.tex:100-115`). -/
inductive AristotleAtom (Individual : Type u) : Type u where
  /-- "`x` is a human" (`H(x)`). -/
  | human (x : Individual)
  /-- "`x` is mortal" (`M(x)`). -/
  | mortal (x : Individual)

/-- Aristotle's knowledge base containing `H(x) / M(x)` for all individuals `x` and the fact
`H(socrates)` (`main.tex:112-116`). -/
def aristotleBase {Individual : Type u} (socrates : Individual) :
    AtomicSystem (AristotleAtom Individual) :=
  {AtomicRule.zeroth (.human socrates)} ∪
    Set.range fun x ↦ AtomicRule.first [.human x] (.mortal x)

/-- Aristotle's knowledge base is a first-level atomic system. -/
theorem aristotleBase_mem_basis1 {Individual : Type u} (socrates : Individual) :
    aristotleBase socrates ∈ basis1 (AristotleAtom Individual) := by
  intro r hr
  rcases hr with rfl | ⟨x, rfl⟩
  · exact AtomicRule.hasLevel_zeroth 1 _
  · exact AtomicRule.hasLevel_first _ _

/-- Aristotle's commitments derive that Socrates is mortal (`main.tex:108-116`). -/
theorem aristotle_mortal_socrates {Individual : Type u} (socrates : Individual) :
    Derives (aristotleBase socrates) ∅ (.mortal socrates) := by
  refine Derives.step
    (AtomicRule.first [AristotleAtom.human socrates] (AristotleAtom.mortal socrates))
    (Or.inl (Or.inr ⟨socrates, rfl⟩)) ?_
  intro p hp
  simp only [AtomicRule.premises_first, List.map_cons, List.map_nil, List.mem_singleton] at hp
  subst hp
  exact Derives.of_zeroth (Or.inl rfl)

/-- Atomic propositions for the Alice/Bob parenthood example (`main.tex:160-169`). -/
inductive ParentAtom : Type where
  /-- "A is a parent of B". -/
  | isParent
  /-- "A is B's father". -/
  | isFather
  /-- "A is B's mother". -/
  | isMother
  /-- "A is older than B". -/
  | isOlder
  deriving DecidableEq

/-- The second-level atomic system from Section 2 (`main.tex:160-169`) relating parenthood,
fatherhood, motherhood, and relative age, together with the fact that A is a parent of B. -/
def parentBase : AtomicSystem ParentAtom :=
  {AtomicRule.zeroth .isParent,
   AtomicRule.first [.isFather] .isOlder,
   AtomicRule.first [.isMother] .isOlder} ∪
    Set.range fun p : ParentAtom ↦
      AtomicRule.mk
        [([], .isParent),
         ([AtomicRule.zeroth .isFather], p),
         ([AtomicRule.zeroth .isMother], p)] p

/-- `parentBase` belongs to the second-level basis `basis2`. -/
theorem parentBase_mem_basis2 : parentBase ∈ basis2 ParentAtom := by
  intro r hr
  rcases hr with (rfl | rfl | rfl) | ⟨p, rfl⟩
  · exact AtomicRule.hasLevel_zeroth 2 _
  · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first _ _)
  · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first _ _)
  · rw [AtomicRule.hasLevel_add_two_iff 0]
    intro q hq s hs
    simp only [AtomicRule.premises_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · cases hs
    · simp only [List.mem_singleton] at hs; subst hs; exact AtomicRule.hasLevel_zeroth 0 _
    · simp only [List.mem_singleton] at hs; subst hs; exact AtomicRule.hasLevel_zeroth 0 _

/-- From `parentBase`, the agent derives that A is older than B (`main.tex:160-169`). -/
theorem alice_older_than_bob : Derives parentBase ∅ .isOlder := by
  let parentRule : AtomicRule ParentAtom :=
    .mk [([], .isParent),
         ([AtomicRule.zeroth .isFather], .isOlder),
         ([AtomicRule.zeroth .isMother], .isOlder)] .isOlder
  refine Derives.step parentRule (Or.inl (Or.inr ⟨.isOlder, rfl⟩)) ?_
  intro q hq
  simp only [parentRule, AtomicRule.premises_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact Derives.of_zeroth (Or.inl (Or.inl rfl))
  · refine Derives.step (AtomicRule.first [ParentAtom.isFather] ParentAtom.isOlder)
      (Or.inl (Or.inl (Or.inr (Or.inl rfl)))) ?_
    intro u hu
    simp only [AtomicRule.premises_first, List.map_cons, List.map_nil, List.mem_singleton] at hu
    subst hu
    exact Derives.of_hyp (Or.inl (Or.inr (by simp)))
  · refine Derives.step (AtomicRule.first [ParentAtom.isMother] ParentAtom.isOlder)
      (Or.inl (Or.inl (Or.inr (Or.inr rfl)))) ?_
    intro u hu
    simp only [AtomicRule.premises_first, List.map_cons, List.map_nil, List.mem_singleton] at hu
    subst hu
    exact Derives.of_hyp (Or.inl (Or.inr (by simp)))

end Papers.arxiv_2503_05355
