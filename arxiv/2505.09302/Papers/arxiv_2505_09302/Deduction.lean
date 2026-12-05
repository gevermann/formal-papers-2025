module

/- Source paper attribution (adapted work):
   Adapted from José Luis Castiglioni, Rodolfo C. Ertola-Biraben
   (https://arxiv.org/abs/2505.09302); copyright (c) 2025 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md.
-/

public import Papers.arxiv_2505_09302.Syntax


/-!
# Gentzen Natural Deduction for $\mathbf{ID}_3$ and Modality Calculus (Section 2)

Formalizes Section 2 (and the constant-domain schema from Section 3.2) of Castiglioni and
Ertola-Biraben (`arXiv:2505.09302`):

1. **Natural deduction for $\mathbf{ID}_3$ (`FinDerives`, `Derives`)**:
   Conjunction, disjunction, intuitionistic negation, dual intuitionistic negation $D$ (`(DI)`,
   `(DE)`), Stone `(S)`, co-Stone `(cS)`, Regularity `(Reg)`, first-order quantifier rules with
   cofinite freshness, and the constant-domain schema $\forall x(\alpha \lor Qx) \vdash
   \alpha \lor \forall x Qx$ (`Section 3.2`, line 680).
2. **Derived rules and modality calculus (`Section 2`)**:
   Equivalent rules `(S')`, `(cS')`, `(DE')`, double negation for $D$ (`lemma_DND`, `\label{DND}`),
   even/odd positive and negative modality string reduction (`modality_chain_neg`,
   `modality_chain_dualNeg`), and contraposition/congruence (`prop_SD_i`, `prop_SD_ii`,
   `prop_SD_iii`, `\label{SD}`).
3. **Alpha-equivalence and bijective variable transport (`FinDerives.mapVarsEquiv`)**:
   Used both for Proposition 1(iii) and for fresh witness renaming in completeness proofs.

## Main declarations

- `Papers.«arxiv-2505.09302».FinDerives`, `Papers.«arxiv-2505.09302».Derives`
- `Papers.«arxiv-2505.09302».derives_rule_S'`, `Papers.«arxiv-2505.09302».derives_rule_cS'`,
  `Papers.«arxiv-2505.09302».derives_rule_DE'`
- `Papers.«arxiv-2505.09302».lemma_DND`, `Papers.«arxiv-2505.09302».modality_chain_neg`,
  `Papers.«arxiv-2505.09302».modality_chain_dualNeg`
- `Papers.«arxiv-2505.09302».prop_SD_i`, `Papers.«arxiv-2505.09302».prop_SD_ii`,
  `Papers.«arxiv-2505.09302».prop_SD_iii`, `Papers.«arxiv-2505.09302».FinDerives.mapVarsEquiv`

## Source correspondence

- `Rough_sets_semantics_for_a_three-valued_logic.tex`
  (`arXiv:2505.09302`):
  - Section 2 (lines 93–355): `FinDerives`, `Derives`, `lemma_DND` (`\label{DND}`),
    `modality_chain_neg`, `modality_chain_dualNeg`, `prop_SD_i`, `prop_SD_ii`, `prop_SD_iii`
    (`\label{SD}`).
  - Section 3.2 (line 680): constant-domain schema `FinDerives.constDomain`.
-/

@[expose] public section

namespace Papers.arxiv_2505_09302

universe u v

/-! ### Gentzen natural deduction for `ID_3` (Section 2) -/

section ID3Deduction
variable {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var] [Infinite Var]

/-- Finite-context Gentzen natural deduction derivability `Δ ⊢ α` for the first-order logic
$\mathbf{ID}_3$ (`Section 2`, lines 93–355, and `Section 3.2`, line 680). -/
inductive FinDerives : List (Formula Rel Var) → Formula Rel Var → Prop
  /-- Hypothesis rule `α ∈ Δ ⟹ Δ ⊢ α`. -/
  | hyp {Δ : List (Formula Rel Var)} {α : Formula Rel Var} (h : α ∈ Δ) : FinDerives Δ α
  /-- Conjunction introduction `(∧I)`. -/
  | andIntro {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ α → FinDerives Δ β → FinDerives Δ (.and α β)
  /-- Left conjunction elimination `(∧E_l)`. -/
  | andElimLeft {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ (.and α β) → FinDerives Δ α
  /-- Right conjunction elimination `(∧E_r)`. -/
  | andElimRight {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ (.and α β) → FinDerives Δ β
  /-- Left disjunction introduction `(∨I_l)`. -/
  | orIntroLeft {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ α → FinDerives Δ (.or α β)
  /-- Right disjunction introduction `(∨I_r)`. -/
  | orIntroRight {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ β → FinDerives Δ (.or α β)
  /-- Disjunction elimination `(∨E)`. -/
  | orElim {Δ : List (Formula Rel Var)} {α β γ : Formula Rel Var} :
      FinDerives Δ (.or α β) → FinDerives (α :: Δ) γ → FinDerives (β :: Δ) γ →
      FinDerives Δ γ
  /-- Intuitionistic negation introduction `(¬I)`. -/
  | negIntro {Δ : List (Formula Rel Var)} {α : Formula Rel Var} :
      FinDerives (α :: Δ) .bot → FinDerives Δ (.neg α)
  /-- Intuitionistic negation elimination `(¬E)`. -/
  | negElim {Δ : List (Formula Rel Var)} {α : Formula Rel Var} :
      FinDerives Δ α → FinDerives Δ (.neg α) → FinDerives Δ .bot
  /-- Ex absurdo sequitur quodlibet `(EASQ)`. -/
  | easq {Δ : List (Formula Rel Var)} {α : Formula Rel Var} :
      FinDerives Δ .bot → FinDerives Δ α
  /-- Dual negation introduction `(DI)`: `⊢ α ∨ Dα`. -/
  | dualNegIntro {Δ : List (Formula Rel Var)} {α : Formula Rel Var} :
      FinDerives Δ (.or α (.dualNeg α))
  /-- Dual negation elimination `(DE)`: from `Dα` and theorem `[] ⊢ α ∨ β`, deduce `β`. -/
  | dualNegElim {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ (.dualNeg α) → FinDerives [] (.or α β) → FinDerives Δ β
  /-- Stone axiom `(S)`: `⊢ ¬α ∨ ¬¬α`. -/
  | stone {Δ : List (Formula Rel Var)} {α : Formula Rel Var} :
      FinDerives Δ (.or (.neg α) (.neg (.neg α)))
  /-- Co-Stone rule `(cS)`: `Dα` and `DDα` derive `⊥`. -/
  | coStone {Δ : List (Formula Rel Var)} {α : Formula Rel Var} :
      FinDerives Δ (.dualNeg α) → FinDerives Δ (.dualNeg (.dualNeg α)) → FinDerives Δ .bot
  /-- Regularity rule `(Reg)`: `α` and `Dα` derive `β ∨ ¬β`. -/
  | reg {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ α → FinDerives Δ (.dualNeg α) → FinDerives Δ (.or β (.neg β))
  /-- Universal introduction `(∀I)` with cofinite freshness. -/
  | allIntro {Δ : List (Formula Rel Var)} {x : Var} {α : Formula Rel Var} (S : Finset Var) :
      (∀ y ∉ S, FinDerives Δ (α.subst x y)) → FinDerives Δ (.all x α)
  /-- Universal elimination `(∀E)`. -/
  | allElim {Δ : List (Formula Rel Var)} {x y : Var} {α : Formula Rel Var} :
      FinDerives Δ (.all x α) → FinDerives Δ (α.subst x y)
  /-- Existential introduction `(∃I)`. -/
  | exIntro {Δ : List (Formula Rel Var)} {x y : Var} {α : Formula Rel Var} :
      FinDerives Δ (α.subst x y) → FinDerives Δ (.ex x α)
  /-- Existential elimination `(∃E)` with cofinite freshness. -/
  | exElim {Δ : List (Formula Rel Var)} {x : Var} {α γ : Formula Rel Var} (S : Finset Var) :
      FinDerives Δ (.ex x α) →
      (∀ y ∉ S, FinDerives (α.subst x y :: Δ) γ) →
      FinDerives Δ γ
  /-- Constant-domain schema `∀ x (α ∨ Q) ⊢ α ∨ ∀ x Q` when `x ∉ α.freeVars` (line 680). -/
  | constDomain {Δ : List (Formula Rel Var)} {x : Var} {α Q : Formula Rel Var}
      (hx : x ∉ α.freeVars) :
      FinDerives Δ (.all x (.or α Q)) → FinDerives Δ (.or α (.all x Q))
  /-- Constant-domain double-negation shift `∀ x ¬¬α ⊢ ¬¬∀ x α` (`MCTN`, Theorem 1). -/
  | doubleNegShift {Δ : List (Formula Rel Var)} {x : Var} {α : Formula Rel Var} :
      FinDerives Δ (.all x (.neg (.neg α))) → FinDerives Δ (.neg (.neg (.all x α)))
  /-- Dual-negation disjunction rule `Dα, Dβ ⊢ D(α ∨ β)` (`MCTN`, Section 5 completeness). -/
  | dualNegOr {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ (.dualNeg α) → FinDerives Δ (.dualNeg β) → FinDerives Δ (.dualNeg (.or α β))
  /-- Constant-domain dual-negation shift `∀ x Dα ⊢ D(∃ x α)` (`MCTN`, Section 5 completeness). -/
  | dualNegShift {Δ : List (Formula Rel Var)} {x : Var} {α : Formula Rel Var} :
      FinDerives Δ (.all x (.dualNeg α)) → FinDerives Δ (.dualNeg (.ex x α))

/-- General set-context derivability `Γ ⊢ α` in $\mathbf{ID}_3$ (`Section 2`, line 263), defined by
the existence of a finite list of assumptions `Δ ⊆ Γ` deriving `α`. -/
def Derives (Γ : Set (Formula Rel Var)) (α : Formula Rel Var) : Prop :=
  ∃ Δ : List (Formula Rel Var), (∀ φ ∈ Δ, φ ∈ Γ) ∧ FinDerives Δ α

/-- Monotonicity (weakening) of `FinDerives` along finite context inclusions. -/
theorem FinDerives.weaken {Δ₁ Δ₂ : List (Formula Rel Var)} (hsub : ∀ φ ∈ Δ₁, φ ∈ Δ₂)
    {α : Formula Rel Var} (h : FinDerives Δ₁ α) : FinDerives Δ₂ α := by
  induction h generalizing Δ₂ with
  | hyp hm => exact .hyp (hsub _ hm)
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ hsub) (ih₂ hsub)
  | andElimLeft _ ih => exact .andElimLeft (ih hsub)
  | andElimRight _ ih => exact .andElimRight (ih hsub)
  | orIntroLeft _ ih => exact .orIntroLeft (ih hsub)
  | orIntroRight _ ih => exact .orIntroRight (ih hsub)
  | orElim _ _ _ ih₁ ih₂ ih₃ =>
    have hcons {α₀ : Formula Rel Var} {Δ₀ Δ₃ : List (Formula Rel Var)}
        (h : ∀ φ ∈ Δ₀, φ ∈ Δ₃) : ∀ φ ∈ α₀ :: Δ₀, φ ∈ α₀ :: Δ₃ := by
      intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h _ hφ')
    exact .orElim (ih₁ hsub) (ih₂ (hcons hsub)) (ih₃ (hcons hsub))
  | negIntro _ ih =>
    refine .negIntro (ih fun φ hφ ↦ ?_)
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub _ hφ')
  | negElim _ _ ih₁ ih₂ => exact .negElim (ih₁ hsub) (ih₂ hsub)
  | easq _ ih => exact .easq (ih hsub)
  | dualNegIntro => exact .dualNegIntro
  | dualNegElim _ h₀ ih _ => exact .dualNegElim (ih hsub) h₀
  | stone => exact .stone
  | coStone _ _ ih₁ ih₂ => exact .coStone (ih₁ hsub) (ih₂ hsub)
  | reg _ _ ih₁ ih₂ => exact .reg (ih₁ hsub) (ih₂ hsub)
  | allIntro S _ ih => exact .allIntro S fun y hy ↦ ih y hy hsub
  | allElim _ ih => exact .allElim (ih hsub)
  | exIntro _ ih => exact .exIntro (ih hsub)
  | exElim S _ _ ih₁ ih₂ =>
    refine .exElim S (ih₁ hsub) fun y hy ↦ ih₂ y hy fun φ hφ ↦ ?_
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub _ hφ')
  | constDomain hx _ ih => exact .constDomain hx (ih hsub)
  | doubleNegShift _ ih => exact .doubleNegShift (ih hsub)
  | dualNegOr _ _ ih₁ ih₂ => exact .dualNegOr (ih₁ hsub) (ih₂ hsub)
  | dualNegShift _ ih => exact .dualNegShift (ih hsub)

/-- Generalized cut admissibility along context maps `∀ φ ∈ Δ₁, φ = α ∨ φ ∈ Δ₂`. -/
private theorem FinDerives.cutGeneral {Δ₁ Δ₂ : List (Formula Rel Var)} {α β : Formula Rel Var}
    (hsub : ∀ φ ∈ Δ₁, φ = α ∨ φ ∈ Δ₂) (h₁ : FinDerives Δ₂ α) (h₂ : FinDerives Δ₁ β) :
    FinDerives Δ₂ β := by
  induction h₂ generalizing Δ₂ with
  | hyp hm =>
    rcases hsub _ hm with rfl | hm'
    · exact h₁
    · exact .hyp hm'
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ hsub h₁) (ih₂ hsub h₁)
  | andElimLeft _ ih => exact .andElimLeft (ih hsub h₁)
  | andElimRight _ ih => exact .andElimRight (ih hsub h₁)
  | orIntroLeft _ ih => exact .orIntroLeft (ih hsub h₁)
  | orIntroRight _ ih => exact .orIntroRight (ih hsub h₁)
  | @orElim _ α₀ β₀ _ _ _ _ ih₁ ih₂ ih₃ =>
    refine .orElim (ih₁ hsub h₁)
      (ih₂ (fun φ hφ ↦ ?_) (h₁.weaken fun _ h ↦ List.mem_cons_of_mem _ h))
      (ih₃ (fun φ hφ ↦ ?_) (h₁.weaken fun _ h ↦ List.mem_cons_of_mem _ h))
    · rcases List.mem_cons.mp hφ with rfl | hm
      · exact Or.inr List.mem_cons_self
      · exact (hsub φ hm).imp_right (List.mem_cons_of_mem _)
    · rcases List.mem_cons.mp hφ with rfl | hm
      · exact Or.inr List.mem_cons_self
      · exact (hsub φ hm).imp_right (List.mem_cons_of_mem _)
  | @negIntro _ α₀ _ ih =>
    refine .negIntro (ih (fun φ hφ ↦ ?_) (h₁.weaken fun _ h ↦ List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp hφ with rfl | hm
    · exact Or.inr List.mem_cons_self
    · exact (hsub φ hm).imp_right (List.mem_cons_of_mem _)
  | negElim _ _ ih₁ ih₂ => exact .negElim (ih₁ hsub h₁) (ih₂ hsub h₁)
  | easq _ ih => exact .easq (ih hsub h₁)
  | dualNegIntro => exact .dualNegIntro
  | dualNegElim _ h₀ ih _ => exact .dualNegElim (ih hsub h₁) h₀
  | stone => exact .stone
  | coStone _ _ ih₁ ih₂ => exact .coStone (ih₁ hsub h₁) (ih₂ hsub h₁)
  | reg _ _ ih₁ ih₂ => exact .reg (ih₁ hsub h₁) (ih₂ hsub h₁)
  | allIntro S _ ih => exact .allIntro S fun y hy ↦ ih y hy hsub h₁
  | allElim _ ih => exact .allElim (ih hsub h₁)
  | exIntro _ ih => exact .exIntro (ih hsub h₁)
  | @exElim _ x α₀ γ S _ _ ih₁ ih₂ =>
    refine .exElim S (ih₁ hsub h₁) fun y hy ↦
      ih₂ y hy (fun φ hφ ↦ ?_) (h₁.weaken fun _ h ↦ List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp hφ with rfl | hm
    · exact Or.inr List.mem_cons_self
    · exact (hsub φ hm).imp_right (List.mem_cons_of_mem _)
  | constDomain hx _ ih => exact .constDomain hx (ih hsub h₁)
  | doubleNegShift _ ih => exact .doubleNegShift (ih hsub h₁)
  | dualNegOr _ _ ih₁ ih₂ => exact .dualNegOr (ih₁ hsub h₁) (ih₂ hsub h₁)
  | dualNegShift _ ih => exact .dualNegShift (ih hsub h₁)

/-- Cut (admissibility of substituting a derivation) for `FinDerives`. -/
theorem FinDerives.cut {Δ : List (Formula Rel Var)} {α β : Formula Rel Var}
    (h₁ : FinDerives Δ α) (h₂ : FinDerives (α :: Δ) β) : FinDerives Δ β :=
  FinDerives.cutGeneral (fun _ hφ ↦ List.mem_cons.mp hφ) h₁ h₂

private theorem FinDerives.weakenSingleton {Δ : List (Formula Rel Var)} {ψ φ : Formula Rel Var}
    (hψ : ψ ∈ Δ) (h : FinDerives [ψ] φ) : FinDerives Δ φ :=
  h.weaken fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hψ

/-- Monotonicity of `Derives` along set inclusions. -/
theorem Derives.weaken {Γ₁ Γ₂ : Set (Formula Rel Var)} (hsub : Γ₁ ⊆ Γ₂)
    {α : Formula Rel Var} : Derives Γ₁ α → Derives Γ₂ α
  | ⟨Δ, hΔ, hd⟩ => ⟨Δ, fun φ hφ ↦ hsub (hΔ φ hφ), hd⟩

/-- Cut rule for `Derives`. -/
theorem Derives.cut {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var}
    (h₁ : Derives Γ α) (h₂ : Derives (insert α Γ) β) : Derives Γ β := by
  classical
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  let Δ := Δ₁ ++ Δ₂.filter (fun φ ↦ decide (φ ≠ α))
  refine ⟨Δ, ?_, ?_⟩
  · intro φ hφ
    rcases List.mem_append.mp hφ with hφ | hφ
    · exact hΔ₁ φ hφ
    · rw [List.mem_filter, decide_eq_true_eq] at hφ
      exact (Set.mem_insert_iff.mp (hΔ₂ φ hφ.1)).resolve_left hφ.2
  · have hd₁' : FinDerives Δ α := hd₁.weaken fun φ hφ ↦ List.mem_append_left _ hφ
    have hd₂' : FinDerives (α :: Δ) β := by
      refine hd₂.weaken fun φ hφ ↦ ?_
      by_cases hφα : φ = α
      · subst hφα; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
        rw [List.mem_filter, decide_eq_true_eq]; exact ⟨hφ, hφα⟩
    exact hd₁'.cut hd₂'

/-- Empty-context `Derives ∅ α` coincides with `FinDerives [] α`. -/
theorem derives_empty_iff {α : Formula Rel Var} :
    Derives (∅ : Set (Formula Rel Var)) α ↔ FinDerives [] α := by
  constructor
  · rintro ⟨Δ, hΔ, hd⟩
    exact hd.weaken fun φ hφ ↦ False.elim (hΔ φ hφ)
  · exact fun hd ↦ ⟨[], ⟨(fun _ h ↦ nomatch h), hd⟩⟩

theorem Derives.hyp {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} (h : α ∈ Γ) :
    Derives Γ α :=
  ⟨[α], ⟨fun _ hφ ↦ (List.mem_singleton.mp hφ) ▸ h, .hyp List.mem_cons_self⟩⟩
theorem Derives.andIntro {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var}
    (h₁ : Derives Γ α) (h₂ : Derives Γ β) : Derives Γ (.and α β) := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, ⟨fun φ hφ ↦ ?_,
    .andIntro (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩⟩
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact hΔ₁ φ hφ
  · exact hΔ₂ φ hφ
theorem Derives.andElimLeft {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var} :
    Derives Γ (.and α β) → Derives Γ α
  | ⟨Δ, hΔ, hd⟩ => ⟨Δ, ⟨hΔ, .andElimLeft hd⟩⟩
theorem Derives.andElimRight {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var} :
    Derives Γ (.and α β) → Derives Γ β
  | ⟨Δ, hΔ, hd⟩ => ⟨Δ, ⟨hΔ, .andElimRight hd⟩⟩
theorem Derives.orIntroLeft {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var} :
    Derives Γ α → Derives Γ (.or α β)
  | ⟨Δ, hΔ, hd⟩ => ⟨Δ, ⟨hΔ, .orIntroLeft hd⟩⟩
theorem Derives.orIntroRight {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var} :
    Derives Γ β → Derives Γ (.or α β)
  | ⟨Δ, hΔ, hd⟩ => ⟨Δ, ⟨hΔ, .orIntroRight hd⟩⟩
theorem Derives.orElim {Γ : Set (Formula Rel Var)} {α β γ : Formula Rel Var}
    (h₁ : Derives Γ (.or α β)) (h₂ : Derives (insert α Γ) γ) (h₃ : Derives (insert β Γ) γ) :
    Derives Γ γ := by
  classical
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  rcases h₃ with ⟨Δ₃, hΔ₃, hd₃⟩
  let Δ := Δ₁ ++ Δ₂.filter (fun φ ↦ decide (φ ≠ α)) ++ Δ₃.filter (fun φ ↦ decide (φ ≠ β))
  refine ⟨Δ, ⟨?_, ?_⟩⟩
  · intro φ hφ
    rcases List.mem_append.mp hφ with hφ | hφ
    · rcases List.mem_append.mp hφ with hφ | hφ
      · exact hΔ₁ φ hφ
      · rw [List.mem_filter, decide_eq_true_eq] at hφ
        exact (Set.mem_insert_iff.mp (hΔ₂ φ hφ.1)).resolve_left hφ.2
    · rw [List.mem_filter, decide_eq_true_eq] at hφ
      exact (Set.mem_insert_iff.mp (hΔ₃ φ hφ.1)).resolve_left hφ.2
  · refine .orElim
      (hd₁.weaken fun φ hφ ↦ List.mem_append_left _ (List.mem_append_left _ hφ))
      (hd₂.weaken fun φ hφ ↦ ?_) (hd₃.weaken fun φ hφ ↦ ?_)
    · by_cases hφα : φ = α
      · subst hφα; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_))
        rw [List.mem_filter, decide_eq_true_eq]; exact ⟨hφ, hφα⟩
    · by_cases hφβ : φ = β
      · subst hφβ; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
        rw [List.mem_filter, decide_eq_true_eq]; exact ⟨hφ, hφβ⟩

theorem Derives.negIntro {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives (insert α Γ) .bot) : Derives Γ (.neg α) := by
  classical
  rcases h with ⟨Δ, hΔ, hd⟩
  refine ⟨Δ.filter (fun φ ↦ decide (φ ≠ α)), ⟨?_, .negIntro (hd.weaken fun φ hφ ↦ ?_)⟩⟩
  · intro φ hφ
    rw [List.mem_filter, decide_eq_true_eq] at hφ
    exact (Set.mem_insert_iff.mp (hΔ φ hφ.1)).resolve_left hφ.2
  · by_cases hφα : φ = α
    · subst hφα; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      rw [List.mem_filter, decide_eq_true_eq]; exact ⟨hφ, hφα⟩

theorem Derives.negElim {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h₁ : Derives Γ α) (h₂ : Derives Γ (.neg α)) : Derives Γ .bot := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, ⟨fun φ hφ ↦ ?_,
    .negElim (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩⟩
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact hΔ₁ φ hφ
  · exact hΔ₂ φ hφ

theorem Derives.easq {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives Γ .bot) : Derives Γ α := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .easq hd⟩⟩

theorem Derives.dualNegIntro {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    Derives Γ (.or α (.dualNeg α)) :=
  ⟨[], ⟨(fun _ h ↦ nomatch h), FinDerives.dualNegIntro⟩⟩

theorem Derives.dualNegElim {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var}
    (h₁ : Derives Γ (.dualNeg α)) (h₂ : Derives ∅ (.or α β)) : Derives Γ β := by
  rcases h₁ with ⟨Δ, hΔ, hd₁⟩
  exact ⟨Δ, ⟨hΔ, .dualNegElim hd₁ (derives_empty_iff.mp h₂)⟩⟩

theorem Derives.stone {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    Derives Γ (.or (.neg α) (.neg (.neg α))) :=
  ⟨[], ⟨(fun _ h ↦ nomatch h), FinDerives.stone⟩⟩

theorem Derives.coStone {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h₁ : Derives Γ (.dualNeg α)) (h₂ : Derives Γ (.dualNeg (.dualNeg α))) : Derives Γ .bot := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, ⟨fun φ hφ ↦ ?_,
    .coStone (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩⟩
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact hΔ₁ φ hφ
  · exact hΔ₂ φ hφ

theorem Derives.reg {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var}
    (h₁ : Derives Γ α) (h₂ : Derives Γ (.dualNeg α)) : Derives Γ (.or β (.neg β)) := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, ⟨fun φ hφ ↦ ?_,
    .reg (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩⟩
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact hΔ₁ φ hφ
  · exact hΔ₂ φ hφ

theorem Derives.allElim {Γ : Set (Formula Rel Var)} {x y : Var} {α : Formula Rel Var}
    (h : Derives Γ (.all x α)) : Derives Γ (α.subst x y) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .allElim hd⟩⟩

theorem Derives.exIntro {Γ : Set (Formula Rel Var)} {x y : Var} {α : Formula Rel Var}
    (h : Derives Γ (α.subst x y)) : Derives Γ (.ex x α) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .exIntro hd⟩⟩

theorem Derives.constDomain {Γ : Set (Formula Rel Var)} {x : Var} {α Q : Formula Rel Var}
    (hx : x ∉ α.freeVars) (h : Derives Γ (.all x (.or α Q))) : Derives Γ (.or α (.all x Q)) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .constDomain hx hd⟩⟩

/-- Equivalent Stone rule `(S')`: `D¬α ⊢ ¬¬α` (`Section 2`, line 230). -/
theorem derives_rule_S' {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives Γ (.dualNeg (.neg α))) : Derives Γ (.neg (.neg α)) :=
  h.dualNegElim Derives.stone

/-- Equivalent co-Stone rule `(cS')`: `DDα ⊢ ¬Dα` (`Section 2`, line 235). -/
theorem derives_rule_cS' {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives Γ (.dualNeg (.dualNeg α))) : Derives Γ (.neg (.dualNeg α)) :=
  .negIntro (.coStone (.hyp (Set.mem_insert _ _)) (h.weaken (Set.subset_insert _ _)))

/-- Equivalent dual-negation elimination rule `(DE')`: `Dα` and `∅ ⊢ α` derive `⊥`
(`Section 2`, line 247). -/
theorem derives_rule_DE' {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h₁ : Derives Γ (.dualNeg α)) (h₂ : Derives ∅ α) : Derives Γ .bot :=
  h₁.dualNegElim h₂.orIntroLeft

/-- Theoremhood implication `∅ ⊢ α ⟹ Γ ⊢ ¬Dα` (`Section 2`, line 255). -/
theorem derives_neg_dualNeg_of_empty {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives ∅ α) : Derives Γ (.neg (.dualNeg α)) :=
  .negIntro (derives_rule_DE' (.hyp (Set.mem_insert _ _)) h)

/-- Lemma 1 (`\label{DND}`, Section 2, line 266): `¬¬Dα ⊣⊢ Dα`. -/
theorem lemma_DND {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    Derives Γ (.neg (.neg (.dualNeg α))) ↔ Derives Γ (.dualNeg α) := by
  constructor
  · intro h
    refine .orElim Derives.dualNegIntro (.hyp (Set.mem_insert _ _)) ?_
    refine .easq (.negElim ?_ (h.weaken (Set.subset_insert _ _)))
    refine .negIntro (.negElim (.hyp (Set.mem_insert _ _)) ?_)
    exact derives_rule_cS' (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · intro h
    exact .negIntro (.negElim (h.weaken (Set.subset_insert _ _)) (.hyp (Set.mem_insert _ _)))

/-- Note on line 242: `¬Dα ⊢ ¬D¬Dα` and `D¬D¬α ⊢ D¬α`. -/
theorem derives_note_neg_dual {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    (Derives Γ (.neg (.dualNeg α)) →
      Derives Γ (.neg (.dualNeg (.neg (.dualNeg α))))) ∧
    (Derives Γ (.dualNeg (.neg (.dualNeg (.neg α)))) →
      Derives Γ (.dualNeg (.neg α))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine .negIntro ?_
    have h₁ : Derives (insert (.dualNeg (.neg (.dualNeg α))) Γ) (.neg (.neg (.dualNeg α))) :=
      derives_rule_S' (.hyp (Set.mem_insert _ _))
    have h₂ : Derives (insert (.dualNeg (.neg (.dualNeg α))) Γ) (.dualNeg α) :=
      lemma_DND.mp h₁
    have h₃ : Derives (insert (.dualNeg (.neg (.dualNeg α))) Γ) (.neg (.dualNeg α)) :=
      h.weaken (Set.subset_insert _ _)
    exact .negElim h₂ h₃
  · exact lemma_DND.mp (derives_rule_S' h)

/-- Interaction laws `D¬α ⊣⊢ ¬¬α` and `¬Dα ⊣⊢ DDα` (`Section 2`, Figure on lines 313–315). -/
theorem derives_dualNeg_neg_iff {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    Derives Γ (.dualNeg (.neg α)) ↔ Derives Γ (.neg (.neg α)) := by
  refine ⟨derives_rule_S', fun h ↦ ?_⟩
  refine .orElim (α := .neg α) (β := .dualNeg (.neg α)) Derives.dualNegIntro ?_
    (.hyp (Set.mem_insert _ _))
  exact .easq (.negElim (.hyp (Set.mem_insert _ _)) (h.weaken (Set.subset_insert _ _)))

theorem derives_neg_dualNeg_iff {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    Derives Γ (.neg (.dualNeg α)) ↔ Derives Γ (.dualNeg (.dualNeg α)) := by
  refine ⟨fun h ↦ ?_, derives_rule_cS'⟩
  refine .orElim Derives.dualNegIntro ?_ (.hyp (Set.mem_insert _ _))
  refine .easq (.negElim (.hyp (Set.mem_insert _ _)) (h.weaken (Set.subset_insert _ _)))

/-- Even/odd positive and negative modality string reduction (`Section 2`, line 305). -/
theorem modality_chain_neg {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} (k : ℕ) :
    (Derives Γ (Formula.iterNeg (2 * k + 1) α) ↔ Derives Γ (.neg α)) ∧
    (Derives Γ (Formula.iterNeg (2 * k + 2) α) ↔ Derives Γ (.neg (.neg α))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htriple (φ : Formula Rel Var) :
        Derives Γ (.neg (.neg (.neg φ))) ↔ Derives Γ (.neg φ) := by
      refine ⟨fun h ↦ .negIntro (.negElim (.negIntro (.negElim
        (.hyp (Set.mem_insert_of_mem φ.neg (Set.mem_insert φ Γ)))
        (.hyp (Set.mem_insert φ.neg (insert φ Γ)))))
        (h.weaken (Set.subset_insert _ _))),
        fun h ↦ .negIntro (.negElim (h.weaken (Set.subset_insert _ _))
          (.hyp (Set.mem_insert _ _)))⟩
    have h₁ : Derives Γ (Formula.iterNeg (2 * (k + 1) + 1) α) ↔ Derives Γ (.neg α) := by
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [heq, Formula.iterNeg_succ, Formula.iterNeg_succ]
      exact (htriple _).trans ih.1
    have h₂ : Derives Γ (Formula.iterNeg (2 * (k + 1) + 2) α) ↔ Derives Γ (.neg (.neg α)) := by
      have heq : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
      rw [heq, Formula.iterNeg_succ, Formula.iterNeg_succ]
      exact (htriple _).trans ih.2
    exact ⟨h₁, h₂⟩

theorem modality_chain_dualNeg {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} (k : ℕ) :
    (Derives Γ (Formula.iterDualNeg (2 * k + 1) α) ↔ Derives Γ (.dualNeg α)) ∧
    (Derives Γ (Formula.iterDualNeg (2 * k + 2) α) ↔ Derives Γ (.dualNeg (.dualNeg α))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htriple (φ : Formula Rel Var) :
        Derives Γ (.dualNeg (.dualNeg (.dualNeg φ))) ↔ Derives Γ (.dualNeg φ) := by
      calc Derives Γ (.dualNeg (.dualNeg (.dualNeg φ)))
        _ ↔ Derives Γ (.neg (.dualNeg (.dualNeg φ))) := derives_neg_dualNeg_iff.symm
        _ ↔ Derives Γ (.neg (.neg (.dualNeg φ))) := by
            refine ⟨fun h ↦ .negIntro (.negElim
              (derives_neg_dualNeg_iff.mp (.hyp (Set.mem_insert _ _)))
              (h.weaken (Set.subset_insert _ _))),
              fun h ↦ .negIntro (.negElim
              (derives_neg_dualNeg_iff.mpr (.hyp (Set.mem_insert _ _)))
              (h.weaken (Set.subset_insert _ _)))⟩
        _ ↔ Derives Γ (.dualNeg φ) := lemma_DND
    have h₁ : Derives Γ (Formula.iterDualNeg (2 * (k + 1) + 1) α) ↔ Derives Γ (.dualNeg α) := by
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [heq, Formula.iterDualNeg_succ, Formula.iterDualNeg_succ]
      exact (htriple _).trans ih.1
    have h₂ : Derives Γ (Formula.iterDualNeg (2 * (k + 1) + 2) α) ↔
        Derives Γ (.dualNeg (.dualNeg α)) := by
      have heq : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
      rw [heq, Formula.iterDualNeg_succ, Formula.iterDualNeg_succ]
      exact (htriple _).trans ih.2
    exact ⟨h₁, h₂⟩

/-- Proposition 1(i) (`\label{SD}`, Section 2, line 334): if `α ⊢ β`, then `Dβ ⊢ Dα`. -/
theorem prop_SD_i {α β : Formula Rel Var} (h : Derives {α} β) :
    Derives {Formula.dualNeg β} (Formula.dualNeg α) := by
  have h0 : Derives (∅ : Set (Formula Rel Var)) (.or β (.dualNeg α)) := by
    refine .orElim (Derives.dualNegIntro (α := α)) ?_ ?_
    · have h' : Derives (insert α ∅) β := by simpa using h
      exact Derives.orIntroLeft (β := .dualNeg α) h'
    · exact (Derives.hyp (Set.mem_insert _ _)).orIntroRight
  exact (Derives.hyp (Set.mem_singleton _)).dualNegElim h0

/-- Proposition 1(ii) (`\label{SD}`, Section 2, line 336): if `α ⊣⊢ β`, then `Dα ⊣⊢ Dβ`. -/
theorem prop_SD_ii {α β : Formula Rel Var} (h : Derives {α} β ∧ Derives {β} α) :
    Derives {Formula.dualNeg α} (Formula.dualNeg β) ∧
      Derives {Formula.dualNeg β} (Formula.dualNeg α) :=
  ⟨prop_SD_i h.2, prop_SD_i h.1⟩

end ID3Deduction

/-! ### Alpha-equivalence, bijective variable renaming, and Proposition 1(iii) -/

section ID3Congruence
variable {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var] [Infinite Var]

/-- Depth-indexed capture-avoiding α-equivalence on `Formula Rel Var`. -/
private inductive AlphaEqN : ℕ → Formula Rel Var → Formula Rel Var → Prop
  | refl (φ : Formula Rel Var) : AlphaEqN 0 φ φ
  | trans {n m : ℕ} {φ ψ χ : Formula Rel Var} :
      AlphaEqN n φ ψ → AlphaEqN m ψ χ → AlphaEqN (max n m + 1) φ χ
  | and {n m : ℕ} {α₁ α₂ β₁ β₂ : Formula Rel Var} :
      AlphaEqN n α₁ α₂ → AlphaEqN m β₁ β₂ → AlphaEqN (max n m + 1) (.and α₁ β₁) (.and α₂ β₂)
  | or {n m : ℕ} {α₁ α₂ β₁ β₂ : Formula Rel Var} :
      AlphaEqN n α₁ α₂ → AlphaEqN m β₁ β₂ → AlphaEqN (max n m + 1) (.or α₁ β₁) (.or α₂ β₂)
  | neg {n : ℕ} {α β : Formula Rel Var} : AlphaEqN n α β → AlphaEqN (n + 1) (.neg α) (.neg β)
  | dualNeg {n : ℕ} {α β : Formula Rel Var} :
      AlphaEqN n α β → AlphaEqN (n + 1) (.dualNeg α) (.dualNeg β)
  | allCong {n : ℕ} {x : Var} {α β : Formula Rel Var} :
      AlphaEqN n α β → AlphaEqN (n + 1) (.all x α) (.all x β)
  | exCong {n : ℕ} {x : Var} {α β : Formula Rel Var} :
      AlphaEqN n α β → AlphaEqN (n + 1) (.ex x α) (.ex x β)
  | allRename {x y : Var} {α : Formula Rel Var} (hy : y ∉ α.allVars) :
      AlphaEqN 0 (.all x α) (.all y (α.mapVars (Equiv.swap x y)))
  | exRename {x y : Var} {α : Formula Rel Var} (hy : y ∉ α.allVars) :
      AlphaEqN 0 (.ex x α) (.ex y (α.mapVars (Equiv.swap x y)))

/-- Capture-avoiding α-equivalence on `Formula Rel Var` used to transport derivations across
variable permutations and fresh witness instantiations. -/
private inductive AlphaEq : Formula Rel Var → Formula Rel Var → Prop
  | mk (n : ℕ) {φ ψ : Formula Rel Var} (proof : AlphaEqN n φ ψ) : AlphaEq φ ψ

omit [Infinite Var] in
private theorem AlphaEqN.size_eq {n : ℕ} {φ ψ : Formula Rel Var} (h : AlphaEqN n φ ψ) :
    φ.size = ψ.size := by
  induction h with
  | refl => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | dualNeg _ ih => simp [ih]
  | allCong _ ih => simp [ih]
  | exCong _ ih => simp [ih]
  | allRename => simp
  | exRename => simp

section
omit [Infinite Var]
private theorem AlphaEq.refl (φ : Formula Rel Var) : AlphaEq φ φ := ⟨0, .refl φ⟩
private theorem AlphaEq.trans {φ ψ χ : Formula Rel Var} : AlphaEq φ ψ → AlphaEq ψ χ → AlphaEq φ χ
  | ⟨_, hn⟩, ⟨_, hm⟩ => ⟨_, .trans hn hm⟩
private theorem AlphaEq.and {α₁ α₂ β₁ β₂ : Formula Rel Var} :
    AlphaEq α₁ α₂ → AlphaEq β₁ β₂ → AlphaEq (.and α₁ β₁) (.and α₂ β₂)
  | ⟨_, hn⟩, ⟨_, hm⟩ => ⟨_, .and hn hm⟩
private theorem AlphaEq.or {α₁ α₂ β₁ β₂ : Formula Rel Var} :
    AlphaEq α₁ α₂ → AlphaEq β₁ β₂ → AlphaEq (.or α₁ β₁) (.or α₂ β₂)
  | ⟨_, hn⟩, ⟨_, hm⟩ => ⟨_, .or hn hm⟩
private theorem AlphaEq.neg {α β : Formula Rel Var} : AlphaEq α β → AlphaEq (.neg α) (.neg β)
  | ⟨_, hn⟩ => ⟨_, .neg hn⟩
private theorem AlphaEq.dualNeg {α β : Formula Rel Var} :
    AlphaEq α β → AlphaEq (.dualNeg α) (.dualNeg β)
  | ⟨_, hn⟩ => ⟨_, .dualNeg hn⟩
private theorem AlphaEq.allCong {x : Var} {α β : Formula Rel Var} :
    AlphaEq α β → AlphaEq (.all x α) (.all x β)
  | ⟨_, hn⟩ => ⟨_, .allCong hn⟩
private theorem AlphaEq.exCong {x : Var} {α β : Formula Rel Var} :
    AlphaEq α β → AlphaEq (.ex x α) (.ex x β)
  | ⟨_, hn⟩ => ⟨_, .exCong hn⟩
private theorem AlphaEq.allRename {x y : Var} {α : Formula Rel Var} (hy : y ∉ α.allVars) :
    AlphaEq (.all x α) (.all y (α.mapVars (Equiv.swap x y))) := ⟨0, .allRename hy⟩
private theorem AlphaEq.exRename {x y : Var} {α : Formula Rel Var} (hy : y ∉ α.allVars) :
    AlphaEq (.ex x α) (.ex y (α.mapVars (Equiv.swap x y))) := ⟨0, .exRename hy⟩
end

omit [Infinite Var] in
private theorem mem_allVars_mapVars_equiv_iff {σ : Var ≃ Var} {φ : Formula Rel Var} {v : Var} :
    v ∈ (φ.mapVars σ).allVars ↔ σ.symm v ∈ φ.allVars := by
  induction φ with
  | bot => simp
  | rel _ _ args =>
    simp only [Formula.mapVars_rel, Formula.allVars_rel, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, by simp⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by simp [hi]⟩
  | and _ _ h₁ h₂ => simp [h₁, h₂]
  | or _ _ h₁ h₂ => simp [h₁, h₂]
  | neg _ h => simpa using h
  | dualNeg _ h => simpa using h
  | all z _ h =>
    simp only [Formula.mapVars_all, Formula.allVars_all, Finset.mem_insert, h]
    constructor
    · rintro (rfl | hm)
      · exact Or.inl (σ.symm_apply_apply z)
      · exact Or.inr hm
    · rintro (hm | hm)
      · exact Or.inl (by rw [← hm, σ.apply_symm_apply])
      · exact Or.inr hm
  | ex z _ h =>
    simp only [Formula.mapVars_ex, Formula.allVars_ex, Finset.mem_insert, h]
    constructor
    · rintro (rfl | hm)
      · exact Or.inl (σ.symm_apply_apply z)
      · exact Or.inr hm
    · rintro (hm | hm)
      · exact Or.inl (by rw [← hm, σ.apply_symm_apply])
      · exact Or.inr hm

omit [Infinite Var] in
private theorem mem_freeVars_mapVars_equiv_iff {σ : Var ≃ Var} {φ : Formula Rel Var} {v : Var} :
    v ∈ (φ.mapVars σ).freeVars ↔ σ.symm v ∈ φ.freeVars := by
  induction φ with
  | bot => simp
  | rel _ _ args =>
    simp only [Formula.mapVars_rel, Formula.freeVars_rel, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, by simp⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by simp [hi]⟩
  | and _ _ h₁ h₂ => simp [h₁, h₂]
  | or _ _ h₁ h₂ => simp [h₁, h₂]
  | neg _ h => simpa using h
  | dualNeg _ h => simpa using h
  | all z _ h =>
    simp only [Formula.mapVars_all, Formula.freeVars_all, Finset.mem_erase, ne_eq, h]
    constructor
    · rintro ⟨hvz, hm⟩
      exact ⟨fun h' ↦ hvz (by rw [← h', σ.apply_symm_apply]), hm⟩
    · rintro ⟨hvz, hm⟩
      exact ⟨fun h' ↦ hvz (by subst h'; exact σ.symm_apply_apply z), hm⟩
  | ex z _ h =>
    simp only [Formula.mapVars_ex, Formula.freeVars_ex, Finset.mem_erase, ne_eq, h]
    constructor
    · rintro ⟨hvz, hm⟩
      exact ⟨fun h' ↦ hvz (by rw [← h', σ.apply_symm_apply]), hm⟩
    · rintro ⟨hvz, hm⟩
      exact ⟨fun h' ↦ hvz (by subst h'; exact σ.symm_apply_apply z), hm⟩

omit [Infinite Var] in
private theorem AlphaEq.symm {φ ψ : Formula Rel Var} (h : AlphaEq φ ψ) : AlphaEq ψ φ := by
  rcases h with ⟨n, hn⟩
  induction hn with
  | refl _ => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | neg _ ih => exact .neg ih
  | dualNeg _ ih => exact .dualNeg ih
  | allCong _ ih => exact .allCong ih
  | exCong _ ih => exact .exCong ih
  | @allRename x y α hy =>
    by_cases hxy : x = y
    · subst hxy
      simp only [Equiv.swap_self, Equiv.coe_refl, Formula.mapVars_id]
      exact AlphaEq.refl _
    · have hx : x ∉ (α.mapVars (Equiv.swap x y)).allVars := by
        rw [mem_allVars_mapVars_equiv_iff]; simpa using hy
      have hback : (α.mapVars (Equiv.swap x y)).mapVars (Equiv.swap y x) = α := by
        rw [Formula.mapVars_comp, Equiv.swap_comm]
        have hid : (⇑(Equiv.swap x y) ∘ ⇑(Equiv.swap x y)) = id := by
          funext v
          simp only [Function.comp_def, Equiv.swap_apply_def]
          split_ifs <;> simp_all
        rw [hid]; exact Formula.mapVars_id _
      conv_rhs => rw [← hback]
      exact .allRename hx
  | @exRename x y α hy =>
    by_cases hxy : x = y
    · subst hxy
      simp only [Equiv.swap_self, Equiv.coe_refl, Formula.mapVars_id]
      exact AlphaEq.refl _
    · have hx : x ∉ (α.mapVars (Equiv.swap x y)).allVars := by
        rw [mem_allVars_mapVars_equiv_iff]; simpa using hy
      have hback : (α.mapVars (Equiv.swap x y)).mapVars (Equiv.swap y x) = α := by
        rw [Formula.mapVars_comp, Equiv.swap_comm]
        have hid : (⇑(Equiv.swap x y) ∘ ⇑(Equiv.swap x y)) = id := by
          funext v
          simp only [Function.comp_def, Equiv.swap_apply_def]
          split_ifs <;> simp_all
        rw [hid]; exact Formula.mapVars_id _
      conv_rhs => rw [← hback]
      exact .exRename hx

private theorem mapVars_swap_alpha_subst (x : Var) {y : Var} {φ : Formula Rel Var}
    (hy : y ∉ φ.allVars) :
    AlphaEq (φ.mapVars (Equiv.swap x y)) (φ.subst x y) := by
  induction φ with
  | bot => simp only [Formula.mapVars_bot, Formula.subst_bot]; exact AlphaEq.refl _
  | rel n r args =>
    simp only [Formula.allVars_rel, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hy
    simp only [Formula.mapVars_rel, Formula.subst_rel]
    suffices h : (fun i ↦ Equiv.swap x y (args i)) =
        (fun i ↦ if args i = x then y else args i) by
      rw [h]; exact .refl _
    funext i
    by_cases hix : args i = x
    · simp [hix]
    · simp [Equiv.swap_apply_of_ne_of_ne hix (hy i), hix]
  | and α β h₁ h₂ =>
    simp only [Formula.allVars_and, Finset.mem_union, not_or] at hy
    simp only [Formula.mapVars_and, Formula.subst_and]
    exact .and (h₁ hy.1) (h₂ hy.2)
  | or α β h₁ h₂ =>
    simp only [Formula.allVars_or, Finset.mem_union, not_or] at hy
    simp only [Formula.mapVars_or, Formula.subst_or]
    exact .or (h₁ hy.1) (h₂ hy.2)
  | neg α h => simp only [Formula.mapVars_neg, Formula.subst_neg]; exact .neg (h hy)
  | dualNeg α h =>
    simp only [Formula.mapVars_dualNeg, Formula.subst_dualNeg]; exact .dualNeg (h hy)
  | all z α h =>
    simp only [Formula.allVars_all, Finset.mem_insert, not_or] at hy
    rw [Formula.mapVars_all, Formula.subst_all]
    split_ifs with hzx hzy
    · subst hzx
      rw [Equiv.swap_apply_left]
      exact (AlphaEq.allRename hy.2).symm
    · exact absurd hzy.1 (Ne.symm hy.1)
    · rw [Equiv.swap_apply_of_ne_of_ne hzx (Ne.symm hy.1)]
      exact .allCong (h hy.2)
  | ex z α h =>
    simp only [Formula.allVars_ex, Finset.mem_insert, not_or] at hy
    rw [Formula.mapVars_ex, Formula.subst_ex]
    split_ifs with hzx hzy
    · subst hzx
      rw [Equiv.swap_apply_left]
      exact (AlphaEq.exRename hy.2).symm
    · exact absurd hzy.1 (Ne.symm hy.1)
    · rw [Equiv.swap_apply_of_ne_of_ne hzx (Ne.symm hy.1)]
      exact .exCong (h hy.2)

private theorem subst_swap_alpha_subst (x : Var) {y z : Var} {φ : Formula Rel Var}
    (hy : y ∉ φ.allVars) (hz : z ∉ ({x, y} : Finset Var) ∪ φ.allVars) :
    AlphaEq ((φ.mapVars (Equiv.swap x y)).subst y z) (φ.subst x z) := by
  have hz_all : z ∉ φ.allVars := fun h ↦ hz (Finset.mem_union_right _ h)
  have hz_swap : z ∉ (φ.mapVars (Equiv.swap x y)).allVars := by
    rw [mem_allVars_mapVars_equiv_iff]
    have hzx : z ≠ x := fun h ↦ hz (by simp [h])
    have hzy : z ≠ y := fun h ↦ hz (by simp [h])
    simpa [Equiv.swap_apply_of_ne_of_ne hzx hzy] using hz_all
  have h1 : AlphaEq ((φ.mapVars (Equiv.swap x y)).subst y z)
      ((φ.mapVars (Equiv.swap x y)).mapVars (Equiv.swap y z)) :=
    (mapVars_swap_alpha_subst y hz_swap).symm
  have h2 : (φ.mapVars (Equiv.swap x y)).mapVars (Equiv.swap y z) =
      φ.mapVars (Equiv.swap x z) := by
    rw [Formula.mapVars_comp]
    apply Formula.mapVars_congr_allVars
    intro v hv
    have hvy : v ≠ y := fun h ↦ hy (h ▸ hv)
    have hvz : v ≠ z := fun h ↦ hz_all (h ▸ hv)
    by_cases hvx : v = x
    · subst hvx; simp
    · simp [Equiv.swap_apply_of_ne_of_ne hvx hvy,
        Equiv.swap_apply_of_ne_of_ne hvy hvz, Equiv.swap_apply_of_ne_of_ne hvx hvz]
  exact .trans h1 (h2 ▸ mapVars_swap_alpha_subst x hz_all)

omit [Infinite Var] in
private theorem AlphaEq.mapVars_equiv (σ : Var ≃ Var) {φ ψ : Formula Rel Var} (h : AlphaEq φ ψ) :
    AlphaEq (φ.mapVars σ) (ψ.mapVars σ) := by
  rcases h with ⟨n, hn⟩
  induction hn with
  | refl _ => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | neg _ ih => exact .neg ih
  | dualNeg _ ih => exact .dualNeg ih
  | allCong _ ih => exact .allCong ih
  | exCong _ ih => exact .exCong ih
  | @allRename x y α hy =>
    have hy' : σ y ∉ (α.mapVars σ).allVars := by
      rwa [mem_allVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
    have hcomp : (α.mapVars (Equiv.swap x y)).mapVars σ =
        (α.mapVars σ).mapVars (Equiv.swap (σ x) (σ y)) := by
      rw [Formula.mapVars_comp, Formula.mapVars_comp]
      congr 1; funext v
      simp only [Function.comp_def, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [Formula.mapVars_all, Formula.mapVars_all, hcomp]
    exact .allRename hy'
  | @exRename x y α hy =>
    have hy' : σ y ∉ (α.mapVars σ).allVars := by
      rwa [mem_allVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
    have hcomp : (α.mapVars (Equiv.swap x y)).mapVars σ =
        (α.mapVars σ).mapVars (Equiv.swap (σ x) (σ y)) := by
      rw [Formula.mapVars_comp, Formula.mapVars_comp]
      congr 1; funext v
      simp only [Function.comp_def, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [Formula.mapVars_ex, Formula.mapVars_ex, hcomp]
    exact .exRename hy'

private theorem AlphaEqN.finDerives_both {n : ℕ} {φ ψ : Formula Rel Var} (h : AlphaEqN n φ ψ) :
    FinDerives [φ] ψ ∧ FinDerives [ψ] φ := by
  cases h with
  | refl _ =>
    exact ⟨.hyp List.mem_cons_self, .hyp List.mem_cons_self⟩
  | trans h₁ h₂ =>
    have hsz := (AlphaEqN.size_eq h₁).symm
    have ih₁ := h₁.finDerives_both
    have ih₂ := h₂.finDerives_both
    refine ⟨ih₁.1.cut (ih₂.1.weakenSingleton List.mem_cons_self),
      ih₂.2.cut (ih₁.2.weakenSingleton List.mem_cons_self)⟩
  | and h₁ h₂ =>
    have ih₁ := h₁.finDerives_both
    have ih₂ := h₂.finDerives_both
    refine ⟨.andIntro
      ((FinDerives.andElimLeft (.hyp List.mem_cons_self)).cut
        (ih₁.1.weakenSingleton List.mem_cons_self))
      ((FinDerives.andElimRight (.hyp List.mem_cons_self)).cut
        (ih₂.1.weakenSingleton List.mem_cons_self)),
      .andIntro
      ((FinDerives.andElimLeft (.hyp List.mem_cons_self)).cut
        (ih₁.2.weakenSingleton List.mem_cons_self))
      ((FinDerives.andElimRight (.hyp List.mem_cons_self)).cut
        (ih₂.2.weakenSingleton List.mem_cons_self))⟩
  | or h₁ h₂ =>
    have ih₁ := h₁.finDerives_both
    have ih₂ := h₂.finDerives_both
    refine ⟨.orElim (.hyp List.mem_cons_self)
        (.orIntroLeft (ih₁.1.weakenSingleton List.mem_cons_self))
        (.orIntroRight (ih₂.1.weakenSingleton List.mem_cons_self)),
      .orElim (.hyp List.mem_cons_self)
        (.orIntroLeft (ih₁.2.weakenSingleton List.mem_cons_self))
        (.orIntroRight (ih₂.2.weakenSingleton List.mem_cons_self))⟩
  | neg h₁ =>
    have ih := h₁.finDerives_both
    refine ⟨.negIntro (.negElim
        (ih.2.weakenSingleton List.mem_cons_self)
        (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))),
      .negIntro (.negElim
        (ih.1.weakenSingleton List.mem_cons_self)
        (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  | @dualNeg _ α β h₁ =>
    have ih := h₁.finDerives_both
    have hd₁ : Derives {.dualNeg α} (.dualNeg β) :=
      prop_SD_i ⟨[β], fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _, ih.2⟩
    have hd₂ : Derives {.dualNeg β} (.dualNeg α) :=
      prop_SD_i ⟨[α], fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _, ih.1⟩
    rcases hd₁ with ⟨Δ₁, hΔ₁, hd₁⟩
    rcases hd₂ with ⟨Δ₂, hΔ₂, hd₂⟩
    exact ⟨hd₁.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₁ φ hφ)),
      hd₂.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₂ φ hφ))⟩
  | @allCong m x α β hαβ =>
    have hsz := (AlphaEqN.size_eq hαβ).symm
    refine ⟨.allIntro ({x} ∪ α.allVars ∪ β.allVars) fun z hz ↦ ?_,
      .allIntro ({x} ∪ α.allVars ∪ β.allVars) fun z hz ↦ ?_⟩
    · have hzα : z ∉ α.allVars := fun hm ↦ hz (by simp [hm])
      have hzβ : z ∉ β.allVars := fun hm ↦ hz (by simp [hm])
      rcases (mapVars_swap_alpha_subst x hzα).symm with ⟨_, h₁⟩
      rcases (AlphaEq.mapVars_equiv (Equiv.swap x z) ⟨m, hαβ⟩) with ⟨_, h₂⟩
      rcases (mapVars_swap_alpha_subst x hzβ) with ⟨_, h₃⟩
      have hαz : FinDerives [.all x α] (α.mapVars (Equiv.swap x z)) :=
        (FinDerives.allElim (.hyp List.mem_cons_self)).cut
          (h₁.finDerives_both.1.weakenSingleton List.mem_cons_self)
      have hmid := h₂.finDerives_both.1
      have hβz := h₃.finDerives_both.1
      exact hαz.cut ((hmid.cut (hβz.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)
    · have hzα : z ∉ α.allVars := fun hm ↦ hz (by simp [hm])
      have hzβ : z ∉ β.allVars := fun hm ↦ hz (by simp [hm])
      rcases (mapVars_swap_alpha_subst x hzβ).symm with ⟨_, h₁⟩
      rcases (AlphaEq.mapVars_equiv (Equiv.swap x z) ⟨m, hαβ⟩) with ⟨_, h₂⟩
      rcases (mapVars_swap_alpha_subst x hzα) with ⟨_, h₃⟩
      have hβz : FinDerives [.all x β] (β.mapVars (Equiv.swap x z)) :=
        (FinDerives.allElim (.hyp List.mem_cons_self)).cut
          (h₁.finDerives_both.1.weakenSingleton List.mem_cons_self)
      have hmid := h₂.finDerives_both.2
      have hαz := h₃.finDerives_both.1
      exact hβz.cut ((hmid.cut (hαz.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)
  | @exCong m x α β hαβ =>
    have hsz := (AlphaEqN.size_eq hαβ).symm
    refine ⟨.exElim ({x} ∪ α.allVars ∪ β.allVars) (.hyp List.mem_cons_self)
        fun z hz ↦ ?_,
      .exElim ({x} ∪ α.allVars ∪ β.allVars) (.hyp List.mem_cons_self)
        fun z hz ↦ ?_⟩
    · have hzα : z ∉ α.allVars := fun hm ↦ hz (by simp [hm])
      have hzβ : z ∉ β.allVars := fun hm ↦ hz (by simp [hm])
      rcases (mapVars_swap_alpha_subst x hzα).symm with ⟨_, h₁⟩
      rcases (AlphaEq.mapVars_equiv (Equiv.swap x z) ⟨m, hαβ⟩) with ⟨_, h₂⟩
      rcases (mapVars_swap_alpha_subst x hzβ) with ⟨_, h₃⟩
      refine .exIntro (x := x) (y := z) ?_
      have hαz := h₁.finDerives_both.1
      have hmid := h₂.finDerives_both.1
      have hβz := h₃.finDerives_both.1
      exact (hαz.cut ((hmid.cut (hβz.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)).weakenSingleton List.mem_cons_self
    · have hzα : z ∉ α.allVars := fun hm ↦ hz (by simp [hm])
      have hzβ : z ∉ β.allVars := fun hm ↦ hz (by simp [hm])
      rcases (mapVars_swap_alpha_subst x hzβ).symm with ⟨_, h₁⟩
      rcases (AlphaEq.mapVars_equiv (Equiv.swap x z) ⟨m, hαβ⟩) with ⟨_, h₂⟩
      rcases (mapVars_swap_alpha_subst x hzα) with ⟨_, h₃⟩
      refine .exIntro (x := x) (y := z) ?_
      have hβz := h₁.finDerives_both.1
      have hmid := h₂.finDerives_both.2
      have hαz := h₃.finDerives_both.1
      exact (hβz.cut ((hmid.cut (hαz.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)).weakenSingleton List.mem_cons_self
  | @allRename x y α hy =>
    refine ⟨.allIntro ({x, y} ∪ α.allVars) fun z hz ↦ ?_,
      .allIntro ({x, y} ∪ α.allVars) fun z hz ↦ ?_⟩
    · rcases (subst_swap_alpha_subst x hy hz).symm with ⟨_, h₁⟩
      exact (FinDerives.allElim (.hyp List.mem_cons_self)).cut
        (h₁.finDerives_both.1.weakenSingleton List.mem_cons_self)
    · rcases (subst_swap_alpha_subst x hy hz) with ⟨_, h₁⟩
      exact (FinDerives.allElim (.hyp List.mem_cons_self)).cut
        (h₁.finDerives_both.1.weakenSingleton List.mem_cons_self)
  | @exRename x y α hy =>
    refine ⟨.exElim ({x, y} ∪ α.allVars) (.hyp List.mem_cons_self) fun z hz ↦ ?_,
      .exElim ({x, y} ∪ α.allVars) (.hyp List.mem_cons_self) fun z hz ↦ ?_⟩
    · rcases (subst_swap_alpha_subst x hy hz).symm with ⟨_, h₁⟩
      refine .exIntro (x := y) (y := z) ?_
      exact h₁.finDerives_both.1.weakenSingleton List.mem_cons_self
    · rcases (subst_swap_alpha_subst x hy hz) with ⟨_, h₁⟩
      refine .exIntro (x := x) (y := z) ?_
      exact h₁.finDerives_both.1.weakenSingleton List.mem_cons_self
termination_by (φ.size, n)
decreasing_by
  all_goals
    simp_wf
    try rw [hsz]
    simp_all only []
    first
    | left; omega
    | right; omega

private theorem AlphaEq.finDerives_both {φ ψ : Formula Rel Var} (h : AlphaEq φ ψ) :
    FinDerives [φ] ψ ∧ FinDerives [ψ] φ := by
  rcases h with ⟨n, hn⟩
  exact hn.finDerives_both

private theorem exists_alphaEq_avoiding (φ : Formula Rel Var) (F : Finset Var) :
    ∃ ψ : Formula Rel Var, AlphaEq φ ψ ∧ ∀ v ∈ ψ.allVars, v ∈ φ.freeVars ∨ v ∉ F := by
  induction φ with
  | bot => exact ⟨.bot, .refl _, by simp⟩
  | rel n r args => exact ⟨.rel n r args, .refl _, fun v hv ↦ Or.inl hv⟩
  | and α β ih₁ ih₂ =>
    rcases ih₁ with ⟨α', hα', h₁⟩
    rcases ih₂ with ⟨β', hβ', h₂⟩
    refine ⟨.and α' β', .and hα' hβ', fun v hv ↦ ?_⟩
    simp only [Formula.allVars_and, Formula.freeVars_and, Finset.mem_union] at hv ⊢
    rcases hv with hv | hv
    · exact (h₁ v hv).imp_left Or.inl
    · exact (h₂ v hv).imp_left Or.inr
  | or α β ih₁ ih₂ =>
    rcases ih₁ with ⟨α', hα', h₁⟩
    rcases ih₂ with ⟨β', hβ', h₂⟩
    refine ⟨.or α' β', .or hα' hβ', fun v hv ↦ ?_⟩
    simp only [Formula.allVars_or, Formula.freeVars_or, Finset.mem_union] at hv ⊢
    rcases hv with hv | hv
    · exact (h₁ v hv).imp_left Or.inl
    · exact (h₂ v hv).imp_left Or.inr
  | neg α ih =>
    rcases ih with ⟨α', hα', h₁⟩
    exact ⟨.neg α', .neg hα', h₁⟩
  | dualNeg α ih =>
    rcases ih with ⟨α', hα', h₁⟩
    exact ⟨.dualNeg α', .dualNeg hα', h₁⟩
  | all x α ih =>
    rcases ih with ⟨α', hα', h₁⟩
    set z := freshVar ({x} ∪ α'.allVars ∪ F)
    have hz : z ∉ ({x} ∪ α'.allVars ∪ F) := freshVar_notMem _
    have hzα' : z ∉ α'.allVars := fun hm ↦ hz (by simp [hm])
    have hzF : z ∉ F := fun hm ↦ hz (by simp [hm])
    refine ⟨.all z (α'.mapVars (Equiv.swap x z)), .trans (.allCong hα') (.allRename hzα'), ?_⟩
    intro v hv
    simp only [Formula.allVars_all, Formula.freeVars_all, Finset.mem_insert,
      Finset.mem_erase] at hv ⊢
    rcases hv with rfl | hv
    · exact Or.inr hzF
    · have hu := mem_allVars_mapVars_equiv_iff.mp hv
      by_cases hvz : v = z
      · subst hvz; exact Or.inr hzF
      · by_cases hvx : v = x
        · subst hvx
          rw [Equiv.symm_swap, Equiv.swap_apply_left] at hu
          exact absurd hu hzα'
        · simp only [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hvx hvz] at hu
          exact (h₁ v hu).imp_left fun hm ↦ ⟨hvx, hm⟩
  | ex x α ih =>
    rcases ih with ⟨α', hα', h₁⟩
    set z := freshVar ({x} ∪ α'.allVars ∪ F)
    have hz : z ∉ ({x} ∪ α'.allVars ∪ F) := freshVar_notMem _
    have hzα' : z ∉ α'.allVars := fun hm ↦ hz (by simp [hm])
    have hzF : z ∉ F := fun hm ↦ hz (by simp [hm])
    refine ⟨.ex z (α'.mapVars (Equiv.swap x z)), .trans (.exCong hα') (.exRename hzα'), ?_⟩
    intro v hv
    simp only [Formula.allVars_ex, Formula.freeVars_ex, Finset.mem_insert,
      Finset.mem_erase] at hv ⊢
    rcases hv with rfl | hv
    · exact Or.inr hzF
    · have hu := mem_allVars_mapVars_equiv_iff.mp hv
      by_cases hvz : v = z
      · subst hvz; exact Or.inr hzF
      · by_cases hvx : v = x
        · subst hvx
          rw [Equiv.symm_swap, Equiv.swap_apply_left] at hu
          exact absurd hu hzα'
        · simp only [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hvx hvz] at hu
          exact (h₁ v hu).imp_left fun hm ↦ ⟨hvx, hm⟩

private theorem Formula.mapVars_subst_alpha (σ : Var ≃ Var) (x y : Var) (φ : Formula Rel Var) :
    AlphaEq ((φ.mapVars σ).subst (σ x) (σ y)) ((φ.subst x y).mapVars σ) := by
  induction φ using Formula.subst.induct (Rel := Rel) x y generalizing σ with
  | case1 => simp only [Formula.mapVars_bot, Formula.subst_bot]; exact AlphaEq.refl _
  | case2 n r args =>
    simp only [Formula.mapVars_rel, Formula.subst_rel]
    suffices h : (fun i ↦ if σ (args i) = σ x then σ y else σ (args i)) =
        (fun i ↦ σ (if args i = x then y else args i)) by
      rw [h]; exact .refl _
    funext i
    by_cases hix : args i = x
    · simp [hix]
    · simp [hix, σ.injective.ne hix]
  | case3 _ _ ih₁ ih₂ =>
    simp only [Formula.mapVars_and, Formula.subst_and]; exact .and (ih₁ σ) (ih₂ σ)
  | case4 _ _ ih₁ ih₂ =>
    simp only [Formula.mapVars_or, Formula.subst_or]; exact .or (ih₁ σ) (ih₂ σ)
  | case5 _ ih =>
    simp only [Formula.mapVars_neg, Formula.subst_neg]; exact .neg (ih σ)
  | case6 _ ih =>
    simp only [Formula.mapVars_dualNeg, Formula.subst_dualNeg]; exact .dualNeg (ih σ)
  | case7 =>
    simp only [Formula.mapVars_all, Formula.subst_all, ↓reduceIte]; exact .refl _
  | case8 z α hz hxy _ ih =>
    have hsz : σ z ≠ σ x := σ.injective.ne hz
    have hsxy : σ z = σ y ∧ σ x ∈ (α.mapVars σ).freeVars := by
      refine ⟨congrArg σ hxy.1, ?_⟩
      rw [mem_freeVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
      exact hxy.2
    rw [Formula.mapVars_all, Formula.subst_all, ite_eq_right hsz, ite_eq_left hsxy,
      Formula.subst_all, ite_eq_right hz, ite_eq_left hxy, Formula.mapVars_all]
    dsimp only
    set S₁ := ({σ x, σ y} : Finset Var) ∪ (α.mapVars σ).allVars
    set S₂ := ({x, y} : Finset Var) ∪ α.allVars
    set w₁ := freshVar S₁
    set w₂ := freshVar S₂
    have hw₁ : w₁ ∉ S₁ := freshVar_notMem S₁
    have hw₂ : w₂ ∉ S₂ := freshVar_notMem S₂
    set body₁ := ((α.mapVars σ).mapVars (varVariant id (σ z) w₁)).subst (σ x) (σ y)
    set body₂ := ((α.mapVars (varVariant id z w₂)).subst x y).mapVars σ
    set S₃ := ({σ x, σ y, w₁, σ w₂} : Finset Var) ∪ (α.mapVars σ).allVars ∪
      body₁.allVars ∪ body₂.allVars
    set w₃ := freshVar S₃
    have hw₃ : w₃ ∉ S₃ := freshVar_notMem S₃
    have hw₁_all : w₁ ∉ (α.mapVars σ).allVars := fun h ↦ hw₁ (by simp [S₁, h])
    have hw₂_all : w₂ ∉ α.allVars := fun h ↦ hw₂ (by simp [S₂, h])
    have hstep₁ : AlphaEq (.all w₁ body₁) (.all w₃ (body₁.mapVars (Equiv.swap w₁ w₃))) :=
      .allRename (fun h ↦ hw₃ (by simp [S₃, h]))
    have hstep₂ : AlphaEq (.all w₃ (body₂.mapVars (Equiv.swap (σ w₂) w₃))) (.all (σ w₂) body₂) :=
      (AlphaEq.allRename (fun h ↦ hw₃ (by simp [S₃, h]))).symm
    rcases exists_alphaEq_avoiding ((α.mapVars (varVariant id z w₂)).subst x y)
      {σ.symm w₁, σ.symm w₃} with ⟨γ, hγ, hγ_avoid⟩
    set σ₁ : Var ≃ Var := σ.trans (Equiv.swap (σ w₂) w₁)
    set σ₂ : Var ≃ Var := σ.trans (Equiv.swap (σ w₂) w₃)
    have hσ₁x : σ₁ x = σ x := by
      have h1 : σ x ≠ σ w₂ := σ.injective.ne (fun h ↦ hw₂ (by simp [S₂, h]))
      have h2 : σ x ≠ w₁ := fun h ↦ hw₁ (by simp [S₁, h])
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hσ₁y : σ₁ y = σ y := by
      have h1 : σ y ≠ σ w₂ := σ.injective.ne (fun h ↦ hw₂ (by simp [S₂, h]))
      have h2 : σ y ≠ w₁ := fun h ↦ hw₁ (by simp [S₁, h])
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hbody₁_eq : body₁ =
        ((α.mapVars (varVariant id z w₂)).mapVars σ₁).subst (σ₁ x) (σ₁ y) := by
      rw [hσ₁x, hσ₁y]
      dsimp only [body₁]
      congr 1
      rw [Formula.mapVars_comp, Formula.mapVars_comp]
      apply Formula.mapVars_congr_allVars
      intro v hv
      have hv_ne_w₂ : v ≠ w₂ := fun h ↦ hw₂_all (h ▸ hv)
      have hsv_ne_sw₂ : σ v ≠ σ w₂ := σ.injective.ne hv_ne_w₂
      have hsv_ne_w₁ : σ v ≠ w₁ := fun h ↦ hw₁_all (h ▸
        mem_allVars_mapVars_equiv_iff.mpr (by simpa using hv))
      by_cases hvz : v = z
      · subst hvz; simp [σ₁]
      · have hsvz : σ v ≠ σ z := σ.injective.ne hvz
        simp [Function.comp_def, hvz, hsvz, σ₁,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₁]
    have hmid₁ : AlphaEq (body₁.mapVars (Equiv.swap w₁ w₃))
        ((γ.mapVars σ₁).mapVars (Equiv.swap w₁ w₃)) := by
      rw [hbody₁_eq]
      exact (AlphaEq.trans (ih σ₁) (hγ.mapVars_equiv σ₁)).mapVars_equiv (Equiv.swap w₁ w₃)
    have hmid₂ : AlphaEq (γ.mapVars σ₂) (body₂.mapVars (Equiv.swap (σ w₂) w₃)) := by
      have h2 := (hγ.mapVars_equiv σ₂).symm
      have hcomp_lhs : (((α.mapVars (varVariant id z w₂)).subst x y).mapVars σ₂) =
          body₂.mapVars (Equiv.swap (σ w₂) w₃) := by
        dsimp only [body₂]; rw [Formula.mapVars_comp]; rfl
      rw [hcomp_lhs] at h2
      exact h2
    have hγ_bridge : (γ.mapVars σ₁).mapVars (Equiv.swap w₁ w₃) = γ.mapVars σ₂ := by
      rw [Formula.mapVars_comp]
      apply Formula.mapVars_congr_allVars
      intro v hv
      by_cases hvw₂ : v = w₂
      · subst hvw₂
        simp [Function.comp_def, σ₁, σ₂, Equiv.swap_apply_left]
      · have hsv_ne_sw₂ : σ v ≠ σ w₂ := σ.injective.ne hvw₂
        have hsv_ne_w₁ : σ v ≠ w₁ := by
          rcases hγ_avoid v hv with hfv | hnotF
          · have hsub := Formula.freeVars_subst_subset x y
              (α.mapVars (varVariant id z w₂)) hfv
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            intro h; apply hw₁
            simp only [S₁, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rcases hsub with rfl | ⟨_, hmap⟩
            · exact Or.inl (Or.inr h.symm)
            · have hm := Formula.freeVars_mapVars_subset (varVariant id z w₂) α hmap
              rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
              by_cases huz : u = z
              · subst huz; simp at hvw₂
              · rw [varVariant_of_ne _ _ huz] at h
                right; exact h ▸ mem_allVars_mapVars_equiv_iff.mpr
                  (by simpa using Formula.freeVars_subset_allVars _ hu)
          · intro h; apply hnotF; simp [← h]
        have hsv_ne_w₃ : σ v ≠ w₃ := by
          rcases hγ_avoid v hv with hfv | hnotF
          · have hsub := Formula.freeVars_subst_subset x y
              (α.mapVars (varVariant id z w₂)) hfv
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            intro h; apply hw₃
            simp only [S₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rcases hsub with rfl | ⟨_, hmap⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h.symm))))
            · have hm := Formula.freeVars_mapVars_subset (varVariant id z w₂) α hmap
              rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
              by_cases huz : u = z
              · subst huz; simp at hvw₂
              · rw [varVariant_of_ne _ _ huz] at h
                left; left; right; exact h ▸ mem_allVars_mapVars_equiv_iff.mpr
                  (by simpa using Formula.freeVars_subset_allVars _ hu)
          · intro h; apply hnotF; simp [← h]
        simp [Function.comp_def, σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₁,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_w₁ hsv_ne_w₃,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₃]
    rw [hγ_bridge] at hmid₁
    exact .trans hstep₁ (.trans (.allCong (.trans hmid₁ hmid₂)) hstep₂)
  | case9 z α hz hxy ih =>
    have hsz : σ z ≠ σ x := σ.injective.ne hz
    have hsxy : ¬(σ z = σ y ∧ σ x ∈ (α.mapVars σ).freeVars) := by
      intro ⟨h1, h2⟩
      apply hxy
      refine ⟨σ.injective h1, ?_⟩
      rwa [mem_freeVars_mapVars_equiv_iff, Equiv.symm_apply_apply] at h2
    simp only [Formula.mapVars_all, Formula.subst_all, ite_eq_right hz, ite_eq_right hxy,
      ite_eq_right hsz, ite_eq_right hsxy]
    exact .allCong (ih σ)
  | case10 =>
    simp only [Formula.mapVars_ex, Formula.subst_ex, ↓reduceIte]; exact .refl _
  | case11 z α hz hxy _ ih =>
    have hsz : σ z ≠ σ x := σ.injective.ne hz
    have hsxy : σ z = σ y ∧ σ x ∈ (α.mapVars σ).freeVars := by
      refine ⟨congrArg σ hxy.1, ?_⟩
      rw [mem_freeVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
      exact hxy.2
    rw [Formula.mapVars_ex, Formula.subst_ex, ite_eq_right hsz, ite_eq_left hsxy,
      Formula.subst_ex, ite_eq_right hz, ite_eq_left hxy, Formula.mapVars_ex]
    dsimp only
    set S₁ := ({σ x, σ y} : Finset Var) ∪ (α.mapVars σ).allVars
    set S₂ := ({x, y} : Finset Var) ∪ α.allVars
    set w₁ := freshVar S₁
    set w₂ := freshVar S₂
    have hw₁ : w₁ ∉ S₁ := freshVar_notMem S₁
    have hw₂ : w₂ ∉ S₂ := freshVar_notMem S₂
    set body₁ := ((α.mapVars σ).mapVars (varVariant id (σ z) w₁)).subst (σ x) (σ y)
    set body₂ := ((α.mapVars (varVariant id z w₂)).subst x y).mapVars σ
    set S₃ := ({σ x, σ y, w₁, σ w₂} : Finset Var) ∪ (α.mapVars σ).allVars ∪
      body₁.allVars ∪ body₂.allVars
    set w₃ := freshVar S₃
    have hw₃ : w₃ ∉ S₃ := freshVar_notMem S₃
    have hw₁_all : w₁ ∉ (α.mapVars σ).allVars := fun h ↦ hw₁ (by simp [S₁, h])
    have hw₂_all : w₂ ∉ α.allVars := fun h ↦ hw₂ (by simp [S₂, h])
    have hstep₁ : AlphaEq (.ex w₁ body₁) (.ex w₃ (body₁.mapVars (Equiv.swap w₁ w₃))) :=
      .exRename (fun h ↦ hw₃ (by simp [S₃, h]))
    have hstep₂ : AlphaEq (.ex w₃ (body₂.mapVars (Equiv.swap (σ w₂) w₃))) (.ex (σ w₂) body₂) :=
      (AlphaEq.exRename (fun h ↦ hw₃ (by simp [S₃, h]))).symm
    rcases exists_alphaEq_avoiding ((α.mapVars (varVariant id z w₂)).subst x y)
      {σ.symm w₁, σ.symm w₃} with ⟨γ, hγ, hγ_avoid⟩
    set σ₁ : Var ≃ Var := σ.trans (Equiv.swap (σ w₂) w₁)
    set σ₂ : Var ≃ Var := σ.trans (Equiv.swap (σ w₂) w₃)
    have hσ₁x : σ₁ x = σ x := by
      have h1 : σ x ≠ σ w₂ := σ.injective.ne (fun h ↦ hw₂ (by simp [S₂, h]))
      have h2 : σ x ≠ w₁ := fun h ↦ hw₁ (by simp [S₁, h])
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hσ₁y : σ₁ y = σ y := by
      have h1 : σ y ≠ σ w₂ := σ.injective.ne (fun h ↦ hw₂ (by simp [S₂, h]))
      have h2 : σ y ≠ w₁ := fun h ↦ hw₁ (by simp [S₁, h])
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hbody₁_eq : body₁ =
        ((α.mapVars (varVariant id z w₂)).mapVars σ₁).subst (σ₁ x) (σ₁ y) := by
      rw [hσ₁x, hσ₁y]
      dsimp only [body₁]
      congr 1
      rw [Formula.mapVars_comp, Formula.mapVars_comp]
      apply Formula.mapVars_congr_allVars
      intro v hv
      have hv_ne_w₂ : v ≠ w₂ := fun h ↦ hw₂_all (h ▸ hv)
      have hsv_ne_sw₂ : σ v ≠ σ w₂ := σ.injective.ne hv_ne_w₂
      have hsv_ne_w₁ : σ v ≠ w₁ := fun h ↦ hw₁_all (h ▸
        mem_allVars_mapVars_equiv_iff.mpr (by simpa using hv))
      by_cases hvz : v = z
      · subst hvz; simp [σ₁]
      · have hsvz : σ v ≠ σ z := σ.injective.ne hvz
        simp [Function.comp_def, hvz, hsvz, σ₁,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₁]
    have hmid₁ : AlphaEq (body₁.mapVars (Equiv.swap w₁ w₃))
        ((γ.mapVars σ₁).mapVars (Equiv.swap w₁ w₃)) := by
      rw [hbody₁_eq]
      exact (AlphaEq.trans (ih σ₁) (hγ.mapVars_equiv σ₁)).mapVars_equiv (Equiv.swap w₁ w₃)
    have hmid₂ : AlphaEq (γ.mapVars σ₂) (body₂.mapVars (Equiv.swap (σ w₂) w₃)) := by
      have h2 := (hγ.mapVars_equiv σ₂).symm
      have hcomp_lhs : (((α.mapVars (varVariant id z w₂)).subst x y).mapVars σ₂) =
          body₂.mapVars (Equiv.swap (σ w₂) w₃) := by
        dsimp only [body₂]; rw [Formula.mapVars_comp]; rfl
      rw [hcomp_lhs] at h2
      exact h2
    have hγ_bridge : (γ.mapVars σ₁).mapVars (Equiv.swap w₁ w₃) = γ.mapVars σ₂ := by
      rw [Formula.mapVars_comp]
      apply Formula.mapVars_congr_allVars
      intro v hv
      by_cases hvw₂ : v = w₂
      · subst hvw₂
        simp [Function.comp_def, σ₁, σ₂, Equiv.swap_apply_left]
      · have hsv_ne_sw₂ : σ v ≠ σ w₂ := σ.injective.ne hvw₂
        have hsv_ne_w₁ : σ v ≠ w₁ := by
          rcases hγ_avoid v hv with hfv | hnotF
          · have hsub := Formula.freeVars_subst_subset x y
              (α.mapVars (varVariant id z w₂)) hfv
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            intro h; apply hw₁
            simp only [S₁, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rcases hsub with rfl | ⟨_, hmap⟩
            · exact Or.inl (Or.inr h.symm)
            · have hm := Formula.freeVars_mapVars_subset (varVariant id z w₂) α hmap
              rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
              by_cases huz : u = z
              · subst huz; simp at hvw₂
              · rw [varVariant_of_ne _ _ huz] at h
                right; exact h ▸ mem_allVars_mapVars_equiv_iff.mpr
                  (by simpa using Formula.freeVars_subset_allVars _ hu)
          · intro h; apply hnotF; simp [← h]
        have hsv_ne_w₃ : σ v ≠ w₃ := by
          rcases hγ_avoid v hv with hfv | hnotF
          · have hsub := Formula.freeVars_subst_subset x y
              (α.mapVars (varVariant id z w₂)) hfv
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            intro h; apply hw₃
            simp only [S₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rcases hsub with rfl | ⟨_, hmap⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h.symm))))
            · have hm := Formula.freeVars_mapVars_subset (varVariant id z w₂) α hmap
              rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
              by_cases huz : u = z
              · subst huz; simp at hvw₂
              · rw [varVariant_of_ne _ _ huz] at h
                left; left; right; exact h ▸ mem_allVars_mapVars_equiv_iff.mpr
                  (by simpa using Formula.freeVars_subset_allVars _ hu)
          · intro h; apply hnotF; simp [← h]
        simp [Function.comp_def, σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₁,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_w₁ hsv_ne_w₃,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₃]
    rw [hγ_bridge] at hmid₁
    exact .trans hstep₁ (.trans (.exCong (.trans hmid₁ hmid₂)) hstep₂)
  | case12 z α hz hxy ih =>
    have hsz : σ z ≠ σ x := σ.injective.ne hz
    have hsxy : ¬(σ z = σ y ∧ σ x ∈ (α.mapVars σ).freeVars) := by
      intro ⟨h1, h2⟩
      apply hxy
      refine ⟨σ.injective h1, ?_⟩
      rwa [mem_freeVars_mapVars_equiv_iff, Equiv.symm_apply_apply] at h2
    simp only [Formula.mapVars_ex, Formula.subst_ex, ite_eq_right hz, ite_eq_right hxy,
      ite_eq_right hsz, ite_eq_right hsxy]
    exact .exCong (ih σ)

/-- Transport a finite derivation `FinDerives Δ φ` along any variable bijection `σ : Var ≃ Var`. -/
theorem FinDerives.mapVarsEquiv (σ : Var ≃ Var) {Δ : List (Formula Rel Var)}
    {φ : Formula Rel Var} (h : FinDerives Δ φ) :
    FinDerives (Δ.map (·.mapVars σ)) (φ.mapVars σ) := by
  induction h with
  | hyp hm => exact .hyp (List.mem_map_of_mem hm)
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | andElimLeft _ ih => exact .andElimLeft ih
  | andElimRight _ ih => exact .andElimRight ih
  | orIntroLeft _ ih => exact .orIntroLeft ih
  | orIntroRight _ ih => exact .orIntroRight ih
  | orElim _ _ _ ih₁ ih₂ ih₃ => exact .orElim ih₁ ih₂ ih₃
  | negIntro _ ih => exact .negIntro ih
  | negElim _ _ ih₁ ih₂ => exact .negElim ih₁ ih₂
  | easq _ ih => exact .easq ih
  | dualNegIntro => exact .dualNegIntro
  | dualNegElim _ _ ih ih₀ => exact .dualNegElim ih ih₀
  | stone => exact .stone
  | coStone _ _ ih₁ ih₂ => exact .coStone ih₁ ih₂
  | reg _ _ ih₁ ih₂ => exact .reg ih₁ ih₂
  | @allIntro Δ' x α S _ ih =>
    rw [Formula.mapVars_all]
    refine .allIntro (S.image σ) fun y hy ↦ ?_
    have hsymm : σ.symm y ∉ S := fun hm ↦
      hy (Finset.mem_image.mpr ⟨σ.symm y, hm, σ.apply_symm_apply y⟩)
    have hstep := ih (σ.symm y) hsymm
    have hbridge : FinDerives ((α.subst x (σ.symm y)).mapVars σ :: Δ'.map (·.mapVars σ))
        ((α.mapVars σ).subst (σ x) y) := by
      have hb := ((Formula.mapVars_subst_alpha σ x (σ.symm y) α).finDerives_both.2).weakenSingleton
        (Δ := (α.subst x (σ.symm y)).mapVars σ :: Δ'.map (·.mapVars σ)) List.mem_cons_self
      rwa [σ.apply_symm_apply] at hb
    exact hstep.cut hbridge
  | @allElim Δ' x y α _ ih =>
    rw [Formula.mapVars_all] at ih
    have hstep : FinDerives (Δ'.map (·.mapVars σ)) ((α.mapVars σ).subst (σ x) (σ y)) :=
      .allElim ih
    have hbridge : FinDerives (((α.mapVars σ).subst (σ x) (σ y)) :: Δ'.map (·.mapVars σ))
        ((α.subst x y).mapVars σ) :=
      ((Formula.mapVars_subst_alpha σ x y α).finDerives_both.1).weakenSingleton
        (Δ := ((α.mapVars σ).subst (σ x) (σ y)) :: Δ'.map (·.mapVars σ)) List.mem_cons_self
    exact hstep.cut hbridge
  | @exIntro Δ' x y α _ ih =>
    rw [Formula.mapVars_ex]
    have hbridge : FinDerives (((α.subst x y).mapVars σ) :: Δ'.map (·.mapVars σ))
        ((α.mapVars σ).subst (σ x) (σ y)) :=
      ((Formula.mapVars_subst_alpha σ x y α).finDerives_both.2).weakenSingleton
        (Δ := ((α.subst x y).mapVars σ) :: Δ'.map (·.mapVars σ)) List.mem_cons_self
    exact .exIntro (ih.cut hbridge)
  | @exElim Δ' x α γ S _ _ ih₁ ih₂ =>
    rw [Formula.mapVars_ex] at ih₁
    refine .exElim (S.image σ) ih₁ fun y hy ↦ ?_
    have hsymm : σ.symm y ∉ S := fun hm ↦
      hy (Finset.mem_image.mpr ⟨σ.symm y, hm, σ.apply_symm_apply y⟩)
    have hstep := ih₂ (σ.symm y) hsymm
    have hbridge := (Formula.mapVars_subst_alpha σ x (σ.symm y) α).finDerives_both.1
    rw [σ.apply_symm_apply] at hbridge
    have hbridge' : FinDerives ((α.mapVars σ).subst (σ x) y :: Δ'.map (·.mapVars σ))
        ((α.subst x (σ.symm y)).mapVars σ) :=
      hbridge.weakenSingleton List.mem_cons_self
    exact hbridge'.cut (hstep.weaken fun φ hφ ↦ by
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ'))
  | @constDomain Δ' x α Q hx _ ih =>
    have hx' : σ x ∉ (α.mapVars σ).freeVars := by
      rwa [mem_freeVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
    simpa only [Formula.mapVars_all, Formula.mapVars_or] using FinDerives.constDomain hx' ih
  | doubleNegShift _ ih =>
    simpa only [Formula.mapVars_all, Formula.mapVars_neg] using FinDerives.doubleNegShift ih
  | dualNegOr _ _ ih₁ ih₂ =>
    simpa only [Formula.mapVars_dualNeg, Formula.mapVars_or] using FinDerives.dualNegOr ih₁ ih₂
  | dualNegShift _ ih =>
    simpa only [Formula.mapVars_all, Formula.mapVars_dualNeg, Formula.mapVars_ex] using
      FinDerives.dualNegShift ih

/-- Proposition 1(iii) (`\label{SD}`, Section 2, line 338): if `α ⊣⊢ β` and `δ'` results from
replacing some or all occurrences of `α` by `β` inside `δ`, then `δ' ⊣⊢ δ`. -/
theorem prop_SD_iii {α β δ δ' : Formula Rel Var}
    (h : Derives {α} β ∧ Derives {β} α) (hrep : Formula.ReplaceSpec α β δ δ') :
    Derives {δ'} δ ∧ Derives {δ} δ' := by
  induction hrep with
  | here => exact ⟨h.2, h.1⟩
  | refl _ => exact ⟨Derives.hyp (Set.mem_singleton _), Derives.hyp (Set.mem_singleton _)⟩
  | and _ _ ih₁ ih₂ =>
    have hw {a b : Formula Rel Var} : ({a} : Set _) ⊆ insert a {b} :=
      Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    refine ⟨.andIntro
        ((Derives.andElimLeft (Derives.hyp (Set.mem_singleton _))).cut (ih₁.1.weaken hw))
        ((Derives.andElimRight (Derives.hyp (Set.mem_singleton _))).cut (ih₂.1.weaken hw)),
      .andIntro
        ((Derives.andElimLeft (Derives.hyp (Set.mem_singleton _))).cut (ih₁.2.weaken hw))
        ((Derives.andElimRight (Derives.hyp (Set.mem_singleton _))).cut (ih₂.2.weaken hw))⟩
  | or _ _ ih₁ ih₂ =>
    have hw {a b : Formula Rel Var} : ({a} : Set _) ⊆ insert a {b} :=
      Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    refine ⟨.orElim (Derives.hyp (Set.mem_singleton _))
        (.orIntroLeft (ih₁.1.weaken hw)) (.orIntroRight (ih₂.1.weaken hw)),
      .orElim (Derives.hyp (Set.mem_singleton _))
        (.orIntroLeft (ih₁.2.weaken hw)) (.orIntroRight (ih₂.2.weaken hw))⟩
  | neg _ ih =>
    refine ⟨.negIntro (.negElim
        (ih.2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))),
      .negIntro (.negElim
        (ih.1.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _))))⟩
  | dualNeg _ ih => exact prop_SD_ii ih
  | @all x γ γ' _ ih =>
    rcases ih.1 with ⟨Δ₁, hΔ₁, hd₁⟩
    rcases ih.2 with ⟨Δ₂, hΔ₂, hd₂⟩
    have hd₁' : FinDerives [γ'] γ :=
      hd₁.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₁ φ hφ))
    have hd₂' : FinDerives [γ] γ' :=
      hd₂.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₂ φ hφ))
    refine ⟨⟨[.all x γ'], ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _,
        .allIntro ({x} ∪ γ.allVars ∪ γ'.allVars) fun y hy ↦ ?_⟩⟩,
      ⟨[.all x γ], ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _,
        .allIntro ({x} ∪ γ.allVars ∪ γ'.allVars) fun y hy ↦ ?_⟩⟩⟩
    · have hyγ : y ∉ γ.allVars := fun hm ↦ hy (by simp [hm])
      have hyγ' : y ∉ γ'.allVars := fun hm ↦ hy (by simp [hm])
      have hstep : FinDerives [.all x γ'] (γ'.mapVars (Equiv.swap x y)) :=
        (FinDerives.allElim (.hyp List.mem_cons_self)).cut
          ((mapVars_swap_alpha_subst x hyγ').symm.finDerives_both.1.weakenSingleton
            List.mem_cons_self)
      have hmap := hd₁'.mapVarsEquiv (Equiv.swap x y)
      have hback := (mapVars_swap_alpha_subst x hyγ).finDerives_both.1
      exact hstep.cut ((hmap.cut (hback.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)
    · have hyγ : y ∉ γ.allVars := fun hm ↦ hy (by simp [hm])
      have hyγ' : y ∉ γ'.allVars := fun hm ↦ hy (by simp [hm])
      have hstep : FinDerives [.all x γ] (γ.mapVars (Equiv.swap x y)) :=
        (FinDerives.allElim (.hyp List.mem_cons_self)).cut
          ((mapVars_swap_alpha_subst x hyγ).symm.finDerives_both.1.weakenSingleton
            List.mem_cons_self)
      have hmap := hd₂'.mapVarsEquiv (Equiv.swap x y)
      have hback := (mapVars_swap_alpha_subst x hyγ').finDerives_both.1
      exact hstep.cut ((hmap.cut (hback.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)
  | @ex x γ γ' _ ih =>
    rcases ih.1 with ⟨Δ₁, hΔ₁, hd₁⟩
    rcases ih.2 with ⟨Δ₂, hΔ₂, hd₂⟩
    have hd₁' : FinDerives [γ'] γ :=
      hd₁.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₁ φ hφ))
    have hd₂' : FinDerives [γ] γ' :=
      hd₂.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₂ φ hφ))
    refine ⟨⟨[.ex x γ'], ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _,
        .exElim ({x} ∪ γ.allVars ∪ γ'.allVars) (.hyp List.mem_cons_self) fun y hy ↦ ?_⟩⟩,
      ⟨[.ex x γ], ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _,
        .exElim ({x} ∪ γ.allVars ∪ γ'.allVars) (.hyp List.mem_cons_self) fun y hy ↦ ?_⟩⟩⟩
    · refine .exIntro (x := x) (y := y) ?_
      have h1 := (mapVars_swap_alpha_subst x (fun hm ↦ hy (by simp [hm]) : y ∉ γ'.allVars))
        |>.symm.finDerives_both.1
      have h2 := (mapVars_swap_alpha_subst x (fun hm ↦ hy (by simp [hm]) : y ∉ γ.allVars))
        |>.finDerives_both.1
      exact (h1.cut (((hd₁'.mapVarsEquiv (Equiv.swap x y)).cut
        (h2.weakenSingleton List.mem_cons_self)).weakenSingleton
          List.mem_cons_self)).weakenSingleton List.mem_cons_self
    · refine .exIntro (x := x) (y := y) ?_
      have h1 := (mapVars_swap_alpha_subst x (fun hm ↦ hy (by simp [hm]) : y ∉ γ.allVars))
        |>.symm.finDerives_both.1
      have h2 := (mapVars_swap_alpha_subst x (fun hm ↦ hy (by simp [hm]) : y ∉ γ'.allVars))
        |>.finDerives_both.1
      exact (h1.cut (((hd₂'.mapVarsEquiv (Equiv.swap x y)).cut
        (h2.weakenSingleton List.mem_cons_self)).weakenSingleton
          List.mem_cons_self)).weakenSingleton List.mem_cons_self
end ID3Congruence
end Papers.arxiv_2505_09302
