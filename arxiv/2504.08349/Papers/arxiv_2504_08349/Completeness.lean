module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Ekaterina
   Piotrovskaya, Elaine Pimentel, "A Proof-Theoretic Approach to the Semantics of Classical
   Linear Logic", arXiv:2504.08349, https://arxiv.org/abs/2504.08349, DOI:
   https://doi.org/10.46298/entics.16888. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08349.BaseExtension
public import Mathlib.Basic.Countable.Defs

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Encodable.Basic

/-!
# Completeness of Classical $\mathrm{MALL}$

This module formalizes Section 5 (Completeness) and the corresponding Appendix proofs of
Barroso-Nascimento, Piotrovskaya, and Pimentel, *"A Proof-Theoretic Approach to the Semantics of
Classical Linear Logic"* (`arXiv:2504.08349`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_08349.subformulaClosure`: the closure $\Gamma_S$ of a set of formulas
  $\Gamma$ under subformulas and their linear negations.
- `Papers.arxiv_2504_08349.AtomicMapping` and `Papers.arxiv_2504_08349.exists_atomicMapping`:
  injective atomic mappings $\sigma : \Gamma_S \cup \{\bot\} \to \At_\bot$ fixing atoms and $\bot$,
  together with their existence for any finite set of formulas over a countably infinite atom type.
- `Papers.arxiv_2504_08349.IsSimulationRule`, `Papers.arxiv_2504_08349.simulationRules`, and
  `Papers.arxiv_2504_08349.simulationBase`: the simulation base $\mathcal{U}$ associated with a
  set of formulas and an atomic mapping.
- `Papers.arxiv_2504_08349.supports_iff_baseDerives_simulationBase`: the simulation lemma
  showing $\Vdash^{\Gamma_{\At}}_{\mathcal{B}} \phi \iff \Gamma_{\At} \vdash_{\mathcal{B}} p^\phi$
  for every $\phi \in S$ and every extension $\mathcal{B} \ge \mathcal{U}$.
- `Papers.arxiv_2504_08349.exists_mallDeriv_hasBotMinorPremises_of_baseDerives`: back-translation
  from derivations in $\mathcal{U}$ to $\mathrm{MALL}$ derivations satisfying
  `MALLDeriv.HasBotMinorPremises`.
- `Papers.arxiv_2504_08349.exists_hasBotMinorPremises_of_valid` and
  `Papers.arxiv_2504_08349.completeness`: every valid inference $\Gamma \Vdash \phi$ admits a
  $\mathrm{MALL}$ derivation in which all applications of $\otimes\mathrm{E}$, $\oplus\mathrm{E}$,
  and $0\mathrm{E}$ (as well as $\parr\mathrm{E}$) have conclusion $\bot$, and hence
  $\Gamma \vdash_{\mathrm{MALL}} \phi$.

## Source correspondence

Corresponds to `completeness.tex` (Section 5) and
`appendix.tex` (Appendix proof of Lemma `lemma:completeness`):

- Definition [Atomic mapping]: `AtomicMapping`, `AtomicMapping.map_bot`, `AtomicMapping.map_atom'`,
  `exists_atomicMapping`.
- Definition [Simulation base]: `IsSimulationRule`, `simulationRules`, `simulationBase`.
- Lemma [completeness]: `supports_iff_baseDerives_simulationBase`.
- Theorem [completeness]: `exists_mallDeriv_hasBotMinorPremises_of_baseDerives`,
  `exists_hasBotMinorPremises_of_valid`, `completeness`.

## Formalization Notes

In `completeness.tex`, Definition [Simulation base] (line 21)
quantifies the rule schemas over $\phi, \psi \in \Gamma$ rather than $\Gamma_S \cup \{\bot\}$
(which omits subformula and $\bot$-negation instances needed in Lemma `lemma:completeness`), and
the $\parr\mathrm{I}$ rule display (line 111) writes $\neg p^\psi$ in place of $p^{\neg \psi}$
(compare `appendix.tex`, line 181). Both are corrected in `IsSimulationRule` / `simulationRules`.
-/

@[expose] public section

namespace Papers.arxiv_2504_08349

open LinearLogic

universe u

/-! ### Subformula closure and atomic mappings -/

/-- Subformula and negated-subformula closure `\Gamma_S` of a set of `MALLFormula`s `\Gamma`:
the set of all subformulas of formulas in `\Gamma` together with their linear negations. -/
def subformulaClosure {α : Type u} (Γ : Set (MALLFormula α)) : Set (MALLFormula α) :=
  {χ | ∃ ψ ∈ Γ, MALLFormula.IsSubformula χ ψ} ∪
    {χ | ∃ ψ ∈ Γ, ∃ τ, MALLFormula.IsSubformula τ ψ ∧ χ = τ.neg}

/-- Definitional membership characterization for `subformulaClosure`. -/
theorem mem_subformulaClosure_iff {α : Type u} {Γ : Set (MALLFormula α)} {χ : MALLFormula α} :
    χ ∈ subformulaClosure Γ ↔
      (∃ ψ ∈ Γ, MALLFormula.IsSubformula χ ψ) ∨
        (∃ ψ ∈ Γ, ∃ τ, MALLFormula.IsSubformula τ ψ ∧ χ = τ.neg) :=
  Iff.rfl

/-- Every subformula of a formula in `\Gamma` belongs to `subformulaClosure \Gamma`. -/
theorem isSubformula_mem_subformulaClosure {α : Type u} {Γ : Set (MALLFormula α)}
    {χ ψ : MALLFormula α} (hψ : ψ ∈ Γ) (hsub : MALLFormula.IsSubformula χ ψ) :
    χ ∈ subformulaClosure Γ :=
  Or.inl ⟨ψ, hψ, hsub⟩

/-- The linear negation of every subformula of a formula in `\Gamma` belongs to
`subformulaClosure \Gamma`. -/
theorem neg_isSubformula_mem_subformulaClosure {α : Type u} {Γ : Set (MALLFormula α)}
    {τ ψ : MALLFormula α} (hψ : ψ ∈ Γ) (hsub : MALLFormula.IsSubformula τ ψ) :
    τ.neg ∈ subformulaClosure Γ :=
  Or.inr ⟨ψ, hψ, τ, hsub, rfl⟩

/-- Every element of `\Gamma` belongs to `subformulaClosure \Gamma`. -/
theorem mem_subformulaClosure_of_mem {α : Type u} {Γ : Set (MALLFormula α)}
    {ψ : MALLFormula α} (hψ : ψ ∈ Γ) :
    ψ ∈ subformulaClosure Γ :=
  isSubformula_mem_subformulaClosure hψ (MALLFormula.IsSubformula.refl ψ)

/-- The linear negation of every element of `\Gamma` belongs to `subformulaClosure \Gamma`. -/
theorem neg_mem_subformulaClosure_of_mem {α : Type u} {Γ : Set (MALLFormula α)}
    {ψ : MALLFormula α} (hψ : ψ ∈ Γ) :
    ψ.neg ∈ subformulaClosure Γ :=
  neg_isSubformula_mem_subformulaClosure hψ (MALLFormula.IsSubformula.refl ψ)

/-- Every subformula of a formula in `\Gamma` belongs to
`insert .bot (subformulaClosure \Gamma)`. -/
theorem mem_insert_bot_subformulaClosure {α : Type u} {Γ : Set (MALLFormula α)}
    {χ ψ : MALLFormula α} (hψ : ψ ∈ Γ) (hsub : MALLFormula.IsSubformula χ ψ) :
    χ ∈ insert .bot (subformulaClosure Γ) :=
  Set.mem_insert_of_mem .bot (isSubformula_mem_subformulaClosure hψ hsub)

/-- The negation of every subformula of a formula in `\Gamma` belongs to
`insert .bot (subformulaClosure \Gamma)`. -/
theorem neg_mem_insert_bot_subformulaClosure {α : Type u} {Γ : Set (MALLFormula α)}
    {τ ψ : MALLFormula α} (hψ : ψ ∈ Γ) (hsub : MALLFormula.IsSubformula τ ψ) :
    τ.neg ∈ insert .bot (subformulaClosure Γ) :=
  Set.mem_insert_of_mem .bot (neg_isSubformula_mem_subformulaClosure hψ hsub)

/-- Monotonicity of `subformulaClosure` under set inclusion. -/
theorem subformulaClosure_mono {α : Type u} {Γ Δ : Set (MALLFormula α)} (h : Γ ⊆ Δ) :
    subformulaClosure Γ ⊆ subformulaClosure Δ := by
  rintro χ (⟨ψ, hψ, hsub⟩ | ⟨ψ, hψ, τ, hsub, rfl⟩)
  · exact isSubformula_mem_subformulaClosure (h hψ) hsub
  · exact neg_isSubformula_mem_subformulaClosure (h hψ) hsub

/-- An atomic mapping `\sigma` for a set of formulas `\Gamma` assigns to each formula in
`\Gamma_S \cup \{\bot\}` an element of `\At \cup \{\bot\}` injectively while fixing all atoms and
`\bot` in `\Gamma_S \cup \{\bot\}`. -/
structure AtomicMapping {α : Type u} (Γ : Set (MALLFormula α)) : Type u where
  /-- Underlying assignment `\phi \mapsto p^\phi`. -/
  toFun : MALLFormula α → BaseAtom α
  /-- Injectivity of `\sigma` on `\Gamma_S \cup \{\bot\}`. -/
  injOn : Set.InjOn toFun (insert .bot (subformulaClosure Γ))
  /-- `\sigma` fixes atomic formulas and `\bot` within `\Gamma_S \cup \{\bot\}`. -/
  map_atom : ∀ p : BaseAtom α,
    p.toFormula ∈ insert .bot (subformulaClosure Γ) → toFun p.toFormula = p

namespace AtomicMapping

variable {α : Type u}

/-- Every atomic mapping sends `\bot` to `BaseAtom.bot`. -/
@[simp]
theorem map_bot {Γ : Set (MALLFormula α)} (σ : AtomicMapping Γ) :
    σ.toFun .bot = .bot :=
  σ.map_atom .bot (Set.mem_insert MALLFormula.bot _)

/-- Every atomic mapping fixes propositional atoms in `insert .bot (subformulaClosure \Gamma)`. -/
theorem map_atom' {Γ : Set (MALLFormula α)} (σ : AtomicMapping Γ) (a : α)
    (ha : MALLFormula.atom a ∈ insert .bot (subformulaClosure Γ)) :
    σ.toFun (.atom a) = .atom a :=
  σ.map_atom (.atom a) ha

/-- Equality of images under an atomic mapping on `insert .bot (subformulaClosure \Gamma)`. -/
theorem inj_iff {Γ : Set (MALLFormula α)} (σ : AtomicMapping Γ)
    {φ ψ : MALLFormula α}
    (hφ : φ ∈ insert .bot (subformulaClosure Γ))
    (hψ : ψ ∈ insert .bot (subformulaClosure Γ)) :
    σ.toFun φ = σ.toFun ψ ↔ φ = ψ :=
  σ.injOn.eq_iff hφ hψ

end AtomicMapping

private def formulaCode {α : Type u} [Encodable α] : MALLFormula α → ℕ
  | .bot => 0
  | .one => 1
  | .top => 2
  | .zero => 3
  | .atom a => 4 + 10 * Encodable.encode a
  | .tensor φ ψ => 5 + 10 * Encodable.encode (formulaCode φ, formulaCode ψ)
  | .lolli φ ψ => 6 + 10 * Encodable.encode (formulaCode φ, formulaCode ψ)
  | .parr φ ψ => 7 + 10 * Encodable.encode (formulaCode φ, formulaCode ψ)
  | .amp φ ψ => 8 + 10 * Encodable.encode (formulaCode φ, formulaCode ψ)
  | .plus φ ψ => 9 + 10 * Encodable.encode (formulaCode φ, formulaCode ψ)

private theorem formulaCode_injective {α : Type u} [Encodable α] :
    Function.Injective (formulaCode (α := α)) := by
  intro φ
  induction φ with
  | atom a =>
    intro ψ h
    cases ψ with
    | atom b =>
      simp only [formulaCode] at h
      have ha : Encodable.encode a = Encodable.encode b := by omega
      rw [Encodable.encode_inj.mp ha]
    | _ => simp only [formulaCode] at h; omega
  | bot =>
    intro ψ h
    cases ψ <;> simp only [formulaCode] at h <;> first | rfl | omega
  | one =>
    intro ψ h
    cases ψ <;> simp only [formulaCode] at h <;> first | rfl | omega
  | top =>
    intro ψ h
    cases ψ <;> simp only [formulaCode] at h <;> first | rfl | omega
  | zero =>
    intro ψ h
    cases ψ <;> simp only [formulaCode] at h <;> first | rfl | omega
  | tensor φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | tensor ψ₁ ψ₂ =>
      simp only [formulaCode] at h
      have hp : Encodable.encode (formulaCode φ₁, formulaCode φ₂) =
          Encodable.encode (formulaCode ψ₁, formulaCode ψ₂) := by omega
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (Encodable.encode_inj.mp hp)
      rw [ih₁ h₁, ih₂ h₂]
    | _ => simp only [formulaCode] at h; omega
  | lolli φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | lolli ψ₁ ψ₂ =>
      simp only [formulaCode] at h
      have hp : Encodable.encode (formulaCode φ₁, formulaCode φ₂) =
          Encodable.encode (formulaCode ψ₁, formulaCode ψ₂) := by omega
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (Encodable.encode_inj.mp hp)
      rw [ih₁ h₁, ih₂ h₂]
    | _ => simp only [formulaCode] at h; omega
  | parr φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | parr ψ₁ ψ₂ =>
      simp only [formulaCode] at h
      have hp : Encodable.encode (formulaCode φ₁, formulaCode φ₂) =
          Encodable.encode (formulaCode ψ₁, formulaCode ψ₂) := by omega
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (Encodable.encode_inj.mp hp)
      rw [ih₁ h₁, ih₂ h₂]
    | _ => simp only [formulaCode] at h; omega
  | amp φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | amp ψ₁ ψ₂ =>
      simp only [formulaCode] at h
      have hp : Encodable.encode (formulaCode φ₁, formulaCode φ₂) =
          Encodable.encode (formulaCode ψ₁, formulaCode ψ₂) := by omega
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (Encodable.encode_inj.mp hp)
      rw [ih₁ h₁, ih₂ h₂]
    | _ => simp only [formulaCode] at h; omega
  | plus φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | plus ψ₁ ψ₂ =>
      simp only [formulaCode] at h
      have hp : Encodable.encode (formulaCode φ₁, formulaCode φ₂) =
          Encodable.encode (formulaCode ψ₁, formulaCode ψ₂) := by omega
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (Encodable.encode_inj.mp hp)
      rw [ih₁ h₁, ih₂ h₂]
    | _ => simp only [formulaCode] at h; omega

private theorem atom_mem_biUnion_of_mem_insert_bot {α : Type u} [DecidableEq α]
    {Γ : Finset (MALLFormula α)} {a : α}
    (ha : MALLFormula.atom a ∈ insert .bot (subformulaClosure (Γ : Set (MALLFormula α)))) :
    a ∈ Γ.biUnion MALLFormula.atomsFinset := by
  rcases Set.mem_insert_iff.mp ha with hbot | hsub
  · cases hbot
  · rcases hsub with ⟨ψ, hψ, hsub⟩ | ⟨ψ, hψ, τ, _, heq⟩
    · refine Finset.mem_biUnion.mpr ⟨ψ, hψ, ?_⟩
      exact MALLFormula.atomsFinset_subset_of_isSubformula hsub (Finset.mem_singleton_self a)
    · rw [MALLFormula.neg_def] at heq
      cases heq

/-- Existence of an atomic mapping for any finite set of formulas `\Gamma` over a countably
infinite type `\alpha` of propositional atoms. -/
theorem exists_atomicMapping {α : Type u} [Countable α] [Infinite α]
    (Γ : Finset (MALLFormula α)) :
    Nonempty (AtomicMapping (Γ : Set (MALLFormula α))) := by
  classical
  let enc : Encodable α := Encodable.ofCountable α
  let used : Finset α := Γ.biUnion MALLFormula.atomsFinset
  have hinf : Infinite ↑(Set.univ \ (used : Set α)) :=
    (Set.infinite_univ.sdiff used.finite_toSet).to_subtype
  let emb : ℕ ↪ ↑(Set.univ \ (used : Set α)) :=
    Infinite.natEmbedding ↑(Set.univ \ (used : Set α))
  let toFun : MALLFormula α → BaseAtom α
    | .bot => .bot
    | .atom a => .atom a
    | χ => .atom (emb (formulaCode χ)).1
  refine ⟨⟨toFun, ?_, ?_⟩⟩
  · intro φ hφ ψ hψ heq
    have hfresh : ∀ n : ℕ, (emb n).1 ∉ used := fun n => (emb n).2.2
    cases φ <;> cases ψ <;> simp only [toFun] at heq
    case atom.atom a b =>
      injection heq with hab
      rw [hab]
    all_goals
      first
      | rfl
      | contradiction
      | (injection heq with ha
         exact False.elim (hfresh _ (ha ▸ atom_mem_biUnion_of_mem_insert_bot hφ)))
      | (injection heq with hb
         exact False.elim (hfresh _ (hb.symm ▸ atom_mem_biUnion_of_mem_insert_bot hψ)))
      | (injection heq with hval
         exact formulaCode_injective (emb.injective (Subtype.ext hval)))
  · intro p _
    cases p <;> rfl

/-! ### Simulation base -/

/-- Inductive characterization of the 15 rule schemas forming the simulation base `\mathcal{U}`
for a formula set `\Gamma` and atomic mapping `\sigma`. -/
inductive IsSimulationRule {α : Type u} (Γ : Set (MALLFormula α)) (σ : AtomicMapping Γ) :
    AtomicRule α → Prop
  /-- Simulation reductio ad absurdum `Raa`: from `\Gamma_{\At}, p^{\neg \phi} \vdash \bot`
  infer `\Gamma_{\At} \vdash p^\phi`. -/
  | raa {φ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ insert .bot (subformulaClosure Γ))
      (hneg : φ.neg ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ ⟨[⟨Γ_At + {σ.toFun φ.neg}, .bot⟩], ⟨Γ_At, σ.toFun φ⟩⟩
  /-- Simulation `\top` introduction `p^\top I`: infer `\Gamma_{\At} \vdash p^\top`. -/
  | topI (Γ_At : Multiset (BaseAtom α))
      (htop : MALLFormula.top ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ ⟨[], ⟨Γ_At, σ.toFun .top⟩⟩
  /-- Simulation `0` elimination `0E`: from `\Gamma_{\At} \vdash p^0` infer
  `\Gamma_{\At}, \Delta_{\At} \vdash \bot`. -/
  | zeroE (Γ_At Δ_At : Multiset (BaseAtom α))
      (hzero : MALLFormula.zero ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ ⟨[⟨Γ_At, σ.toFun .zero⟩], ⟨Γ_At + Δ_At, .bot⟩⟩
  /-- Simulation `\otimes` introduction `\otimes I`: from `\Gamma_{\At} \vdash p^\phi` and
  `\Delta_{\At} \vdash p^\psi` infer `\Gamma_{\At}, \Delta_{\At} \vdash p^{\phi \otimes \psi}`. -/
  | tensorI {φ ψ : MALLFormula α} (Γ_At Δ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ insert .bot (subformulaClosure Γ))
      (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
      (ht : φ.tensor ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun φ⟩, ⟨Δ_At, σ.toFun ψ⟩], ⟨Γ_At + Δ_At, σ.toFun (φ.tensor ψ)⟩⟩
  /-- Simulation `1` introduction `1I`: infer `\vdash p^1`. -/
  | oneI (hone : MALLFormula.one ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ ⟨[], ⟨0, σ.toFun .one⟩⟩
  /-- Simulation `\with` introduction `\with I`: from `\Gamma_{\At} \vdash p^\phi` and
  `\Gamma_{\At} \vdash p^\psi` infer `\Gamma_{\At} \vdash p^{\phi \with \psi}`. -/
  | ampI {φ ψ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ insert .bot (subformulaClosure Γ))
      (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
      (ha : φ.amp ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun φ⟩, ⟨Γ_At, σ.toFun ψ⟩], ⟨Γ_At, σ.toFun (φ.amp ψ)⟩⟩
  /-- Simulation `\otimes` elimination `\otimes E`: from `\Gamma_{\At} \vdash p^{\phi \otimes \psi}`
  and `\Delta_{\At}, p^\phi, p^\psi \vdash \bot` infer `\Gamma_{\At}, \Delta_{\At} \vdash \bot`. -/
  | tensorE {φ ψ : MALLFormula α} (Γ_At Δ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ insert .bot (subformulaClosure Γ))
      (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
      (ht : φ.tensor ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun (φ.tensor ψ)⟩, ⟨Δ_At + {σ.toFun φ, σ.toFun ψ}, .bot⟩],
          ⟨Γ_At + Δ_At, .bot⟩⟩
  /-- Simulation `1` elimination `1E`: from `\Gamma_{\At} \vdash p^\phi` and
  `\Delta_{\At} \vdash p^1` infer `\Gamma_{\At}, \Delta_{\At} \vdash p^\phi`. -/
  | oneE {φ : MALLFormula α} (Γ_At Δ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ insert .bot (subformulaClosure Γ))
      (hone : MALLFormula.one ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun φ⟩, ⟨Δ_At, σ.toFun .one⟩], ⟨Γ_At + Δ_At, σ.toFun φ⟩⟩
  /-- Simulation `\with` first elimination `\with E_1`: from
  `\Gamma_{\At} \vdash p^{\phi_1 \with \phi_2}` infer `\Gamma_{\At} \vdash p^{\phi_1}`. -/
  | ampE₁ {φ₁ φ₂ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (h₁ : φ₁ ∈ insert .bot (subformulaClosure Γ))
      (h₂ : φ₂ ∈ insert .bot (subformulaClosure Γ))
      (ha : φ₁.amp φ₂ ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ ⟨[⟨Γ_At, σ.toFun (φ₁.amp φ₂)⟩], ⟨Γ_At, σ.toFun φ₁⟩⟩
  /-- Simulation `\with` second elimination `\with E_2`: from
  `\Gamma_{\At} \vdash p^{\phi_1 \with \phi_2}` infer `\Gamma_{\At} \vdash p^{\phi_2}`. -/
  | ampE₂ {φ₁ φ₂ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (h₁ : φ₁ ∈ insert .bot (subformulaClosure Γ))
      (h₂ : φ₂ ∈ insert .bot (subformulaClosure Γ))
      (ha : φ₁.amp φ₂ ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ ⟨[⟨Γ_At, σ.toFun (φ₁.amp φ₂)⟩], ⟨Γ_At, σ.toFun φ₂⟩⟩
  /-- Simulation `\multimap` introduction `\multimap I`: from
  `\Gamma_{\At}, p^\phi \vdash p^\psi` infer `\Gamma_{\At} \vdash p^{\phi \multimap \psi}`. -/
  | lolliI {φ ψ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ insert .bot (subformulaClosure Γ))
      (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
      (hl : φ.lolli ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ
        ⟨[⟨Γ_At + {σ.toFun φ}, σ.toFun ψ⟩], ⟨Γ_At, σ.toFun (φ.lolli ψ)⟩⟩
  /-- Simulation `\parr` introduction `\parr I`: from
  `\Gamma_{\At}, p^{\neg \phi}, p^{\neg \psi} \vdash \bot` infer
  `\Gamma_{\At} \vdash p^{\phi \parr \psi}`. -/
  | parrI {φ ψ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ insert .bot (subformulaClosure Γ))
      (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
      (hnφ : φ.neg ∈ insert .bot (subformulaClosure Γ))
      (hnψ : ψ.neg ∈ insert .bot (subformulaClosure Γ))
      (hp : φ.parr ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ
        ⟨[⟨Γ_At + {σ.toFun φ.neg, σ.toFun ψ.neg}, .bot⟩], ⟨Γ_At, σ.toFun (φ.parr ψ)⟩⟩
  /-- Simulation `\oplus` first introduction `\oplus I_1`: from `\Gamma_{\At} \vdash p^{\phi_1}`
  infer `\Gamma_{\At} \vdash p^{\phi_1 \oplus \phi_2}`. -/
  | plusI₁ {φ₁ φ₂ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (h₁ : φ₁ ∈ insert .bot (subformulaClosure Γ))
      (h₂ : φ₂ ∈ insert .bot (subformulaClosure Γ))
      (hp : φ₁.plus φ₂ ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ ⟨[⟨Γ_At, σ.toFun φ₁⟩], ⟨Γ_At, σ.toFun (φ₁.plus φ₂)⟩⟩
  /-- Simulation `\oplus` second introduction `\oplus I_2`: from `\Gamma_{\At} \vdash p^{\phi_2}`
  infer `\Gamma_{\At} \vdash p^{\phi_1 \oplus \phi_2}`. -/
  | plusI₂ {φ₁ φ₂ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (h₁ : φ₁ ∈ insert .bot (subformulaClosure Γ))
      (h₂ : φ₂ ∈ insert .bot (subformulaClosure Γ))
      (hp : φ₁.plus φ₂ ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ ⟨[⟨Γ_At, σ.toFun φ₂⟩], ⟨Γ_At, σ.toFun (φ₁.plus φ₂)⟩⟩
  /-- Simulation `\multimap` elimination `\multimap E`: from
  `\Gamma_{\At} \vdash p^{\phi \multimap \psi}` and `\Delta_{\At} \vdash p^\phi` infer
  `\Gamma_{\At}, \Delta_{\At} \vdash p^\psi`. -/
  | lolliE {φ ψ : MALLFormula α} (Γ_At Δ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ insert .bot (subformulaClosure Γ))
      (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
      (hl : φ.lolli ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun (φ.lolli ψ)⟩, ⟨Δ_At, σ.toFun φ⟩], ⟨Γ_At + Δ_At, σ.toFun ψ⟩⟩
  /-- Simulation `\parr` elimination `\parr E`: from
  `\Gamma_{\At} \vdash p^{\phi \parr \psi}`, `\Delta_{\At}, p^\phi \vdash \bot`, and
  `\Theta_{\At}, p^\psi \vdash \bot` infer `\Gamma_{\At}, \Delta_{\At}, \Theta_{\At} \vdash \bot`.
  -/
  | parrE {φ ψ : MALLFormula α} (Γ_At Δ_At Θ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ insert .bot (subformulaClosure Γ))
      (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
      (hp : φ.parr ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun (φ.parr ψ)⟩, ⟨Δ_At + {σ.toFun φ}, .bot⟩,
          ⟨Θ_At + {σ.toFun ψ}, .bot⟩], ⟨Γ_At + Δ_At + Θ_At, .bot⟩⟩
  /-- Simulation `\oplus` elimination `\oplus E`: from
  `\Gamma_{\At} \vdash p^{\phi \oplus \psi}`, `\Delta_{\At}, p^\phi \vdash \bot`, and
  `\Delta_{\At}, p^\psi \vdash \bot` infer `\Gamma_{\At}, \Delta_{\At} \vdash \bot`. -/
  | plusE {φ ψ : MALLFormula α} (Γ_At Δ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ insert .bot (subformulaClosure Γ))
      (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
      (hp : φ.plus ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun (φ.plus ψ)⟩, ⟨Δ_At + {σ.toFun φ}, .bot⟩,
          ⟨Δ_At + {σ.toFun ψ}, .bot⟩], ⟨Γ_At + Δ_At, .bot⟩⟩

/-- Set of atomic inference rules defining the simulation base for `\Gamma` and `\sigma`. -/
def simulationRules {α : Type u} (Γ : Set (MALLFormula α)) (σ : AtomicMapping Γ) :
    Set (AtomicRule α) :=
  {r | IsSimulationRule Γ σ r}

/-- Membership characterization for `simulationRules`. -/
theorem mem_simulationRules_iff {α : Type u} {Γ : Set (MALLFormula α)}
    {σ : AtomicMapping Γ} {r : AtomicRule α} :
    r ∈ simulationRules Γ σ ↔ IsSimulationRule Γ σ r :=
  Iff.rfl

/-- Simulation base `\mathcal{U}` associated with a formula set `\Gamma` and atomic mapping
`\sigma`, obtained by closing `simulationRules \Gamma \sigma` under `Ax` and `Subs`. -/
def simulationBase {α : Type u} (Γ : Set (MALLFormula α)) (σ : AtomicMapping Γ) :
    AtomicBase α :=
  AtomicBase.ofRules (simulationRules Γ σ)

/-- Membership characterization for `simulationBase`. -/
theorem mem_simulationBase_iff {α : Type u} {Γ : Set (MALLFormula α)}
    {σ : AtomicMapping Γ} {r : AtomicRule α} :
    r ∈ (simulationBase Γ σ).rules ↔
      r ∈ (AtomicBase.structural : AtomicBase α).rules ∨ IsSimulationRule Γ σ r :=
  AtomicBase.mem_ofRules_iff

section SimulationRulesAPI

variable {α : Type u} {Γ : Set (MALLFormula α)} {σ : AtomicMapping Γ} {B : AtomicBase α}

private theorem mem_rules_of_sim (hB : simulationBase Γ σ ≤ B) {r : AtomicRule α}
    (hr : IsSimulationRule Γ σ r) : r ∈ B.rules :=
  hB (AtomicBase.subset_rules_ofRules (simulationRules Γ σ) hr)

private theorem sim_raa (hB : simulationBase Γ σ ≤ B) {φ : MALLFormula α}
    (Γ_At : Multiset (BaseAtom α)) (hφ : φ ∈ insert .bot (subformulaClosure Γ))
    (hneg : φ.neg ∈ insert .bot (subformulaClosure Γ))
    (h : BaseDerives B (Γ_At + {σ.toFun φ.neg}) .bot) :
    BaseDerives B Γ_At (σ.toFun φ) := by
  refine BaseDerives.rule (mem_rules_of_sim hB (IsSimulationRule.raa Γ_At hφ hneg)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  exact h

private theorem sim_topI (hB : simulationBase Γ σ ≤ B) (Γ_At : Multiset (BaseAtom α))
    (htop : MALLFormula.top ∈ insert .bot (subformulaClosure Γ)) :
    BaseDerives B Γ_At (σ.toFun .top) := by
  refine BaseDerives.rule (mem_rules_of_sim hB (IsSimulationRule.topI Γ_At htop)) ?_
  intro s hs
  simp at hs

private theorem sim_zeroE (hB : simulationBase Γ σ ≤ B) (Γ_At Δ_At : Multiset (BaseAtom α))
    (hzero : MALLFormula.zero ∈ insert .bot (subformulaClosure Γ))
    (h : BaseDerives B Γ_At (σ.toFun .zero)) :
    BaseDerives B (Γ_At + Δ_At) .bot := by
  refine BaseDerives.rule (mem_rules_of_sim hB (IsSimulationRule.zeroE Γ_At Δ_At hzero)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  exact h

private theorem sim_tensorI (hB : simulationBase Γ σ ≤ B) {φ ψ : MALLFormula α}
    (Γ_At Δ_At : Multiset (BaseAtom α))
    (hφ : φ ∈ insert .bot (subformulaClosure Γ))
    (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
    (ht : φ.tensor ψ ∈ insert .bot (subformulaClosure Γ))
    (h₁ : BaseDerives B Γ_At (σ.toFun φ)) (h₂ : BaseDerives B Δ_At (σ.toFun ψ)) :
    BaseDerives B (Γ_At + Δ_At) (σ.toFun (φ.tensor ψ)) := by
  refine BaseDerives.rule
    (mem_rules_of_sim hB (IsSimulationRule.tensorI Γ_At Δ_At hφ hψ ht)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> assumption

private theorem sim_oneI (hB : simulationBase Γ σ ≤ B)
    (hone : MALLFormula.one ∈ insert .bot (subformulaClosure Γ)) :
    BaseDerives B 0 (σ.toFun .one) := by
  refine BaseDerives.rule (mem_rules_of_sim hB (IsSimulationRule.oneI hone)) ?_
  intro s hs
  simp at hs

private theorem sim_ampI (hB : simulationBase Γ σ ≤ B) {φ ψ : MALLFormula α}
    (Γ_At : Multiset (BaseAtom α))
    (hφ : φ ∈ insert .bot (subformulaClosure Γ))
    (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
    (ha : φ.amp ψ ∈ insert .bot (subformulaClosure Γ))
    (h₁ : BaseDerives B Γ_At (σ.toFun φ)) (h₂ : BaseDerives B Γ_At (σ.toFun ψ)) :
    BaseDerives B Γ_At (σ.toFun (φ.amp ψ)) := by
  refine BaseDerives.rule (mem_rules_of_sim hB (IsSimulationRule.ampI Γ_At hφ hψ ha)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> assumption

private theorem sim_tensorE (hB : simulationBase Γ σ ≤ B) {φ ψ : MALLFormula α}
    (Γ_At Δ_At : Multiset (BaseAtom α))
    (hφ : φ ∈ insert .bot (subformulaClosure Γ))
    (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
    (ht : φ.tensor ψ ∈ insert .bot (subformulaClosure Γ))
    (h₁ : BaseDerives B Γ_At (σ.toFun (φ.tensor ψ)))
    (h₂ : BaseDerives B (Δ_At + {σ.toFun φ, σ.toFun ψ}) .bot) :
    BaseDerives B (Γ_At + Δ_At) .bot := by
  refine BaseDerives.rule
    (mem_rules_of_sim hB (IsSimulationRule.tensorE Γ_At Δ_At hφ hψ ht)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> assumption

private theorem sim_oneE (hB : simulationBase Γ σ ≤ B) {φ : MALLFormula α}
    (Γ_At Δ_At : Multiset (BaseAtom α))
    (hφ : φ ∈ insert .bot (subformulaClosure Γ))
    (hone : MALLFormula.one ∈ insert .bot (subformulaClosure Γ))
    (h₁ : BaseDerives B Γ_At (σ.toFun φ)) (h₂ : BaseDerives B Δ_At (σ.toFun .one)) :
    BaseDerives B (Γ_At + Δ_At) (σ.toFun φ) := by
  refine BaseDerives.rule (mem_rules_of_sim hB (IsSimulationRule.oneE Γ_At Δ_At hφ hone)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> assumption

private theorem sim_ampE₁ (hB : simulationBase Γ σ ≤ B) {φ₁ φ₂ : MALLFormula α}
    (Γ_At : Multiset (BaseAtom α))
    (h₁ : φ₁ ∈ insert .bot (subformulaClosure Γ))
    (h₂ : φ₂ ∈ insert .bot (subformulaClosure Γ))
    (ha : φ₁.amp φ₂ ∈ insert .bot (subformulaClosure Γ))
    (h : BaseDerives B Γ_At (σ.toFun (φ₁.amp φ₂))) :
    BaseDerives B Γ_At (σ.toFun φ₁) := by
  refine BaseDerives.rule (mem_rules_of_sim hB (IsSimulationRule.ampE₁ Γ_At h₁ h₂ ha)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  exact h

private theorem sim_ampE₂ (hB : simulationBase Γ σ ≤ B) {φ₁ φ₂ : MALLFormula α}
    (Γ_At : Multiset (BaseAtom α))
    (h₁ : φ₁ ∈ insert .bot (subformulaClosure Γ))
    (h₂ : φ₂ ∈ insert .bot (subformulaClosure Γ))
    (ha : φ₁.amp φ₂ ∈ insert .bot (subformulaClosure Γ))
    (h : BaseDerives B Γ_At (σ.toFun (φ₁.amp φ₂))) :
    BaseDerives B Γ_At (σ.toFun φ₂) := by
  refine BaseDerives.rule (mem_rules_of_sim hB (IsSimulationRule.ampE₂ Γ_At h₁ h₂ ha)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  exact h

private theorem sim_lolliI (hB : simulationBase Γ σ ≤ B) {φ ψ : MALLFormula α}
    (Γ_At : Multiset (BaseAtom α))
    (hφ : φ ∈ insert .bot (subformulaClosure Γ))
    (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
    (hl : φ.lolli ψ ∈ insert .bot (subformulaClosure Γ))
    (h : BaseDerives B (Γ_At + {σ.toFun φ}) (σ.toFun ψ)) :
    BaseDerives B Γ_At (σ.toFun (φ.lolli ψ)) := by
  refine BaseDerives.rule (mem_rules_of_sim hB (IsSimulationRule.lolliI Γ_At hφ hψ hl)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  exact h

private theorem sim_parrI (hB : simulationBase Γ σ ≤ B) {φ ψ : MALLFormula α}
    (Γ_At : Multiset (BaseAtom α))
    (hφ : φ ∈ insert .bot (subformulaClosure Γ))
    (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
    (hnφ : φ.neg ∈ insert .bot (subformulaClosure Γ))
    (hnψ : ψ.neg ∈ insert .bot (subformulaClosure Γ))
    (hp : φ.parr ψ ∈ insert .bot (subformulaClosure Γ))
    (h : BaseDerives B (Γ_At + {σ.toFun φ.neg, σ.toFun ψ.neg}) .bot) :
    BaseDerives B Γ_At (σ.toFun (φ.parr ψ)) := by
  refine BaseDerives.rule
    (mem_rules_of_sim hB (IsSimulationRule.parrI Γ_At hφ hψ hnφ hnψ hp)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  exact h

private theorem sim_plusI₁ (hB : simulationBase Γ σ ≤ B) {φ₁ φ₂ : MALLFormula α}
    (Γ_At : Multiset (BaseAtom α))
    (h₁ : φ₁ ∈ insert .bot (subformulaClosure Γ))
    (h₂ : φ₂ ∈ insert .bot (subformulaClosure Γ))
    (hp : φ₁.plus φ₂ ∈ insert .bot (subformulaClosure Γ))
    (h : BaseDerives B Γ_At (σ.toFun φ₁)) :
    BaseDerives B Γ_At (σ.toFun (φ₁.plus φ₂)) := by
  refine BaseDerives.rule (mem_rules_of_sim hB (IsSimulationRule.plusI₁ Γ_At h₁ h₂ hp)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  exact h

private theorem sim_plusI₂ (hB : simulationBase Γ σ ≤ B) {φ₁ φ₂ : MALLFormula α}
    (Γ_At : Multiset (BaseAtom α))
    (h₁ : φ₁ ∈ insert .bot (subformulaClosure Γ))
    (h₂ : φ₂ ∈ insert .bot (subformulaClosure Γ))
    (hp : φ₁.plus φ₂ ∈ insert .bot (subformulaClosure Γ))
    (h : BaseDerives B Γ_At (σ.toFun φ₂)) :
    BaseDerives B Γ_At (σ.toFun (φ₁.plus φ₂)) := by
  refine BaseDerives.rule (mem_rules_of_sim hB (IsSimulationRule.plusI₂ Γ_At h₁ h₂ hp)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  exact h

private theorem sim_lolliE (hB : simulationBase Γ σ ≤ B) {φ ψ : MALLFormula α}
    (Γ_At Δ_At : Multiset (BaseAtom α))
    (hφ : φ ∈ insert .bot (subformulaClosure Γ))
    (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
    (hl : φ.lolli ψ ∈ insert .bot (subformulaClosure Γ))
    (h₁ : BaseDerives B Γ_At (σ.toFun (φ.lolli ψ))) (h₂ : BaseDerives B Δ_At (σ.toFun φ)) :
    BaseDerives B (Γ_At + Δ_At) (σ.toFun ψ) := by
  refine BaseDerives.rule
    (mem_rules_of_sim hB (IsSimulationRule.lolliE Γ_At Δ_At hφ hψ hl)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> assumption

private theorem sim_parrE (hB : simulationBase Γ σ ≤ B) {φ ψ : MALLFormula α}
    (Γ_At Δ_At Θ_At : Multiset (BaseAtom α))
    (hφ : φ ∈ insert .bot (subformulaClosure Γ))
    (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
    (hp : φ.parr ψ ∈ insert .bot (subformulaClosure Γ))
    (h₁ : BaseDerives B Γ_At (σ.toFun (φ.parr ψ)))
    (h₂ : BaseDerives B (Δ_At + {σ.toFun φ}) .bot)
    (h₃ : BaseDerives B (Θ_At + {σ.toFun ψ}) .bot) :
    BaseDerives B (Γ_At + Δ_At + Θ_At) .bot := by
  refine BaseDerives.rule
    (mem_rules_of_sim hB (IsSimulationRule.parrE Γ_At Δ_At Θ_At hφ hψ hp)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> assumption

private theorem sim_plusE (hB : simulationBase Γ σ ≤ B) {φ ψ : MALLFormula α}
    (Γ_At Δ_At : Multiset (BaseAtom α))
    (hφ : φ ∈ insert .bot (subformulaClosure Γ))
    (hψ : ψ ∈ insert .bot (subformulaClosure Γ))
    (hp : φ.plus ψ ∈ insert .bot (subformulaClosure Γ))
    (h₁ : BaseDerives B Γ_At (σ.toFun (φ.plus ψ)))
    (h₂ : BaseDerives B (Δ_At + {σ.toFun φ}) .bot)
    (h₃ : BaseDerives B (Δ_At + {σ.toFun ψ}) .bot) :
    BaseDerives B (Γ_At + Δ_At) .bot := by
  refine BaseDerives.rule
    (mem_rules_of_sim hB (IsSimulationRule.plusE Γ_At Δ_At hφ hψ hp)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> assumption

private theorem sim_add_neg_bot (hB : simulationBase Γ σ ≤ B) {φ : MALLFormula α}
    (hφ : φ ∈ insert .bot (subformulaClosure Γ))
    (hneg : φ.neg ∈ insert .bot (subformulaClosure Γ))
    {Δ_At : Multiset (BaseAtom α)} (h : BaseDerives B Δ_At (σ.toFun φ)) :
    BaseDerives B (Δ_At + {σ.toFun φ.neg}) .bot := by
  have hbot : MALLFormula.bot ∈ insert .bot (subformulaClosure Γ) :=
    Set.mem_insert MALLFormula.bot _
  have hl : BaseDerives B ({σ.toFun φ.neg} + Δ_At) (σ.toFun .bot) :=
    sim_lolliE hB {σ.toFun φ.neg} Δ_At hφ hbot hneg (BaseDerives.ax B (σ.toFun φ.neg)) h
  rw [σ.map_bot, add_comm] at hl
  exact hl

end SimulationRulesAPI

/-! ### Simulation lemma (`Lemma [completeness]`) -/

/-- Subformula simulation lemma: for any formula `\psi \in S`, any subformula `\chi` of `\psi`,
any base extension `\mathcal{B} \ge \mathcal{U}`, and any atomic context `\Gamma_{\At}`,
`\Vdash^{\Gamma_{\At}}_{\mathcal{B}} \chi \iff \Gamma_{\At} \vdash_{\mathcal{B}} p^{\chi}`. -/
theorem supports_iff_baseDerives_simulationBase_of_isSubformula {α : Type u}
    (S : Set (MALLFormula α)) (σ : AtomicMapping S)
    {ψ χ : MALLFormula α} (hψ : ψ ∈ S) (hsub : MALLFormula.IsSubformula χ ψ) :
    ∀ (B : AtomicBase α), simulationBase S σ ≤ B → ∀ (Γ_At : Multiset (BaseAtom α)),
      Supports B Γ_At χ ↔ BaseDerives B Γ_At (σ.toFun χ) := by
  induction χ with
  | atom a =>
    intro B hB Γ_At
    have ha_mem : MALLFormula.atom a ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hsub
    have hneg_mem : (MALLFormula.atom a).neg ∈ insert .bot (subformulaClosure S) :=
      neg_mem_insert_bot_subformulaClosure hψ hsub
    rw [σ.map_atom' a ha_mem]
    constructor
    · intro h
      have hax : BaseDerives B ({σ.toFun (MALLFormula.atom a).neg} + {BaseAtom.atom a}) .bot := by
        rw [add_comm]
        exact sim_add_neg_bot hB ha_mem hneg_mem
          (by simpa [σ.map_atom' a ha_mem] using BaseDerives.ax B (.atom a))
      have hbot : BaseDerives B (Γ_At + {σ.toFun (MALLFormula.atom a).neg}) .bot :=
        h B le_rfl {σ.toFun (MALLFormula.atom a).neg} hax
      have hres := sim_raa hB Γ_At ha_mem hneg_mem hbot
      simpa [σ.map_atom' a ha_mem] using hres
    · intro h
      exact supports_of_baseDerives (p := .atom a) h
  | bot =>
    intro B _ Γ_At
    rw [σ.map_bot, supports_bot_iff]
  | tensor α β ih₁ ih₂ =>
    intro B hB Γ_At
    have hα : MALLFormula.IsSubformula α ψ :=
      MALLFormula.IsSubformula.trans (MALLFormula.IsSubformula.tensor_left α β) hsub
    have hβ : MALLFormula.IsSubformula β ψ :=
      MALLFormula.IsSubformula.trans (MALLFormula.IsSubformula.tensor_right α β) hsub
    have hα_mem : α ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hα
    have hβ_mem : β ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hβ
    have ht_mem : α.tensor β ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hsub
    have hneg_mem : (α.tensor β).neg ∈ insert .bot (subformulaClosure S) :=
      neg_mem_insert_bot_subformulaClosure hψ hsub
    constructor
    · intro h
      refine sim_raa hB Γ_At ht_mem hneg_mem ?_
      rw [← supports_bot_iff]
      refine (supports_tensor_iff.mp h) B le_rfl {σ.toFun (α.tensor β).neg} ?_
      rw [infSupports_pair_iff_forall]
      intro C hBC Ξ₁ Ξ₂ h₁ h₂
      have hBC' : simulationBase S σ ≤ C := le_trans hB hBC
      have d₁ : BaseDerives C Ξ₁ (σ.toFun α) := (ih₁ hα C hBC' Ξ₁).mp h₁
      have d₂ : BaseDerives C Ξ₂ (σ.toFun β) := (ih₂ hβ C hBC' Ξ₂).mp h₂
      have d₁₂ : BaseDerives C (Ξ₁ + Ξ₂) (σ.toFun (α.tensor β)) :=
        sim_tensorI hBC' Ξ₁ Ξ₂ hα_mem hβ_mem ht_mem d₁ d₂
      exact supports_bot_iff.mpr (sim_add_neg_bot hBC' ht_mem hneg_mem d₁₂)
    · intro h
      rw [supports_tensor_iff]
      intro C hBC Δ hΔ
      have hBC' : simulationBase S σ ≤ C := le_trans hB hBC
      have hsupp₁ : Supports C {σ.toFun α} α :=
        (ih₁ hα C hBC' {σ.toFun α}).mpr (BaseDerives.ax C (σ.toFun α))
      have hsupp₂ : Supports C {σ.toFun β} β :=
        (ih₂ hβ C hBC' {σ.toFun β}).mpr (BaseDerives.ax C (σ.toFun β))
      have hbot : BaseDerives C ({σ.toFun α} + {σ.toFun β} + Δ) .bot :=
        supports_bot_iff.mp ((infSupports_pair_iff_forall.mp hΔ) C le_rfl
          {σ.toFun α} {σ.toFun β} hsupp₁ hsupp₂)
      have hbot' : BaseDerives C (Δ + {σ.toFun α, σ.toFun β}) .bot := by
        simpa [Multiset.insert_eq_cons, ← Multiset.singleton_add,
          add_comm, add_left_comm, add_assoc] using hbot
      exact supports_bot_iff.mpr (sim_tensorE hBC' Γ_At Δ hα_mem hβ_mem ht_mem (h.mono hBC) hbot')
  | lolli α β ih₁ ih₂ =>
    intro B hB Γ_At
    have hα : MALLFormula.IsSubformula α ψ :=
      MALLFormula.IsSubformula.trans (MALLFormula.IsSubformula.lolli_left α β) hsub
    have hβ : MALLFormula.IsSubformula β ψ :=
      MALLFormula.IsSubformula.trans (MALLFormula.IsSubformula.lolli_right α β) hsub
    have hα_mem : α ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hα
    have hβ_mem : β ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hβ
    have hnβ_mem : β.neg ∈ insert .bot (subformulaClosure S) :=
      neg_mem_insert_bot_subformulaClosure hψ hβ
    have hl_mem : α.lolli β ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hsub
    constructor
    · intro h
      refine sim_lolliI hB Γ_At hα_mem hβ_mem hl_mem
        (sim_raa hB (Γ_At + {σ.toFun α}) hβ_mem hnβ_mem ?_)
      rw [← supports_bot_iff, add_assoc]
      have hsuppα : Supports B {σ.toFun α} α :=
        (ih₁ hα B hB {σ.toFun α}).mpr (BaseDerives.ax B (σ.toFun α))
      have hinfβ : InfSupports B {β} {σ.toFun β.neg} .bot := by
        rw [infSupports_singleton_iff_forall]
        intro C hBC Δ hΔ
        have hBC' : simulationBase S σ ≤ C := le_trans hB hBC
        have dβ : BaseDerives C Δ (σ.toFun β) := (ih₂ hβ C hBC' Δ).mp hΔ
        exact supports_bot_iff.mpr (sim_add_neg_bot hBC' hβ_mem hnβ_mem dβ)
      simpa [add_assoc] using
        (supports_lolli_iff.mp h) B le_rfl {σ.toFun α} {σ.toFun β.neg} hsuppα hinfβ
    · intro h
      rw [supports_lolli_iff]
      intro C hBC Δ Θ hΔ hΘ
      have hBC' : simulationBase S σ ≤ C := le_trans hB hBC
      have dα : BaseDerives C Δ (σ.toFun α) := (ih₁ hα C hBC' Δ).mp hΔ
      have dβ : BaseDerives C (Γ_At + Δ) (σ.toFun β) :=
        sim_lolliE hBC' Γ_At Δ hα_mem hβ_mem hl_mem (h.mono hBC) dα
      have hsuppβ : Supports C {σ.toFun β} β :=
        (ih₂ hβ C hBC' {σ.toFun β}).mpr (BaseDerives.ax C (σ.toFun β))
      have hbot : BaseDerives C ({σ.toFun β} + Θ) .bot :=
        supports_bot_iff.mp ((infSupports_singleton_iff_forall.mp hΘ) C le_rfl {σ.toFun β} hsuppβ)
      rw [add_comm {σ.toFun β} Θ] at hbot
      exact supports_bot_iff.mpr (BaseDerives.subs dβ hbot)
  | one =>
    intro B hB Γ_At
    have hone_mem : MALLFormula.one ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hsub
    have hneg_mem : (MALLFormula.one : MALLFormula α).neg ∈ insert .bot (subformulaClosure S) :=
      neg_mem_insert_bot_subformulaClosure hψ hsub
    have hbot_mem : MALLFormula.bot ∈ insert .bot (subformulaClosure S) :=
      Set.mem_insert MALLFormula.bot _
    constructor
    · intro h
      refine sim_raa hB Γ_At hone_mem hneg_mem ?_
      have hneg_bot : BaseDerives B ({σ.toFun (MALLFormula.one : MALLFormula α).neg} + 0) .bot :=
        sim_add_neg_bot hB hone_mem hneg_mem (sim_oneI hB hone_mem)
      rw [add_zero] at hneg_bot
      have hbot : Supports B (Γ_At + {σ.toFun (MALLFormula.one : MALLFormula α).neg}) .bot :=
        (supports_one_iff.mp h) B le_rfl {σ.toFun (MALLFormula.one : MALLFormula α).neg}
          (supports_bot_iff.mpr hneg_bot)
      exact supports_bot_iff.mp hbot
    · intro h
      rw [supports_one_iff]
      intro C hBC Δ hΔ
      have hBC' : simulationBase S σ ≤ C := le_trans hB hBC
      have dΔ : BaseDerives C Δ (σ.toFun .bot) := by
        rw [σ.map_bot]
        exact supports_bot_iff.mp hΔ
      have dres : BaseDerives C (Δ + Γ_At) (σ.toFun .bot) :=
        sim_oneE hBC' Δ Γ_At hbot_mem hone_mem dΔ (h.mono hBC)
      rw [σ.map_bot, add_comm] at dres
      exact supports_bot_iff.mpr dres
  | parr α β ih₁ ih₂ =>
    intro B hB Γ_At
    have hα : MALLFormula.IsSubformula α ψ :=
      MALLFormula.IsSubformula.trans (MALLFormula.IsSubformula.parr_left α β) hsub
    have hβ : MALLFormula.IsSubformula β ψ :=
      MALLFormula.IsSubformula.trans (MALLFormula.IsSubformula.parr_right α β) hsub
    have hα_mem : α ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hα
    have hβ_mem : β ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hβ
    have hnα_mem : α.neg ∈ insert .bot (subformulaClosure S) :=
      neg_mem_insert_bot_subformulaClosure hψ hα
    have hnβ_mem : β.neg ∈ insert .bot (subformulaClosure S) :=
      neg_mem_insert_bot_subformulaClosure hψ hβ
    have hp_mem : α.parr β ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hsub
    constructor
    · intro h
      refine sim_parrI hB Γ_At hα_mem hβ_mem hnα_mem hnβ_mem hp_mem ?_
      have hinfα : InfSupports B {α} {σ.toFun α.neg} .bot := by
        rw [infSupports_singleton_iff_forall]
        intro C hBC Δ hΔ
        have hBC' : simulationBase S σ ≤ C := le_trans hB hBC
        exact supports_bot_iff.mpr
          (sim_add_neg_bot hBC' hα_mem hnα_mem ((ih₁ hα C hBC' Δ).mp hΔ))
      have hinfβ : InfSupports B {β} {σ.toFun β.neg} .bot := by
        rw [infSupports_singleton_iff_forall]
        intro C hBC Δ hΔ
        have hBC' : simulationBase S σ ≤ C := le_trans hB hBC
        exact supports_bot_iff.mpr
          (sim_add_neg_bot hBC' hβ_mem hnβ_mem ((ih₂ hβ C hBC' Δ).mp hΔ))
      have hbot : Supports B (Γ_At + {σ.toFun α.neg} + {σ.toFun β.neg}) .bot :=
        (supports_parr_iff.mp h) B le_rfl {σ.toFun α.neg} {σ.toFun β.neg} hinfα hinfβ
      have hbot' : BaseDerives B (Γ_At + {σ.toFun α.neg, σ.toFun β.neg}) .bot := by
        simpa [Multiset.insert_eq_cons, ← Multiset.singleton_add, add_assoc] using
          supports_bot_iff.mp hbot
      exact hbot'
    · intro h
      rw [supports_parr_iff]
      intro C hBC Δ Θ hΔ hΘ
      have hBC' : simulationBase S σ ≤ C := le_trans hB hBC
      have hsuppα : Supports C {σ.toFun α} α :=
        (ih₁ hα C hBC' {σ.toFun α}).mpr (BaseDerives.ax C (σ.toFun α))
      have hsuppβ : Supports C {σ.toFun β} β :=
        (ih₂ hβ C hBC' {σ.toFun β}).mpr (BaseDerives.ax C (σ.toFun β))
      have dΔ : BaseDerives C (Δ + {σ.toFun α}) .bot := by
        have h1 := supports_bot_iff.mp
          ((infSupports_singleton_iff_forall.mp hΔ) C le_rfl {σ.toFun α} hsuppα)
        rwa [add_comm {σ.toFun α} Δ] at h1
      have dΘ : BaseDerives C (Θ + {σ.toFun β}) .bot := by
        have h2 := supports_bot_iff.mp
          ((infSupports_singleton_iff_forall.mp hΘ) C le_rfl {σ.toFun β} hsuppβ)
        rwa [add_comm {σ.toFun β} Θ] at h2
      exact supports_bot_iff.mpr
        (sim_parrE hBC' Γ_At Δ Θ hα_mem hβ_mem hp_mem (h.mono hBC) dΔ dΘ)
  | amp α β ih₁ ih₂ =>
    intro B hB Γ_At
    have hα : MALLFormula.IsSubformula α ψ :=
      MALLFormula.IsSubformula.trans (MALLFormula.IsSubformula.amp_left α β) hsub
    have hβ : MALLFormula.IsSubformula β ψ :=
      MALLFormula.IsSubformula.trans (MALLFormula.IsSubformula.amp_right α β) hsub
    have hα_mem : α ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hα
    have hβ_mem : β ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hβ
    have ha_mem : α.amp β ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hsub
    rw [supports_amp_iff, ih₁ hα B hB Γ_At, ih₂ hβ B hB Γ_At]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact sim_ampI hB Γ_At hα_mem hβ_mem ha_mem h₁ h₂
    · intro h
      exact ⟨sim_ampE₁ hB Γ_At hα_mem hβ_mem ha_mem h,
        sim_ampE₂ hB Γ_At hα_mem hβ_mem ha_mem h⟩
  | plus α β ih₁ ih₂ =>
    intro B hB Γ_At
    have hα : MALLFormula.IsSubformula α ψ :=
      MALLFormula.IsSubformula.trans (MALLFormula.IsSubformula.plus_left α β) hsub
    have hβ : MALLFormula.IsSubformula β ψ :=
      MALLFormula.IsSubformula.trans (MALLFormula.IsSubformula.plus_right α β) hsub
    have hα_mem : α ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hα
    have hβ_mem : β ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hβ
    have hp_mem : α.plus β ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hsub
    have hneg_mem : (α.plus β).neg ∈ insert .bot (subformulaClosure S) :=
      neg_mem_insert_bot_subformulaClosure hψ hsub
    constructor
    · intro h
      refine sim_raa hB Γ_At hp_mem hneg_mem ?_
      rw [← supports_bot_iff]
      refine (supports_plus_iff.mp h) B le_rfl {σ.toFun (α.plus β).neg} ?_ ?_
      · rw [infSupports_singleton_iff_forall]
        intro C hBC Δ hΔ
        have hBC' : simulationBase S σ ≤ C := le_trans hB hBC
        have d₁ : BaseDerives C Δ (σ.toFun (α.plus β)) :=
          sim_plusI₁ hBC' Δ hα_mem hβ_mem hp_mem ((ih₁ hα C hBC' Δ).mp hΔ)
        exact supports_bot_iff.mpr (sim_add_neg_bot hBC' hp_mem hneg_mem d₁)
      · rw [infSupports_singleton_iff_forall]
        intro C hBC Δ hΔ
        have hBC' : simulationBase S σ ≤ C := le_trans hB hBC
        have d₂ : BaseDerives C Δ (σ.toFun (α.plus β)) :=
          sim_plusI₂ hBC' Δ hα_mem hβ_mem hp_mem ((ih₂ hβ C hBC' Δ).mp hΔ)
        exact supports_bot_iff.mpr (sim_add_neg_bot hBC' hp_mem hneg_mem d₂)
    · intro h
      rw [supports_plus_iff]
      intro C hBC Δ h₁ h₂
      have hBC' : simulationBase S σ ≤ C := le_trans hB hBC
      have hsuppα : Supports C {σ.toFun α} α :=
        (ih₁ hα C hBC' {σ.toFun α}).mpr (BaseDerives.ax C (σ.toFun α))
      have hsuppβ : Supports C {σ.toFun β} β :=
        (ih₂ hβ C hBC' {σ.toFun β}).mpr (BaseDerives.ax C (σ.toFun β))
      have d₁ : BaseDerives C (Δ + {σ.toFun α}) .bot := by
        have h1 := supports_bot_iff.mp
          ((infSupports_singleton_iff_forall.mp h₁) C le_rfl {σ.toFun α} hsuppα)
        rwa [add_comm {σ.toFun α} Δ] at h1
      have d₂ : BaseDerives C (Δ + {σ.toFun β}) .bot := by
        have h2 := supports_bot_iff.mp
          ((infSupports_singleton_iff_forall.mp h₂) C le_rfl {σ.toFun β} hsuppβ)
        rwa [add_comm {σ.toFun β} Δ] at h2
      exact supports_bot_iff.mpr
        (sim_plusE hBC' Γ_At Δ hα_mem hβ_mem hp_mem (h.mono hBC) d₁ d₂)
  | top =>
    intro B hB Γ_At
    have htop_mem : MALLFormula.top ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hsub
    rw [supports_top_iff]
    exact ⟨fun _ => sim_topI hB Γ_At htop_mem, fun _ => trivial⟩
  | zero =>
    intro B hB Γ_At
    have hzero_mem : MALLFormula.zero ∈ insert .bot (subformulaClosure S) :=
      mem_insert_bot_subformulaClosure hψ hsub
    have hneg_mem : (MALLFormula.zero : MALLFormula α).neg ∈ insert .bot (subformulaClosure S) :=
      neg_mem_insert_bot_subformulaClosure hψ hsub
    constructor
    · intro h
      refine sim_raa hB Γ_At hzero_mem hneg_mem ?_
      exact supports_bot_iff.mp
        ((supports_zero_iff.mp h) {σ.toFun (MALLFormula.zero : MALLFormula α).neg})
    · intro h
      rw [supports_zero_iff]
      intro Δ
      exact supports_bot_iff.mpr (sim_zeroE hB Γ_At Δ hzero_mem h)

/-- Simulation lemma: for any `\phi \in S`, any base extension `\mathcal{B} \ge \mathcal{U}`
of the simulation base `\mathcal{U}` for `S` and `\sigma`, and any atomic context `\Gamma_{\At}`,
`\Vdash^{\Gamma_{\At}}_{\mathcal{B}} \phi` holds if and only if
`\Gamma_{\At} \vdash_{\mathcal{B}} p^{\phi}`. -/
theorem supports_iff_baseDerives_simulationBase {α : Type u}
    (S : Set (MALLFormula α)) (σ : AtomicMapping S)
    {φ : MALLFormula α} (hφ : φ ∈ S)
    (B : AtomicBase α) (hB : simulationBase S σ ≤ B)
    (Γ_At : Multiset (BaseAtom α)) :
    Supports B Γ_At φ ↔ BaseDerives B Γ_At (σ.toFun φ) :=
  supports_iff_baseDerives_simulationBase_of_isSubformula S σ hφ (MALLFormula.IsSubformula.refl φ)
    B hB Γ_At

/-! ### Translation back to `MALLDeriv` and completeness -/

private noncomputable def decodeAtom {α : Type u} {S : Set (MALLFormula α)}
    (σ : AtomicMapping S) (p : BaseAtom α) : MALLFormula α := by
  classical
  exact if h : ∃ χ ∈ insert .bot (subformulaClosure S), σ.toFun χ = p
    then h.choose else p.toFormula

private theorem decodeAtom_apply {α : Type u} {S : Set (MALLFormula α)}
    (σ : AtomicMapping S) {χ : MALLFormula α}
    (hχ : χ ∈ insert .bot (subformulaClosure S)) :
    decodeAtom σ (σ.toFun χ) = χ := by
  classical
  rw [decodeAtom]
  split_ifs with hex
  · exact σ.injOn hex.choose_spec.1 hχ hex.choose_spec.2
  · exact False.elim (hex ⟨χ, hχ, rfl⟩)

private theorem decodeAtom_bot {α : Type u} {S : Set (MALLFormula α)}
    (σ : AtomicMapping S) :
    decodeAtom σ .bot = .bot := by
  have h := decodeAtom_apply σ (Set.mem_insert MALLFormula.bot (subformulaClosure S))
  rwa [σ.map_bot] at h

private def castConclusion {α : Type u} {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : φ = ψ) (d : MALLDeriv Γ φ) : MALLDeriv Γ ψ :=
  h ▸ d

@[simp]
private theorem hasBotMinorPremises_castConclusion {α : Type u}
    {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : φ = ψ) (d : MALLDeriv Γ φ) :
    (castConclusion h d).HasBotMinorPremises ↔ d.HasBotMinorPremises := by
  subst h
  rfl

private theorem exists_mallDeriv_hasBotMinorPremises_of_baseDerives_aux {α : Type u}
    (S : Set (MALLFormula α)) (σ : AtomicMapping S)
    {Γ_At : Multiset (BaseAtom α)} {p : BaseAtom α}
    (h : BaseDerives (simulationBase S σ) Γ_At p) :
    ∃ d : MALLDeriv (Γ_At.map (decodeAtom σ)) (decodeAtom σ p), d.HasBotMinorPremises := by
  induction h with
  | @rule r hr _ ih =>
    rcases hr with (⟨q, rfl⟩ | ⟨Γ, Δ, q, t, rfl⟩) | hsim
    · refine ⟨MALLDeriv.castContext (by simp) (MALLDeriv.ax (decodeAtom σ q)), ?_⟩
      simp
    · obtain ⟨d₁, hd₁⟩ := ih ⟨Γ, q⟩ (by simp)
      obtain ⟨d₂, hd₂⟩ := ih ⟨Δ + {q}, t⟩ (by simp)
      have hctx₂ : (Δ + {q}).map (decodeAtom σ) = Δ.map (decodeAtom σ) + {decodeAtom σ q} := by
        simp
      let d₂' := MALLDeriv.castContext hctx₂ d₂
      have hctx : Γ.map (decodeAtom σ) + Δ.map (decodeAtom σ) =
          (Γ + Δ).map (decodeAtom σ) := (Multiset.map_add _ _ _).symm
      dsimp only [AtomicRule.conclusion_subs]
      refine ⟨MALLDeriv.castContext hctx (d₁.subs d₂'), ?_⟩
      rw [MALLDeriv.hasBotMinorPremises_castContext]
      exact MALLDeriv.HasBotMinorPremises.subs hd₁
        ((MALLDeriv.hasBotMinorPremises_castContext hctx₂ d₂).mpr hd₂)
    · cases hsim with
      | @raa φ Γ_At hφ hneg =>
        obtain ⟨d, hd⟩ := ih ⟨Γ_At + {σ.toFun φ.neg}, .bot⟩ (by simp)
        have hctx : (Γ_At + {σ.toFun φ.neg}).map (decodeAtom σ) =
            Γ_At.map (decodeAtom σ) + {φ.neg} := by
          simp [decodeAtom_apply σ hneg]
        let d' := castConclusion (decodeAtom_bot σ) (MALLDeriv.castContext hctx d)
        refine ⟨castConclusion (decodeAtom_apply σ hφ).symm (MALLDeriv.raa d'), ?_⟩
        simp [d', hd]
      | topI Γ_At htop =>
        refine ⟨castConclusion (decodeAtom_apply σ htop).symm (MALLDeriv.topI _), ?_⟩
        simp
      | zeroE Γ_At Δ_At hzero =>
        obtain ⟨d, hd⟩ := ih ⟨Γ_At, σ.toFun .zero⟩ (by simp)
        let d' := castConclusion (decodeAtom_apply σ hzero) d
        have hctx : Γ_At.map (decodeAtom σ) + Δ_At.map (decodeAtom σ) =
            (Γ_At + Δ_At).map (decodeAtom σ) := (Multiset.map_add _ _ _).symm
        refine ⟨castConclusion (decodeAtom_bot σ).symm
          (MALLDeriv.castContext hctx (MALLDeriv.zeroE (Δ_At.map (decodeAtom σ)) .bot d')), ?_⟩
        simp [d', hd]
      | @tensorI φ ψ Γ_At Δ_At hφ hψ ht =>
        obtain ⟨d₁, hd₁⟩ := ih ⟨Γ_At, σ.toFun φ⟩ (by simp)
        obtain ⟨d₂, hd₂⟩ := ih ⟨Δ_At, σ.toFun ψ⟩ (by simp)
        let d₁' := castConclusion (decodeAtom_apply σ hφ) d₁
        let d₂' := castConclusion (decodeAtom_apply σ hψ) d₂
        have hctx : Γ_At.map (decodeAtom σ) + Δ_At.map (decodeAtom σ) =
            (Γ_At + Δ_At).map (decodeAtom σ) := (Multiset.map_add _ _ _).symm
        refine ⟨castConclusion (decodeAtom_apply σ ht).symm
          (MALLDeriv.castContext hctx (MALLDeriv.tensorI d₁' d₂')), ?_⟩
        simp [d₁', d₂', hd₁, hd₂]
      | oneI hone =>
        have hctx : (0 : Multiset (MALLFormula α)) =
            (0 : Multiset (BaseAtom α)).map (decodeAtom σ) := by
          simp
        refine ⟨castConclusion (decodeAtom_apply σ hone).symm
          (MALLDeriv.castContext hctx MALLDeriv.oneI), ?_⟩
        rw [hasBotMinorPremises_castConclusion, MALLDeriv.hasBotMinorPremises_castContext]
        exact MALLDeriv.hasBotMinorPremises_oneI
      | @ampI φ ψ Γ_At hφ hψ ha =>
        obtain ⟨d₁, hd₁⟩ := ih ⟨Γ_At, σ.toFun φ⟩ (by simp)
        obtain ⟨d₂, hd₂⟩ := ih ⟨Γ_At, σ.toFun ψ⟩ (by simp)
        let d₁' := castConclusion (decodeAtom_apply σ hφ) d₁
        let d₂' := castConclusion (decodeAtom_apply σ hψ) d₂
        refine ⟨castConclusion (decodeAtom_apply σ ha).symm (MALLDeriv.ampI d₁' d₂'), ?_⟩
        simp [d₁', d₂', hd₁, hd₂]
      | @tensorE φ ψ Γ_At Δ_At hφ hψ ht =>
        obtain ⟨d₁, hd₁⟩ := ih ⟨Γ_At, σ.toFun (φ.tensor ψ)⟩ (by simp)
        obtain ⟨d₂, hd₂⟩ := ih ⟨Δ_At + {σ.toFun φ, σ.toFun ψ}, .bot⟩ (by simp)
        let d₁' := castConclusion (decodeAtom_apply σ ht) d₁
        have hctx₂ : (Δ_At + {σ.toFun φ, σ.toFun ψ}).map (decodeAtom σ) =
            Δ_At.map (decodeAtom σ) + {φ, ψ} := by
          simp [decodeAtom_apply σ hφ, decodeAtom_apply σ hψ]
        let d₂' := castConclusion (decodeAtom_bot σ) (MALLDeriv.castContext hctx₂ d₂)
        have hctx : Γ_At.map (decodeAtom σ) + Δ_At.map (decodeAtom σ) =
            (Γ_At + Δ_At).map (decodeAtom σ) := (Multiset.map_add _ _ _).symm
        refine ⟨castConclusion (decodeAtom_bot σ).symm
          (MALLDeriv.castContext hctx (MALLDeriv.tensorE d₁' d₂')), ?_⟩
        simp [d₁', d₂', hd₁, hd₂]
      | @oneE φ Γ_At Δ_At hφ hone =>
        obtain ⟨d₁, hd₁⟩ := ih ⟨Γ_At, σ.toFun φ⟩ (by simp)
        obtain ⟨d₂, hd₂⟩ := ih ⟨Δ_At, σ.toFun .one⟩ (by simp)
        let d₁' := castConclusion (decodeAtom_apply σ hφ) d₁
        let d₂' := castConclusion (decodeAtom_apply σ hone) d₂
        have hctx : Γ_At.map (decodeAtom σ) + Δ_At.map (decodeAtom σ) =
            (Γ_At + Δ_At).map (decodeAtom σ) := (Multiset.map_add _ _ _).symm
        refine ⟨castConclusion (decodeAtom_apply σ hφ).symm
          (MALLDeriv.castContext hctx (MALLDeriv.oneE d₁' d₂')), ?_⟩
        simp [d₁', d₂', hd₁, hd₂]
      | @ampE₁ φ₁ φ₂ Γ_At h₁ _ ha =>
        obtain ⟨d, hd⟩ := ih ⟨Γ_At, σ.toFun (φ₁.amp φ₂)⟩ (by simp)
        let d' := castConclusion (decodeAtom_apply σ ha) d
        refine ⟨castConclusion (decodeAtom_apply σ h₁).symm (MALLDeriv.ampE₁ d'), ?_⟩
        simp [d', hd]
      | @ampE₂ φ₁ φ₂ Γ_At _ h₂ ha =>
        obtain ⟨d, hd⟩ := ih ⟨Γ_At, σ.toFun (φ₁.amp φ₂)⟩ (by simp)
        let d' := castConclusion (decodeAtom_apply σ ha) d
        refine ⟨castConclusion (decodeAtom_apply σ h₂).symm (MALLDeriv.ampE₂ d'), ?_⟩
        simp [d', hd]
      | @lolliI φ ψ Γ_At hφ hψ hl =>
        obtain ⟨d, hd⟩ := ih ⟨Γ_At + {σ.toFun φ}, σ.toFun ψ⟩ (by simp)
        have hctx : (Γ_At + {σ.toFun φ}).map (decodeAtom σ) =
            Γ_At.map (decodeAtom σ) + {φ} := by
          simp [decodeAtom_apply σ hφ]
        let d' := castConclusion (decodeAtom_apply σ hψ) (MALLDeriv.castContext hctx d)
        refine ⟨castConclusion (decodeAtom_apply σ hl).symm (MALLDeriv.lolliI d'), ?_⟩
        simp [d', hd]
      | @parrI φ ψ Γ_At _ _ hnφ hnψ hp =>
        obtain ⟨d, hd⟩ := ih ⟨Γ_At + {σ.toFun φ.neg, σ.toFun ψ.neg}, .bot⟩ (by simp)
        have hctx : (Γ_At + {σ.toFun φ.neg, σ.toFun ψ.neg}).map (decodeAtom σ) =
            Γ_At.map (decodeAtom σ) + {φ.neg, ψ.neg} := by
          simp [decodeAtom_apply σ hnφ, decodeAtom_apply σ hnψ]
        let d' := castConclusion (decodeAtom_bot σ) (MALLDeriv.castContext hctx d)
        refine ⟨castConclusion (decodeAtom_apply σ hp).symm (MALLDeriv.parrI d'), ?_⟩
        simp [d', hd]
      | @plusI₁ φ₁ φ₂ Γ_At h₁ _ hp =>
        obtain ⟨d, hd⟩ := ih ⟨Γ_At, σ.toFun φ₁⟩ (by simp)
        let d' := castConclusion (decodeAtom_apply σ h₁) d
        refine ⟨castConclusion (decodeAtom_apply σ hp).symm (MALLDeriv.plusI₁ d'), ?_⟩
        simp [d', hd]
      | @plusI₂ φ₁ φ₂ Γ_At _ h₂ hp =>
        obtain ⟨d, hd⟩ := ih ⟨Γ_At, σ.toFun φ₂⟩ (by simp)
        let d' := castConclusion (decodeAtom_apply σ h₂) d
        refine ⟨castConclusion (decodeAtom_apply σ hp).symm (MALLDeriv.plusI₂ d'), ?_⟩
        simp [d', hd]
      | @lolliE φ ψ Γ_At Δ_At hφ hψ hl =>
        obtain ⟨d₁, hd₁⟩ := ih ⟨Γ_At, σ.toFun (φ.lolli ψ)⟩ (by simp)
        obtain ⟨d₂, hd₂⟩ := ih ⟨Δ_At, σ.toFun φ⟩ (by simp)
        let d₁' := castConclusion (decodeAtom_apply σ hl) d₁
        let d₂' := castConclusion (decodeAtom_apply σ hφ) d₂
        have hctx : Γ_At.map (decodeAtom σ) + Δ_At.map (decodeAtom σ) =
            (Γ_At + Δ_At).map (decodeAtom σ) := (Multiset.map_add _ _ _).symm
        refine ⟨castConclusion (decodeAtom_apply σ hψ).symm
          (MALLDeriv.castContext hctx (MALLDeriv.lolliE d₁' d₂')), ?_⟩
        simp [d₁', d₂', hd₁, hd₂]
      | @parrE φ ψ Γ_At Δ_At Θ_At hφ hψ hp =>
        obtain ⟨d₁, hd₁⟩ := ih ⟨Γ_At, σ.toFun (φ.parr ψ)⟩ (by simp)
        obtain ⟨d₂, hd₂⟩ := ih ⟨Δ_At + {σ.toFun φ}, .bot⟩ (by simp)
        obtain ⟨d₃, hd₃⟩ := ih ⟨Θ_At + {σ.toFun ψ}, .bot⟩ (by simp)
        let d₁' := castConclusion (decodeAtom_apply σ hp) d₁
        have hctx₂ : (Δ_At + {σ.toFun φ}).map (decodeAtom σ) =
            Δ_At.map (decodeAtom σ) + {φ} := by
          simp [decodeAtom_apply σ hφ]
        let d₂' := castConclusion (decodeAtom_bot σ) (MALLDeriv.castContext hctx₂ d₂)
        have hctx₃ : (Θ_At + {σ.toFun ψ}).map (decodeAtom σ) =
            Θ_At.map (decodeAtom σ) + {ψ} := by
          simp [decodeAtom_apply σ hψ]
        let d₃' := castConclusion (decodeAtom_bot σ) (MALLDeriv.castContext hctx₃ d₃)
        have hctx : Γ_At.map (decodeAtom σ) + Δ_At.map (decodeAtom σ) + Θ_At.map (decodeAtom σ) =
            (Γ_At + Δ_At + Θ_At).map (decodeAtom σ) := by
          simp [Multiset.map_add]
        refine ⟨castConclusion (decodeAtom_bot σ).symm
          (MALLDeriv.castContext hctx (MALLDeriv.parrE d₁' d₂' d₃')), ?_⟩
        simp [d₁', d₂', d₃', hd₁, hd₂, hd₃]
      | @plusE φ ψ Γ_At Δ_At hφ hψ hp =>
        obtain ⟨d₁, hd₁⟩ := ih ⟨Γ_At, σ.toFun (φ.plus ψ)⟩ (by simp)
        obtain ⟨d₂, hd₂⟩ := ih ⟨Δ_At + {σ.toFun φ}, .bot⟩ (by simp)
        obtain ⟨d₃, hd₃⟩ := ih ⟨Δ_At + {σ.toFun ψ}, .bot⟩ (by simp)
        let d₁' := castConclusion (decodeAtom_apply σ hp) d₁
        have hctx₂ : (Δ_At + {σ.toFun φ}).map (decodeAtom σ) =
            Δ_At.map (decodeAtom σ) + {φ} := by
          simp [decodeAtom_apply σ hφ]
        let d₂' := castConclusion (decodeAtom_bot σ) (MALLDeriv.castContext hctx₂ d₂)
        have hctx₃ : (Δ_At + {σ.toFun ψ}).map (decodeAtom σ) =
            Δ_At.map (decodeAtom σ) + {ψ} := by
          simp [decodeAtom_apply σ hψ]
        let d₃' := castConclusion (decodeAtom_bot σ) (MALLDeriv.castContext hctx₃ d₃)
        have hctx : Γ_At.map (decodeAtom σ) + Δ_At.map (decodeAtom σ) =
            (Γ_At + Δ_At).map (decodeAtom σ) := (Multiset.map_add _ _ _).symm
        refine ⟨castConclusion (decodeAtom_bot σ).symm
          (MALLDeriv.castContext hctx (MALLDeriv.plusE d₁' d₂' d₃')), ?_⟩
        simp [d₁', d₂', d₃', hd₁, hd₂, hd₃]

/-- Back-translation of derivations in `simulationBase S \sigma` to `MALLDeriv` preserving
`HasBotMinorPremises`. -/
theorem exists_mallDeriv_hasBotMinorPremises_of_baseDerives {α : Type u}
    (S : Set (MALLFormula α)) (σ : AtomicMapping S)
    {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (hΓ : ∀ ψ ∈ Γ, ψ ∈ insert .bot (subformulaClosure S))
    (hφ : φ ∈ insert .bot (subformulaClosure S))
    (h : BaseDerives (simulationBase S σ) (Γ.map σ.toFun) (σ.toFun φ)) :
    ∃ d : MALLDeriv Γ φ, d.HasBotMinorPremises := by
  obtain ⟨d, hd⟩ := exists_mallDeriv_hasBotMinorPremises_of_baseDerives_aux S σ h
  have hctx : (Γ.map σ.toFun).map (decodeAtom σ) = Γ := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl (fun ψ hψ => decodeAtom_apply σ (hΓ ψ hψ))).trans
      (Multiset.map_id Γ)
  refine ⟨castConclusion (decodeAtom_apply σ hφ) (MALLDeriv.castContext hctx d), ?_⟩
  simp [hd]

private theorem multiset_map_singleton_sum {α β : Type*} (Γ : Multiset α) (f : α → β) :
    ((Γ.map fun x => (x, ({f x} : Multiset β))).map Prod.snd).sum = Γ.map f := by
  induction Γ using Multiset.induction_on with
  | empty => simp
  | @cons a Γ ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.singleton_add]

/-- Every valid inference `\Gamma \Vdash \phi` over a countably infinite atom type admits a
`MALLDeriv` in which all `tensorE`, `plusE`, and `zeroE` applications (as well as `parrE`) have
conclusion `\bot`. -/
theorem exists_hasBotMinorPremises_of_valid {α : Type u} [Countable α] [Infinite α]
    {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α} (h : Valid Γ φ) :
    ∃ d : MALLDeriv Γ φ, d.HasBotMinorPremises := by
  classical
  let Sfin : Finset (MALLFormula α) := insert φ Γ.toFinset
  let S : Set (MALLFormula α) := (Sfin : Set (MALLFormula α))
  have hφS_mem : φ ∈ S := Finset.mem_insert_self φ Γ.toFinset
  have hΓS_mem : ∀ ψ ∈ Γ, ψ ∈ S := fun ψ hψ =>
    Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr hψ)
  obtain ⟨σ⟩ := exists_atomicMapping Sfin
  let U : AtomicBase α := simulationBase S σ
  let M : Multiset (MALLFormula α × Multiset (BaseAtom α)) :=
    Γ.map fun ψ => (ψ, {σ.toFun ψ})
  have hmap : M.map Prod.fst = Γ := by
    simp [M]
  have hsupp : ∀ x ∈ M, Supports U x.2 x.1 := by
    intro x hx
    obtain ⟨ψ, hψΓ, rfl⟩ := Multiset.mem_map.mp hx
    exact (supports_iff_baseDerives_simulationBase S σ (hΓS_mem ψ hψΓ) U le_rfl {σ.toFun ψ}).mpr
      (BaseDerives.ax U (σ.toFun ψ))
  have hsuppφ : Supports U (Γ.map σ.toFun) φ := by
    have hres := h U U le_rfl M hmap hsupp
    have hsum : (M.map Prod.snd).sum + 0 = Γ.map σ.toFun := by
      rw [add_zero]
      exact multiset_map_singleton_sum Γ σ.toFun
    rwa [hsum] at hres
  have hderiv : BaseDerives U (Γ.map σ.toFun) (σ.toFun φ) :=
    (supports_iff_baseDerives_simulationBase S σ hφS_mem U le_rfl (Γ.map σ.toFun)).mp hsuppφ
  have hΓS : ∀ ψ ∈ Γ, ψ ∈ insert .bot (subformulaClosure S) := fun ψ hψ =>
    Set.mem_insert_of_mem .bot (mem_subformulaClosure_of_mem (hΓS_mem ψ hψ))
  have hφS : φ ∈ insert .bot (subformulaClosure S) :=
    Set.mem_insert_of_mem .bot (mem_subformulaClosure_of_mem hφS_mem)
  exact exists_mallDeriv_hasBotMinorPremises_of_baseDerives S σ hΓS hφS hderiv

/-- Completeness of Classical `\mathrm{MALL}` with respect to base-extension semantics:
if `\Gamma \Vdash \phi`, then `\Gamma \vdash_{\mathrm{MALL}} \phi`. -/
theorem completeness {α : Type u} [Countable α] [Infinite α]
    {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α} (h : Valid Γ φ) :
    MALLProves Γ φ := by
  obtain ⟨d, _⟩ := exists_hasBotMinorPremises_of_valid h
  exact ⟨d⟩

end Papers.arxiv_2504_08349
