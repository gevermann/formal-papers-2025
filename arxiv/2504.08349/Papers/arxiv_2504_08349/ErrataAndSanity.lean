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
public import Papers.arxiv_2504_08349.Soundness
public import Papers.arxiv_2504_08349.Completeness

import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Set.Finite.Basic

/-!
# Main Equivalence, Source Discrepancy Counterexamples, and Sanity Checks

This module establishes the soundness-and-completeness equivalence and $\bot$-minor-premise
corollary for Classical $\mathrm{MALL}$ from Barroso-Nascimento, Piotrovskaya, and Pimentel,
*"A Proof-Theoretic Approach to the Semantics of Classical Linear Logic"* (`arXiv:2504.08349`),
together with formal counterexamples for two discrepancies in `completeness.tex` and
intended-domain substructural and classical benchmark theorems, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_08349.mallProves_iff_valid`: soundness and completeness equivalence
  $\Gamma \vdash_{\mathrm{MALL}} \phi \iff \Gamma \Vdash \phi$ over any countably infinite atom
  type.
- `Papers.arxiv_2504_08349.bot_minor_premises_corollary`: every provable sequent admits a
  $\mathrm{MALL}$ derivation in which all $\otimes\mathrm{E}$, $\oplus\mathrm{E}$, and
  $0\mathrm{E}$ applications (as well as $\parr\mathrm{E}$) have conclusion $\bot$.
- `Papers.arxiv_2504_08349.IsLiteralSimulationRule`,
  `Papers.arxiv_2504_08349.literalSimulationBase`, and
  `Papers.arxiv_2504_08349.literalSimulationBase_counterexample`: formalization of the literal
  simulation base quantified over $\phi, \psi \in \Gamma$ rather than $\Gamma_S \cup \{\bot\}$ and
  a counterexample showing that the simulation lemma fails for $\Pi = \{p_0 \multimap p_0\}$.
- `Papers.arxiv_2504_08349.atomicMapping_range_atom_isEmpty`: proof that no injective atomic
  mapping exists when $\Gamma$ contains all propositional atoms over $\mathbb{N}$.
- `Papers.arxiv_2504_08349.mallProves_dne_atom0`, `Papers.arxiv_2504_08349.valid_dne_atom0`,
  `Papers.arxiv_2504_08349.mallProves_parr_to_neg_lolli`,
  `Papers.arxiv_2504_08349.valid_parr_to_neg_lolli`,
  `Papers.arxiv_2504_08349.not_valid_empty_bot`,
  `Papers.arxiv_2504_08349.not_mallProves_empty_bot`,
  `Papers.arxiv_2504_08349.not_valid_weakening`,
  `Papers.arxiv_2504_08349.not_mallProves_weakening`,
  `Papers.arxiv_2504_08349.not_valid_contraction`, and
  `Papers.arxiv_2504_08349.not_mallProves_contraction`: intended-domain non-vacuity and
  substructural/classical separation benchmarks.

## Source correspondence

Corresponds to `completeness.tex` (Section 5, lines 12–15,
lines 20–153, and lines 455–474):

- Theorem [Completeness] (`thm:completeness`, lines 455–464) combined with Soundness:
  `mallProves_iff_valid`.
- Corollary (lines 468–474): `bot_minor_premises_corollary`.
- Definition [Simulation base] (line 21) and Lemma `lemma:completeness` (line 151):
  `IsLiteralSimulationRule`, `literalSimulationBase`, `literalSimulationBase_counterexample`.
- Definition [Atomic mapping] (lines 12–15): `atomicMapping_range_atom_isEmpty`.

## Formalization Notes

1. In `completeness.tex`, Definition [Simulation base] (line 21)
   quantifies the 15 rule schemas literally over $\phi, \psi \in \Gamma$ rather than
   $\Gamma_S \cup \{\bot\}$, and the $\parr\mathrm{I}$ rule display (line 111) writes $\neg p^\psi$
   in place of $p^{\neg \psi}$ (compare `appendix.tex`, line 181). For
   $\Pi = \{p_0 \multimap p_0\}$, the literal simulation base omits $\multimap\mathrm{I}$ for
   $p_0, p_0 \in \Pi_S$, so $\Vdash_{\mathcal{U}_{\mathrm{lit}}} p_0 \multimap p_0$ holds while
   $\nvdash_{\mathcal{U}_{\mathrm{lit}}} p^{p_0 \multimap p_0}$
   (`literalSimulationBase_counterexample`).
2. In `completeness.tex`, Definition [Atomic mapping] (lines 12–15)
   defines an atomic mapping for an arbitrary set of formulas $\Gamma$ as an injective map
   $\sigma : \Gamma_S \cup \{\bot\} \to \At$ fixing $\At$ and states unconditionally that such
   maps exist because $\At$ is countably infinite. When $\Gamma$ contains every atom of
   $\mathbb{N}$, no injective map fixing atoms and $\bot$ can exist
   (`atomicMapping_range_atom_isEmpty`); existence holds when $\Gamma$ is finite (or leaves
   infinitely many fresh atoms), as proved in `exists_atomicMapping`.
-/

@[expose] public section

namespace Papers.arxiv_2504_08349

open LinearLogic

universe u

/-! ### Main equivalence and bottom-minor-premise corollary -/

/-- Soundness and completeness of Classical $\mathrm{MALL}$ with respect to base-extension
semantics: $\Gamma \vdash_{\mathrm{MALL}} \phi \iff \Gamma \Vdash \phi$. -/
theorem mallProves_iff_valid {α : Type u} [Countable α] [Infinite α]
    {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α} :
    MALLProves Γ φ ↔ Valid Γ φ :=
  ⟨soundness, completeness⟩

/-- Every provable sequent $\Gamma \vdash_{\mathrm{MALL}} \phi$ admits a derivation in which all
applications of $\otimes\mathrm{E}$, $\oplus\mathrm{E}$, and $0\mathrm{E}$ (as well as
$\parr\mathrm{E}$) have conclusion $\bot$. -/
theorem bot_minor_premises_corollary {α : Type u} [Countable α] [Infinite α]
    {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α} (h : MALLProves Γ φ) :
    ∃ d : MALLDeriv Γ φ, d.HasBotMinorPremises :=
  exists_hasBotMinorPremises_of_valid (soundness h)

/-! ### Compiled-source discrepancy counterexamples -/

/-- Literal simulation rule schemas instantiated over schema parameters `\phi, \psi \in \Gamma`
(with formula indices in `\Gamma_S \cup \{\bot\}`) rather than over `\Gamma_S \cup \{\bot\}`. -/
inductive IsLiteralSimulationRule {α : Type u} (Γ : Set (MALLFormula α)) (σ : AtomicMapping Γ) :
    AtomicRule α → Prop
  /-- Literal simulation reductio ad absurdum `Raa` for `\phi \in \Gamma`. -/
  | raa {φ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ Γ)
      (hneg : φ.neg ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ ⟨[⟨Γ_At + {σ.toFun φ.neg}, .bot⟩], ⟨Γ_At, σ.toFun φ⟩⟩
  /-- Literal simulation `\top` introduction `p^\top I`. -/
  | topI (Γ_At : Multiset (BaseAtom α))
      (htop : MALLFormula.top ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ ⟨[], ⟨Γ_At, σ.toFun .top⟩⟩
  /-- Literal simulation `0` elimination `0E`. -/
  | zeroE (Γ_At Δ_At : Multiset (BaseAtom α))
      (hzero : MALLFormula.zero ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ ⟨[⟨Γ_At, σ.toFun .zero⟩], ⟨Γ_At + Δ_At, .bot⟩⟩
  /-- Literal simulation `\otimes` introduction `\otimes I` for `\phi, \psi \in \Gamma`. -/
  | tensorI {φ ψ : MALLFormula α} (Γ_At Δ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ Γ) (hψ : ψ ∈ Γ)
      (ht : φ.tensor ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun φ⟩, ⟨Δ_At, σ.toFun ψ⟩], ⟨Γ_At + Δ_At, σ.toFun (φ.tensor ψ)⟩⟩
  /-- Literal simulation `1` introduction `1I`. -/
  | oneI (hone : MALLFormula.one ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ ⟨[], ⟨0, σ.toFun .one⟩⟩
  /-- Literal simulation `\with` introduction `\with I` for `\phi, \psi \in \Gamma`. -/
  | ampI {φ ψ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ Γ) (hψ : ψ ∈ Γ)
      (ha : φ.amp ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun φ⟩, ⟨Γ_At, σ.toFun ψ⟩], ⟨Γ_At, σ.toFun (φ.amp ψ)⟩⟩
  /-- Literal simulation `\otimes` elimination `\otimes E` for `\phi, \psi \in \Gamma`. -/
  | tensorE {φ ψ : MALLFormula α} (Γ_At Δ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ Γ) (hψ : ψ ∈ Γ)
      (ht : φ.tensor ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun (φ.tensor ψ)⟩, ⟨Δ_At + {σ.toFun φ, σ.toFun ψ}, .bot⟩],
          ⟨Γ_At + Δ_At, .bot⟩⟩
  /-- Literal simulation `1` elimination `1E` for `\phi \in \Gamma`. -/
  | oneE {φ : MALLFormula α} (Γ_At Δ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ Γ)
      (hone : MALLFormula.one ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun φ⟩, ⟨Δ_At, σ.toFun .one⟩], ⟨Γ_At + Δ_At, σ.toFun φ⟩⟩
  /-- Literal simulation `\with` first elimination `\with E_1` for
  `\phi_1, \phi_2 \in \Gamma`. -/
  | ampE₁ {φ₁ φ₂ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (h₁ : φ₁ ∈ Γ) (h₂ : φ₂ ∈ Γ)
      (ha : φ₁.amp φ₂ ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ ⟨[⟨Γ_At, σ.toFun (φ₁.amp φ₂)⟩], ⟨Γ_At, σ.toFun φ₁⟩⟩
  /-- Literal simulation `\with` second elimination `\with E_2` for
  `\phi_1, \phi_2 \in \Gamma`. -/
  | ampE₂ {φ₁ φ₂ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (h₁ : φ₁ ∈ Γ) (h₂ : φ₂ ∈ Γ)
      (ha : φ₁.amp φ₂ ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ ⟨[⟨Γ_At, σ.toFun (φ₁.amp φ₂)⟩], ⟨Γ_At, σ.toFun φ₂⟩⟩
  /-- Literal simulation `\multimap` introduction `\multimap I` for `\phi, \psi \in \Gamma`. -/
  | lolliI {φ ψ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ Γ) (hψ : ψ ∈ Γ)
      (hl : φ.lolli ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ
        ⟨[⟨Γ_At + {σ.toFun φ}, σ.toFun ψ⟩], ⟨Γ_At, σ.toFun (φ.lolli ψ)⟩⟩
  /-- Literal simulation `\parr` introduction `\parr I` for `\phi, \psi \in \Gamma`. -/
  | parrI {φ ψ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ Γ) (hψ : ψ ∈ Γ)
      (hnφ : φ.neg ∈ insert .bot (subformulaClosure Γ))
      (hnψ : ψ.neg ∈ insert .bot (subformulaClosure Γ))
      (hp : φ.parr ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ
        ⟨[⟨Γ_At + {σ.toFun φ.neg, σ.toFun ψ.neg}, .bot⟩], ⟨Γ_At, σ.toFun (φ.parr ψ)⟩⟩
  /-- Literal simulation `\oplus` first introduction `\oplus I_1` for
  `\phi_1, \phi_2 \in \Gamma`. -/
  | plusI₁ {φ₁ φ₂ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (h₁ : φ₁ ∈ Γ) (h₂ : φ₂ ∈ Γ)
      (hp : φ₁.plus φ₂ ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ ⟨[⟨Γ_At, σ.toFun φ₁⟩], ⟨Γ_At, σ.toFun (φ₁.plus φ₂)⟩⟩
  /-- Literal simulation `\oplus` second introduction `\oplus I_2` for
  `\phi_1, \phi_2 \in \Gamma`. -/
  | plusI₂ {φ₁ φ₂ : MALLFormula α} (Γ_At : Multiset (BaseAtom α))
      (h₁ : φ₁ ∈ Γ) (h₂ : φ₂ ∈ Γ)
      (hp : φ₁.plus φ₂ ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ ⟨[⟨Γ_At, σ.toFun φ₂⟩], ⟨Γ_At, σ.toFun (φ₁.plus φ₂)⟩⟩
  /-- Literal simulation `\multimap` elimination `\multimap E` for `\phi, \psi \in \Gamma`. -/
  | lolliE {φ ψ : MALLFormula α} (Γ_At Δ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ Γ) (hψ : ψ ∈ Γ)
      (hl : φ.lolli ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun (φ.lolli ψ)⟩, ⟨Δ_At, σ.toFun φ⟩], ⟨Γ_At + Δ_At, σ.toFun ψ⟩⟩
  /-- Literal simulation `\parr` elimination `\parr E` for `\phi, \psi \in \Gamma`. -/
  | parrE {φ ψ : MALLFormula α} (Γ_At Δ_At Θ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ Γ) (hψ : ψ ∈ Γ)
      (hp : φ.parr ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun (φ.parr ψ)⟩, ⟨Δ_At + {σ.toFun φ}, .bot⟩,
          ⟨Θ_At + {σ.toFun ψ}, .bot⟩], ⟨Γ_At + Δ_At + Θ_At, .bot⟩⟩
  /-- Literal simulation `\oplus` elimination `\oplus E` for `\phi, \psi \in \Gamma`. -/
  | plusE {φ ψ : MALLFormula α} (Γ_At Δ_At : Multiset (BaseAtom α))
      (hφ : φ ∈ Γ) (hψ : ψ ∈ Γ)
      (hp : φ.plus ψ ∈ insert .bot (subformulaClosure Γ)) :
      IsLiteralSimulationRule Γ σ
        ⟨[⟨Γ_At, σ.toFun (φ.plus ψ)⟩, ⟨Δ_At + {σ.toFun φ}, .bot⟩,
          ⟨Δ_At + {σ.toFun ψ}, .bot⟩], ⟨Γ_At + Δ_At, .bot⟩⟩

/-- Literal simulation base generated by closing `IsLiteralSimulationRule \Gamma \sigma` under
`Ax` and `Subs`. -/
def literalSimulationBase {α : Type u} (Γ : Set (MALLFormula α)) (σ : AtomicMapping Γ) :
    AtomicBase α :=
  AtomicBase.ofRules {r | IsLiteralSimulationRule Γ σ r}

/-- Definitional characterization of `literalSimulationBase`. -/
theorem literalSimulationBase_def {α : Type u} (Γ : Set (MALLFormula α)) (σ : AtomicMapping Γ) :
    literalSimulationBase Γ σ = AtomicBase.ofRules {r | IsLiteralSimulationRule Γ σ r} :=
  rfl

/-- Membership characterization for `literalSimulationBase`. -/
theorem mem_literalSimulationBase_iff {α : Type u} {Γ : Set (MALLFormula α)}
    {σ : AtomicMapping Γ} {r : AtomicRule α} :
    r ∈ (literalSimulationBase Γ σ).rules ↔
      r ∈ (AtomicBase.structural : AtomicBase α).rules ∨ IsLiteralSimulationRule Γ σ r :=
  AtomicBase.mem_ofRules_iff

/-- Every rule of `literalSimulationBase \Gamma \sigma` belongs to `simulationBase \Gamma \sigma`.
-/
theorem literalSimulationBase_le_simulationBase {α : Type u} (Γ : Set (MALLFormula α))
    (σ : AtomicMapping Γ) :
    literalSimulationBase Γ σ ≤ simulationBase Γ σ := by
  rw [literalSimulationBase, AtomicBase.ofRules_le_iff]
  intro r hr
  refine AtomicBase.subset_rules_ofRules (simulationRules Γ σ) ?_
  have mem_cl : ∀ {χ : MALLFormula α}, χ ∈ Γ → χ ∈ insert .bot (subformulaClosure Γ) :=
    fun hχ => Set.mem_insert_of_mem .bot (mem_subformulaClosure_of_mem hχ)
  cases hr with
  | raa Γ_At hφ hneg => exact IsSimulationRule.raa Γ_At (mem_cl hφ) hneg
  | topI Γ_At htop => exact IsSimulationRule.topI Γ_At htop
  | zeroE Γ_At Δ_At hzero => exact IsSimulationRule.zeroE Γ_At Δ_At hzero
  | tensorI Γ_At Δ_At hφ hψ ht =>
    exact IsSimulationRule.tensorI Γ_At Δ_At (mem_cl hφ) (mem_cl hψ) ht
  | oneI hone => exact IsSimulationRule.oneI hone
  | ampI Γ_At hφ hψ ha =>
    exact IsSimulationRule.ampI Γ_At (mem_cl hφ) (mem_cl hψ) ha
  | tensorE Γ_At Δ_At hφ hψ ht =>
    exact IsSimulationRule.tensorE Γ_At Δ_At (mem_cl hφ) (mem_cl hψ) ht
  | oneE Γ_At Δ_At hφ hone =>
    exact IsSimulationRule.oneE Γ_At Δ_At (mem_cl hφ) hone
  | ampE₁ Γ_At h₁ h₂ ha =>
    exact IsSimulationRule.ampE₁ Γ_At (mem_cl h₁) (mem_cl h₂) ha
  | ampE₂ Γ_At h₁ h₂ ha =>
    exact IsSimulationRule.ampE₂ Γ_At (mem_cl h₁) (mem_cl h₂) ha
  | lolliI Γ_At hφ hψ hl =>
    exact IsSimulationRule.lolliI Γ_At (mem_cl hφ) (mem_cl hψ) hl
  | parrI Γ_At hφ hψ hnφ hnψ hp =>
    exact IsSimulationRule.parrI Γ_At (mem_cl hφ) (mem_cl hψ) hnφ hnψ hp
  | plusI₁ Γ_At h₁ h₂ hp =>
    exact IsSimulationRule.plusI₁ Γ_At (mem_cl h₁) (mem_cl h₂) hp
  | plusI₂ Γ_At h₁ h₂ hp =>
    exact IsSimulationRule.plusI₂ Γ_At (mem_cl h₁) (mem_cl h₂) hp
  | lolliE Γ_At Δ_At hφ hψ hl =>
    exact IsSimulationRule.lolliE Γ_At Δ_At (mem_cl hφ) (mem_cl hψ) hl
  | parrE Γ_At Δ_At Θ_At hφ hψ hp =>
    exact IsSimulationRule.parrE Γ_At Δ_At Θ_At (mem_cl hφ) (mem_cl hψ) hp
  | plusE Γ_At Δ_At hφ hψ hp =>
    exact IsSimulationRule.plusE Γ_At Δ_At (mem_cl hφ) (mem_cl hψ) hp

private theorem isSubformula_lolli_atom0 {χ : MALLFormula ℕ}
    (h : MALLFormula.IsSubformula χ ((MALLFormula.atom 0).lolli (.atom 0))) :
    χ = (MALLFormula.atom 0).lolli (.atom 0) ∨ χ = .atom 0 := by
  cases h with
  | refl => exact Or.inl rfl
  | tail hxy hyz =>
    cases hyz with
    | lolli_left =>
      cases hxy with
      | refl => exact Or.inr rfl
      | tail _ hstep2 => cases hstep2
    | lolli_right =>
      cases hxy with
      | refl => exact Or.inr rfl
      | tail _ hstep2 => cases hstep2

private theorem mem_insert_bot_subformulaClosure_lolli_atom0 {χ : MALLFormula ℕ}
    (h : χ ∈ insert .bot (subformulaClosure ({(MALLFormula.atom 0).lolli (.atom 0)} :
      Set (MALLFormula ℕ)))) :
    χ = .bot ∨ χ = (MALLFormula.atom 0).lolli (.atom 0) ∨ χ = .atom 0 ∨
      χ = ((MALLFormula.atom 0).lolli (.atom 0)).neg ∨ χ = (MALLFormula.atom 0).neg := by
  rcases Set.mem_insert_iff.mp h with rfl | (⟨ψ, hψ, hsub⟩ | ⟨ψ, hψ, τ, hsub, rfl⟩)
  · exact Or.inl rfl
  · rw [Set.mem_singleton_iff] at hψ
    subst hψ
    rcases isSubformula_lolli_atom0 hsub with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rw [Set.mem_singleton_iff] at hψ
    subst hψ
    rcases isSubformula_lolli_atom0 hsub with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem isLiteralSimulationRule_lolli_atom0
    (σ : AtomicMapping ({(MALLFormula.atom (0 : ℕ)).lolli (.atom 0)} : Set (MALLFormula ℕ)))
    {r : AtomicRule ℕ}
    (hr : IsLiteralSimulationRule ({(MALLFormula.atom 0).lolli (.atom 0)} : Set (MALLFormula ℕ))
      σ r) :
    ∃ Γ_At : Multiset (BaseAtom ℕ),
      r = ⟨[⟨Γ_At + {σ.toFun ((MALLFormula.atom 0).lolli (.atom 0)).neg}, .bot⟩],
        ⟨Γ_At, σ.toFun ((MALLFormula.atom 0).lolli (.atom 0))⟩⟩ := by
  cases hr with
  | @raa φ Γ_At hφ _ =>
    rw [Set.mem_singleton_iff] at hφ
    subst hφ
    exact ⟨Γ_At, rfl⟩
  | topI _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | zeroE _ _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | tensorI _ _ _ _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | oneI h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | ampI _ _ _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | tensorE _ _ _ _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | oneE _ _ _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | ampE₁ _ _ _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | ampE₂ _ _ _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | @lolliI φ ψ Γ_At hφ hψ hl =>
    rw [Set.mem_singleton_iff] at hφ hψ
    subst hφ; subst hψ
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 hl with h | h | h | h | h <;>
      simp [MALLFormula.neg_def] at h
  | parrI _ _ _ _ _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | plusI₁ _ _ _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | plusI₂ _ _ _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | @lolliE φ ψ Γ_At Δ_At hφ hψ hl =>
    rw [Set.mem_singleton_iff] at hφ hψ
    subst hφ; subst hψ
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 hl with h | h | h | h | h <;>
      simp [MALLFormula.neg_def] at h
  | parrE _ _ _ _ _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h
  | plusE _ _ _ _ h =>
    rcases mem_insert_bot_subformulaClosure_lolli_atom0 h with h | h | h | h | h <;> cases h

private theorem baseDerives_literalSimulationBase_invariant
    (σ : AtomicMapping ({(MALLFormula.atom (0 : ℕ)).lolli (.atom 0)} : Set (MALLFormula ℕ)))
    {Δ : Multiset (BaseAtom ℕ)} {q : BaseAtom ℕ}
    (h : BaseDerives (literalSimulationBase
      ({(MALLFormula.atom 0).lolli (.atom 0)} : Set (MALLFormula ℕ)) σ) Δ q) :
    (q = .bot → .bot ∈ Δ) ∧ Δ ≠ 0 := by
  let S : Set (MALLFormula ℕ) := {(MALLFormula.atom 0).lolli (.atom 0)}
  let φ₀ : MALLFormula ℕ := (MALLFormula.atom 0).lolli (.atom 0)
  have hφ₀_mem : φ₀ ∈ insert .bot (subformulaClosure S) :=
    Set.mem_insert_of_mem .bot (mem_subformulaClosure_of_mem (Set.mem_singleton φ₀))
  have hneg_mem : φ₀.neg ∈ insert .bot (subformulaClosure S) :=
    Set.mem_insert_of_mem .bot (neg_mem_subformulaClosure_of_mem (Set.mem_singleton φ₀))
  have hbot_mem : MALLFormula.bot ∈ insert .bot (subformulaClosure S) :=
    Set.mem_insert MALLFormula.bot _
  have hq0_ne : σ.toFun φ₀ ≠ .bot := by
    intro heq
    rw [← σ.map_bot] at heq
    have hbot : φ₀ = .bot := σ.injOn hφ₀_mem hbot_mem heq
    simp [φ₀] at hbot
  have hq1_ne : σ.toFun φ₀.neg ≠ .bot := by
    intro heq
    rw [← σ.map_bot] at heq
    have hbot : φ₀.neg = .bot := σ.injOn hneg_mem hbot_mem heq
    simp [φ₀, MALLFormula.neg_def] at hbot
  induction h with
  | @rule r hr _ ih =>
    rcases hr with (⟨p, rfl⟩ | ⟨Γ', Δ', p, t, rfl⟩) | hsim
    · exact ⟨fun hp => hp ▸ Multiset.mem_singleton_self p, Multiset.singleton_ne_zero p⟩
    · obtain ⟨ih₁_bot, ih₁_ne⟩ := ih ⟨Γ', p⟩ (by simp)
      obtain ⟨ih₂_bot, _⟩ := ih ⟨Δ' + {p}, t⟩ (by simp)
      simp only [AtomicRule.conclusion_subs]
      refine ⟨fun ht => ?_, fun hzero => ?_⟩
      · rcases Multiset.mem_add.mp (ih₂_bot ht) with hΔ' | hp
        · exact Multiset.mem_add.mpr (Or.inr hΔ')
        · rw [Multiset.mem_singleton] at hp
          exact Multiset.mem_add.mpr (Or.inl (ih₁_bot hp.symm))
      · have hcard := congr_arg Multiset.card hzero
        simp only [Multiset.card_add, Multiset.card_zero, Nat.add_eq_zero_iff] at hcard
        exact ih₁_ne (Multiset.card_eq_zero.mp hcard.1)
    · obtain ⟨Γ_At, rfl⟩ := isLiteralSimulationRule_lolli_atom0 σ hsim
      obtain ⟨ih_bot, _⟩ := ih ⟨Γ_At + {σ.toFun φ₀.neg}, .bot⟩ (by simp [φ₀])
      dsimp only at ih_bot ⊢
      refine ⟨fun hbot => False.elim (hq0_ne hbot), ?_⟩
      have hmem : (BaseAtom.bot : BaseAtom ℕ) ∈ Γ_At + {σ.toFun φ₀.neg} := ih_bot rfl
      rcases Multiset.mem_add.mp hmem with hΓ | hq1
      · intro hzero
        rw [hzero] at hΓ
        exact Multiset.notMem_zero _ hΓ
      · rw [Multiset.mem_singleton] at hq1
        exact False.elim (hq1_ne hq1.symm)

/-- Counterexample showing that instantiating the simulation rule schemas literally over `\Gamma`
rather than `\Gamma_S \cup \{\bot\}` falsifies the simulation lemma for
`\Pi = \{p_0 \multimap p_0\}`. -/
theorem literalSimulationBase_counterexample :
    ∃ (S : Set (MALLFormula ℕ)) (σ : AtomicMapping S) (φ : MALLFormula ℕ),
      φ ∈ S ∧ Supports (literalSimulationBase S σ) 0 φ ∧
        ¬ BaseDerives (literalSimulationBase S σ) 0 (σ.toFun φ) := by
  let φ₀ : MALLFormula ℕ := (MALLFormula.atom 0).lolli (.atom 0)
  let Sfin : Finset (MALLFormula ℕ) := {φ₀}
  obtain ⟨σ⟩ := exists_atomicMapping Sfin
  have hcoe : (Sfin : Set (MALLFormula ℕ)) = {φ₀} := Finset.coe_singleton φ₀
  let σ' : AtomicMapping ({φ₀} : Set (MALLFormula ℕ)) := hcoe ▸ σ
  refine ⟨{φ₀}, σ', φ₀, Set.mem_singleton φ₀, ?_, ?_⟩
  · have hvalid : Valid (0 : Multiset (MALLFormula ℕ)) φ₀ :=
      soundness ⟨MALLDeriv.lolliSelf (.atom 0)⟩
    exact infSupports_zero_iff.mp (hvalid (literalSimulationBase {φ₀} σ'))
  · intro hderiv
    exact (baseDerives_literalSimulationBase_invariant σ' hderiv).2 rfl

/-- When `\Gamma` contains every propositional atom over `\mathbb{N}`, no injective atomic
mapping `\Gamma_S \cup \{\bot\} \to \At_\bot` fixing atoms and `\bot` exists. -/
theorem atomicMapping_range_atom_isEmpty :
    IsEmpty (AtomicMapping (Set.range (MALLFormula.atom : ℕ → MALLFormula ℕ))) := by
  refine ⟨fun σ => ?_⟩
  let Γ : Set (MALLFormula ℕ) := Set.range (MALLFormula.atom : ℕ → MALLFormula ℕ)
  have hneg_mem : (MALLFormula.atom (0 : ℕ)).neg ∈ insert .bot (subformulaClosure Γ) :=
    neg_mem_insert_bot_subformulaClosure ⟨0, rfl⟩ (MALLFormula.IsSubformula.refl (.atom 0))
  cases hval : σ.toFun (MALLFormula.atom (0 : ℕ)).neg with
  | bot =>
    have hbot_mem : (MALLFormula.bot : MALLFormula ℕ) ∈ insert .bot (subformulaClosure Γ) :=
      Set.mem_insert MALLFormula.bot _
    have heq : σ.toFun (MALLFormula.atom (0 : ℕ)).neg = σ.toFun .bot :=
      hval.trans σ.map_bot.symm
    cases σ.injOn hneg_mem hbot_mem heq
  | atom b =>
    have hb_mem : MALLFormula.atom b ∈ insert .bot (subformulaClosure Γ) :=
      mem_insert_bot_subformulaClosure ⟨b, rfl⟩ (MALLFormula.IsSubformula.refl (.atom b))
    have heq : σ.toFun (MALLFormula.atom (0 : ℕ)).neg = σ.toFun (.atom b) :=
      hval.trans (σ.map_atom' b hb_mem).symm
    cases σ.injOn hneg_mem hb_mem heq

/-! ### Intended-domain non-vacuity and substructural/classical benchmarks -/

/-- Classical double-negation elimination `\neg \neg p_0 \vdash_{\mathrm{MALL}} p_0`. -/
theorem mallProves_dne_atom0 :
    MALLProves {((MALLFormula.atom (0 : ℕ)).neg.neg)} (.atom 0) :=
  MALLProves.dne (.atom 0)

/-- Semantic validity of classical double-negation elimination `\neg \neg p_0 \Vdash p_0`. -/
theorem valid_dne_atom0 :
    Valid {((MALLFormula.atom (0 : ℕ)).neg.neg)} (.atom 0) :=
  soundness mallProves_dne_atom0

/-- Classical multiplicative bridge `p_0 \parr p_1 \vdash_{\mathrm{MALL}} \neg p_0 \multimap p_1`.
-/
theorem mallProves_parr_to_neg_lolli :
    MALLProves {((MALLFormula.atom (0 : ℕ)).parr (.atom 1))}
      ((MALLFormula.atom (0 : ℕ)).neg.lolli (.atom 1)) := by
  let p₀ : MALLFormula ℕ := .atom 0
  let p₁ : MALLFormula ℕ := .atom 1
  refine ⟨MALLDeriv.lolliI (MALLDeriv.raa ?_)⟩
  exact MALLDeriv.parrE (MALLDeriv.ax (p₀.parr p₁))
    (MALLDeriv.lolliE (MALLDeriv.ax p₀.neg) (MALLDeriv.ax p₀))
    (MALLDeriv.lolliE (MALLDeriv.ax p₁.neg) (MALLDeriv.ax p₁))

/-- Semantic validity of the multiplicative bridge
`p_0 \parr p_1 \Vdash \neg p_0 \multimap p_1`. -/
theorem valid_parr_to_neg_lolli :
    Valid {((MALLFormula.atom (0 : ℕ)).parr (.atom 1))}
      ((MALLFormula.atom (0 : ℕ)).neg.lolli (.atom 1)) :=
  soundness mallProves_parr_to_neg_lolli

private theorem baseDerives_structural_eq {α : Type u}
    {Γ : Multiset (BaseAtom α)} {p : BaseAtom α}
    (h : BaseDerives (AtomicBase.structural : AtomicBase α) Γ p) :
    Γ = {p} := by
  induction h with
  | @rule r hr _ ih =>
    rcases hr with ⟨q, rfl⟩ | ⟨Γ', Δ', q, t, rfl⟩
    · rfl
    · have ih₁ : Γ' = {q} := ih ⟨Γ', q⟩ (by simp)
      have ih₂ : Δ' + {q} = {t} := ih ⟨Δ' + {q}, t⟩ (by simp)
      have hcard := congr_arg Multiset.card ih₂
      simp only [Multiset.card_add, Multiset.card_singleton, Nat.add_eq_right] at hcard
      have hΔ' : Δ' = 0 := Multiset.card_eq_zero.mp hcard
      subst hΔ'
      simp only [zero_add, Multiset.singleton_inj] at ih₂
      subst ih₂
      simp [ih₁]

/-- Consistency of base-extension semantics: `\bot` is not valid from the empty context. -/
theorem not_valid_empty_bot : ¬ Valid (0 : Multiset (MALLFormula ℕ)) .bot := by
  intro h
  have hsupp : Supports (AtomicBase.structural : AtomicBase ℕ) 0 .bot :=
    infSupports_zero_iff.mp (h AtomicBase.structural)
  have hderiv : BaseDerives (AtomicBase.structural : AtomicBase ℕ) 0 .bot :=
    supports_bot_iff.mp hsupp
  have heq := baseDerives_structural_eq hderiv
  have hcard := congr_arg Multiset.card heq
  simp at hcard

/-- Consistency of Classical `\mathrm{MALL}`: `\bot` is not provable from the empty context. -/
theorem not_mallProves_empty_bot : ¬ MALLProves (0 : Multiset (MALLFormula ℕ)) .bot :=
  fun h => not_valid_empty_bot (soundness h)

private theorem baseDerives_weakening_counterBase_card
    {Γ : Multiset (BaseAtom ℕ)} {p : BaseAtom ℕ}
    (h : BaseDerives (AtomicBase.ofRules {⟨[], ⟨{BaseAtom.atom 0}, .bot⟩⟩}) Γ p) :
    Γ.card = 1 := by
  induction h with
  | @rule r hr _ ih =>
    rcases hr with (⟨q, rfl⟩ | ⟨Γ', Δ', q, t, rfl⟩) | hr0
    · simp
    · have ih₁ : Γ'.card = 1 := ih ⟨Γ', q⟩ (by simp)
      have ih₂ : (Δ' + {q}).card = 1 := ih ⟨Δ' + {q}, t⟩ (by simp)
      simp only [AtomicRule.conclusion_subs, Multiset.card_add, Multiset.card_singleton] at ih₂ ⊢
      omega
    · rw [Set.mem_singleton_iff] at hr0
      subst hr0
      simp

/-- Failure of weakening in base-extension semantics: `p_0, p_1 \nVdash p_0`. -/
theorem not_valid_weakening :
    ¬ Valid ({MALLFormula.atom (0 : ℕ), MALLFormula.atom 1} : Multiset (MALLFormula ℕ))
      (.atom 0) := by
  intro h
  let B : AtomicBase ℕ := AtomicBase.structural
  have hs0 : Supports B {BaseAtom.atom 0} (.atom 0) :=
    supports_of_baseDerives (BaseDerives.ax B (.atom 0))
  have hs1 : Supports B {BaseAtom.atom 1} (.atom 1) :=
    supports_of_baseDerives (BaseDerives.ax B (.atom 1))
  have hsupp : Supports B ({BaseAtom.atom 0} + {BaseAtom.atom 1} + 0) (.atom 0) :=
    (infSupports_pair_iff_forall.mp (h B)) B le_rfl {BaseAtom.atom 0} {BaseAtom.atom 1} hs0 hs1
  let r₀ : AtomicRule ℕ := ⟨[], ⟨{BaseAtom.atom 0}, .bot⟩⟩
  let C : AtomicBase ℕ := AtomicBase.ofRules {r₀}
  have hBC : B ≤ C := AtomicBase.structural_le C
  have hr₀ : BaseDerives C (0 + {BaseAtom.atom 0}) .bot := by
    have hmem : r₀ ∈ C.rules := AtomicBase.subset_rules_ofRules {r₀} (Set.mem_singleton r₀)
    simpa [r₀] using BaseDerives.rule hmem (fun _ hs => by simp [r₀] at hs)
  have hderiv : BaseDerives C (({BaseAtom.atom 0} + {BaseAtom.atom 1} + 0) + 0) .bot :=
    hsupp C hBC 0 hr₀
  have hcard := baseDerives_weakening_counterBase_card hderiv
  simp at hcard

/-- Failure of weakening in Classical `\mathrm{MALL}`: `p_0, p_1 \nvdash_{\mathrm{MALL}} p_0`. -/
theorem not_mallProves_weakening :
    ¬ MALLProves ({MALLFormula.atom (0 : ℕ), MALLFormula.atom 1} : Multiset (MALLFormula ℕ))
      (.atom 0) :=
  fun h => not_valid_weakening (soundness h)

private theorem baseDerives_contraction_counterBase
    {Γ : Multiset (BaseAtom ℕ)} {p : BaseAtom ℕ}
    (h : BaseDerives (AtomicBase.ofRules {⟨[], ⟨{BaseAtom.atom 0, BaseAtom.atom 0}, .bot⟩⟩})
      Γ p) :
    Γ = {p} ∨ (p = .bot ∧ 2 ≤ Γ.card) := by
  induction h with
  | @rule r hr _ ih =>
    rcases hr with (⟨q, rfl⟩ | ⟨Γ', Δ', q, t, rfl⟩) | hr1
    · exact Or.inl rfl
    · have ih₁ : Γ' = {q} ∨ (q = .bot ∧ 2 ≤ Γ'.card) := ih ⟨Γ', q⟩ (by simp)
      have ih₂ : Δ' + {q} = {t} ∨ (t = .bot ∧ 2 ≤ (Δ' + {q}).card) := ih ⟨Δ' + {q}, t⟩ (by simp)
      simp only [AtomicRule.conclusion_subs]
      rcases ih₁ with rfl | ⟨rfl, hcard₁⟩ <;> rcases ih₂ with hΔ' | ⟨rfl, hcard₂⟩
      · have hcard := congr_arg Multiset.card hΔ'
        simp only [Multiset.card_add, Multiset.card_singleton, Nat.add_eq_right] at hcard
        have hΔ'0 : Δ' = 0 := Multiset.card_eq_zero.mp hcard
        subst hΔ'0
        simp only [zero_add, Multiset.singleton_inj] at hΔ'
        subst hΔ'
        exact Or.inl rfl
      · refine Or.inr ⟨rfl, ?_⟩
        simp only [Multiset.card_add, Multiset.card_singleton] at hcard₂ ⊢
        omega
      · have hcard := congr_arg Multiset.card hΔ'
        simp only [Multiset.card_add, Multiset.card_singleton, Nat.add_eq_right] at hcard
        have hΔ'0 : Δ' = 0 := Multiset.card_eq_zero.mp hcard
        subst hΔ'0
        simp only [zero_add, Multiset.singleton_inj] at hΔ'
        subst hΔ'
        exact Or.inr ⟨rfl, by simpa using hcard₁⟩
      · refine Or.inr ⟨rfl, ?_⟩
        simp only [Multiset.card_add] at hcard₁ hcard₂ ⊢
        omega
    · rw [Set.mem_singleton_iff] at hr1
      subst hr1
      exact Or.inr ⟨rfl, by simp⟩

/-- Failure of contraction in base-extension semantics: `p_0 \nVdash p_0 \otimes p_0`. -/
theorem not_valid_contraction :
    ¬ Valid ({MALLFormula.atom (0 : ℕ)} : Multiset (MALLFormula ℕ))
      ((MALLFormula.atom 0).tensor (.atom 0)) := by
  intro h
  let B : AtomicBase ℕ := AtomicBase.structural
  have hs0 : Supports B {BaseAtom.atom 0} (.atom 0) :=
    supports_of_baseDerives (BaseDerives.ax B (.atom 0))
  have htens : Supports B ({BaseAtom.atom 0} + 0) ((MALLFormula.atom 0).tensor (.atom 0)) :=
    (infSupports_singleton_iff_forall.mp (h B)) B le_rfl {BaseAtom.atom 0} hs0
  let r₁ : AtomicRule ℕ := ⟨[], ⟨{BaseAtom.atom 0, BaseAtom.atom 0}, .bot⟩⟩
  let C : AtomicBase ℕ := AtomicBase.ofRules {r₁}
  have hBC : B ≤ C := AtomicBase.structural_le C
  have hr₁ : BaseDerives C ({BaseAtom.atom 0, BaseAtom.atom 0} + 0) .bot := by
    have hmem : r₁ ∈ C.rules := AtomicBase.subset_rules_ofRules {r₁} (Set.mem_singleton r₁)
    simpa [r₁] using BaseDerives.rule hmem (fun _ hs => by simp [r₁] at hs)
  have hinf : InfSupports C {MALLFormula.atom 0, MALLFormula.atom 0} 0 .bot := by
    have hmap : ({BaseAtom.atom 0, BaseAtom.atom 0} : Multiset (BaseAtom ℕ)).map
        BaseAtom.toFormula = {MALLFormula.atom 0, MALLFormula.atom 0} := by
      simp
    rw [← hmap]
    exact infSupports_map_bot_iff.mpr (supports_bot_iff.mpr hr₁)
  have hsupp_bot : Supports C (({BaseAtom.atom 0} + 0) + 0) .bot :=
    (supports_tensor_iff.mp htens) C hBC 0 hinf
  have hderiv : BaseDerives C (({BaseAtom.atom 0} + 0) + 0) .bot :=
    supports_bot_iff.mp hsupp_bot
  rcases baseDerives_contraction_counterBase hderiv with heq | ⟨_, hcard⟩
  · simp at heq
  · simp at hcard

/-- Failure of contraction in Classical `\mathrm{MALL}`:
`p_0 \nvdash_{\mathrm{MALL}} p_0 \otimes p_0`. -/
theorem not_mallProves_contraction :
    ¬ MALLProves ({MALLFormula.atom (0 : ℕ)} : Multiset (MALLFormula ℕ))
      ((MALLFormula.atom 0).tensor (.atom 0)) :=
  fun h => not_valid_contraction (soundness h)

end Papers.arxiv_2504_08349
