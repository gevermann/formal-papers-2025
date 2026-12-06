module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Maria Osório,
   "Bilateral base-extension semantics", arXiv:2505.01593, https://arxiv.org/abs/2505.01593v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01593.Semantics

import Mathlib.Data.List.Forall2
import Mathlib.Logic.Embedding.Set

/-!
# Completeness of Bilateral Base-Extension Semantics for $\mathsf{2Int}$

Atomic mappings on subformula-closed sets, Sandqvist-style bilateral atomic simulation bases,
the simulation equivalence relating base-extension support and atomic derivability, translation of
atomic simulation derivations back into $\mathsf{N2Int}^*$ and $\mathsf{N2Int}$, completeness of
bilateral base-extension semantics for finite contexts over infinite atom types (and more generally
for countable contexts leaving infinitely many fresh atoms) under standard Lean axioms, and the
infinite-context counterexample demonstrating why finiteness cannot be omitted from contexts.

## Main declarations

- `Papers.arxiv_2505_01593.IsAtomicMapping`, `isAtomicMapping_def`, `isAtomicMapping_iff`,
  `IsAtomicMapping.injOn`, `IsAtomicMapping.atom_eq`: injective atom assignments fixing atomic
  subformulas on a set `S`.
- `Papers.arxiv_2505_01593.exists_atomicMapping`, `exists_atomicMapping_of_finite`: existence of
  atomic mappings for countable sets leaving infinitely many unused atoms and for finite sets
  over any infinite atom type.
- `Papers.arxiv_2505_01593.IsSimulationRule`, `Papers.arxiv_2505_01593.simulationBase`,
  `simulationBase_def`, `mem_simulationBase_iff`: atomic simulation base $\mathcal{U}$ induced by
  an atomic mapping on `S`.
- `Papers.arxiv_2505_01593.simulationBase_supports_iff`: in every extension `B` of
  `simulationBase S α` over a subformula-closed set `S`, bilateral support of `φ ∈ S` coincides
  with atomic derivability of `α φ`.
- `Papers.arxiv_2505_01593.besCompleteness_of_atomicMapping`,
  `Papers.arxiv_2505_01593.besCompleteness_of_countable`,
  `Papers.arxiv_2505_01593.besCompleteness`,
  `Papers.arxiv_2505_01593.nd2IntDerives_besCompleteness`,
  `Papers.arxiv_2505_01593.besValid_completeness`: completeness of bilateral base-extension
  semantics for $\mathsf{N2Int}^*$ and $\mathsf{N2Int}$.
- `Papers.arxiv_2505_01593.completeness_infinite_counterexample`,
  `Papers.arxiv_2505_01593.no_atomicMapping_all_atoms`: infinite-context counterexample over
  `ℕ` showing that `Γ; Δ ⊩^+ ⊥` holds semantically while `Γ; Δ ⊢^+ ⊥` fails syntactically when
  `Γ = Δ = Set.range Formula.atom`.

## Source correspondence

- `sn-article.tex` §2.5 ("Completeness"):
  - Subformula closure and atomic mappings (lines 2096–2105): `IsAtomicMapping`,
    `exists_atomicMapping`, `exists_atomicMapping_of_finite`.
  - Simulation base $\mathcal{U}$ (lines 2111–2494): `IsSimulationRule`, `simulationBase`.
  - Simulation lemma (Lemma 7, `sn-article.tex:2527`): `simulationBase_supports_iff`.
  - Completeness Theorem (Theorem 4, `sn-article.tex:2669`): `besCompleteness_of_atomicMapping`,
    `besCompleteness_of_countable`, `besCompleteness`, `nd2IntDerives_besCompleteness`,
    `besValid_completeness`.

## Formalization Notes

- In `sn-article.tex` §2.5 (Theorem 4, line 2669,
  `arXiv:2505.01593v1`), the theorem states $\Gamma; \Delta \Vdash^* \phi \implies
  \Gamma; \Delta \vdash^*_{\mathsf{N2Int}^*} \phi$ without assuming finiteness of $\Gamma$ and
  $\Delta$ (or that infinitely many atoms lie outside $(\Gamma \cup \Delta \cup \{\phi\})^{Sub}$).
  Even over the countably infinite atom type $\mathbb{N}$, taking
  $\Gamma = \Delta = \{\mathrm{atom}(n) \mid n \in \mathbb{N}\}$ and $\chi = \bot$ makes
  $\Gamma; \Delta \Vdash^+ \bot$ hold by clause $(\bot +)$ while $\Gamma; \Delta \nvdash^+ \bot$
  (`completeness_infinite_counterexample`), and no atomic mapping exists on
  $(\Gamma \cup \Delta \cup \{\bot\})^{Sub}$ (`no_atomicMapping_all_atoms`). The repaired
  completeness theorems `besCompleteness` and `nd2IntDerives_besCompleteness` require `Γ.Finite`,
  `Δ.Finite`, and `[Infinite At]` (generalized in `besCompleteness_of_countable`).
-/

public section

namespace Papers.arxiv_2505_01593

universe u

/-! ### Atomic Mappings and Atom Closure Helpers -/

section AtomicMappings

/-- An atomic mapping for a set of formulas `S` is a function `α : Formula At → At` that is
injective on `S` and fixes every atomic formula occurring in `S`. -/
def IsAtomicMapping {At : Type u} (S : Set (Formula At)) (α : Formula At → At) : Prop :=
  Set.InjOn α S ∧ ∀ p : At, Formula.atom p ∈ S → α (.atom p) = p

/-- Definitional unfolding of `IsAtomicMapping`. -/
lemma isAtomicMapping_def {At : Type u} (S : Set (Formula At)) (α : Formula At → At) :
    IsAtomicMapping S α =
      (Set.InjOn α S ∧ ∀ p : At, Formula.atom p ∈ S → α (.atom p) = p) := by rfl

/-- Characterization of `IsAtomicMapping`. -/
@[simp, grind =] lemma isAtomicMapping_iff {At : Type u} {S : Set (Formula At)}
    {α : Formula At → At} :
    IsAtomicMapping S α ↔
      Set.InjOn α S ∧ ∀ p : At, Formula.atom p ∈ S → α (.atom p) = p := Iff.rfl

/-- An atomic mapping for `S` is injective on `S`. -/
lemma IsAtomicMapping.injOn {At : Type u} {S : Set (Formula At)} {α : Formula At → At}
    (h : IsAtomicMapping S α) : Set.InjOn α S := h.1

/-- An atomic mapping for `S` maps every atomic formula `atom p ∈ S` to `p`. -/
lemma IsAtomicMapping.atom_eq {At : Type u} {S : Set (Formula At)} {α : Formula At → At}
    (h : IsAtomicMapping S α) (p : At) (hp : Formula.atom p ∈ S) : α (.atom p) = p :=
  h.2 p hp

/-- An atomic mapping restricts along subset inclusions. -/
theorem IsAtomicMapping.mono {At : Type u} {S T : Set (Formula At)} {α : Formula At → At}
    (hST : S ⊆ T) (h : IsAtomicMapping T α) : IsAtomicMapping S α :=
  ⟨h.1.mono hST, fun p hp ↦ h.2 p (hST hp)⟩

/-- Atoms occurring in `Formula.subformulaClosure T` coincide with atoms occurring in `T`. -/
@[simp, grind =] theorem atomsClosure_subformulaClosure {At : Type u} [DecidableEq At]
    (T : Set (Formula At)) :
    Formula.atomsClosure (Formula.subformulaClosure T) = Formula.atomsClosure T := by
  ext p
  simp only [Formula.mem_atomsClosure_iff, Formula.mem_subformulaClosure_iff]
  constructor
  · rintro ⟨ψ, ⟨φ, hφ, hsub⟩, hp⟩
    exact ⟨φ, hφ, Formula.atoms_subset_of_mem_subformulas hsub hp⟩
  · rintro ⟨φ, hφ, hp⟩
    exact ⟨φ, ⟨φ, hφ, Formula.self_mem_subformulas φ⟩, hp⟩

/-- Every countable set of formulas leaving infinitely many fresh atoms outside `atomsClosure S`
admits an atomic mapping `α : Formula At → At`. -/
theorem exists_atomicMapping {At : Type u} [DecidableEq At] {S : Set (Formula At)}
    (hS : S.Countable) (hInf : (Set.univ \ Formula.atomsClosure S).Infinite) :
    ∃ α : Formula At → At, IsAtomicMapping S α := by
  classical
  let F : Set At := Set.univ \ Formula.atomsClosure S
  let S₀ : Set (Formula At) := {φ ∈ S | ∀ p : At, φ ≠ .atom p}
  have hS₀_count : S₀.Countable := hS.mono fun _ h ↦ h.1
  obtain ⟨f, hf⟩ := @Countable.exists_injective_nat S₀ hS₀_count.to_subtype
  let g : ℕ ↪ F := @Infinite.natEmbedding F hInf.to_subtype
  obtain ⟨a₀, _⟩ := hInf.nonempty
  let α : Formula At → At := fun φ ↦
    if h : φ ∈ S₀ then (g (f ⟨φ, h⟩)).1 else match φ with | .atom p => p | _ => a₀
  have hα_atom : ∀ p : At, α (.atom p) = p := by
    intro p
    dsimp only [α]
    split_ifs with h
    · exact absurd rfl (h.2 p)
    · rfl
  have hα_nonatom : ∀ {φ : Formula At} (h : φ ∈ S₀), α φ = (g (f ⟨φ, h⟩)).1 := by
    intro φ h
    dsimp only [α]
    split_ifs
    rfl
  refine ⟨α, ?_, ?_⟩
  · intro φ hφ ψ hψ heq
    by_cases hφat : ∃ p, φ = .atom p <;> by_cases hψat : ∃ q, ψ = .atom q
    · obtain ⟨p, rfl⟩ := hφat
      obtain ⟨q, rfl⟩ := hψat
      rw [hα_atom p, hα_atom q] at heq
      exact congrArg Formula.atom heq
    · obtain ⟨p, rfl⟩ := hφat
      have hψS₀ : ψ ∈ S₀ := ⟨hψ, fun q hq ↦ hψat ⟨q, hq⟩⟩
      rw [hα_atom p, hα_nonatom hψS₀] at heq
      have hp_mem : p ∈ Formula.atomsClosure S :=
        Formula.mem_atomsClosure_iff.mpr ⟨.atom p, hφ, by simp⟩
      have hnot : (g (f ⟨ψ, hψS₀⟩)).1 ∉ Formula.atomsClosure S :=
        (g (f ⟨ψ, hψS₀⟩)).2.2
      exact False.elim (hnot (heq ▸ hp_mem))
    · obtain ⟨q, rfl⟩ := hψat
      have hφS₀ : φ ∈ S₀ := ⟨hφ, fun p hp ↦ hφat ⟨p, hp⟩⟩
      rw [hα_nonatom hφS₀, hα_atom q] at heq
      have hq_mem : q ∈ Formula.atomsClosure S :=
        Formula.mem_atomsClosure_iff.mpr ⟨.atom q, hψ, by simp⟩
      have hnot : (g (f ⟨φ, hφS₀⟩)).1 ∉ Formula.atomsClosure S :=
        (g (f ⟨φ, hφS₀⟩)).2.2
      exact False.elim (hnot (heq.symm ▸ hq_mem))
    · have hφS₀ : φ ∈ S₀ := ⟨hφ, fun p hp ↦ hφat ⟨p, hp⟩⟩
      have hψS₀ : ψ ∈ S₀ := ⟨hψ, fun q hq ↦ hψat ⟨q, hq⟩⟩
      rw [hα_nonatom hφS₀, hα_nonatom hψS₀] at heq
      have hsub : (⟨φ, hφS₀⟩ : S₀) = ⟨ψ, hψS₀⟩ :=
        hf (g.injective (Subtype.ext heq))
      exact congrArg Subtype.val hsub
  · intro p _
    exact hα_atom p

/-- Every finite set of formulas over an infinite atom type admits an atomic mapping. -/
theorem exists_atomicMapping_of_finite {At : Type u} [Infinite At] {S : Set (Formula At)}
    (hS : S.Finite) : ∃ α : Formula At → At, IsAtomicMapping S α := by
  classical
  exact exists_atomicMapping hS.countable
    (Set.infinite_univ.sdiff (Formula.atomsClosure_finite hS))

end AtomicMappings

/-! ### Bilateral Atomic Simulation Bases -/

section SimulationBase

/-- Inductive predicate characterizing the atomic rules of the bilateral simulation base for a
formula set `S` and atom assignment `α`. Every rule mirrors a connective or constant rule of
$\mathsf{N2Int}^*$ for formulas in `S` (and arbitrary conclusion atoms `q : At` for generalized
elimination rules). -/
inductive IsSimulationRule {At : Type u} (S : Set (Formula At)) (α : Formula At → At) :
    AtomicRule At → Prop where
  /-- Simulation of $I \to (+)$. -/
  | impIntroPos {φ ψ : Formula At} :
      φ.imp ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α ψ, .pos, {α φ}, ∅⟩], α (φ.imp ψ), .pos⟩
  /-- Simulation of $E \to (+)$. -/
  | impElimPos {φ ψ : Formula At} :
      φ.imp ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α (φ.imp ψ), .pos, ∅, ∅⟩, ⟨α φ, .pos, ∅, ∅⟩], α ψ, .pos⟩
  /-- Simulation of $I_1 \vee (+)$. -/
  | orIntroPosL {φ ψ : Formula At} :
      φ.or ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α φ, .pos, ∅, ∅⟩], α (φ.or ψ), .pos⟩
  /-- Simulation of $I_2 \vee (+)$. -/
  | orIntroPosR {φ ψ : Formula At} :
      φ.or ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α ψ, .pos, ∅, ∅⟩], α (φ.or ψ), .pos⟩
  /-- Simulation of generalized $E \vee (+)$ for both conclusion polarities `s` and all `q`. -/
  | orElimPos {φ ψ : Formula At} :
      φ.or ψ ∈ S →
      ∀ (s : Sign) (q : At),
        IsSimulationRule S α
          ⟨[⟨α (φ.or ψ), .pos, ∅, ∅⟩, ⟨q, s, {α φ}, ∅⟩, ⟨q, s, {α ψ}, ∅⟩], q, s⟩
  /-- Simulation of $I \wedge (+)$. -/
  | andIntroPos {φ ψ : Formula At} :
      φ.and ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α φ, .pos, ∅, ∅⟩, ⟨α ψ, .pos, ∅, ∅⟩], α (φ.and ψ), .pos⟩
  /-- Simulation of $E_1 \wedge (+)$. -/
  | andElimPosL {φ ψ : Formula At} :
      φ.and ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α (φ.and ψ), .pos, ∅, ∅⟩], α φ, .pos⟩
  /-- Simulation of $E_2 \wedge (+)$. -/
  | andElimPosR {φ ψ : Formula At} :
      φ.and ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α (φ.and ψ), .pos, ∅, ∅⟩], α ψ, .pos⟩
  /-- Simulation of $I \mapsfrom (+)$. -/
  | coimpIntroPos {φ ψ : Formula At} :
      φ.coimp ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α φ, .pos, ∅, ∅⟩, ⟨α ψ, .neg, ∅, ∅⟩], α (φ.coimp ψ), .pos⟩
  /-- Simulation of $E_1 \mapsfrom (+)$. -/
  | coimpElimPosL {φ ψ : Formula At} :
      φ.coimp ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α (φ.coimp ψ), .pos, ∅, ∅⟩], α φ, .pos⟩
  /-- Simulation of $E_2 \mapsfrom (+)$. -/
  | coimpElimPosR {φ ψ : Formula At} :
      φ.coimp ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α (φ.coimp ψ), .pos, ∅, ∅⟩], α ψ, .neg⟩
  /-- Simulation of $\top (+)$. -/
  | topIntroPos :
      Formula.top ∈ S →
      IsSimulationRule S α ⟨[], α .top, .pos⟩
  /-- Simulation of $\bot (-)$. -/
  | botIntroNeg :
      Formula.bot ∈ S →
      IsSimulationRule S α ⟨[], α .bot, .neg⟩
  /-- Simulation of generalized $\bot (+)$ for both conclusion polarities `s` and all `q`. -/
  | botElimPos :
      Formula.bot ∈ S →
      ∀ (s : Sign) (q : At),
        IsSimulationRule S α ⟨[⟨α .bot, .pos, ∅, ∅⟩], q, s⟩
  /-- Simulation of generalized $\top (-)$ for both conclusion polarities `s` and all `q`. -/
  | topElimNeg :
      Formula.top ∈ S →
      ∀ (s : Sign) (q : At),
        IsSimulationRule S α ⟨[⟨α .top, .neg, ∅, ∅⟩], q, s⟩
  /-- Simulation of $I \mapsfrom (-)$. -/
  | coimpIntroNeg {φ ψ : Formula At} :
      φ.coimp ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α φ, .neg, ∅, {α ψ}⟩], α (φ.coimp ψ), .neg⟩
  /-- Simulation of $E \mapsfrom (-)$. -/
  | coimpElimNeg {φ ψ : Formula At} :
      φ.coimp ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α (φ.coimp ψ), .neg, ∅, ∅⟩, ⟨α ψ, .neg, ∅, ∅⟩], α φ, .neg⟩
  /-- Simulation of $I_1 \wedge (-)$. -/
  | andIntroNegL {φ ψ : Formula At} :
      φ.and ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α φ, .neg, ∅, ∅⟩], α (φ.and ψ), .neg⟩
  /-- Simulation of $I_2 \wedge (-)$. -/
  | andIntroNegR {φ ψ : Formula At} :
      φ.and ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α ψ, .neg, ∅, ∅⟩], α (φ.and ψ), .neg⟩
  /-- Simulation of generalized $E \wedge (-)$ for both conclusion polarities `s` and all `q`. -/
  | andElimNeg {φ ψ : Formula At} :
      φ.and ψ ∈ S →
      ∀ (s : Sign) (q : At),
        IsSimulationRule S α
          ⟨[⟨α (φ.and ψ), .neg, ∅, ∅⟩, ⟨q, s, ∅, {α φ}⟩, ⟨q, s, ∅, {α ψ}⟩], q, s⟩
  /-- Simulation of $I \vee (-)$. -/
  | orIntroNeg {φ ψ : Formula At} :
      φ.or ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α φ, .neg, ∅, ∅⟩, ⟨α ψ, .neg, ∅, ∅⟩], α (φ.or ψ), .neg⟩
  /-- Simulation of $E_1 \vee (-)$. -/
  | orElimNegL {φ ψ : Formula At} :
      φ.or ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α (φ.or ψ), .neg, ∅, ∅⟩], α φ, .neg⟩
  /-- Simulation of $E_2 \vee (-)$. -/
  | orElimNegR {φ ψ : Formula At} :
      φ.or ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α (φ.or ψ), .neg, ∅, ∅⟩], α ψ, .neg⟩
  /-- Simulation of $I \to (-)$. -/
  | impIntroNeg {φ ψ : Formula At} :
      φ.imp ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α φ, .pos, ∅, ∅⟩, ⟨α ψ, .neg, ∅, ∅⟩], α (φ.imp ψ), .neg⟩
  /-- Simulation of $E_1 \to (-)$. -/
  | impElimNegL {φ ψ : Formula At} :
      φ.imp ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α (φ.imp ψ), .neg, ∅, ∅⟩], α φ, .pos⟩
  /-- Simulation of $E_2 \to (-)$. -/
  | impElimNegR {φ ψ : Formula At} :
      φ.imp ψ ∈ S →
      IsSimulationRule S α ⟨[⟨α (φ.imp ψ), .neg, ∅, ∅⟩], α ψ, .neg⟩

/-- Bilateral atomic simulation base $\mathcal{U}$ associated with `S` and `α`. -/
def simulationBase {At : Type u} (S : Set (Formula At)) (α : Formula At → At) : Base At :=
  {R | IsSimulationRule S α R}

/-- Definitional unfolding of `simulationBase`. -/
lemma simulationBase_def {At : Type u} (S : Set (Formula At)) (α : Formula At → At) :
    simulationBase S α = {R | IsSimulationRule S α R} := by rfl

/-- Membership characterization for `simulationBase`. -/
@[simp, grind =] lemma mem_simulationBase_iff {At : Type u} {S : Set (Formula At)}
    {α : Formula At → At} {R : AtomicRule At} :
    R ∈ simulationBase S α ↔ IsSimulationRule S α R := Iff.rfl

private lemma apply_unary_simRule {At : Type u} {B : Base At} {R : AtomicRule At}
    (hR : R ∈ B) {P₁ : AtomicPremise At} (hpre : R.premises = [P₁])
    (h₁ : AtomicDerives B P₁.sign P₁.proofDischarged P₁.refutDischarged P₁.atom) :
    AtomicDerives B R.sign ∅ ∅ R.conclusion := by
  refine AtomicDerives.ofRule_mem hR fun prem hmem ↦ ?_
  rw [hpre] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  simpa using h₁

private lemma apply_binary_simRule {At : Type u} {B : Base At} {R : AtomicRule At}
    (hR : R ∈ B) {P₁ P₂ : AtomicPremise At} (hpre : R.premises = [P₁, P₂])
    (h₁ : AtomicDerives B P₁.sign P₁.proofDischarged P₁.refutDischarged P₁.atom)
    (h₂ : AtomicDerives B P₂.sign P₂.proofDischarged P₂.refutDischarged P₂.atom) :
    AtomicDerives B R.sign ∅ ∅ R.conclusion := by
  refine AtomicDerives.ofRule_mem hR fun prem hmem ↦ ?_
  rw [hpre] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simpa using h₁
  · simpa using h₂

private lemma apply_trinary_simRule {At : Type u} {B : Base At} {R : AtomicRule At}
    (hR : R ∈ B) {P₁ P₂ P₃ : AtomicPremise At} (hpre : R.premises = [P₁, P₂, P₃])
    (h₁ : AtomicDerives B P₁.sign P₁.proofDischarged P₁.refutDischarged P₁.atom)
    (h₂ : AtomicDerives B P₂.sign P₂.proofDischarged P₂.refutDischarged P₂.atom)
    (h₃ : AtomicDerives B P₃.sign P₃.proofDischarged P₃.refutDischarged P₃.atom) :
    AtomicDerives B R.sign ∅ ∅ R.conclusion := by
  refine AtomicDerives.ofRule_mem hR fun prem hmem ↦ ?_
  rw [hpre] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · simpa using h₁
  · simpa using h₂
  · simpa using h₃

private lemma atomicDerives_of_baseEntails_pos_singleton {At : Type u} {B : Base At}
    {s : Sign} {φ : Formula At} {p a : At}
    (ih : ∀ ⦃C : Base At⦄, B ⊆ C → (baseSupports C .pos φ ↔ AtomicDerives C .pos ∅ ∅ a))
    (h : baseEntails B s {φ} ∅ (.atom p)) :
    AtomicDerives B s {a} ∅ p := by
  refine baseEntails_atom_iff_atomicDerives.mp ?_
  rw [baseEntails_iff]
  intro C hBC hC _
  have hCa : AtomicDerives C .pos ∅ ∅ a :=
    (baseSupports_pos_atom C a).mp (hC _ ⟨a, Set.mem_singleton a, rfl⟩)
  have hCφ : baseSupports C .pos φ := (ih hBC).mpr hCa
  exact baseEntails_iff.mp h C hBC
    (fun _ hmem ↦ by subst hmem; exact hCφ) (fun _ hmem ↦ False.elim hmem)

private lemma atomicDerives_of_baseEntails_neg_singleton {At : Type u} {B : Base At}
    {s : Sign} {φ : Formula At} {p a : At}
    (ih : ∀ ⦃C : Base At⦄, B ⊆ C → (baseSupports C .neg φ ↔ AtomicDerives C .neg ∅ ∅ a))
    (h : baseEntails B s ∅ {φ} (.atom p)) :
    AtomicDerives B s ∅ {a} p := by
  refine baseEntails_atom_iff_atomicDerives.mp ?_
  rw [baseEntails_iff]
  intro C hBC _ hC
  have hCa : AtomicDerives C .neg ∅ ∅ a :=
    (baseSupports_neg_atom C a).mp (hC _ ⟨a, Set.mem_singleton a, rfl⟩)
  have hCφ : baseSupports C .neg φ := (ih hBC).mpr hCa
  exact baseEntails_iff.mp h C hBC
    (fun _ hmem ↦ False.elim hmem) (fun _ hmem ↦ by subst hmem; exact hCφ)

/-- Simulation lemma: over a subformula-closed set `S` with atomic mapping `α`, in every
extension `B` of `simulationBase S α`, bilateral base support of `φ ∈ S` coincides with atomic
derivability of `α φ`. -/
theorem simulationBase_supports_iff {At : Type u} [DecidableEq At]
    {S : Set (Formula At)}
    (hS : ∀ ⦃φ ψ : Formula At⦄, φ ∈ S → ψ ∈ φ.subformulas → ψ ∈ S)
    {α : Formula At → At} (hα : IsAtomicMapping S α)
    {B : Base At} (hB : simulationBase S α ⊆ B)
    {s : Sign} {φ : Formula At} (hφ : φ ∈ S) :
    baseSupports B s φ ↔ AtomicDerives B s ∅ ∅ (α φ) := by
  induction φ generalizing B s with
  | atom p =>
    rw [hα.atom_eq p hφ]
    exact baseSupports_atom_iff B s p
  | bot =>
    cases s with
    | pos =>
      constructor
      · intro h
        exact (baseSupports_pos_atom B (α .bot)).mp ((baseSupports_pos_bot B).mp h (α .bot)).1
      · intro h
        rw [baseSupports_pos_bot]
        intro p
        refine ⟨(baseSupports_pos_atom B p).mpr ?_, (baseSupports_neg_atom B p).mpr ?_⟩
        · exact apply_unary_simRule (hB (IsSimulationRule.botElimPos hφ .pos p)) rfl h
        · exact apply_unary_simRule (hB (IsSimulationRule.botElimPos hφ .neg p)) rfl h
    | neg =>
      constructor
      · intro _
        exact AtomicDerives.ofAxiom (hB (IsSimulationRule.botIntroNeg hφ))
          (AtomicRule.isAxiom_iff.mpr rfl)
      · intro _; simp
  | top =>
    cases s with
    | pos =>
      constructor
      · intro _
        exact AtomicDerives.ofAxiom (hB (IsSimulationRule.topIntroPos hφ))
          (AtomicRule.isAxiom_iff.mpr rfl)
      · intro _; simp
    | neg =>
      constructor
      · intro h
        exact (baseSupports_neg_atom B (α .top)).mp ((baseSupports_neg_top B).mp h (α .top)).2
      · intro h
        rw [baseSupports_neg_top]
        intro p
        refine ⟨(baseSupports_pos_atom B p).mpr ?_, (baseSupports_neg_atom B p).mpr ?_⟩
        · exact apply_unary_simRule (hB (IsSimulationRule.topElimNeg hφ .pos p)) rfl h
        · exact apply_unary_simRule (hB (IsSimulationRule.topElimNeg hφ .neg p)) rfl h
  | and φ ψ ih₁ ih₂ =>
    have hφ' : φ ∈ S := hS hφ (Formula.and_left_mem_subformulas φ ψ)
    have hψ' : ψ ∈ S := hS hφ (Formula.and_right_mem_subformulas φ ψ)
    cases s with
    | pos =>
      constructor
      · intro h
        rw [baseSupports_pos_and] at h
        exact apply_binary_simRule (hB (IsSimulationRule.andIntroPos hφ)) rfl
          ((ih₁ hB hφ').mp h.1) ((ih₂ hB hψ').mp h.2)
      · intro h
        rw [baseSupports_pos_and]
        exact ⟨(ih₁ hB hφ').mpr
            (apply_unary_simRule (hB (IsSimulationRule.andElimPosL hφ)) rfl h),
          (ih₂ hB hψ').mpr
            (apply_unary_simRule (hB (IsSimulationRule.andElimPosR hφ)) rfl h)⟩
    | neg =>
      constructor
      · intro h
        have hC := (baseSupports_neg_and_iff_baseEntails B φ ψ).mp h B Set.Subset.rfl
          (α (φ.and ψ))
        refine (baseSupports_neg_atom B (α (φ.and ψ))).mp (hC.2 ?_ ?_)
        · rw [baseEntails_iff]
          intro C hBC _ hCφ
          have hder := (ih₁ (hB.trans hBC) hφ').mp (hCφ φ rfl)
          exact (baseSupports_neg_atom C (α (φ.and ψ))).mpr
            (apply_unary_simRule (hB.trans hBC (IsSimulationRule.andIntroNegL hφ)) rfl hder)
        · rw [baseEntails_iff]
          intro C hBC _ hCψ
          have hder := (ih₂ (hB.trans hBC) hψ').mp (hCψ ψ rfl)
          exact (baseSupports_neg_atom C (α (φ.and ψ))).mpr
            (apply_unary_simRule (hB.trans hBC (IsSimulationRule.andIntroNegR hφ)) rfl hder)
      · intro h
        rw [baseSupports_neg_and_iff_baseEntails]
        intro C hBC p
        have aux : ∀ s' : Sign,
            baseEntails C s' ∅ {φ} (.atom p) → baseEntails C s' ∅ {ψ} (.atom p) →
            baseSupports C s' (.atom p) := by
          intro s' h₁ h₂
          have h₁' := atomicDerives_of_baseEntails_neg_singleton
            (fun D hCD ↦ ih₁ (hB.trans (hBC.trans hCD)) hφ') h₁
          have h₂' := atomicDerives_of_baseEntails_neg_singleton
            (fun D hCD ↦ ih₂ (hB.trans (hBC.trans hCD)) hψ') h₂
          have hand := h.mono hBC Set.Subset.rfl Set.Subset.rfl
          exact (baseSupports_atom_iff C s' p).mpr
            (apply_trinary_simRule (hB.trans hBC (IsSimulationRule.andElimNeg hφ s' p)) rfl
              hand h₁' h₂')
        exact ⟨aux .pos, aux .neg⟩
  | or φ ψ ih₁ ih₂ =>
    have hφ' : φ ∈ S := hS hφ (Formula.or_left_mem_subformulas φ ψ)
    have hψ' : ψ ∈ S := hS hφ (Formula.or_right_mem_subformulas φ ψ)
    cases s with
    | pos =>
      constructor
      · intro h
        have hC := (baseSupports_pos_or_iff_baseEntails B φ ψ).mp h B Set.Subset.rfl
          (α (φ.or ψ))
        refine (baseSupports_pos_atom B (α (φ.or ψ))).mp (hC.1 ?_ ?_)
        · rw [baseEntails_iff]
          intro C hBC hCφ _
          have hder := (ih₁ (hB.trans hBC) hφ').mp (hCφ φ rfl)
          exact (baseSupports_pos_atom C (α (φ.or ψ))).mpr
            (apply_unary_simRule (hB.trans hBC (IsSimulationRule.orIntroPosL hφ)) rfl hder)
        · rw [baseEntails_iff]
          intro C hBC hCψ _
          have hder := (ih₂ (hB.trans hBC) hψ').mp (hCψ ψ rfl)
          exact (baseSupports_pos_atom C (α (φ.or ψ))).mpr
            (apply_unary_simRule (hB.trans hBC (IsSimulationRule.orIntroPosR hφ)) rfl hder)
      · intro h
        rw [baseSupports_pos_or_iff_baseEntails]
        intro C hBC p
        have aux : ∀ s' : Sign,
            baseEntails C s' {φ} ∅ (.atom p) → baseEntails C s' {ψ} ∅ (.atom p) →
            baseSupports C s' (.atom p) := by
          intro s' h₁ h₂
          have h₁' := atomicDerives_of_baseEntails_pos_singleton
            (fun D hCD ↦ ih₁ (hB.trans (hBC.trans hCD)) hφ') h₁
          have h₂' := atomicDerives_of_baseEntails_pos_singleton
            (fun D hCD ↦ ih₂ (hB.trans (hBC.trans hCD)) hψ') h₂
          have hor := h.mono hBC Set.Subset.rfl Set.Subset.rfl
          exact (baseSupports_atom_iff C s' p).mpr
            (apply_trinary_simRule (hB.trans hBC (IsSimulationRule.orElimPos hφ s' p)) rfl
              hor h₁' h₂')
        exact ⟨aux .pos, aux .neg⟩
    | neg =>
      constructor
      · intro h
        rw [baseSupports_neg_or] at h
        exact apply_binary_simRule (hB (IsSimulationRule.orIntroNeg hφ)) rfl
          ((ih₁ hB hφ').mp h.1) ((ih₂ hB hψ').mp h.2)
      · intro h
        rw [baseSupports_neg_or]
        exact ⟨(ih₁ hB hφ').mpr
            (apply_unary_simRule (hB (IsSimulationRule.orElimNegL hφ)) rfl h),
          (ih₂ hB hψ').mpr
            (apply_unary_simRule (hB (IsSimulationRule.orElimNegR hφ)) rfl h)⟩
  | imp φ ψ ih₁ ih₂ =>
    have hφ' : φ ∈ S := hS hφ (Formula.imp_left_mem_subformulas φ ψ)
    have hψ' : ψ ∈ S := hS hφ (Formula.imp_right_mem_subformulas φ ψ)
    cases s with
    | pos =>
      constructor
      · intro h
        have hsub : AtomicDerives B .pos {α φ} ∅ (α ψ) := by
          refine baseEntails_atom_iff_atomicDerives.mp ?_
          rw [baseEntails_iff]
          intro C hBC hC _
          have hCφ : AtomicDerives C .pos ∅ ∅ (α φ) :=
            (baseSupports_pos_atom C (α φ)).mp (hC _ ⟨α φ, Set.mem_singleton (α φ), rfl⟩)
          have hCψ : baseSupports C .pos ψ :=
            (baseSupports_pos_imp B φ ψ).mp h C hBC ((ih₁ (hB.trans hBC) hφ').mpr hCφ)
          exact (baseSupports_pos_atom C (α ψ)).mpr ((ih₂ (hB.trans hBC) hψ').mp hCψ)
        exact apply_unary_simRule (hB (IsSimulationRule.impIntroPos hφ)) rfl hsub
      · intro h
        rw [baseSupports_pos_imp]
        intro C hBC hCφ
        have hder := (ih₁ (hB.trans hBC) hφ').mp hCφ
        have himp := h.mono hBC Set.Subset.rfl Set.Subset.rfl
        exact (ih₂ (hB.trans hBC) hψ').mpr
          (apply_binary_simRule (hB.trans hBC (IsSimulationRule.impElimPos hφ)) rfl himp hder)
    | neg =>
      constructor
      · intro h
        rw [baseSupports_neg_imp] at h
        exact apply_binary_simRule (hB (IsSimulationRule.impIntroNeg hφ)) rfl
          ((ih₁ hB hφ').mp h.1) ((ih₂ hB hψ').mp h.2)
      · intro h
        rw [baseSupports_neg_imp]
        exact ⟨(ih₁ hB hφ').mpr
            (apply_unary_simRule (hB (IsSimulationRule.impElimNegL hφ)) rfl h),
          (ih₂ hB hψ').mpr
            (apply_unary_simRule (hB (IsSimulationRule.impElimNegR hφ)) rfl h)⟩
  | coimp φ ψ ih₁ ih₂ =>
    have hφ' : φ ∈ S := hS hφ (Formula.coimp_left_mem_subformulas φ ψ)
    have hψ' : ψ ∈ S := hS hφ (Formula.coimp_right_mem_subformulas φ ψ)
    cases s with
    | pos =>
      constructor
      · intro h
        rw [baseSupports_pos_coimp] at h
        exact apply_binary_simRule (hB (IsSimulationRule.coimpIntroPos hφ)) rfl
          ((ih₁ hB hφ').mp h.1) ((ih₂ hB hψ').mp h.2)
      · intro h
        rw [baseSupports_pos_coimp]
        exact ⟨(ih₁ hB hφ').mpr
            (apply_unary_simRule (hB (IsSimulationRule.coimpElimPosL hφ)) rfl h),
          (ih₂ hB hψ').mpr
            (apply_unary_simRule (hB (IsSimulationRule.coimpElimPosR hφ)) rfl h)⟩
    | neg =>
      constructor
      · intro h
        have hsub : AtomicDerives B .neg ∅ {α ψ} (α φ) := by
          refine baseEntails_atom_iff_atomicDerives.mp ?_
          rw [baseEntails_iff]
          intro C hBC _ hC
          have hCψ : AtomicDerives C .neg ∅ ∅ (α ψ) :=
            (baseSupports_neg_atom C (α ψ)).mp (hC _ ⟨α ψ, Set.mem_singleton (α ψ), rfl⟩)
          have hCφ : baseSupports C .neg φ :=
            (baseSupports_neg_coimp B φ ψ).mp h C hBC ((ih₂ (hB.trans hBC) hψ').mpr hCψ)
          exact (baseSupports_neg_atom C (α φ)).mpr ((ih₁ (hB.trans hBC) hφ').mp hCφ)
        exact apply_unary_simRule (hB (IsSimulationRule.coimpIntroNeg hφ)) rfl hsub
      · intro h
        rw [baseSupports_neg_coimp]
        intro C hBC hCψ
        have hder := (ih₂ (hB.trans hBC) hψ').mp hCψ
        have hco := h.mono hBC Set.Subset.rfl Set.Subset.rfl
        exact (ih₁ (hB.trans hBC) hφ').mpr
          (apply_binary_simRule (hB.trans hBC (IsSimulationRule.coimpElimNeg hφ)) rfl hco hder)

end SimulationBase

/-! ### Translation of Simulation Trees and Completeness Theorems -/

section Completeness

private noncomputable def simDecode {At : Type u} (S : Set (Formula At))
    (α : Formula At → At) (q : At) : Formula At := by
  classical
  exact if h : ∃ θ ∈ S, α θ = q then Classical.choose h else .atom q

private lemma simDecode_apply {At : Type u} {S : Set (Formula At)} {α : Formula At → At}
    (hinj : Set.InjOn α S) {θ : Formula At} (hθ : θ ∈ S) :
    simDecode S α (α θ) = θ := by
  classical
  dsimp only [simDecode]
  split_ifs with h
  · have hspec := Classical.choose_spec h
    exact hinj hspec.1 hθ hspec.2
  · exact False.elim (h ⟨θ, hθ, rfl⟩)

private lemma image_subset_insert_of_sdiff {At : Type u} {d : At → Formula At}
    {s t : Set At} {a : At} (hsub : s \ {a} ⊆ t) :
    d '' s ⊆ insert (d a) (d '' t) := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxa : x = a
  · subst hxa; exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨x, hsub ⟨hx, hxa⟩, rfl⟩

private lemma simDecode_image_insert_of_sdiff {At : Type u} {S : Set (Formula At)}
    {α : Formula At → At} (hinj : Set.InjOn α S) {θ : Formula At} (hθ : θ ∈ S)
    {s t : Set At} (hsub : s \ {α θ} ⊆ t) :
    simDecode S α '' s ⊆ insert θ (simDecode S α '' t) := by
  rw [← simDecode_apply hinj hθ]
  exact image_subset_insert_of_sdiff hsub

private lemma unary_child_info {At : Type u} {B : Base At} {R : AtomicRule At}
    {children : List (AtomicTree At)} {P₁ : AtomicPremise At}
    (ht : (AtomicTree.rule R children).IsDeductionIn B) (hpre : R.premises = [P₁]) :
    ∃ ch₁ : AtomicTree At,
      children = [ch₁] ∧ ch₁.IsDeductionIn B ∧ ch₁.concl = P₁.atom ∧ ch₁.conclSign = P₁.sign ∧
      ch₁.proofAssumps \ P₁.proofDischarged ⊆ (AtomicTree.rule R children).proofAssumps ∧
      ch₁.refutAssumps \ P₁.refutDischarged ⊆ (AtomicTree.rule R children).refutAssumps := by
  rw [AtomicTree.isDeductionIn_rule, hpre] at ht
  rcases ht.2 with _ | ⟨⟨h1, hc1, hs1⟩, hrest⟩
  cases hrest
  refine ⟨_, rfl, h1, hc1, hs1, ?_, ?_⟩
  · intro x hx
    rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion]
    exact ⟨(P₁, _), Set.mem_iUnion.mpr ⟨by simp [hpre], hx⟩⟩
  · intro x hx
    rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
    exact ⟨(P₁, _), Set.mem_iUnion.mpr ⟨by simp [hpre], hx⟩⟩

private lemma binary_children_info {At : Type u} {B : Base At} {R : AtomicRule At}
    {children : List (AtomicTree At)} {P₁ P₂ : AtomicPremise At}
    (ht : (AtomicTree.rule R children).IsDeductionIn B) (hpre : R.premises = [P₁, P₂]) :
    ∃ ch₁ ch₂ : AtomicTree At,
      children = [ch₁, ch₂] ∧
      ch₁.IsDeductionIn B ∧ ch₁.concl = P₁.atom ∧ ch₁.conclSign = P₁.sign ∧
      ch₁.proofAssumps \ P₁.proofDischarged ⊆ (AtomicTree.rule R children).proofAssumps ∧
      ch₁.refutAssumps \ P₁.refutDischarged ⊆ (AtomicTree.rule R children).refutAssumps ∧
      ch₂.IsDeductionIn B ∧ ch₂.concl = P₂.atom ∧ ch₂.conclSign = P₂.sign ∧
      ch₂.proofAssumps \ P₂.proofDischarged ⊆ (AtomicTree.rule R children).proofAssumps ∧
      ch₂.refutAssumps \ P₂.refutDischarged ⊆ (AtomicTree.rule R children).refutAssumps := by
  rw [AtomicTree.isDeductionIn_rule, hpre] at ht
  rcases ht.2 with _ | ⟨⟨h1, hc1, hs1⟩, hrest⟩
  rcases hrest with _ | ⟨⟨h2, hc2, hs2⟩, hrest2⟩
  cases hrest2
  refine ⟨_, _, rfl, h1, hc1, hs1, ?_, ?_, h2, hc2, hs2, ?_, ?_⟩
  · intro x hx
    rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion]
    exact ⟨(P₁, _), Set.mem_iUnion.mpr ⟨by simp [hpre], hx⟩⟩
  · intro x hx
    rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
    exact ⟨(P₁, _), Set.mem_iUnion.mpr ⟨by simp [hpre], hx⟩⟩
  · intro x hx
    rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion]
    exact ⟨(P₂, _), Set.mem_iUnion.mpr ⟨by simp [hpre], hx⟩⟩
  · intro x hx
    rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
    exact ⟨(P₂, _), Set.mem_iUnion.mpr ⟨by simp [hpre], hx⟩⟩

private lemma trinary_children_info {At : Type u} {B : Base At} {R : AtomicRule At}
    {children : List (AtomicTree At)} {P₁ P₂ P₃ : AtomicPremise At}
    (ht : (AtomicTree.rule R children).IsDeductionIn B) (hpre : R.premises = [P₁, P₂, P₃]) :
    ∃ ch₁ ch₂ ch₃ : AtomicTree At,
      children = [ch₁, ch₂, ch₃] ∧
      ch₁.IsDeductionIn B ∧ ch₁.concl = P₁.atom ∧ ch₁.conclSign = P₁.sign ∧
      ch₁.proofAssumps \ P₁.proofDischarged ⊆ (AtomicTree.rule R children).proofAssumps ∧
      ch₁.refutAssumps \ P₁.refutDischarged ⊆ (AtomicTree.rule R children).refutAssumps ∧
      ch₂.IsDeductionIn B ∧ ch₂.concl = P₂.atom ∧ ch₂.conclSign = P₂.sign ∧
      ch₂.proofAssumps \ P₂.proofDischarged ⊆ (AtomicTree.rule R children).proofAssumps ∧
      ch₂.refutAssumps \ P₂.refutDischarged ⊆ (AtomicTree.rule R children).refutAssumps ∧
      ch₃.IsDeductionIn B ∧ ch₃.concl = P₃.atom ∧ ch₃.conclSign = P₃.sign ∧
      ch₃.proofAssumps \ P₃.proofDischarged ⊆ (AtomicTree.rule R children).proofAssumps ∧
      ch₃.refutAssumps \ P₃.refutDischarged ⊆ (AtomicTree.rule R children).refutAssumps := by
  rw [AtomicTree.isDeductionIn_rule, hpre] at ht
  rcases ht.2 with _ | ⟨⟨h1, hc1, hs1⟩, hrest⟩
  rcases hrest with _ | ⟨⟨h2, hc2, hs2⟩, hrest2⟩
  rcases hrest2 with _ | ⟨⟨h3, hc3, hs3⟩, hrest3⟩
  cases hrest3
  refine ⟨_, _, _, rfl, h1, hc1, hs1, ?_, ?_, h2, hc2, hs2, ?_, ?_, h3, hc3, hs3, ?_, ?_⟩
  · intro x hx
    rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion]
    exact ⟨(P₁, _), Set.mem_iUnion.mpr ⟨by simp [hpre], hx⟩⟩
  · intro x hx
    rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
    exact ⟨(P₁, _), Set.mem_iUnion.mpr ⟨by simp [hpre], hx⟩⟩
  · intro x hx
    rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion]
    exact ⟨(P₂, _), Set.mem_iUnion.mpr ⟨by simp [hpre], hx⟩⟩
  · intro x hx
    rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
    exact ⟨(P₂, _), Set.mem_iUnion.mpr ⟨by simp [hpre], hx⟩⟩
  · intro x hx
    rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion]
    exact ⟨(P₃, _), Set.mem_iUnion.mpr ⟨by simp [hpre], hx⟩⟩
  · intro x hx
    rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
    exact ⟨(P₃, _), Set.mem_iUnion.mpr ⟨by simp [hpre], hx⟩⟩

private lemma nd2IntStarDerives_of_simulationTree {At : Type u} [DecidableEq At]
    {S : Set (Formula At)}
    (hS : ∀ ⦃φ ψ : Formula At⦄, φ ∈ S → ψ ∈ φ.subformulas → ψ ∈ S)
    {α : Formula At → At} (hinj : Set.InjOn α S)
    {t : AtomicTree At} (ht : t.IsDeductionIn (simulationBase S α)) :
    ND2IntStarDerives t.conclSign
      (simDecode S α '' t.proofAssumps) (simDecode S α '' t.refutAssumps)
      (simDecode S α t.concl) := by
  induction t using AtomicTree.recOn' with
  | assumePos p =>
    simp only [AtomicTree.concl_assumePos, AtomicTree.conclSign_assumePos,
      AtomicTree.proofAssumps_assumePos, AtomicTree.refutAssumps_assumePos]
    exact .assumePos ⟨p, by simp, rfl⟩
  | assumeNeg p =>
    simp only [AtomicTree.concl_assumeNeg, AtomicTree.conclSign_assumeNeg,
      AtomicTree.proofAssumps_assumeNeg, AtomicTree.refutAssumps_assumeNeg]
    exact .assumeNeg ⟨p, by simp, rfl⟩
  | rule R children ih =>
    have hR : IsSimulationRule S α R := (AtomicTree.isDeductionIn_rule _ _ _).mp ht |>.1
    cases hR with
    | impIntroPos hmem =>
      have hφ := hS hmem (Formula.imp_left_mem_subformulas _ _)
      have hψ := hS hmem (Formula.imp_right_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hψ] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hmem]
      refine .impIntroPos (d1.mono ?_ (Set.image_mono (by simpa using hr1)))
      exact simDecode_image_insert_of_sdiff hinj hφ hp1
    | impElimPos hmem =>
      have hφ := hS hmem (Formula.imp_left_mem_subformulas _ _)
      have hψ := hS hmem (Formula.imp_right_mem_subformulas _ _)
      obtain ⟨ch₁, ch₂, hcs, h1, hc1, hs1, hp1, hr1, h2, hc2, hs2, hp2, hr2⟩ :=
        binary_children_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      have d2 := ih ch₂ (hcs ▸ List.mem_cons_of_mem _ List.mem_cons_self) h2
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [hc2, hs2, simDecode_apply hinj hφ] at d2
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hψ]
      exact .impElimPos
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
        (d2.mono (Set.image_mono (by simpa using hp2)) (Set.image_mono (by simpa using hr2)))
    | orIntroPosL hmem =>
      have hφ := hS hmem (Formula.or_left_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hφ] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hmem]
      exact .orIntroPosL
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | orIntroPosR hmem =>
      have hψ := hS hmem (Formula.or_right_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hψ] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hmem]
      exact .orIntroPosR
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | orElimPos hmem s q =>
      have hφ := hS hmem (Formula.or_left_mem_subformulas _ _)
      have hψ := hS hmem (Formula.or_right_mem_subformulas _ _)
      obtain ⟨ch₁, ch₂, ch₃, hcs, h1, hc1, hs1, hp1, hr1, h2, hc2, hs2, hp2, hr2,
        h3, hc3, hs3, hp3, hr3⟩ := trinary_children_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      have d2 := ih ch₂ (hcs ▸ List.mem_cons_of_mem _ List.mem_cons_self) h2
      have d3 :=
        ih ch₃ (hcs ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h3
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [hc2, hs2] at d2
      rw [hc3, hs3] at d3
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule]
      refine .orElimPos
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
        (d2.mono ?_ (Set.image_mono (by simpa using hr2)))
        (d3.mono ?_ (Set.image_mono (by simpa using hr3)))
      · exact simDecode_image_insert_of_sdiff hinj hφ hp2
      · exact simDecode_image_insert_of_sdiff hinj hψ hp3
    | andIntroPos hmem =>
      have hφ := hS hmem (Formula.and_left_mem_subformulas _ _)
      have hψ := hS hmem (Formula.and_right_mem_subformulas _ _)
      obtain ⟨ch₁, ch₂, hcs, h1, hc1, hs1, hp1, hr1, h2, hc2, hs2, hp2, hr2⟩ :=
        binary_children_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      have d2 := ih ch₂ (hcs ▸ List.mem_cons_of_mem _ List.mem_cons_self) h2
      rw [hc1, hs1, simDecode_apply hinj hφ] at d1
      rw [hc2, hs2, simDecode_apply hinj hψ] at d2
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hmem]
      exact .andIntroPos
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
        (d2.mono (Set.image_mono (by simpa using hp2)) (Set.image_mono (by simpa using hr2)))
    | andElimPosL hmem =>
      have hφ := hS hmem (Formula.and_left_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hφ]
      exact .andElimPosL
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | andElimPosR hmem =>
      have hψ := hS hmem (Formula.and_right_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hψ]
      exact .andElimPosR
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | coimpIntroPos hmem =>
      have hφ := hS hmem (Formula.coimp_left_mem_subformulas _ _)
      have hψ := hS hmem (Formula.coimp_right_mem_subformulas _ _)
      obtain ⟨ch₁, ch₂, hcs, h1, hc1, hs1, hp1, hr1, h2, hc2, hs2, hp2, hr2⟩ :=
        binary_children_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      have d2 := ih ch₂ (hcs ▸ List.mem_cons_of_mem _ List.mem_cons_self) h2
      rw [hc1, hs1, simDecode_apply hinj hφ] at d1
      rw [hc2, hs2, simDecode_apply hinj hψ] at d2
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hmem]
      exact .coimpIntroPos
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
        (d2.mono (Set.image_mono (by simpa using hp2)) (Set.image_mono (by simpa using hr2)))
    | coimpElimPosL hmem =>
      have hφ := hS hmem (Formula.coimp_left_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hφ]
      exact .coimpElimPosL
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | coimpElimPosR hmem =>
      have hψ := hS hmem (Formula.coimp_right_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hψ]
      exact .coimpElimPosR
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | topIntroPos hmem =>
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hmem]
      exact .topIntroPos
    | botIntroNeg hmem =>
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hmem]
      exact .botIntroNeg
    | botElimPos hmem s q =>
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule]
      exact .botElimPos
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | topElimNeg hmem s q =>
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule]
      exact .topElimNeg
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | coimpIntroNeg hmem =>
      have hφ := hS hmem (Formula.coimp_left_mem_subformulas _ _)
      have hψ := hS hmem (Formula.coimp_right_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hφ] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hmem]
      refine .coimpIntroNeg (d1.mono (Set.image_mono (by simpa using hp1)) ?_)
      exact simDecode_image_insert_of_sdiff hinj hψ hr1
    | coimpElimNeg hmem =>
      have hφ := hS hmem (Formula.coimp_left_mem_subformulas _ _)
      have hψ := hS hmem (Formula.coimp_right_mem_subformulas _ _)
      obtain ⟨ch₁, ch₂, hcs, h1, hc1, hs1, hp1, hr1, h2, hc2, hs2, hp2, hr2⟩ :=
        binary_children_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      have d2 := ih ch₂ (hcs ▸ List.mem_cons_of_mem _ List.mem_cons_self) h2
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [hc2, hs2, simDecode_apply hinj hψ] at d2
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hφ]
      exact .coimpElimNeg
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
        (d2.mono (Set.image_mono (by simpa using hp2)) (Set.image_mono (by simpa using hr2)))
    | andIntroNegL hmem =>
      have hφ := hS hmem (Formula.and_left_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hφ] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hmem]
      exact .andIntroNegL
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | andIntroNegR hmem =>
      have hψ := hS hmem (Formula.and_right_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hψ] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hmem]
      exact .andIntroNegR
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | andElimNeg hmem s q =>
      have hφ := hS hmem (Formula.and_left_mem_subformulas _ _)
      have hψ := hS hmem (Formula.and_right_mem_subformulas _ _)
      obtain ⟨ch₁, ch₂, ch₃, hcs, h1, hc1, hs1, hp1, hr1, h2, hc2, hs2, hp2, hr2,
        h3, hc3, hs3, hp3, hr3⟩ := trinary_children_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      have d2 := ih ch₂ (hcs ▸ List.mem_cons_of_mem _ List.mem_cons_self) h2
      have d3 :=
        ih ch₃ (hcs ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h3
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [hc2, hs2] at d2
      rw [hc3, hs3] at d3
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule]
      refine .andElimNeg
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
        (d2.mono (Set.image_mono (by simpa using hp2)) ?_)
        (d3.mono (Set.image_mono (by simpa using hp3)) ?_)
      · exact simDecode_image_insert_of_sdiff hinj hφ hr2
      · exact simDecode_image_insert_of_sdiff hinj hψ hr3
    | orIntroNeg hmem =>
      have hφ := hS hmem (Formula.or_left_mem_subformulas _ _)
      have hψ := hS hmem (Formula.or_right_mem_subformulas _ _)
      obtain ⟨ch₁, ch₂, hcs, h1, hc1, hs1, hp1, hr1, h2, hc2, hs2, hp2, hr2⟩ :=
        binary_children_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      have d2 := ih ch₂ (hcs ▸ List.mem_cons_of_mem _ List.mem_cons_self) h2
      rw [hc1, hs1, simDecode_apply hinj hφ] at d1
      rw [hc2, hs2, simDecode_apply hinj hψ] at d2
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hmem]
      exact .orIntroNeg
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
        (d2.mono (Set.image_mono (by simpa using hp2)) (Set.image_mono (by simpa using hr2)))
    | orElimNegL hmem =>
      have hφ := hS hmem (Formula.or_left_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hφ]
      exact .orElimNegL
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | orElimNegR hmem =>
      have hψ := hS hmem (Formula.or_right_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hψ]
      exact .orElimNegR
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | impIntroNeg hmem =>
      have hφ := hS hmem (Formula.imp_left_mem_subformulas _ _)
      have hψ := hS hmem (Formula.imp_right_mem_subformulas _ _)
      obtain ⟨ch₁, ch₂, hcs, h1, hc1, hs1, hp1, hr1, h2, hc2, hs2, hp2, hr2⟩ :=
        binary_children_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      have d2 := ih ch₂ (hcs ▸ List.mem_cons_of_mem _ List.mem_cons_self) h2
      rw [hc1, hs1, simDecode_apply hinj hφ] at d1
      rw [hc2, hs2, simDecode_apply hinj hψ] at d2
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hmem]
      exact .impIntroNeg
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
        (d2.mono (Set.image_mono (by simpa using hp2)) (Set.image_mono (by simpa using hr2)))
    | impElimNegL hmem =>
      have hφ := hS hmem (Formula.imp_left_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hφ]
      exact .impElimNegL
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))
    | impElimNegR hmem =>
      have hψ := hS hmem (Formula.imp_right_mem_subformulas _ _)
      obtain ⟨ch₁, hcs, h1, hc1, hs1, hp1, hr1⟩ := unary_child_info ht rfl
      have d1 := ih ch₁ (hcs ▸ List.mem_cons_self) h1
      rw [hc1, hs1, simDecode_apply hinj hmem] at d1
      rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, simDecode_apply hinj hψ]
      exact .impElimNegR
        (d1.mono (Set.image_mono (by simpa using hp1)) (Set.image_mono (by simpa using hr1)))

/-- Completeness of bilateral base-extension semantics for $\mathsf{N2Int}^*$ relative to a
given atomic mapping on the subformula closure of `Γ ∪ Δ ∪ {χ}`. -/
theorem besCompleteness_of_atomicMapping {At : Type u} [DecidableEq At] {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At} {α : Formula At → At}
    (hα : IsAtomicMapping (Formula.subformulaClosure (Γ ∪ Δ ∪ {χ})) α)
    (hent : besEntails s Γ Δ χ) : ND2IntStarDerives s Γ Δ χ := by
  let S : Set (Formula At) := Formula.subformulaClosure (Γ ∪ Δ ∪ {χ})
  let U : Base At := simulationBase S α
  have hS : ∀ ⦃φ ψ : Formula At⦄, φ ∈ S → ψ ∈ φ.subformulas → ψ ∈ S :=
    fun _ _ hφ hψ ↦ Formula.subformulaClosure_closed hφ hψ
  have hΓsub : Γ ⊆ S :=
    fun _ hmem ↦ Formula.subset_subformulaClosure _ (Or.inl (Or.inl hmem))
  have hΔsub : Δ ⊆ S :=
    fun _ hmem ↦ Formula.subset_subformulaClosure _ (Or.inl (Or.inr hmem))
  have hχmem : χ ∈ S := Formula.subset_subformulaClosure _ (Or.inr rfl)
  have hUat :
      baseEntails U s (Formula.atom '' (α '' Γ)) (Formula.atom '' (α '' Δ)) (.atom (α χ)) := by
    rw [baseEntails_iff]
    intro C hUC hCΓ hCΔ
    have hCφ : ∀ φ ∈ Γ, baseSupports C .pos φ := by
      intro φ hφ
      have hat : AtomicDerives C .pos ∅ ∅ (α φ) :=
        (baseSupports_pos_atom C (α φ)).mp (hCΓ _ ⟨α φ, ⟨φ, hφ, rfl⟩, rfl⟩)
      exact (simulationBase_supports_iff hS hα hUC (hΓsub hφ)).mpr hat
    have hCψ : ∀ ψ ∈ Δ, baseSupports C .neg ψ := by
      intro ψ hψ
      have hat : AtomicDerives C .neg ∅ ∅ (α ψ) :=
        (baseSupports_neg_atom C (α ψ)).mp (hCΔ _ ⟨α ψ, ⟨ψ, hψ, rfl⟩, rfl⟩)
      exact (simulationBase_supports_iff hS hα hUC (hΔsub hψ)).mpr hat
    have hCχ : baseSupports C s χ := baseEntails_iff.mp (besEntails_iff.mp hent U) C hUC hCφ hCψ
    exact (baseSupports_atom_iff C s (α χ)).mpr
      ((simulationBase_supports_iff hS hα hUC hχmem).mp hCχ)
  have hder := baseEntails_atom_iff_atomicDerives.mp hUat
  rw [atomicDerives_iff] at hder
  obtain ⟨t, ht, hconcl, hsign, hp, hr⟩ := hder
  have hd := nd2IntStarDerives_of_simulationTree hS hα.injOn ht
  rw [hconcl, hsign, simDecode_apply hα.injOn hχmem] at hd
  refine hd.mono ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := hp hq
    rwa [simDecode_apply hα.injOn (hΓsub hφ)]
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨ψ, hψ, rfl⟩ := hr hq
    rwa [simDecode_apply hα.injOn (hΔsub hψ)]

/-- Completeness of bilateral base-extension semantics for $\mathsf{N2Int}^*$ whenever
`Γ ∪ Δ ∪ {χ}` is countable and infinitely many atoms remain outside its atom closure. -/
theorem besCompleteness_of_countable {At : Type u} [DecidableEq At] {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At}
    (hCount : (Γ ∪ Δ ∪ {χ}).Countable)
    (hInf : (Set.univ \ Formula.atomsClosure (Γ ∪ Δ ∪ {χ})).Infinite)
    (hent : besEntails s Γ Δ χ) : ND2IntStarDerives s Γ Δ χ := by
  have hScount : (Formula.subformulaClosure (Γ ∪ Δ ∪ {χ})).Countable :=
    Formula.subformulaClosure_countable hCount
  have hSinf :
      (Set.univ \ Formula.atomsClosure (Formula.subformulaClosure (Γ ∪ Δ ∪ {χ}))).Infinite := by
    rwa [atomsClosure_subformulaClosure]
  obtain ⟨α, hα⟩ := exists_atomicMapping hScount hSinf
  exact besCompleteness_of_atomicMapping hα hent

/-- Completeness of bilateral base-extension semantics for $\mathsf{N2Int}^*$ for finite
contexts over any infinite atom type. -/
theorem besCompleteness {At : Type u} [Infinite At] {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At}
    (hΓ : Γ.Finite) (hΔ : Δ.Finite) (hent : besEntails s Γ Δ χ) :
    ND2IntStarDerives s Γ Δ χ := by
  classical
  have hFin : (Γ ∪ Δ ∪ {χ}).Finite := (hΓ.union hΔ).union (Set.finite_singleton χ)
  exact besCompleteness_of_countable hFin.countable
    (Set.infinite_univ.sdiff (Formula.atomsClosure_finite hFin)) hent

/-- Completeness of bilateral base-extension semantics for $\mathsf{N2Int}$ for finite contexts
over any infinite atom type. -/
theorem nd2IntDerives_besCompleteness {At : Type u} [Infinite At] {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At}
    (hΓ : Γ.Finite) (hΔ : Δ.Finite) (hent : besEntails s Γ Δ χ) :
    ND2IntDerives s Γ Δ χ :=
  (besCompleteness hΓ hΔ hent).toBase

/-- Completeness of bilateral base-extension validity for $\mathsf{N2Int}^*$ over any infinite
atom type. -/
theorem besValid_completeness {At : Type u} [Infinite At] {s : Sign} {φ : Formula At}
    (hvalid : besValid s φ) : ND2IntStarDerives s ∅ ∅ φ :=
  besCompleteness Set.finite_empty Set.finite_empty (besValid_iff.mp hvalid)

/-- Completeness of bilateral base-extension validity for $\mathsf{N2Int}$ over any infinite
atom type. -/
theorem nd2IntDerives_besValid_completeness {At : Type u} [Infinite At] {s : Sign}
    {φ : Formula At} (hvalid : besValid s φ) : ND2IntDerives s ∅ ∅ φ :=
  (besValid_completeness hvalid).toBase

/-- Soundness and completeness of $\mathsf{N2Int}^*$ with respect to bilateral base-extension
entailment for finite contexts over an infinite atom type. -/
theorem besEntails_iff_nd2IntStarDerives {At : Type u} [Infinite At] {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At} (hΓ : Γ.Finite) (hΔ : Δ.Finite) :
    besEntails s Γ Δ χ ↔ ND2IntStarDerives s Γ Δ χ :=
  ⟨besCompleteness hΓ hΔ, besSoundness⟩

/-- Soundness and completeness of $\mathsf{N2Int}$ with respect to bilateral base-extension
entailment for finite contexts over an infinite atom type. -/
theorem besEntails_iff_nd2IntDerives {At : Type u} [Infinite At] {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At} (hΓ : Γ.Finite) (hΔ : Δ.Finite) :
    besEntails s Γ Δ χ ↔ ND2IntDerives s Γ Δ χ :=
  ⟨nd2IntDerives_besCompleteness hΓ hΔ, nd2IntDerives_besSoundness⟩

/-- Soundness and completeness of $\mathsf{N2Int}^*$ with respect to bilateral base-extension
validity over an infinite atom type. -/
theorem besValid_iff_nd2IntStarDerives {At : Type u} [Infinite At] {s : Sign} {φ : Formula At} :
    besValid s φ ↔ ND2IntStarDerives s ∅ ∅ φ :=
  ⟨besValid_completeness, fun h ↦ besValid_iff.mpr (besSoundness h)⟩

/-- Soundness and completeness of $\mathsf{N2Int}$ with respect to bilateral base-extension
validity over an infinite atom type. -/
theorem besValid_iff_nd2IntDerives {At : Type u} [Infinite At] {s : Sign} {φ : Formula At} :
    besValid s φ ↔ ND2IntDerives s ∅ ∅ φ :=
  ⟨nd2IntDerives_besValid_completeness, fun h ↦ besValid_iff.mpr (nd2IntDerives_besSoundness h)⟩

end Completeness

/-! ### Infinite-Context Counterexample to Unrestricted Completeness -/

section InfiniteContextCounterexample

/-- Over `ℕ`, taking `Γ = Δ = Set.range Formula.atom` and `χ = .bot` gives a counterexample to
unrestricted completeness: `Γ; Δ ⊩^+ ⊥` holds semantically by the falsum support clause, whereas
`Γ; Δ ⊢^+ ⊥` fails in $\mathsf{N2Int}^*$ (by soundness with respect to a single-world Kripke model
where every atom is both forced and refuted). -/
theorem completeness_infinite_counterexample :
    besEntails .pos (Set.range Formula.atom) (Set.range Formula.atom) (.bot : Formula ℕ) ∧
      ¬ ND2IntStarDerives .pos
        (Set.range Formula.atom) (Set.range Formula.atom) (.bot : Formula ℕ) := by
  constructor
  · rw [besEntails_iff]
    intro B
    rw [baseEntails_iff]
    intro C _ hΓ hΔ
    rw [baseSupports_pos_bot]
    intro p
    exact ⟨hΓ _ ⟨p, rfl⟩, hΔ _ ⟨p, rfl⟩⟩
  · intro hder
    let Vpos : ℕ → UpperSet Unit := fun _ ↦ ⟨Set.univ, fun _ _ _ h ↦ h⟩
    let Vneg : ℕ → UpperSet Unit := fun _ ↦ ⟨Set.univ, fun _ _ _ h ↦ h⟩
    have hbot : kripkeForces Vpos Vneg .pos () (.bot : Formula ℕ) :=
      kripkeForces_of_nd2IntStarDerives Vpos Vneg hder
        (fun _ ⟨p, hp⟩ ↦ by
          subst hp; exact (kripkeForces_pos_atom Vpos Vneg () p).mpr (Set.mem_univ _))
        (fun _ ⟨p, hp⟩ ↦ by
          subst hp; exact (kripkeForces_neg_atom Vpos Vneg () p).mpr (Set.mem_univ _))
    exact (kripkeForces_pos_bot Vpos Vneg ()).mp hbot

/-- No atomic mapping exists on the subformula closure of
`Set.range Formula.atom ∪ Set.range Formula.atom ∪ {Formula.bot}` over `ℕ`, pinpointing why the
atomic-mapping construction fails without a finiteness or fresh-atom assumption on contexts. -/
theorem no_atomicMapping_all_atoms :
    ¬ ∃ α : Formula ℕ → ℕ,
      IsAtomicMapping
        (Formula.subformulaClosure
          ((Set.range Formula.atom ∪ Set.range Formula.atom ∪ {Formula.bot} : Set (Formula ℕ))))
        α := by
  rintro ⟨α, hα⟩
  let S : Set (Formula ℕ) :=
    Formula.subformulaClosure
      ((Set.range Formula.atom ∪ Set.range Formula.atom ∪ {Formula.bot} : Set (Formula ℕ)))
  have hbot : (Formula.bot : Formula ℕ) ∈ S :=
    Formula.subset_subformulaClosure _ (Or.inr rfl)
  have hat : Formula.atom (α .bot) ∈ S :=
    Formula.subset_subformulaClosure _ (Or.inl (Or.inl ⟨α .bot, rfl⟩))
  have heq : α (.atom (α .bot)) = α .bot := hα.atom_eq (α .bot) hat
  have hcontra : Formula.atom (α .bot) = Formula.bot := hα.injOn hat hbot heq
  cases hcontra

end InfiniteContextCounterexample

end Papers.arxiv_2505_01593
