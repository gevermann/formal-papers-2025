module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Mata, "Infinite convex geometries with
   lower semi-modularity and join semi-distributivity", arXiv:2508.15511,
   https://arxiv.org/abs/2508.15511. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Algebra.Lattice
public import PaperLib.ModelTheory.Saturation.ElementaryChain
public import PaperLib.ModelTheory.Saturation.Frayne
public import Mathlib.ModelTheory.DirectLimit
public import Mathlib.ModelTheory.ElementarySubstructures

import PaperLib.ModelTheory.Semantics.Diagram.LosTarski
import TauCeti.ModelTheory.Complexity

/-!
# Universal and $\forall\exists$ Formulas, Elementary Chains, and the Chang–Łoś–Suszko Theorem

This module formalizes under standard Lean axioms the model-theoretic preliminaries and
preservation theorems from Section 3 and Section 6 of Adam Mata, *"Infinite convex geometries with
lower semi-modularity and join semi-distributivity"* (`arXiv:2508.15511`), inside
`namespace Papers.arxiv_2508_15511`: universal and $\forall\exists$ ($\Pi_2$) formulas and
theories, elementary substructures and mappings, Frayne's joint elementary embeddability criterion
for elementary equivalence (with a finite-lattice counterexample to the plain-embedding converse),
unions and direct limits of chains, Tarski's elementary chain theorem, the Chang–Łoś–Suszko
theorem across arbitrary universes, and the Tarski–Vaught test.

## Main declarations

- `iterAll`, `iterAll_def`, `iterEx`, `iterEx_def`, `IsForallExists`, `isForallExists_all_iff`,
  `isForallExists_of_isQF`, `isForallExists_of_isUniversal`, `IsForallExists.isPrenex`,
  `isForallExists_iff`, `isForallExists_formula_iff`, `IsForallExists.castLE`,
  `IsForallExists.liftAt`, `IsForallExists.relabel`, `IsForallExists.alls`,
  `IsForallExists.onBoundedFormula`, `IsForallExists.exists_inf`,
  `exists_isForallExists_iff_finset`, `IsForallExistsTheory`, `isForallExistsTheory_def`,
  `isForallExistsTheory_iff`, `forallExistsConsequences`, `forallExistsConsequences_def`,
  `mem_forallExistsConsequences`, `isForallExistsTheory_forallExistsConsequences`,
  `isForallExistsTheory_of_isUniversal`, `model_forallExistsConsequences_of_model`.
- `elementaryMapping_injective`, `elementaryEmbeddingOfMapping`, `embeddingOfElementaryMapping`,
  `embedding_isElementary_iff_isElementary_range`, `elementarilyEquivalent_iff_completeTheory`,
  `elementarilyEquivalent_of_joint_elementaryEmbedding`,
  `elementarilyEquivalent_iff_exists_joint_elementaryEmbedding`,
  `elementarilyEquivalent_iff_exists_nonempty_joint_elementaryEmbedding`,
  `exists_joint_embedding_not_elementarilyEquivalent_lattice`,
  `not_forall_elementarilyEquivalent_of_joint_embedding_lattice`.
- `coe_iSup_chain`, `relMap_chainInclusion_iff`, `funMap_chainInclusion`,
  `constants_chainInclusion`, `relMap_directLimit_of_iff`, `funMap_directLimit_of`,
  `constants_directLimit_of`, `chainDirectLimitEquiv`, `chainDirectLimitEquiv_of`,
  `elementaryEmbedding_directLimit_of_lt`, `isElementary_range_directLimit_of_lt`,
  `elementaryEmbedding_iSup_of_lt`, `isElementary_range_inclusion_iSup_of_lt`.
- `IsForallExists.realize_directLimit`, `IsForallExists.realize_iSup_chain`,
  `IsForallExistsTheory.model_directLimit`, `IsForallExistsTheory.model_iSup_chain`,
  `model_directLimit_of_isUniversal`, `model_iSup_chain_of_isUniversal`, `IsPreservedByChainUnions`,
  `isPreservedByChainUnions_def`, `isPreservedByChainUnions_iff`,
  `exists_isExistentiallyClosed_embedding_of_model_forallExistsConsequences`,
  `exists_elementary_sandwich`, `model_of_model_forallExistsConsequences_of_nat_chain`,
  `isPreservedByChainUnions_iff_substructure_chain`, `isPreservedByChainUnions_iff_nat_chain`,
  `isPreservedByChainUnions_iff_forallExistsConsequences`, `chang_los_suszko_iff`,
  `models_forallExistsConsequences_any_universe`, `chang_los_suszko_any_universe_iff`,
  `chang_los_suszko_tfae`, `tarskiVaughtTest`, `elementaryEmbeddingOfTarskiVaught`,
  `isElementary_iff_tarskiVaught`, `not_isElementary_of_exists_realize_not`.

## Source correspondence

In `Infinite-convex-geometries-with-lower-semi-modularity-and-join-semi-distributivity.tex`
(`arXiv:2508.15511`):

- Section 3, Def. 3.1 & observation (lines 120–136): `IsForallExists`, `iterAll`, `iterEx`,
  `isForallExists_iff`, `isForallExists_formula_iff`, `isForallExists_of_isQF`,
  `isForallExists_of_isUniversal`, `IsForallExistsTheory`, `forallExistsConsequences`.
- Section 3.1, Defs. 3.2–3.3 & observations (lines 139–170): `elementaryMapping_injective`,
  `embeddingOfElementaryMapping`, `elementaryEmbeddingOfMapping`,
  `embedding_isElementary_iff_isElementary_range`, `elementarilyEquivalent_iff_completeTheory`.
- Section 3.1, Thm. 3.4 (`\label{equivthm}`, lines 172–176):
  `elementarilyEquivalent_iff_exists_joint_elementaryEmbedding`,
  `elementarilyEquivalent_iff_exists_nonempty_joint_elementaryEmbedding`,
  `exists_joint_embedding_not_elementarilyEquivalent_lattice`.
- Section 3.1, chains (lines 178–196) & Sec. 5 remark (lines 344–346):
  `coe_iSup_chain`, `relMap_chainInclusion_iff`, `funMap_chainInclusion`,
  `constants_chainInclusion`, `relMap_directLimit_of_iff`, `funMap_directLimit_of`,
  `constants_directLimit_of`, `chainDirectLimitEquiv`, `IsPreservedByChainUnions`,
  `elementaryEmbedding_directLimit_of_lt`, `elementaryEmbedding_iSup_of_lt`.
- Section 3.1, Thm. 3.7 (`\label{union-ae-thm}`, lines 198–202):
  `IsForallExists.realize_directLimit`, `IsForallExistsTheory.model_directLimit`,
  `chang_los_suszko_iff`, `chang_los_suszko_any_universe_iff`, `chang_los_suszko_tfae`.
- Section 6, Thm. 6.1 (`\label{tarski-vaught-test}`, lines 354–365): `tarskiVaughtTest`,
  `elementaryEmbeddingOfTarskiVaught`, `isElementary_iff_tarskiVaught`,
  `not_isElementary_of_exists_realize_not`.

## Formalization Notes

- **Section 3.1, Theorem 3.4 (`\label{equivthm}`, `arXiv:2508.15511`, lines 172–176)**:
  Citing Cori–Lascar, *Mathematical Logic, Part II*, Theorem 8.22, the compiled text states that
  $\mathcal{M}_1 \equiv \mathcal{M}_2$ if and only if there is a third $L$-structure into which
  both $\mathcal{M}_1$ and $\mathcal{M}_2$ can be *"embedded"*, omitting the modifier
  *"elementarily"*. Under plain first-order embeddings (`↪[L]`), the backward implication fails
  even for finite chain lattices (finite convex geometries of convex dimension $1$): `Fin 2` and
  `Fin 3` both lattice-embed into `Fin 3`, yet `¬ (Fin 2 ≅[Language.lattice] Fin 3)`
  (`exists_joint_embedding_not_elementarilyEquivalent_lattice`,
  `not_forall_elementarilyEquivalent_of_joint_embedding_lattice`). Replacing plain embeddings by
  elementary embeddings (`↪ₑ[L]`) as in Cori–Lascar Theorem 8.22 yields the sharp equivalence
  (`elementarilyEquivalent_iff_exists_joint_elementaryEmbedding`).
-/

@[expose] public section
universe u v w w' w₁ w₂ w₃

namespace Papers.arxiv_2508_15511
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-! ### 1. Universal and `∀∃` (`Π₂`) formulas and theories -/

section ForallExistsFormulas
variable {L L' : Language} {α β : Type*}

/-- Applies a block of `k` universal quantifiers to a bounded formula of bound arity `n + k`. -/
def iterAll : ∀ {n : ℕ} (k : ℕ), L.BoundedFormula α (n + k) → L.BoundedFormula α n
  | _, 0, φ => φ | _, k + 1, φ => iterAll k φ.all
/-- Explicit pattern-matching definition of `iterAll`. -/
theorem iterAll_def {n k : ℕ} (φ : L.BoundedFormula α (n + k)) :
    iterAll k φ = match k with | 0 => φ | k + 1 => iterAll k φ.all := by cases k <;> rfl
/-- Applying `0` universal quantifiers via `iterAll` is the identity. -/
@[simp, grind =] theorem iterAll_zero {n : ℕ} (φ : L.BoundedFormula α n) : iterAll 0 φ = φ := rfl
/-- Applying `k + 1` universal quantifiers via `iterAll` peels one inner `.all`. -/
@[simp, grind =] theorem iterAll_succ {n k : ℕ} (φ : L.BoundedFormula α (n + (k + 1))) :
    iterAll (k + 1) φ = iterAll k φ.all := rfl
/-- Applies a block of `m` existential quantifiers to a bounded formula of bound arity `n + m`. -/
def iterEx : ∀ {n : ℕ} (m : ℕ), L.BoundedFormula α (n + m) → L.BoundedFormula α n
  | _, 0, φ => φ | _, m + 1, φ => iterEx m φ.ex
/-- Explicit pattern-matching definition of `iterEx`. -/
theorem iterEx_def {n m : ℕ} (φ : L.BoundedFormula α (n + m)) :
    iterEx m φ = match m with | 0 => φ | m + 1 => iterEx m φ.ex := by cases m <;> rfl
/-- Applying `0` existential quantifiers via `iterEx` is the identity. -/
@[simp, grind =] theorem iterEx_zero {n : ℕ} (φ : L.BoundedFormula α n) : iterEx 0 φ = φ := rfl
/-- Applying `m + 1` existential quantifiers via `iterEx` peels one inner `.ex`. -/
@[simp, grind =] theorem iterEx_succ {n m : ℕ} (φ : L.BoundedFormula α (n + (m + 1))) :
    iterEx (m + 1) φ = iterEx m φ.ex := rfl
/-- A bounded first-order formula is a $\forall\exists$ ($\Pi_2$) formula if it is obtained by
applying zero or more universal quantifiers to an existential formula. -/
inductive IsForallExists {L : Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Every existential bounded formula is a $\forall\exists$ formula. -/
  | of_isExistential {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsExistential) : IsForallExists φ
  /-- Universally quantifying the last bound variable preserves $\forall\exists$ formulas. -/
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (h : IsForallExists φ) : IsForallExists φ.all
private lemma not_isExistential_all {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    ¬ φ.all.IsExistential := fun h ↦ by cases h with | of_isQF hqf => exact φ.not_all_isQF hqf
/-- `φ.all` is $\forall\exists$ if and only if `φ` is $\forall\exists$. -/
@[simp, grind =] theorem isForallExists_all_iff {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    IsForallExists φ.all ↔ IsForallExists φ :=
  ⟨fun h ↦ by
    cases h with
    | of_isExistential he => exact (not_isExistential_all φ he).elim
    | all hφ => exact hφ, .all⟩
/-- Every quantifier-free bounded formula is a $\forall\exists$ formula. -/
theorem isForallExists_of_isQF {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    IsForallExists φ := .of_isExistential h.isExistential
/-- Every universal bounded formula is an instance of a $\forall\exists$ formula. -/
theorem isForallExists_of_isUniversal {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsUniversal) :
    IsForallExists φ := by
  induction h with | of_isQF hqf => exact isForallExists_of_isQF hqf | all _ ih => exact ih.all
/-- Every $\forall\exists$ bounded formula is in prenex normal form (`BoundedFormula.IsPrenex`). -/
theorem IsForallExists.isPrenex {n : ℕ} {φ : L.BoundedFormula α n} (h : IsForallExists φ) :
    φ.IsPrenex := by
  induction h with
  | of_isExistential he =>
    induction he with | of_isQF hqf => exact hqf.isPrenex | ex _ ih => exact ih.ex
  | all _ ih => exact ih.all
private lemma isExistential_iterEx {n m : ℕ} {ψ : L.BoundedFormula α (n + m)}
    (hψ : ψ.IsExistential) : (iterEx m ψ).IsExistential := by
  induction m with | zero => exact hψ | succ _ ih => exact ih hψ.ex
private lemma isForallExists_iterAll {n k : ℕ} {θ : L.BoundedFormula α (n + k)}
    (hθ : IsForallExists θ) : IsForallExists (iterAll k θ) := by
  induction k with | zero => exact hθ | succ _ ih => exact ih hθ.all
private lemma iterEx_ex_eq {n m : ℕ} (ψ : L.BoundedFormula α (n + 1 + m)) :
    (iterEx m ψ).ex = iterEx (m + 1) (ψ.castLE (by omega)) := by
  induction m with
  | zero => change ψ.ex = (ψ.castLE _).ex; rw [BoundedFormula.castLE_rfl]
  | succ _ ih => rw [iterEx_succ, ih ψ.ex, iterEx_succ]; congr 1
private lemma iterEx_castLE_eq {n n' m : ℕ} (h : n ≤ n') (ψ : L.BoundedFormula α (n + m)) :
    (iterEx m ψ).castLE h = iterEx m (ψ.castLE (by omega)) := by
  induction m with | zero => rfl | succ _ ih => rw [iterEx_succ, ih ψ.ex, iterEx_succ]; congr 1
private lemma iterAll_all_eq {n k : ℕ} (θ : L.BoundedFormula α (n + 1 + k)) :
    (iterAll k θ).all = iterAll (k + 1) (θ.castLE (by omega)) := by
  induction k with
  | zero => change θ.all = (θ.castLE _).all; rw [BoundedFormula.castLE_rfl]
  | succ _ ih => rw [iterAll_succ, ih θ.all, iterAll_succ]; congr 1
private lemma exists_iterEx_of_isExistential {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsExistential) :
    ∃ (m : ℕ) (ψ : L.BoundedFormula α (n + m)), ψ.IsQF ∧ φ = iterEx m ψ := by
  induction h with
  | of_isQF hqf => exact ⟨0, _, hqf, rfl⟩
  | ex _ ih =>
    obtain ⟨m, ψ, hψ, rfl⟩ := ih; exact ⟨m + 1, ψ.castLE (by omega), hψ.castLE, iterEx_ex_eq ψ⟩
/-- Explicit prenex block characterization of $\forall\exists$ bounded formulas via `iterAll` and
`iterEx` (where either block length `k` or `m` may be `0`). -/
theorem isForallExists_iff {n : ℕ} {φ : L.BoundedFormula α n} :
    IsForallExists φ ↔ ∃ (k m : ℕ) (ψ : L.BoundedFormula α (n + k + m)),
      ψ.IsQF ∧ φ = iterAll k (iterEx m ψ) := by
  refine ⟨fun h ↦ ?_, fun ⟨k, m, ψ, hψ, hEq⟩ ↦ ?_⟩
  · induction h with
    | of_isExistential he =>
      obtain ⟨m, ψ, hψ, rfl⟩ := exists_iterEx_of_isExistential he; exact ⟨0, m, ψ, hψ, rfl⟩
    | all _ ih =>
      obtain ⟨k, m, ψ, hψ, rfl⟩ := ih
      refine ⟨k + 1, m, ψ.castLE (by omega), hψ.castLE, ?_⟩
      rw [iterAll_all_eq, iterEx_castLE_eq]
  · rw [hEq]
    exact isForallExists_iterAll (.of_isExistential (isExistential_iterEx hψ.isExistential))
private lemma exists_alls_of_isForallExists {n : ℕ} {φ : L.BoundedFormula α n}
    (h : IsForallExists φ) :
    ∃ (k : ℕ) (θ : L.BoundedFormula α k), θ.IsExistential ∧ φ.alls = θ.alls := by
  induction h with | of_isExistential he => exact ⟨_, _, he, rfl⟩ | all _ ih => exact ih
/-- Universal closure (`BoundedFormula.alls`) preserves $\forall\exists$ formulas. -/
theorem IsForallExists.alls {n : ℕ} {φ : L.BoundedFormula α n} (hφ : IsForallExists φ) :
    IsForallExists φ.alls := by
  induction n with | zero => exact hφ | succ _ ih => exact ih hφ.all
/-- Formula-level prenex characterization: `φ : L.Formula α` is $\forall\exists$ if and only if
`φ = (iterEx m ψ).alls` for some `k, m : ℕ` and quantifier-free `ψ : L.BoundedFormula α (k + m)`. -/
theorem isForallExists_formula_iff {φ : L.Formula α} :
    IsForallExists φ ↔
      ∃ (k m : ℕ) (ψ : L.BoundedFormula α (k + m)), ψ.IsQF ∧ φ = (iterEx m ψ).alls := by
  refine ⟨fun h ↦ ?_, fun ⟨k, m, ψ, hψ, hEq⟩ ↦ ?_⟩
  · obtain ⟨k, θ, hθ, heq⟩ := exists_alls_of_isForallExists h
    obtain ⟨m, ψ, hψ, rfl⟩ := exists_iterEx_of_isExistential hθ
    exact ⟨k, m, ψ, hψ, heq⟩
  · rw [hEq]; exact (IsForallExists.of_isExistential (isExistential_iterEx hψ.isExistential)).alls
/-- Bound-arity weakening `BoundedFormula.castLE` preserves $\forall\exists$ formulas. -/
theorem IsForallExists.castLE {l n : ℕ} {φ : L.BoundedFormula α l} (hφ : IsForallExists φ)
    {h : l ≤ n} : IsForallExists (φ.castLE h) := by
  induction hφ generalizing n with
  | of_isExistential he => exact .of_isExistential he.castLE | all _ ih => exact ih.all
/-- Bound-variable lifting `BoundedFormula.liftAt` preserves $\forall\exists$ formulas. -/
theorem IsForallExists.liftAt {n k m : ℕ} {φ : L.BoundedFormula α n} (hφ : IsForallExists φ) :
    IsForallExists (φ.liftAt k m) := by
  induction hφ with
  | of_isExistential he => exact .of_isExistential he.liftAt | all _ ih => exact ih.castLE.all
/-- Variable relabeling `BoundedFormula.relabel` preserves $\forall\exists$ formulas. -/
theorem IsForallExists.relabel {k m : ℕ} {φ : L.BoundedFormula α k} (hφ : IsForallExists φ)
    (g : α → β ⊕ Fin m) : IsForallExists (φ.relabel g) := by
  induction hφ with
  | of_isExistential he => exact .of_isExistential (he.relabel g)
  | all _ ih => rw [BoundedFormula.relabel_all]; exact ih.all
private lemma isExistential_onBoundedFormula {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsExistential) (ϕ : L →ᴸ L') : (ϕ.onBoundedFormula φ).IsExistential := by
  induction hφ with
  | of_isQF hqf => exact (hqf.onBoundedFormula ϕ).isExistential | ex _ ih => exact ih.ex
/-- Language homomorphisms preserve $\forall\exists$ bounded formulas. -/
theorem IsForallExists.onBoundedFormula {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : IsForallExists φ) (ϕ : L →ᴸ L') : IsForallExists (ϕ.onBoundedFormula φ) := by
  induction hφ with
  | of_isExistential he => exact .of_isExistential (isExistential_onBoundedFormula he ϕ)
  | all _ ih => exact ih.all
private lemma exists_isForallExists_inf_of_isExistential {n : ℕ}
    {θ₂ : L.BoundedFormula α n} (h₂ : IsForallExists θ₂) :
    ∀ {θ₁ : L.BoundedFormula α n}, θ₁.IsExistential →
      ∃ η : L.BoundedFormula α n, IsForallExists η ∧ ((θ₁ ⊓ θ₂) ⇔[∅] η) := by
  induction h₂ with
  | of_isExistential he₂ =>
    exact fun he₁ ↦ let ⟨η, hηE, hηEq⟩ := he₁.exists_inf he₂; ⟨η, .of_isExistential hηE, hηEq⟩
  | @all m ψ _ ih =>
    intro θ₁ he₁; obtain ⟨η, hηFE, hηEq⟩ := ih he₁.liftAt
    refine ⟨η.all, hηFE.all, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_all]
    have hstep (a : M) : (θ₁.liftAt 1 m ⊓ ψ).Realize v (Fin.snoc xs a) ↔
        η.Realize v (Fin.snoc xs a) := hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_inf, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
    obtain ⟨a₀⟩ : Nonempty M := inferInstance
    exact ⟨fun ⟨h₁, h₂⟩ a ↦ ⟨h₁, h₂ a⟩, fun h ↦ ⟨(h a₀).1, fun a ↦ (h a).2⟩⟩
/-- Binary conjunctions of $\forall\exists$ bounded formulas are equivalent over `∅` (`⇔[∅]`) to a
$\forall\exists$ bounded formula. -/
theorem IsForallExists.exists_inf {n : ℕ} {θ₁ θ₂ : L.BoundedFormula α n}
    (h₁ : IsForallExists θ₁) (h₂ : IsForallExists θ₂) :
    ∃ η : L.BoundedFormula α n, IsForallExists η ∧ ((θ₁ ⊓ θ₂) ⇔[∅] η) := by
  revert θ₂ h₂; induction h₁ with
  | of_isExistential he₁ => exact fun h₂ ↦ exists_isForallExists_inf_of_isExistential h₂ he₁
  | @all m ψ _ ih =>
    intro θ₂ h₂; obtain ⟨η, hηFE, hηEq⟩ := ih h₂.liftAt
    refine ⟨η.all, hηFE.all, fun M v xs ↦ ?_⟩
    have hstep (a : M) : (ψ ⊓ θ₂.liftAt 1 m).Realize v (Fin.snoc xs a) ↔
        η.Realize v (Fin.snoc xs a) := hηEq.realize_bd_iff
    obtain ⟨a₀⟩ : Nonempty M := inferInstance
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      ← hstep, BoundedFormula.realize_liftAt_one_self, Fin.snoc_comp_castSucc]
    exact ⟨fun ⟨h₁, h₂⟩ a ↦ ⟨h₁ a, h₂⟩, fun h ↦ ⟨fun a ↦ (h a).1, (h a₀).2⟩⟩
/-- Every finite set of $\forall\exists$ sentences is semantically equivalent on all nonempty
`L`-structures to a single $\forall\exists$ sentence. -/
theorem exists_isForallExists_iff_finset {s : Finset L.Sentence} (hs : ∀ θ ∈ s, IsForallExists θ) :
    ∃ θ : L.Sentence, IsForallExists θ ∧
      (∀ (M : Type*) [L.Structure M] [Nonempty M], M ⊨ θ ↔ M ⊨ (s : L.Theory)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, isForallExists_of_isQF BoundedFormula.IsQF.top, fun _ _ _ ↦ by simp⟩
  | @insert φ s' _ ih =>
    obtain ⟨η, hηFE, hηM⟩ := ih fun ψ hψ ↦ hs ψ (Finset.mem_insert_of_mem hψ)
    obtain ⟨θ, hθFE, hθEq⟩ := (hs φ (Finset.mem_insert_self φ s')).exists_inf hηFE
    refine ⟨θ, hθFE, fun M _ _ ↦ ?_⟩
    have hiff : M ⊨ (φ ⊓ η) ↔ M ⊨ θ := hθEq.models_sentence_iff
    rw [← hiff, Sentence.realize_inf, hηM M, Finset.coe_insert, Theory.model_insert_iff]
/-- A first-order theory `T : L.Theory` is a $\forall\exists$ theory if every sentence in `T` is
$\forall\exists$. -/
def IsForallExistsTheory (T : L.Theory) : Prop := ∀ ⦃φ : L.Sentence⦄, φ ∈ T → IsForallExists φ
/-- Definitional equality for `IsForallExistsTheory`. -/
theorem isForallExistsTheory_def (T : L.Theory) :
    IsForallExistsTheory T = (∀ ⦃φ : L.Sentence⦄, φ ∈ T → IsForallExists φ) := rfl
/-- Characterization of `IsForallExistsTheory` via membership of $\forall\exists$ sentences. -/
@[simp, grind =] theorem isForallExistsTheory_iff {T : L.Theory} :
    IsForallExistsTheory T ↔ ∀ φ ∈ T, IsForallExists φ := Iff.rfl
/-- The set $T_{\forall\exists}$ of all $\forall\exists$ sentences entailed by `T` on nonempty
`L`-structures. -/
def forallExistsConsequences (T : L.Theory) : L.Theory :=
  {φ : L.Sentence | IsForallExists φ ∧ T ⊨ᵇ φ}
/-- Definitional equality for `forallExistsConsequences`. -/
theorem forallExistsConsequences_def (T : L.Theory) :
    forallExistsConsequences T = {φ : L.Sentence | IsForallExists φ ∧ T ⊨ᵇ φ} := rfl
/-- Membership characterization for `forallExistsConsequences`. -/
@[simp, grind =] theorem mem_forallExistsConsequences {T : L.Theory} {φ : L.Sentence} :
    φ ∈ forallExistsConsequences T ↔ IsForallExists φ ∧ T ⊨ᵇ φ := Iff.rfl
/-- `forallExistsConsequences T` is a $\forall\exists$ theory. -/
theorem isForallExistsTheory_forallExistsConsequences (T : L.Theory) :
    IsForallExistsTheory (forallExistsConsequences T) := fun _ h ↦ h.1
/-- Every universal theory (`Theory.IsUniversal`) is a $\forall\exists$ theory. -/
theorem isForallExistsTheory_of_isUniversal (T : L.Theory) [hT : T.IsUniversal] :
    IsForallExistsTheory T := fun _ hφ ↦ isForallExists_of_isUniversal (hT.isUniversal_of_mem hφ)
/-- Every nonempty model of `T` models `forallExistsConsequences T`. -/
theorem model_forallExistsConsequences_of_model {T : L.Theory} {M : Type w} [L.Structure M]
    [Nonempty M] [M ⊨ T] : M ⊨ forallExistsConsequences T :=
  ⟨fun _ ⟨_, hφ⟩ ↦ hφ.realize_sentence M⟩
end ForallExistsFormulas

/-! ### 2. Elementary substructures, elementary mappings, and joint elementary embeddability -/

section ElementaryMappingsAndEquivalence
variable {L : Language.{u, v}}

section ElementaryMappings
variable {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
/-- Every elementary mapping `h : M → N` is injective, witnessed by `x₀ = x₁`. -/
theorem elementaryMapping_injective {h : M → N}
    (helem : ∀ ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → M),
      φ.Realize x ↔ φ.Realize (h ∘ x)) : Function.Injective h := fun x y hxy ↦ by
  have hreal : (((Term.var 0 : L.Term (Fin 2)).equal (Term.var 1)).Realize
      (h ∘ fun i : Fin 2 ↦ if i = 0 then x else y)) := by simpa [Formula.realize_equal] using hxy
  simpa [Formula.realize_equal] using (helem _ _).mpr hreal
/-- Bundles an elementary mapping `h : M → N` into an `ElementaryEmbedding` (`M ↪ₑ[L] N`). -/
def elementaryEmbeddingOfMapping (h : M → N)
    (helem : ∀ ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → M),
      φ.Realize x ↔ φ.Realize (h ∘ x)) : M ↪ₑ[L] N := ⟨h, fun _ φ x ↦ (helem φ x).symm⟩
/-- Function evaluation for `elementaryEmbeddingOfMapping`. -/
@[simp, grind =] theorem elementaryEmbeddingOfMapping_apply (h : M → N)
    (helem : ∀ ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → M),
      φ.Realize x ↔ φ.Realize (h ∘ x)) (x : M) :
    elementaryEmbeddingOfMapping h helem x = h x := rfl
/-- Every elementary mapping `h : M → N` is a first-order `L`-embedding (`M ↪[L] N`). -/
def embeddingOfElementaryMapping (h : M → N)
    (helem : ∀ ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → M),
      φ.Realize x ↔ φ.Realize (h ∘ x)) : M ↪[L] N :=
  (elementaryEmbeddingOfMapping h helem).toEmbedding
/-- Function evaluation for `embeddingOfElementaryMapping`. -/
@[simp, grind =] theorem embeddingOfElementaryMapping_apply (h : M → N)
    (helem : ∀ ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → M),
      φ.Realize x ↔ φ.Realize (h ∘ x)) (x : M) :
    embeddingOfElementaryMapping h helem x = h x := rfl
/-- A first-order `L`-embedding `h : M ↪[L] N` is elementary if and only if its image
`h.toHom.range` is an elementary substructure of `N`. -/
theorem embedding_isElementary_iff_isElementary_range (h : M ↪[L] N) :
    (∀ ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → M),
      φ.Realize (h ∘ x) ↔ φ.Realize x) ↔ h.toHom.range.IsElementary := by
  refine ⟨fun helem ↦ (ElementaryEmbedding.mk h helem).elemRange.isElementary,
    fun hrange n φ x ↦ ?_⟩
  let e : M ≃[L] h.toHom.range := h.equivRange
  have hcomp : (((↑) : h.toHom.range → N) ∘ (e ∘ x)) = h ∘ x :=
    funext fun i ↦ Embedding.equivRange_apply h (x i)
  rw [← hcomp, hrange φ (e ∘ x), StrongHomClass.realize_formula e φ]
end ElementaryMappings

/-- `M₁ ≅[L] M₂` holds if and only if `L.completeTheory M₁ = L.completeTheory M₂`. -/
theorem elementarilyEquivalent_iff_completeTheory {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] :
    (M₁ ≅[L] M₂) ↔ L.completeTheory M₁ = L.completeTheory M₂ := Iff.rfl
/-- Structures admitting elementary embeddings into a common third structure are elementarily
equivalent. -/
theorem elementarilyEquivalent_of_joint_elementaryEmbedding {M₁ : Type w₁} {M₂ : Type w₂}
    {N : Type w₃} [L.Structure M₁] [L.Structure M₂] [L.Structure N]
    (f₁ : M₁ ↪ₑ[L] N) (f₂ : M₂ ↪ₑ[L] N) : M₁ ≅[L] M₂ :=
  f₁.elementarilyEquivalent.trans f₂.elementarilyEquivalent.symm
/-- **Joint Elementary Embeddability Criterion**: `M₁ ≅[L] M₂` if and only if both embed
elementarily into a common `L`-structure `N : Type (max u v w₁ w₂)`. -/
theorem elementarilyEquivalent_iff_exists_joint_elementaryEmbedding
    {M₁ : Type w₁} {M₂ : Type w₂} [L.Structure M₁] [L.Structure M₂] :
    (M₁ ≅[L] M₂) ↔ ∃ (N : Type (max u v w₁ w₂)) (_ : L.Structure N),
      Nonempty (M₁ ↪ₑ[L] N) ∧ Nonempty (M₂ ↪ₑ[L] N) := by
  refine ⟨fun hEq ↦ ?_, fun ⟨_, _, ⟨f₁⟩, ⟨f₂⟩⟩ ↦
    elementarilyEquivalent_of_joint_elementaryEmbedding f₁ f₂⟩
  obtain ⟨I, U, ⟨f₁⟩⟩ := hEq.exists_ultrapower_elementaryEmbedding
  exact ⟨Ultrapower U M₂, inferInstance, ⟨f₁⟩, ⟨Ultrapower.elementaryEmbedding L M₂ U⟩⟩
/-- Nonempty-carrier form of the joint elementary embeddability criterion. -/
theorem elementarilyEquivalent_iff_exists_nonempty_joint_elementaryEmbedding
    {M₁ : Type w₁} {M₂ : Type w₂} [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] :
    (M₁ ≅[L] M₂) ↔ ∃ (N : Type (max u v w₁ w₂)) (_ : L.Structure N) (_ : Nonempty N),
      Nonempty (M₁ ↪ₑ[L] N) ∧ Nonempty (M₂ ↪ₑ[L] N) := by
  rw [elementarilyEquivalent_iff_exists_joint_elementaryEmbedding]
  exact ⟨fun ⟨N, _, ⟨f₁⟩, ⟨f₂⟩⟩ ↦
    ⟨N, inferInstance, f₁.nonempty_iff.mpr inferInstance, ⟨f₁⟩, ⟨f₂⟩⟩,
    fun ⟨N, _, _, hf₁, hf₂⟩ ↦ ⟨N, inferInstance, hf₁, hf₂⟩⟩
/-- Counterexample on finite chain lattices in `FirstOrder.Language.lattice`: `Fin 2` and `Fin 3`
are nonempty models of `Theory.lattice` that both lattice-embed into `Fin 3`, yet
`¬ (Fin 2 ≅[Language.lattice] Fin 3)`. -/
theorem exists_joint_embedding_not_elementarilyEquivalent_lattice :
    let _ : Language.lattice.Structure (Fin 2) := FirstOrder.Lattice.structureOfLattice (Fin 2)
    let _ : Language.lattice.Structure (Fin 3) := FirstOrder.Lattice.structureOfLattice (Fin 3)
    Fin 2 ⊨ Theory.lattice ∧ Fin 3 ⊨ Theory.lattice ∧
      Nonempty (Fin 2 ↪[Language.lattice] Fin 3) ∧ Nonempty (Fin 3 ↪[Language.lattice] Fin 3) ∧
      ¬ (Fin 2 ≅[Language.lattice] Fin 3) := by
  let _ : FirstOrder.Lattice.CompatibleLattice (Fin 2) :=
    FirstOrder.Lattice.compatibleLatticeOfOps (Fin 2)
  let _ : FirstOrder.Lattice.CompatibleLattice (Fin 3) :=
    FirstOrder.Lattice.compatibleLatticeOfOps (Fin 3)
  let hom23 : LatticeHom (Fin 2) (Fin 3) :=
    { toFun := Fin.castLE (by decide)
      map_sup' := fun a b ↦ by revert a b; decide
      map_inf' := fun a b ↦ by revert a b; decide }
  let emb23 : Fin 2 ↪[Language.lattice] Fin 3 :=
    (Language.latticeEmbeddingEquiv (Fin 2) (Fin 3)).symm
      ⟨hom23, fun a b h ↦ by revert a b h; decide⟩
  let atMostTwo : Language.lattice.Sentence :=
    ∀' ∀' ∀' (((&0 : Language.lattice.Term (Empty ⊕ Fin 3)) =' &1) ⊔ ((&0 =' &2) ⊔ (&1 =' &2)))
  have hreal (A : Type) [Language.lattice.Structure A] :
      A ⊨ atMostTwo ↔ ∀ x y z : A, x = y ∨ x = z ∨ y = z := by
    rw [Sentence.Realize, Formula.Realize]; simp [atMostTwo, Fin.snoc]
  have h2 : Fin 2 ⊨ atMostTwo := (hreal (Fin 2)).mpr (by decide)
  have hn3 : ¬ Fin 3 ⊨ atMostTwo := fun h ↦ absurd ((hreal (Fin 3)).mp h 0 1 2) (by decide)
  exact ⟨inferInstance, inferInstance, ⟨emb23⟩, ⟨Embedding.refl Language.lattice (Fin 3)⟩,
    fun hEq ↦ hn3 ((hEq.realize_sentence atMostTwo).mp h2)⟩
/-- Refutation of the plain-embedding converse for elementary equivalence across nonempty models of
`FirstOrder.Language.Theory.lattice`. -/
theorem not_forall_elementarilyEquivalent_of_joint_embedding_lattice :
    ¬ ∀ (M₁ M₂ N : Type) [Language.lattice.Structure M₁] [Language.lattice.Structure M₂]
      [Language.lattice.Structure N] [Nonempty M₁] [Nonempty M₂] [Nonempty N]
      [M₁ ⊨ Theory.lattice] [M₂ ⊨ Theory.lattice] [N ⊨ Theory.lattice],
      Nonempty (M₁ ↪[Language.lattice] N) → Nonempty (M₂ ↪[Language.lattice] N) →
        (M₁ ≅[Language.lattice] M₂) := fun hall ↦ by
  let _ : Language.lattice.Structure (Fin 2) := FirstOrder.Lattice.structureOfLattice (Fin 2)
  let _ : Language.lattice.Structure (Fin 3) := FirstOrder.Lattice.structureOfLattice (Fin 3)
  obtain ⟨_, _, hemb2, hemb3, hneq⟩ := exists_joint_embedding_not_elementarilyEquivalent_lattice
  exact hneq (hall (Fin 2) (Fin 3) (Fin 3) hemb2 hemb3)

end ElementaryMappingsAndEquivalence

/-! ### 3. Unions of chains and Tarski's elementary chain theorem -/

section UnionsOfChainsAndElementaryChain
variable {L : Language.{u, v}}

section SubstructureChain
variable {ι : Type*} [Preorder ι] {M : Type w} [L.Structure M] (S : ι →o L.Substructure M)
/-- The carrier of `⨆ i, S i` for a nonempty directed family of substructures equals
`⋃ i, (S i : Set M)`. -/
theorem coe_iSup_chain [IsDirectedOrder ι] [Nonempty ι] :
    ((⨆ i, S i : L.Substructure M) : Set M) = ⋃ i, (S i : Set M) := by
  ext x; simp [Substructure.mem_iSup_of_directed S.monotone.directed_le]
/-- Relational symbol agreement between `S i` and `⨆ j, S j`. -/
theorem relMap_chainInclusion_iff (i : ι) {k : ℕ} (R : L.Relations k)
    (x : Fin k → S i) : RelMap R (Substructure.inclusion (le_iSup S i) ∘ x) ↔ RelMap R x :=
  (Substructure.inclusion (le_iSup S i)).map_rel R x
/-- Function symbol agreement between `S i` and `⨆ j, S j`. -/
theorem funMap_chainInclusion (i : ι) {k : ℕ} (F : L.Functions k)
    (x : Fin k → S i) : Substructure.inclusion (le_iSup S i) (funMap F x) =
      funMap F (Substructure.inclusion (le_iSup S i) ∘ x) :=
  (Substructure.inclusion (le_iSup S i)).map_fun F x
/-- Constant symbol agreement between `S i` and `⨆ j, S j`. -/
theorem constants_chainInclusion (i : ι) (c : L.Constants) :
    Substructure.inclusion (le_iSup S i) (c : S i) = (c : (⨆ j, S j : L.Substructure M)) :=
  (Substructure.inclusion (le_iSup S i)).map_constants c
/-- Canonical `L`-isomorphism between the direct limit of `S` and `⨆ i, S i`. -/
noncomputable def chainDirectLimitEquiv [IsDirectedOrder ι] [Nonempty ι] :
    Language.DirectLimit (fun i ↦ S i) (fun _ _ h ↦ Substructure.inclusion (S.monotone h)) ≃[L]
      (⨆ i, S i : L.Substructure M) := Language.DirectLimit.Equiv_iSup S
/-- `chainDirectLimitEquiv` maps `Language.DirectLimit.of` to `Substructure.inclusion`. -/
theorem chainDirectLimitEquiv_of [IsDirectedOrder ι] [Nonempty ι]
    (i : ι) (x : S i) :
    chainDirectLimitEquiv S (Language.DirectLimit.of L ι (fun j ↦ S j)
      (fun _ _ h ↦ Substructure.inclusion (S.monotone h)) i x) =
      Substructure.inclusion (le_iSup S i) x := Language.DirectLimit.Equiv_isup_of_apply S x
end SubstructureChain

section DirectLimitChain
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (G : ι → Type w) [∀ i, L.Structure (G i)]
  (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h]
/-- Relational symbol agreement between `G i` and `Language.DirectLimit G f`. -/
theorem relMap_directLimit_of_iff (i : ι) {k : ℕ} (R : L.Relations k)
    (x : Fin k → G i) : RelMap R (Language.DirectLimit.of L ι G f i ∘ x) ↔ RelMap R x :=
  (Language.DirectLimit.of L ι G f i).map_rel R x
/-- Function symbol agreement between `G i` and `Language.DirectLimit G f`. -/
theorem funMap_directLimit_of (i : ι) {k : ℕ} (F : L.Functions k)
    (x : Fin k → G i) : Language.DirectLimit.of L ι G f i (funMap F x) =
      funMap F (Language.DirectLimit.of L ι G f i ∘ x) :=
  (Language.DirectLimit.of L ι G f i).map_fun F x
/-- Constant symbol agreement between `G i` and `Language.DirectLimit G f`. -/
theorem constants_directLimit_of (i : ι) (c : L.Constants) :
    Language.DirectLimit.of L ι G f i (c : G i) = (c : Language.DirectLimit G f) :=
  (Language.DirectLimit.of L ι G f i).map_constants c
end DirectLimitChain

section ElementaryChain
variable {ι : Type*} [LinearOrder ι]
section DirectLimitElementaryChain
variable [Nonempty ι] (G : ι → Type w) [∀ i, L.Structure (G i)]
  (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h]
/-- **Elementary Chain Theorem (Direct-Limit Form)**: if every strict transition `f i j hij.le`
(`i < j`) in a chain `G` is elementary, then each `Language.DirectLimit.of L ι G f i` promotes to
`G i ↪ₑ[L] Language.DirectLimit G f`. -/
noncomputable def elementaryEmbedding_directLimit_of_lt
    (helem : ∀ ⦃i j : ι⦄ (hij : i < j) ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j hij.le ∘ x) ↔ φ.Realize x) (i : ι) : G i ↪ₑ[L] Language.DirectLimit G f := by
  let fₑ : ∀ a b, a ≤ b → G a ↪ₑ[L] G b := fun a b hab ↦
    { toFun := f a b hab
      map_formula' := fun n φ x ↦ (eq_or_lt_of_le hab).elim
        (fun hEq ↦ by
          subst hEq
          have hid : (f a a hab ∘ x) = x := funext fun k ↦
            DirectedSystem.map_self (f := fun i j h ↦ (f i j h : G i → G j)) (x k)
          rw [hid]) fun hlt ↦ helem hlt φ x }
  have hf_eq : (fun a b h ↦ (fₑ a b h).toEmbedding) = f := by funext a b h; ext x; rfl
  let _ : DirectedSystem G fun a b h ↦ (fₑ a b h).toEmbedding :=
    { map_self := fun {_} x ↦ DirectedSystem.map_self (f := fun i j h ↦ (f i j h : G i → G j)) x
      map_map := fun {_ _ _} h₁ h₂ x ↦
        DirectedSystem.map_map (f := fun i j h ↦ (f i j h : G i → G j)) h₁ h₂ x }
  refine { toFun := Language.DirectLimit.of L ι G f i, map_formula' := fun n φ x ↦ ?_ }
  have hmap := (Language.DirectLimit.ofElementary L ι G fₑ i).map_formula φ x
  revert hmap; cases hf_eq; exact id
/-- Evaluating `elementaryEmbedding_directLimit_of_lt` agrees with `Language.DirectLimit.of`. -/
@[simp, grind =] theorem elementaryEmbedding_directLimit_of_lt_apply
    (helem : ∀ ⦃i j : ι⦄ (hij : i < j) ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j hij.le ∘ x) ↔ φ.Realize x) (i : ι) (x : G i) :
    elementaryEmbedding_directLimit_of_lt G f helem i x = Language.DirectLimit.of L ι G f i x :=
  rfl
/-- Under the direct-limit elementary chain theorem, the image of `G i` in
`Language.DirectLimit G f` is an elementary substructure. -/
theorem isElementary_range_directLimit_of_lt
    (helem : ∀ ⦃i j : ι⦄ (hij : i < j) ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j hij.le ∘ x) ↔ φ.Realize x) (i : ι) :
    (Language.DirectLimit.of L ι G f i).toHom.range.IsElementary :=
  (embedding_isElementary_iff_isElementary_range (Language.DirectLimit.of L ι G f i)).mp
    (elementaryEmbedding_directLimit_of_lt G f helem i).map_formula'
end DirectLimitElementaryChain
section SubstructureElementaryChain
variable {M : Type w} [L.Structure M] (S : ι →o L.Substructure M)
/-- **Elementary Chain Theorem (Substructure-Chain Form)**: if `S i` embeds elementarily into `S j`
whenever `i < j`, then each inclusion `S i → ⨆ j, S j` promotes to an elementary embedding. -/
noncomputable def elementaryEmbedding_iSup_of_lt
    (helem : ∀ ⦃i j : ι⦄ (hij : i < j),
      (Substructure.inclusion (S.monotone hij.le)).toHom.range.IsElementary) (i : ι) :
    S i ↪ₑ[L] (⨆ j, S j : L.Substructure M) := by
  have _ : Nonempty ι := ⟨i⟩
  have helem' : ∀ ⦃a b : ι⦄ (hab : a < b) ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → S a),
      φ.Realize (Substructure.inclusion (S.monotone hab.le) ∘ x) ↔ φ.Realize x :=
    fun _ _ hab ↦ (embedding_isElementary_iff_isElementary_range
      (Substructure.inclusion (S.monotone hab.le))).mpr (helem hab)
  exact (chainDirectLimitEquiv S).toElementaryEmbedding.comp
    (elementaryEmbedding_directLimit_of_lt (fun j ↦ S j)
      (fun _ _ h ↦ Substructure.inclusion (S.monotone h)) helem' i)
/-- Evaluating `elementaryEmbedding_iSup_of_lt` agrees with `Substructure.inclusion`. -/
@[simp, grind =] theorem elementaryEmbedding_iSup_of_lt_apply
    (helem : ∀ ⦃i j : ι⦄ (hij : i < j),
      (Substructure.inclusion (S.monotone hij.le)).toHom.range.IsElementary) (i : ι) (x : S i) :
    elementaryEmbedding_iSup_of_lt S helem i x = Substructure.inclusion (le_iSup S i) x := by
  have _ : Nonempty ι := ⟨i⟩; exact chainDirectLimitEquiv_of S i x
/-- Under the substructure-chain elementary chain theorem, the image of each `S i` inside
`⨆ j, S j` is an elementary substructure. -/
theorem isElementary_range_inclusion_iSup_of_lt
    (helem : ∀ ⦃i j : ι⦄ (hij : i < j),
      (Substructure.inclusion (S.monotone hij.le)).toHom.range.IsElementary) (i : ι) :
    (Substructure.inclusion (le_iSup S i)).toHom.range.IsElementary := by
  refine (embedding_isElementary_iff_isElementary_range (Substructure.inclusion (le_iSup S i))).mp
    fun n φ x ↦ ?_
  have hcomp :
      ((elementaryEmbedding_iSup_of_lt S helem i : S i → (⨆ j, S j : L.Substructure M)) ∘ x) =
      Substructure.inclusion (le_iSup S i) ∘ x :=
    funext fun k ↦ elementaryEmbedding_iSup_of_lt_apply S helem i (x k)
  rw [← hcomp]; exact (elementaryEmbedding_iSup_of_lt S helem i).map_formula φ x
end SubstructureElementaryChain
end ElementaryChain
end UnionsOfChainsAndElementaryChain

/-! ### 4. Upward preservation and the Chang–Łoś–Suszko theorem -/

section ChangLosSuszko
variable {L : Language.{u, v}}
section UpwardPreservation
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

private lemma realize_directLimit_boundedFormula_of_isForallExists
    (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h]
    {n : ℕ} {θ : L.BoundedFormula Empty n} (hθ : IsForallExists θ)
    (hG : ∀ (i : ι) (ys : Fin n → G i), θ.Realize default ys) :
    ∀ xs : Fin n → Language.DirectLimit G f, θ.Realize default xs := by
  induction hθ with
  | of_isExistential he =>
    intro xs; obtain ⟨i, ys, rfl⟩ := Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f xs
    have hpush := he.realize_embedding (Language.DirectLimit.of L ι G f i) (hG i ys)
    rwa [Unique.eq_default (Language.DirectLimit.of L ι G f i ∘ default)] at hpush
  | @all m ψ _ ih =>
    intro xs; rw [BoundedFormula.realize_all]; intro a; refine ih (fun i zs ↦ ?_) (Fin.snoc xs a)
    have hsnoc := BoundedFormula.realize_all.mp (hG i (Fin.init zs)) (zs (Fin.last m))
    rwa [Fin.snoc_init_self] at hsnoc
/-- Every $\forall\exists$ sentence holding across a nonempty directed system holds in its direct
limit. -/
theorem IsForallExists.realize_directLimit {G : ι → Type w} [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h]
    {φ : L.Sentence} (hφ : IsForallExists φ) (hG : ∀ i : ι, G i ⊨ φ) :
    Language.DirectLimit G f ⊨ φ :=
  realize_directLimit_boundedFormula_of_isForallExists G f hφ
    (fun i ys ↦ by rw [Unique.eq_default ys]; exact hG i) default
/-- Every $\forall\exists$ sentence holding across a nonempty directed family of substructures
holds in `⨆ i, S i`. -/
theorem IsForallExists.realize_iSup_chain {M : Type w} [L.Structure M]
    (S : ι →o L.Substructure M) {φ : L.Sentence} (hφ : IsForallExists φ)
    (hS : ∀ i : ι, S i ⊨ φ) : (⨆ i, S i : L.Substructure M) ⊨ φ :=
  (StrongHomClass.realize_sentence (chainDirectLimitEquiv S) φ).mp
    (hφ.realize_directLimit (fun _ _ h ↦ Substructure.inclusion (S.monotone h)) hS)
/-- Every $\forall\exists$ theory is preserved under nonempty directed limits of `L`-embeddings. -/
theorem IsForallExistsTheory.model_directLimit {G : ι → Type w} [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h]
    {T : L.Theory} (hT : IsForallExistsTheory T) [hG : ∀ i, G i ⊨ T] :
    Language.DirectLimit G f ⊨ T :=
  ⟨fun _ hφ ↦ (hT hφ).realize_directLimit f fun i ↦ (hG i).realize_of_mem _ hφ⟩
/-- Every $\forall\exists$ theory is preserved under unions of nonempty directed families of
substructures. -/
theorem IsForallExistsTheory.model_iSup_chain {M : Type w} [L.Structure M]
    (S : ι →o L.Substructure M) {T : L.Theory} (hT : IsForallExistsTheory T) [∀ i, S i ⊨ T] :
    (⨆ i, S i : L.Substructure M) ⊨ T := by
  have _ : Language.DirectLimit (fun i ↦ S i)
      (fun _ _ h ↦ Substructure.inclusion (S.monotone h)) ⊨ T :=
    hT.model_directLimit (fun _ _ h ↦ Substructure.inclusion (S.monotone h))
  exact StrongHomClass.theory_model (chainDirectLimitEquiv S)
/-- Every universal theory (`Theory.IsUniversal`) is preserved under nonempty directed limits. -/
theorem model_directLimit_of_isUniversal {G : ι → Type w} [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h]
    (T : L.Theory) [T.IsUniversal] [∀ i, G i ⊨ T] : Language.DirectLimit G f ⊨ T :=
  (isForallExistsTheory_of_isUniversal T).model_directLimit f
/-- Every universal theory (`Theory.IsUniversal`) is preserved under unions of nonempty directed
families of substructures. -/
theorem model_iSup_chain_of_isUniversal {M : Type w} [L.Structure M]
    (S : ι →o L.Substructure M) (T : L.Theory) [T.IsUniversal] [∀ i, S i ⊨ T] :
    (⨆ i, S i : L.Substructure M) ⊨ T :=
  (isForallExistsTheory_of_isUniversal T).model_iSup_chain S

end UpwardPreservation

/-- A theory `T : L.Theory` is *preserved by unions of chains* in `Type (max u v w)` if the direct
limit of every nonempty linearly ordered chain of nonempty models of `T` in `Type (max u v w)`
models `T`. -/
def IsPreservedByChainUnions (T : L.Theory) : Prop :=
  ∀ (ι : Type (max u v w)) [LinearOrder ι] [Nonempty ι]
    (G : ι → Type (max u v w)) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)] [∀ i, G i ⊨ T]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
    Language.DirectLimit G f ⊨ T
/-- Definitional equality for `IsPreservedByChainUnions`. -/
theorem isPreservedByChainUnions_def (T : L.Theory) :
    IsPreservedByChainUnions.{u, v, w} T =
      (∀ (ι : Type (max u v w)) [LinearOrder ι] [Nonempty ι]
        (G : ι → Type (max u v w)) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)] [∀ i, G i ⊨ T]
        (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
        Language.DirectLimit G f ⊨ T) := rfl
/-- Unfolding characterization of `IsPreservedByChainUnions`. -/
@[simp, grind =] theorem isPreservedByChainUnions_iff {T : L.Theory} :
    IsPreservedByChainUnions.{u, v, w} T ↔
      ∀ (ι : Type (max u v w)) [LinearOrder ι] [Nonempty ι]
        (G : ι → Type (max u v w)) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)] [∀ i, G i ⊨ T]
        (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
        Language.DirectLimit G f ⊨ T := Iff.rfl
private lemma isUniversal_mapTermRel {L' : Language} {α β : Type*} {n : ℕ}
    {ft : ∀ k, L.Term (α ⊕ Fin k) → L'.Term (β ⊕ Fin k)}
    {fr : ∀ k, L.Relations k → L'.Relations k}
    {φ : L.BoundedFormula α n} (hφ : φ.IsUniversal) :
    (φ.mapTermRel ft fr fun _ ↦ id).IsUniversal := by
  induction hφ with | of_isQF hq => exact hq.mapTermRel.isUniversal | all _ ih => exact ih.all
private lemma isQF_restrictFreeVar_local {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (g : ↥φ.freeVarFinset → β) :
    (φ.restrictFreeVar g).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact (ih₁ _).imp (ih₂ _)
private lemma isUniversal_restrictFreeVar {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsUniversal) (g : ↥φ.freeVarFinset → β) :
    (φ.restrictFreeVar g).IsUniversal := by
  induction hφ with
  | of_isQF hq => exact (isQF_restrictFreeVar_local hq g).isUniversal | all _ ih => exact (ih g).all
/-- Every nonempty `L`-structure `M : Type (max u v w)` modeling `forallExistsConsequences T`
admits an existentially closed `L`-embedding into a nonempty model `N : Type (max u v w)` of `T`. -/
theorem exists_isExistentiallyClosed_embedding_of_model_forallExistsConsequences
    {T : L.Theory} (M : Type (max u v w)) [L.Structure M] [Nonempty M]
    (hM : M ⊨ forallExistsConsequences T) :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T)
      (g : M ↪[L] N), g.IsExistentiallyClosed := by
  let uDiag : L[[M]].Theory := {σ : L[[M]].Sentence | σ.IsUniversal ∧ M ⊨ σ}
  have hsat : ((L.lhomWithConstants M).onTheory T ∪ uDiag).IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro F hF; classical
    let D : Finset L[[M]].Sentence := F.filter (· ∈ uDiag)
    obtain ⟨δ, hδU, hδIff⟩ := Theory.exists_isUniversal_iff_finset (s := D) fun σ hσ ↦
      (Finset.mem_filter.mp hσ).2.1
    have hMδ : M ⊨ δ := (hδIff M).mpr ⟨fun σ hσ ↦ (Finset.mem_filter.mp hσ).2.2⟩
    let ψ : L.Formula M := Formula.equivSentence.symm δ
    have hψU : ψ.IsUniversal := isUniversal_mapTermRel (isUniversal_mapTermRel hδU)
    have hMψ : ψ.Realize (id : M → M) := (Formula.realize_equivSentence_symm_con M δ).mpr hMδ
    let ψ₀ : L.Formula ↥ψ.freeVarFinset := ψ.restrictFreeVar id
    obtain ⟨η₀, hη₀E, hη₀Eq⟩ := (isUniversal_restrictFreeVar hψU id).exists_isExistential_not
    let θ : L.Sentence :=
      (Formula.relabel Sum.inr (η₀ : L.Formula ↥ψ.freeVarFinset)).iAlls ↥ψ.freeVarFinset
    have hθFE : IsForallExists θ :=
      (IsForallExists.of_isExistential ((hη₀E.relabel _).relabel _)).alls
    have hMnotθ : ¬ M ⊨ θ := by
      rw [Sentence.Realize, Formula.realize_iAlls]; intro hall
      have hsub := hall Subtype.val; rw [Formula.realize_relabel] at hsub
      have hsub' : BoundedFormula.Realize η₀ (Subtype.val : ↥ψ.freeVarFinset → M) default := by
        simpa only [Formula.Realize, Function.comp_def, Sum.elim_inr] using hsub
      exact BoundedFormula.realize_not.mp (hη₀Eq.realize_bd_iff.mpr hsub')
        ((BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
          (v := Subtype.val) (xs := default) id (fun _ ↦ rfl)).mpr hMψ)
    have hnotModels : ¬ T ⊨ᵇ θ := fun hTθ ↦ hMnotθ (hM.realize_of_mem θ ⟨hθFE, hTθ⟩)
    obtain ⟨N₀⟩ := Classical.not_not.mp ((Theory.models_iff_not_satisfiable θ).not.mp hnotModels)
    let N₁ : Theory.ModelType.{u, v, max (max u v) (max u v w)} (T ∪ {θ.not}) :=
      Theory.ModelType.ulift.{u, v, max u v, max u v w} N₀
    have hN₁T : (N₁ : Type (max u v w)) ⊨ T := N₁.is_model.mono Set.subset_union_left
    have hN₁notθ : ¬ (N₁ : Type (max u v w)) ⊨ θ :=
      (Sentence.realize_not N₁).mp
        (Theory.realize_sentence_of_mem (T ∪ {θ.not}) (Set.mem_union_right _ rfl))
    rw [Sentence.Realize, Formula.realize_iAlls, not_forall] at hN₁notθ
    obtain ⟨v₀, hv₀⟩ := hN₁notθ; rw [Formula.realize_relabel] at hv₀
    have hv₀' : ¬ BoundedFormula.Realize η₀ v₀ default := by
      simpa only [Formula.Realize, Function.comp_def, Sum.elim_inr] using hv₀
    have hv₀_ψ₀ : ψ₀.Realize v₀ := by
      by_contra hnot; exact hv₀' (hη₀Eq.realize_bd_iff.mp (BoundedFormula.realize_not.mpr hnot))
    let d₀ : N₁ := Classical.choice N₁.nonempty'
    let v : M → N₁ := fun m ↦ if hm : m ∈ ψ.freeVarFinset then v₀ ⟨m, hm⟩ else d₀
    have hN₁ψ : ψ.Realize v := (BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
      (v := v₀) (xs := default) v (fun a ↦ by simp [v])).mp hv₀_ψ₀
    let _ : (constantsOn M).Structure N₁ := constantsOn.structure v
    have hN₁D : (N₁ : Type (max u v w)) ⊨ (D : L[[M]].Theory) :=
      (hδIff N₁).mp ((Formula.realize_equivSentence_symm (M := (N₁ : Type (max u v w))) δ v).mp
        hN₁ψ)
    have hN₁onT : (N₁ : Type (max u v w)) ⊨ (L.lhomWithConstants M).onTheory T :=
      (LHom.onTheory_model (L.lhomWithConstants M) T).mpr hN₁T
    have _ : (N₁ : Type (max u v w)) ⊨ (F : L[[M]].Theory) := ⟨fun φ hφF ↦
      (hF hφF).elim (hN₁onT.realize_of_mem φ) fun hφD ↦
        hN₁D.realize_of_mem φ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hφF, hφD⟩))⟩
    exact Theory.Model.isSatisfiable (N₁ : Type (max u v w))
  obtain ⟨N₀⟩ := hsat; let _ : L.Structure N₀ := (L.lhomWithConstants M).reduct N₀
  have _ : (L.lhomWithConstants M).IsExpansionOn N₀ :=
    (L.lhomWithConstants M).isExpansionOn_reduct N₀
  have hNT : (N₀ : Type (max u v w)) ⊨ T :=
    (LHom.onTheory_model (L.lhomWithConstants M) T).mp (N₀.is_model.mono Set.subset_union_left)
  have hNuDiag : (N₀ : Type (max u v w)) ⊨ uDiag := N₀.is_model.mono Set.subset_union_right
  have _ : (N₀ : Type (max u v w)) ⊨ L.diagram M :=
    hNuDiag.mono fun _ ⟨hqf, hm⟩ ↦ ⟨hqf.isUniversal, hm⟩
  let g : M ↪[L] N₀ := Embedding.ofModelsDiagram L M N₀
  refine ⟨N₀, inferInstance, inferInstance, hNT, g, ?_⟩
  rw [Embedding.isExistentiallyClosed_def]; intro k φ hφE v hNφ; by_contra hnotM
  obtain ⟨χ, hχU, hχEq⟩ := hφE.exists_isUniversal_not
  have hMχ : BoundedFormula.Realize χ v default :=
    hχEq.realize_bd_iff.mp (BoundedFormula.realize_not.mpr hnotM)
  let χM : L.Formula M := Formula.relabel v (χ : L.Formula (Fin k))
  let σ : L[[M]].Sentence := Formula.equivSentence χM
  have hσU : σ.IsUniversal := isUniversal_mapTermRel (isUniversal_mapTermRel (hχU.relabel _))
  have hMσ : M ⊨ σ := (Formula.realize_equivSentence_symm_con M σ).mp (by
    simpa only [σ, _root_.Equiv.symm_apply_apply] using
      (Formula.realize_relabel (φ := (χ : L.Formula (Fin k))) (g := v)
        (v := fun a : M ↦ (L.con a : M))).mpr hMχ)
  have hNχM : χM.Realize (fun a : M ↦ (L.con a : N₀)) := by
    simpa only [σ, _root_.Equiv.symm_apply_apply] using
      (Formula.realize_equivSentence_symm_con (N₀ : Type (max u v w)) σ).mpr
        (hNuDiag.realize_of_mem σ ⟨hσU, hMσ⟩)
  exact BoundedFormula.realize_not.mp (hχEq.realize_bd_iff.mpr
    ((Formula.realize_relabel (φ := (χ : L.Formula (Fin k))) (g := v)
      (v := fun a : M ↦ (L.con a : N₀))).mp hNχM)) hNφ
/-- **Elementary Sandwich Lemma**: given a nonempty `M : Type (max u v w)` and an existentially
closed `g : M ↪[L] N`, there exist a nonempty `M' : Type (max u v w)`, `h : N ↪[L] M'`, and
`e : M ↪ₑ[L] M'` with `h.comp g = e.toEmbedding`. -/
theorem exists_elementary_sandwich {M N : Type (max u v w)} [L.Structure M] [L.Structure N]
    [Nonempty M] {g : M ↪[L] N} (hg : g.IsExistentiallyClosed) :
    ∃ (M' : Type (max u v w)) (_ : L.Structure M') (_ : Nonempty M')
      (h : N ↪[L] M') (e : M ↪ₑ[L] M'), h.comp g = e.toEmbedding := by
  have hrange : g.toHom.range.IsExistentiallyClosed :=
    (Embedding.isExistentiallyClosed_iff_range g).mp hg
  let iso : M ≃[L] g.toHom.range := g.equivRange
  have hex : ∀ (ψ : L.Formula M), ψ.IsExistential → ψ.Realize (g : M → N) →
      ψ.Realize (id : M → M) := fun ψ hψ hNψ ↦ by
    have hcomp : g.toHom.range.subtype ∘ (iso : M → g.toHom.range) = (g : M → N) :=
      funext fun x ↦ Embedding.equivRange_apply g x
    rw [← hcomp] at hNψ
    exact (StrongHomClass.realize_formula iso ψ).mp ((hrange.realize_formula_iff hψ iso).mp hNψ)
  obtain ⟨M', _, _, e, h, hcomm⟩ :=
    exists_embedding_into_elementary_extension_of_existential_imp (g : M → N) (id : M → M) hex
  exact ⟨M', inferInstance, inferInstance, h, e, Embedding.ext hcomm⟩
private abbrev SandwichState (T : L.Theory) :=
  { A : CategoryTheory.Bundled.{max u v w} L.Structure //
    Nonempty A ∧ A ⊨ forallExistsConsequences T }
private abbrev SandwichStep {T : L.Theory} (s : SandwichState.{u, v, w} T) :=
  (N : CategoryTheory.Bundled.{max u v w} L.Structure) × (s' : SandwichState.{u, v, w} T) ×
  (g : s.1 ↪[L] N) × (h : N ↪[L] s'.1) ×
  { e : s.1 ↪ₑ[L] s'.1 // Nonempty N ∧ N ⊨ T ∧ h.comp g = e.toEmbedding }
private noncomputable def sandwichStepPkg {T : L.Theory}
    (s : SandwichState.{u, v, w} T) : SandwichStep s := Classical.choice <| by
  let _ : L.Structure s.1 := s.1.str; have _ : Nonempty s.1 := s.2.1
  obtain ⟨N, _, _, hNT, g, hg⟩ :=
    exists_isExistentiallyClosed_embedding_of_model_forallExistsConsequences s.1 s.2.2
  obtain ⟨M', _, _, h, e, hcomp⟩ := exists_elementary_sandwich hg
  exact ⟨⟨⟨N, inferInstance⟩, ⟨⟨M', inferInstance⟩, inferInstance,
    (e.theory_model_iff _).mp s.2.2⟩, g, h, ⟨e, inferInstance, hNT, hcomp⟩⟩⟩
/-- **Converse Step of the Chang–Łoś–Suszko Theorem**: if `T` is preserved under direct limits of
$\mathbb{N}$-chains of nonempty models in `Type (max u v w)`, then every nonempty model of
`forallExistsConsequences T` in `Type (max u v w)` models `T`. -/
theorem model_of_model_forallExistsConsequences_of_nat_chain {T : L.Theory}
    (hNat : ∀ (G : ℕ → Type (max u v w)) [∀ k, L.Structure (G k)] [∀ k, Nonempty (G k)]
      [∀ k, G k ⊨ T] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
      [DirectedSystem G fun i j h ↦ f i j h], Language.DirectLimit G f ⊨ T)
    (M₀ : Type (max u v w)) [L.Structure M₀] [Nonempty M₀]
    (hM₀ : M₀ ⊨ forallExistsConsequences T) : M₀ ⊨ T := by
  let seq : ℕ → SandwichState.{u, v, w} T := fun k ↦
    Nat.rec ⟨⟨M₀, inferInstance⟩, inferInstance, hM₀⟩ (fun _ s ↦ (sandwichStepPkg s).2.1) k
  let MSeq (k : ℕ) : Type (max u v w) := (seq k).1
  let _ (k : ℕ) : L.Structure (MSeq k) := (seq k).1.str
  let NSeq (k : ℕ) : Type (max u v w) := (sandwichStepPkg (seq k)).1
  let _ (k : ℕ) : L.Structure (NSeq k) := (sandwichStepPkg (seq k)).1.str
  have _ (k : ℕ) : Nonempty (NSeq k) := (sandwichStepPkg (seq k)).2.2.2.2.2.1
  have _ (k : ℕ) : NSeq k ⊨ T := (sandwichStepPkg (seq k)).2.2.2.2.2.2.1
  let gSeq (k : ℕ) : MSeq k ↪[L] NSeq k := (sandwichStepPkg (seq k)).2.2.1
  let hSeq (k : ℕ) : NSeq k ↪[L] MSeq (k + 1) := (sandwichStepPkg (seq k)).2.2.2.1
  let eSeq (k : ℕ) : MSeq k ↪ₑ[L] MSeq (k + 1) := (sandwichStepPkg (seq k)).2.2.2.2.1
  have hcompSeq (k : ℕ) : (hSeq k).comp (gSeq k) = (eSeq k).toEmbedding :=
    (sandwichStepPkg (seq k)).2.2.2.2.2.2.2
  let fM (i j : ℕ) (hij : i ≤ j) : MSeq i ↪[L] MSeq j :=
    (natElementaryChain eSeq i j hij).toEmbedding
  let stepN (k : ℕ) : NSeq k ↪[L] NSeq (k + 1) := (gSeq (k + 1)).comp (hSeq k)
  let fN : ∀ i j, i ≤ j → NSeq i ↪[L] NSeq j := DirectedSystem.natLERec stepN
  have hfN_step (k : ℕ) (y : NSeq k) : fN k (k + 1) (Nat.le_succ k) y = stepN k y := by
    simpa only [fN, Nat.leRecOn_succ le_rfl, Nat.leRecOn_self] using
      congrFun (DirectedSystem.coe_natLERec stepN k (k + 1) (Nat.le_succ k)) y
  let uMap (k : ℕ) : MSeq k ↪[L] Language.DirectLimit NSeq fN :=
    (Language.DirectLimit.of L ℕ NSeq fN k).comp (gSeq k)
  have hu_step (k : ℕ) (x : MSeq k) : uMap (k + 1) (eSeq k x) = uMap k x := by
    have hgx : hSeq k (gSeq k x) = eSeq k x := DFunLike.congr_fun (hcompSeq k) x
    dsimp only [uMap, Embedding.comp_apply]; rw [← hgx]
    change Language.DirectLimit.of L ℕ NSeq fN (k + 1) (stepN k (gSeq k x)) = _
    rw [← hfN_step k (gSeq k x), Language.DirectLimit.of_f]
  have hu_compat (i j : ℕ) (hij : i ≤ j) (x : MSeq i) : uMap j (fM i j hij x) = uMap i x := by
    induction j with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; simp [fM]
    | succ j ih =>
      by_cases hij' : i ≤ j
      · have hsucc : fM i (j + 1) hij x = eSeq j (fM i j hij' x) := by
          dsimp only [fM]; rw [natElementaryChain_succ eSeq hij']; rfl
        rw [hsucc, hu_step j, ih hij']
      · obtain rfl : i = j + 1 := by omega
        simp [fM]
  let liftM : Language.DirectLimit MSeq fM ↪[L] Language.DirectLimit NSeq fN :=
    Language.DirectLimit.lift L ℕ MSeq fM uMap hu_compat
  have hsurj : Function.Surjective liftM := fun z ↦
    Language.DirectLimit.inductionOn z fun k y ↦
      ⟨Language.DirectLimit.of L ℕ MSeq fM (k + 1) (hSeq k y), by
        rw [Language.DirectLimit.lift_of]; dsimp only [uMap, Embedding.comp_apply]
        change Language.DirectLimit.of L ℕ NSeq fN (k + 1) (stepN k y) = _
        rw [← hfN_step k y, Language.DirectLimit.of_f]⟩
  let iso : Language.DirectLimit MSeq fM ≃[L] Language.DirectLimit NSeq fN :=
    ⟨_root_.Equiv.ofBijective liftM ⟨liftM.injective, hsurj⟩, liftM.map_fun', liftM.map_rel'⟩
  have _ : Language.DirectLimit NSeq fN ⊨ T := hNat NSeq fN
  have hLimM : Language.DirectLimit MSeq fM ⊨ T := StrongHomClass.theory_model iso.symm
  exact ((Language.DirectLimit.ofElementary L ℕ MSeq (natElementaryChain eSeq) 0).theory_model_iff
    T).mpr hLimM
private lemma nat_chain_of_substructure_chain {T : L.Theory}
    (hSub : ∀ (ι : Type (max u v w)) [LinearOrder ι] [Nonempty ι]
      (M : Type (max u v w)) [L.Structure M] (S : ι →o L.Substructure M),
      (∀ i, Nonempty (S i)) → (∀ i, S i ⊨ T) → (⨆ i, S i : L.Substructure M) ⊨ T) :
    ∀ (G : ℕ → Type (max u v w)) [∀ k, L.Structure (G k)] [∀ k, Nonempty (G k)] [∀ k, G k ⊨ T]
      (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
      Language.DirectLimit G f ⊨ T := by
  intro G _ hGne hGT f _; let ι : Type (max u v w) := ULift.{max u v w} ℕ
  let _ : LinearOrder ι := LinearOrder.lift' ULift.down ULift.down_injective
  let _ : Nonempty ι := ⟨⟨0⟩⟩; let G' (i : ι) : Type (max u v w) := G i.down
  let f' (i j : ι) (hij : i ≤ j) : G' i ↪[L] G' j := f i.down j.down hij
  let _ : DirectedSystem G' fun i j h ↦ f' i j h :=
    { map_self := fun {_} x ↦ DirectedSystem.map_self (f := fun i j h ↦ (f i j h : G i → G j)) x
      map_map := fun {_ _ _} h₁ h₂ x ↦
        DirectedSystem.map_map (f := fun i j h ↦ (f i j h : G i → G j)) h₁ h₂ x }
  let S : ι →o L.Substructure (Language.DirectLimit G' f') :=
    { toFun := fun i ↦ (Language.DirectLimit.of L ι G' f' i).toHom.range
      monotone' := fun i j hij _ ⟨x, hx⟩ ↦
        ⟨f' i j hij x, (Language.DirectLimit.of_f (hij := hij)).trans hx⟩ }
  have hSne (i : ι) : Nonempty (S i) :=
    let ⟨x₀⟩ := hGne i.down; ⟨⟨Language.DirectLimit.of L ι G' f' i x₀, x₀, rfl⟩⟩
  have hST (i : ι) : S i ⊨ T := by
    have _ : G' i ⊨ T := hGT i.down
    exact StrongHomClass.theory_model (Language.DirectLimit.of L ι G' f' i).equivRange
  have hTopEq : (⨆ i, S i : L.Substructure (Language.DirectLimit G' f')) = ⊤ :=
    Language.DirectLimit.iSup_range_of_eq_top
  have _ : (⊤ : L.Substructure (Language.DirectLimit G' f')) ⊨ T := hTopEq ▸ hSub ι _ S hSne hST
  have _ : Language.DirectLimit G' f' ⊨ T := StrongHomClass.theory_model
    (Substructure.topEquiv (L := L) (M := Language.DirectLimit G' f'))
  let toG : Language.DirectLimit G' f' ↪[L] Language.DirectLimit G f :=
    Language.DirectLimit.lift L ι G' f' (fun i ↦ Language.DirectLimit.of L ℕ G f i.down)
      (fun i j hij _ ↦ Language.DirectLimit.of_f (ι := ℕ) (G := G) (f := f) (hij := hij))
  have hsurj : Function.Surjective toG := fun z ↦
    Language.DirectLimit.inductionOn z fun k x ↦ ⟨Language.DirectLimit.of L ι G' f' ⟨k⟩ x, rfl⟩
  let iso : Language.DirectLimit G' f' ≃[L] Language.DirectLimit G f :=
    ⟨_root_.Equiv.ofBijective toG ⟨toG.injective, hsurj⟩, toG.map_fun', toG.map_rel'⟩
  exact StrongHomClass.theory_model iso
private lemma directLimit_models_forallExistsConsequences (T : L.Theory)
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (G : ι → Type (max u v w)) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)] [∀ i, G i ⊨ T]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h] :
    Nonempty (Language.DirectLimit G f) ∧ Language.DirectLimit G f ⊨ forallExistsConsequences T :=
  let ⟨i₀⟩ := ‹Nonempty ι›; let ⟨x₀⟩ := ‹∀ i, Nonempty (G i)› i₀
  ⟨⟨Language.DirectLimit.of L ι G f i₀ x₀⟩,
    (isForallExistsTheory_forallExistsConsequences T).model_directLimit f
      (hG := fun _ ↦ model_forallExistsConsequences_of_model)⟩
/-- Chain-union preservation via `Language.DirectLimit` is equivalent to preservation under unions
`⨆ i, S i` of nonempty linearly ordered substructure chains `S : ι →o L.Substructure M`. -/
theorem isPreservedByChainUnions_iff_substructure_chain {T : L.Theory} :
    IsPreservedByChainUnions.{u, v, w} T ↔
      ∀ (ι : Type (max u v w)) [LinearOrder ι] [Nonempty ι]
        (M : Type (max u v w)) [L.Structure M] (S : ι →o L.Substructure M),
        (∀ i, Nonempty (S i)) → (∀ i, S i ⊨ T) → (⨆ i, S i : L.Substructure M) ⊨ T := by
  refine ⟨fun hLim ι _ _ M _ S hSne hST ↦ ?_, fun hSub ι _ _ G _ _ _ f _ ↦ ?_⟩
  · have _ : ∀ i, Nonempty (S i) := hSne; have _ : ∀ i, S i ⊨ T := hST
    have _ : Language.DirectLimit (fun i ↦ S i)
        (fun _ _ h ↦ Substructure.inclusion (S.monotone h)) ⊨ T :=
      hLim ι (fun i ↦ S i) (fun _ _ h ↦ Substructure.inclusion (S.monotone h))
    exact StrongHomClass.theory_model (chainDirectLimitEquiv S)
  · obtain ⟨_, hLimFE⟩ := directLimit_models_forallExistsConsequences T G f
    exact model_of_model_forallExistsConsequences_of_nat_chain
      (nat_chain_of_substructure_chain hSub) (Language.DirectLimit G f) hLimFE
/-- Chain-union preservation across all nonempty linear orders in `Type (max u v w)` is equivalent
to preservation under $\mathbb{N}$-chains in `Type (max u v w)`. -/
theorem isPreservedByChainUnions_iff_nat_chain {T : L.Theory} :
    IsPreservedByChainUnions.{u, v, w} T ↔
      ∀ (G : ℕ → Type (max u v w)) [∀ k, L.Structure (G k)] [∀ k, Nonempty (G k)] [∀ k, G k ⊨ T]
        (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
        Language.DirectLimit G f ⊨ T := by
  refine ⟨fun hLim ↦ nat_chain_of_substructure_chain
    (isPreservedByChainUnions_iff_substructure_chain.mp hLim), fun hNat ι _ _ G _ _ _ f _ ↦ ?_⟩
  obtain ⟨_, hLimFE⟩ := directLimit_models_forallExistsConsequences T G f
  exact model_of_model_forallExistsConsequences_of_nat_chain hNat (Language.DirectLimit G f) hLimFE
/-- Chain-union preservation in `Type (max u v w)` holds if and only if every nonempty model of
`forallExistsConsequences T` in `Type (max u v w)` models `T`. -/
theorem isPreservedByChainUnions_iff_forallExistsConsequences {T : L.Theory} :
    IsPreservedByChainUnions.{u, v, w} T ↔
      ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M],
        M ⊨ forallExistsConsequences T → M ⊨ T := by
  rw [isPreservedByChainUnions_iff_nat_chain]
  refine ⟨fun hNat M _ _ ↦ model_of_model_forallExistsConsequences_of_nat_chain hNat M,
    fun hFE G _ _ _ f _ ↦ ?_⟩
  obtain ⟨_, hLimFE⟩ := directLimit_models_forallExistsConsequences T G f
  exact hFE (Language.DirectLimit G f) hLimFE
/-- **Chang–Łoś–Suszko Theorem**: `T` is preserved by unions of chains in `Type (max u v w)` if
and only if `T` is semantically equivalent on all nonempty `L`-structures in `Type (max u v w)` to
some $\forall\exists$ theory `T'`. -/
theorem chang_los_suszko_iff {T : L.Theory} :
    IsPreservedByChainUnions.{u, v, w} T ↔ ∃ T' : L.Theory, IsForallExistsTheory T' ∧
      ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T' := by
  refine ⟨fun hPres ↦ ⟨forallExistsConsequences T, isForallExistsTheory_forallExistsConsequences T,
    fun M _ _ ↦ ⟨fun _ ↦ model_forallExistsConsequences_of_model,
      isPreservedByChainUnions_iff_forallExistsConsequences.mp hPres M⟩⟩,
    fun ⟨T', hT'FE, hiff⟩ ι _ _ G _ _ hGT f _ ↦ ?_⟩
  have _ : ∀ i, G i ⊨ T' := fun i ↦ (hiff (G i)).mp (hGT i)
  obtain ⟨_, _⟩ := directLimit_models_forallExistsConsequences T G f
  exact (hiff (Language.DirectLimit G f)).mpr (hT'FE.model_directLimit f)
private lemma models_iff_of_ulift_max {T₁ T₂ : L.Theory}
    (hmax : ∀ (M₀ : Type (max u v w)) [L.Structure M₀] [Nonempty M₀], M₀ ⊨ T₁ ↔ M₀ ⊨ T₂)
    (M : Type w') [L.Structure M] [Nonempty M] : M ⊨ T₁ ↔ M ⊨ T₂ := by
  have hbase (N₀ : Type (max u v)) [L.Structure N₀] [hne : Nonempty N₀] : N₀ ⊨ T₁ ↔ N₀ ⊨ T₂ := by
    let _ : L.Structure (ULift.{w} N₀) := L.uliftStructure N₀
    let iso := L.uliftStructureEquiv.{u, v, max u v, w} N₀
    obtain ⟨x₀⟩ := hne; have _ : Nonempty (ULift.{w} N₀) := ⟨ULift.up x₀⟩
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have _ : ULift.{w} N₀ ⊨ T₁ := StrongHomClass.theory_model iso
      have _ : ULift.{w} N₀ ⊨ T₂ := (hmax (ULift.{w} N₀)).mp inferInstance
      exact StrongHomClass.theory_model iso.symm
    · have _ : ULift.{w} N₀ ⊨ T₂ := StrongHomClass.theory_model iso
      have _ : ULift.{w} N₀ ⊨ T₁ := (hmax (ULift.{w} N₀)).mpr inferInstance
      exact StrongHomClass.theory_model iso.symm
  have hdir {A B : L.Theory}
      (hAB : ∀ (N₀ : Type (max u v)) [L.Structure N₀] [Nonempty N₀], N₀ ⊨ A → N₀ ⊨ B)
      (hMA : M ⊨ A) : M ⊨ B := ⟨fun φ hφB ↦ by
    by_contra hnotφ
    have _ : M ⊨ A ∪ {φ.not} :=
      hMA.union (Theory.model_singleton_iff.mpr ((Sentence.realize_not M).mpr hnotφ))
    obtain ⟨N₀⟩ := Theory.Model.isSatisfiable (T := A ∪ {φ.not}) M
    have hN₀B : (N₀ : Type (max u v)) ⊨ B := hAB N₀ (N₀.is_model.mono Set.subset_union_left)
    exact ((Sentence.realize_not N₀).mp
      (Theory.realize_sentence_of_mem (A ∪ {φ.not}) (Set.mem_union_right _ rfl)))
      (hN₀B.realize_of_mem φ hφB)⟩
  exact ⟨hdir fun N₀ _ _ ↦ (hbase N₀).mp, hdir fun N₀ _ _ ↦ (hbase N₀).mpr⟩
/-- Universe-unrestricted transfer: if `T` is preserved by unions of chains in `Type (max u v w)`,
then `T` and `forallExistsConsequences T` share the same nonempty models in every `Type w'`. -/
theorem models_forallExistsConsequences_any_universe {T : L.Theory}
    (hPres : IsPreservedByChainUnions.{u, v, w} T) (M : Type w') [L.Structure M] [Nonempty M] :
    M ⊨ T ↔ M ⊨ forallExistsConsequences T :=
  models_iff_of_ulift_max
    (fun M₀ _ _ ↦ ⟨fun _ ↦ model_forallExistsConsequences_of_model,
      isPreservedByChainUnions_iff_forallExistsConsequences.mp hPres M₀⟩) M
/-- Cross-universe **Chang–Łoś–Suszko Theorem**: `T` is preserved by unions of chains in
`Type (max u v w)` if and only if `T` is semantically equivalent on all nonempty `L`-structures in
`Type (max u v w')` to some $\forall\exists$ theory `T'`. -/
theorem chang_los_suszko_any_universe_iff {T : L.Theory} :
    IsPreservedByChainUnions.{u, v, w} T ↔ ∃ T' : L.Theory, IsForallExistsTheory T' ∧
      ∀ (M : Type (max u v w')) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T' :=
  ⟨fun hPres ↦ ⟨forallExistsConsequences T, isForallExistsTheory_forallExistsConsequences T,
    fun M _ _ ↦ models_forallExistsConsequences_any_universe hPres M⟩,
    fun ⟨T', hT'FE, hiff⟩ ↦ chang_los_suszko_iff.mpr
      ⟨T', hT'FE, fun M _ _ ↦ models_iff_of_ulift_max hiff M⟩⟩
/-- Five-way **Chang–Łoś–Suszko** equivalence (`List.TFAE`). -/
theorem chang_los_suszko_tfae (T : L.Theory) : List.TFAE
    [IsPreservedByChainUnions.{u, v, w} T,
     ∀ (ι : Type (max u v w)) [LinearOrder ι] [Nonempty ι] (M : Type (max u v w)) [L.Structure M]
       (S : ι →o L.Substructure M),
       (∀ i, Nonempty (S i)) → (∀ i, S i ⊨ T) → (⨆ i, S i : L.Substructure M) ⊨ T,
     ∀ (G : ℕ → Type (max u v w)) [∀ k, L.Structure (G k)] [∀ k, Nonempty (G k)] [∀ k, G k ⊨ T]
       (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
       Language.DirectLimit G f ⊨ T,
     ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M],
       M ⊨ forallExistsConsequences T → M ⊨ T,
     ∃ T' : L.Theory, IsForallExistsTheory T' ∧
       ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T'] := by
  tfae_have 1 ↔ 2 := isPreservedByChainUnions_iff_substructure_chain
  tfae_have 1 ↔ 3 := isPreservedByChainUnions_iff_nat_chain
  tfae_have 1 ↔ 4 := isPreservedByChainUnions_iff_forallExistsConsequences
  tfae_have 1 ↔ 5 := chang_los_suszko_iff
  tfae_finish
end ChangLosSuszko

/-! ### 5. The Tarski–Vaught test -/

section TarskiVaughtTest
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] (N : L.Substructure M)
/-- **Tarski–Vaught Test**: if `N : L.Substructure M` witnesses inside `N` every one-variable
existential bounded formula over `N` satisfied in `M`, then `N` is elementary in `M`. -/
theorem tarskiVaughtTest
    (htv : ∀ (n : ℕ) (A : L.BoundedFormula Empty (n + 1)) (a : Fin n → N),
      (∃ x : M, A.Realize default (Fin.snoc (((↑) : N → M) ∘ a) x)) →
        ∃ a₀ : N, A.Realize default (Fin.snoc (((↑) : N → M) ∘ a) (a₀ : M))) :
    N.IsElementary := N.isElementary_of_exists fun n A a x hx ↦ htv n A a ⟨x, hx⟩
/-- Promotes `N : L.Substructure M` satisfying the Tarski–Vaught test to `N ↪ₑ[L] M`. -/
def elementaryEmbeddingOfTarskiVaught
    (htv : ∀ (n : ℕ) (A : L.BoundedFormula Empty (n + 1)) (a : Fin n → N),
      (∃ x : M, A.Realize default (Fin.snoc (((↑) : N → M) ∘ a) x)) →
        ∃ a₀ : N, A.Realize default (Fin.snoc (((↑) : N → M) ∘ a) (a₀ : M))) : N ↪ₑ[L] M :=
  (ElementarySubstructure.mk N (tarskiVaughtTest N htv)).subtype
/-- Evaluating `elementaryEmbeddingOfTarskiVaught` agrees with subtype coercion `(↑) : N → M`. -/
@[simp, grind =] theorem elementaryEmbeddingOfTarskiVaught_apply
    (htv : ∀ (n : ℕ) (A : L.BoundedFormula Empty (n + 1)) (a : Fin n → N),
      (∃ x : M, A.Realize default (Fin.snoc (((↑) : N → M) ∘ a) x)) →
        ∃ a₀ : N, A.Realize default (Fin.snoc (((↑) : N → M) ∘ a) (a₀ : M))) (x : N) :
    elementaryEmbeddingOfTarskiVaught N htv x = (x : M) := rfl
/-- Bidirectional **Tarski–Vaught Test** for `N : L.Substructure M`. -/
theorem isElementary_iff_tarskiVaught :
    N.IsElementary ↔ ∀ (n : ℕ) (A : L.BoundedFormula Empty (n + 1)) (a : Fin n → N),
      (∃ x : M, A.Realize default (Fin.snoc (((↑) : N → M) ∘ a) x)) →
        ∃ a₀ : N, A.Realize default (Fin.snoc (((↑) : N → M) ∘ a) (a₀ : M)) := by
  refine ⟨fun hEl n A a ⟨x, hx⟩ ↦ ?_, tarskiVaughtTest N⟩
  let E : L.ElementarySubstructure M := ⟨N, hEl⟩
  have hExM : A.ex.Realize (E.subtype ∘ (default : Empty → N)) (E.subtype ∘ a) := by
    rw [Unique.eq_default (E.subtype ∘ (default : Empty → N)), BoundedFormula.realize_ex]
    exact ⟨x, hx⟩
  obtain ⟨a₀, ha₀⟩ :=
    BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula A.ex default a).mp hExM)
  have hM := (E.subtype.map_boundedFormula A default (Fin.snoc a a₀)).mpr ha₀
  exact ⟨a₀, by rwa [Unique.eq_default (E.subtype ∘ (default : Empty → N)), Fin.comp_snoc] at hM⟩
/-- Parameterized refutation form of the Tarski–Vaught test. -/
theorem not_isElementary_of_exists_realize_not {α : Type*} {N : L.Substructure M}
    (φ : L.BoundedFormula α 1) (a : α → N) (hex : ∃ x : M, φ.Realize ((↑) ∘ a) ![x])
    (hnone : ∀ a₀ : N, ¬ φ.Realize ((↑) ∘ a) ![(a₀ : M)]) : ¬ N.IsElementary := fun hEl ↦ by
  let E : L.ElementarySubstructure M := ⟨N, hEl⟩; obtain ⟨x, hx⟩ := hex
  have hsnocM : Fin.snoc (default : Fin 0 → M) x = ![x] :=
    funext fun i ↦ by rcases Fin.eq_zero i with rfl; rfl
  have hExM : φ.ex.Realize (E.subtype ∘ a) (E.subtype ∘ (default : Fin 0 → N)) := by
    rw [Unique.eq_default (E.subtype ∘ (default : Fin 0 → N)), BoundedFormula.realize_ex]
    exact ⟨x, hsnocM.symm ▸ hx⟩
  obtain ⟨a₀, ha₀⟩ :=
    BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula φ.ex a default).mp hExM)
  have hM := (E.subtype.map_boundedFormula φ a (Fin.snoc default a₀)).mpr ha₀
  have hsnocN : E.subtype ∘ Fin.snoc (default : Fin 0 → N) a₀ = ![(a₀ : M)] :=
    funext fun i ↦ by rcases Fin.eq_zero i with rfl; rfl
  exact hnone a₀ (hsnocN ▸ hM)
end TarskiVaughtTest
end Papers.arxiv_2508_15511
