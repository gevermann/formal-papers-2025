module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Ginsburg and Bill Sands,
   "Cutsets in ${\mathcal P}(X)$", arXiv:2508.10221 (v1), https://arxiv.org/abs/2508.10221v1.
   Original paper copyright (c) 2025 John Ginsburg and Bill Sands, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Order.Chain.Cutset
public import PaperLib.SetTheory.Cardinal.EndExtensionLex
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Core Definitions for Cutsets in $\mathcal{P}(X)$ (`arXiv:2508.10221v1`)

This module defines the paper-specific objects and recalls canonical upstream carriers inside
`namespace Papers.arxiv_2508_10221` for John Ginsburg and Bill Sands,
*Cutsets in $\mathcal{P}(X)$* (`arXiv:2508.10221v1`), under standard Lean axioms.

## Main declarations

- Upstream carrier recalls (`Order.IsCutset`, `Order.IsNontrivialCutset`, `Set.maxChainAtom`,
  `Set.maxChainPred`, and `Order.EndExtensionLex`):
  - `Papers.arxiv_2508_10221.IsCutset`
  - `Papers.arxiv_2508_10221.IsNontrivialCutset`
  - `Papers.arxiv_2508_10221.maxChainAtom`
  - `Papers.arxiv_2508_10221.maxChainPred`
  - `Papers.arxiv_2508_10221.OrdinalFuncTree`
  - `Papers.arxiv_2508_10221.ordinalFuncDenseSubtree`
- Paper-specific constructions:
  - `Papers.arxiv_2508_10221.ordinalCutChain`: the maximal chain $\mathcal{C}_A$ in
    $\mathcal{P}(\kappa)$ from Lemma 1.
  - `Papers.arxiv_2508_10221.leastPowGt`: the least cardinal $\lambda$ satisfying
    $\kappa^\lambda > \kappa$ from the proof of Lemma 3(a).
  - `Papers.arxiv_2508_10221.jumpFilledStep` and `Papers.arxiv_2508_10221.jumpFilledChain`:
    rational jump-filling of a maximal chain in $\mathcal{P}(X \times \mathbb{Q})$ for the
    Section 2 Remark.
  - `Papers.arxiv_2508_10221.pairCutset`: the two-point cutset $\mathcal{C}_{x, y}$ from
    Section 3 (Theorem 3).
-/

public section

namespace Papers.arxiv_2508_10221

universe u

open Cardinal Set

/-! ### 1. Canonical Upstream Carrier Recalls -/

/-- A subset `C` of a preorder `P` is a *cutset* if `C` meets every maximal chain of `P`. -/
abbrev IsCutset {P : Type*} [LE P] (C : Set P) : Prop :=
  Order.IsCutset C

/-- A subset `C` of a bounded order `P` is a *non-trivial cutset* if `C` is a cutset containing
neither `⊤` nor `⊥`. -/
abbrev IsNontrivialCutset {P : Type*} [LE P] [BoundedOrder P] (C : Set P) : Prop :=
  Order.IsNontrivialCutset C

/-- Minimal member `M(x) = ⋂₀ {A ∈ M | x ∈ A}` of a family `M` containing `x`. -/
abbrev maxChainAtom {X : Type u} (M : Set (Set X)) (x : X) : Set X :=
  Set.maxChainAtom M x

/-- Immediate predecessor `U(x) = ⋃₀ {B ∈ M | x ∉ B}` of `maxChainAtom M x`. -/
abbrev maxChainPred {X : Type u} (M : Set (Set X)) (x : X) : Set X :=
  Set.maxChainPred M x

/-! ### 2. Lemma 1 Initial-Ordinal Cut Chains -/

/-- Given `A : Set κ.ord.ToType`, `ordinalCutChain A` is the chain
`{∅, Set.univ} ∪ {A \ Set.Iio α | α} ∪ {A ∪ Set.Iio α | α}` in `Set κ.ord.ToType`. -/
@[expose] noncomputable def ordinalCutChain {κ : Cardinal.{u}} (A : Set κ.ord.ToType) :
    Set (Set κ.ord.ToType) :=
  {∅, Set.univ} ∪ Set.range (fun α : κ.ord.ToType ↦ A \ Set.Iio α) ∪
    Set.range (fun α : κ.ord.ToType ↦ A ∪ Set.Iio α)

/-- Definitional unfolding of `ordinalCutChain`. -/
theorem ordinalCutChain_def {κ : Cardinal.{u}} (A : Set κ.ord.ToType) :
    ordinalCutChain A =
      {∅, Set.univ} ∪ Set.range (fun α : κ.ord.ToType ↦ A \ Set.Iio α) ∪
        Set.range (fun α : κ.ord.ToType ↦ A ∪ Set.Iio α) :=
  rfl

@[simp, grind =]
theorem mem_ordinalCutChain_iff {κ : Cardinal.{u}} {A S : Set κ.ord.ToType} :
    S ∈ ordinalCutChain A ↔
      S = ∅ ∨ S = Set.univ ∨ (∃ α : κ.ord.ToType, S = A \ Set.Iio α) ∨
        (∃ α : κ.ord.ToType, S = A ∪ Set.Iio α) := by
  simp [ordinalCutChain_def, eq_comm, or_assoc]

/-! ### 3. Lemma 3(a) Least Exponent and Ordinal Function Tree -/

/-- For a cardinal `κ`, `leastPowGt κ` is `sInf {μ | κ < κ ^ μ}`, the smallest cardinal exponent
`μ` such that `κ < κ ^ μ`. -/
@[expose] noncomputable def leastPowGt (κ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {μ : Cardinal.{u} | κ < κ ^ μ}

/-- Definitional unfolding of `leastPowGt`. -/
theorem leastPowGt_def (κ : Cardinal.{u}) :
    leastPowGt κ = sInf {μ : Cardinal.{u} | κ < κ ^ μ} :=
  rfl

/-- The extension-lexicographically ordered ordinal function tree
$T = (\bigcup_{\alpha < \lambda} \kappa^\alpha) \cup \kappa^\lambda$ for
$\lambda = \mathrm{leastPowGt}(\kappa)$, instantiated via `Order.EndExtensionLex`. -/
abbrev OrdinalFuncTree (κ : Cardinal.{u}) : Type u :=
  Order.EndExtensionLex (WithTop (leastPowGt κ).ord.ToType) κ.ord.ToType

/-- The bounded-length dense subtree $D = \bigcup_{\alpha < \lambda} \kappa^\alpha$ inside
`OrdinalFuncTree κ`. -/
noncomputable abbrev ordinalFuncDenseSubtree (κ : Cardinal.{u}) : Set (OrdinalFuncTree κ) :=
  Order.EndExtensionLex.boundedSubtree (leastPowGt κ).ord.ToType κ.ord.ToType

/-! ### 4. Section 2 Remark Rational Jump-Filling -/

/-- Given `M : Set (Set X)`, `x : X`, and `q : ℚ`, `jumpFilledStep M x q` is the subset
`(maxChainPred M x ×ˢ Set.univ) ∪ ({x} ×ˢ Set.Iio q)` of `X × ℚ`. -/
@[expose] def jumpFilledStep {X : Type u} (M : Set (Set X)) (x : X) (q : ℚ) : Set (X × ℚ) :=
  (maxChainPred M x ×ˢ Set.univ) ∪ ({x} ×ˢ Set.Iio q)

/-- Definitional unfolding of `jumpFilledStep`. -/
theorem jumpFilledStep_def {X : Type u} (M : Set (Set X)) (x : X) (q : ℚ) :
    jumpFilledStep M x q = (maxChainPred M x ×ˢ Set.univ) ∪ ({x} ×ˢ Set.Iio q) :=
  rfl

@[simp, grind =]
theorem mem_jumpFilledStep_iff {X : Type u} {M : Set (Set X)} {x : X} {q : ℚ} {p : X × ℚ} :
    p ∈ jumpFilledStep M x q ↔ p.1 ∈ maxChainPred M x ∨ p.1 = x ∧ p.2 < q := by
  simp only [jumpFilledStep_def, mem_union, mem_prod, mem_univ, and_true, mem_singleton_iff,
    mem_Iio]

/-- Given `M : Set (Set X)`, `jumpFilledChain M` is the family of cylinders `A ×ˢ Set.univ` for
`A ∈ M` together with the rational interpolation steps `jumpFilledStep M x q`. -/
@[expose] def jumpFilledChain {X : Type u} (M : Set (Set X)) : Set (Set (X × ℚ)) :=
  (fun A : Set X ↦ A ×ˢ (Set.univ : Set ℚ)) '' M ∪
    Set.range (fun p : X × ℚ ↦ jumpFilledStep M p.1 p.2)

/-- Definitional unfolding of `jumpFilledChain`. -/
theorem jumpFilledChain_def {X : Type u} (M : Set (Set X)) :
    jumpFilledChain M =
      (fun A : Set X ↦ A ×ˢ (Set.univ : Set ℚ)) '' M ∪
        Set.range (fun p : X × ℚ ↦ jumpFilledStep M p.1 p.2) :=
  rfl

@[simp, grind =]
theorem mem_jumpFilledChain_iff {X : Type u} {M : Set (Set X)} {S : Set (X × ℚ)} :
    S ∈ jumpFilledChain M ↔
      (∃ A ∈ M, A ×ˢ (Set.univ : Set ℚ) = S) ∨ ∃ x q, jumpFilledStep M x q = S := by
  simp [jumpFilledChain_def]

/-! ### 5. Section 3 Two-Point Cutsets -/

/-- For elements `x, y : X`, `pairCutset x y` is the family of subsets `S : Set X` whose
intersection with `{x, y}` has cardinality `1`. -/
@[expose] def pairCutset {X : Type u} (x y : X) : Set (Set X) :=
  {S : Set X | #(S ∩ {x, y} : Set X) = 1}

/-- Definitional unfolding of `pairCutset`. -/
theorem pairCutset_def {X : Type u} (x y : X) :
    pairCutset x y = {S : Set X | #(S ∩ {x, y} : Set X) = 1} :=
  rfl

@[simp, grind =]
theorem mem_pairCutset_iff {X : Type u} {x y : X} {S : Set X} :
    S ∈ pairCutset x y ↔ #(S ∩ {x, y} : Set X) = 1 :=
  Iff.rfl

end Papers.arxiv_2508_10221
