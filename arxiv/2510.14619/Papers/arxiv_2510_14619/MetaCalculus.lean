module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Ayhan, "Problems and Consequences of
   Bilateral Notions of (Meta-)Derivability", arXiv:2510.14619,
   https://arxiv.org/abs/2510.14619, DOI: https://doi.org/10.1007/s10670-025-01004-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Cslib.Logics.Propositional.Defs
public import Mathlib.Data.Set.Image
public import Papers.arxiv_2510_14619.Defs

/-! # Bilateral Meta-Sequent Calculus, Asymmetry, and Symmetry Restoration

Syntactic formalization of the doubly bilateral sequent calculus for conjunction and structural
coordination rules analyzed in Sections 3 and 4 of Sara Ayhan, *Problems and Consequences of
Bilateral Notions of (Meta-)Derivability* (`arXiv:2510.14619`, `paper.md:92–272`).

## Main definitions

- `MetaDerivation cfg init m`: derivation trees in the bilateral meta-sequent calculus with
  configuration `cfg : RuleConfig` and initial meta-sequent set `init : Set (MetaSequent Atom)`,
  instantiated as a `Cslib.Logic.InferenceSystem` via `MetaSystemTag`.

## Main results

- `derivable_asymmetricFull_iff_asymmetricS1` and `derivable_unifiedFull_iff_unifiedS12`: the 3
  dependency conjunction rules (`∧R₂ₐ⁺`, `∧R₂ᵦ⁺`, `∧R₃⁻`) are derivable from `S₁ₐ/S₁ᵦ` plus the 6
  pure rules, and the 3 `⚡` conjunction rules (`∧R_⚡⁺`, `∧R_⚡ₐ⁻`, `∧R_⚡ᵦ⁻`) are derivable from
  `S₂ₐ/S₂ᵦ` plus the 6 pure rules.
- `double_premises_only_double_conclusions`, `asymmetric_single_premises_reach_all_four`, and
  `asymmetric_not_dual_closed`: exact syntactic proof of the Section 3 asymmetry (`paper.md:125,
  150`) — from double-lined premises, only double-lined conclusions can be derived (for both `⊢⁺`
  and `⊢⁻`), whereas single-lined premises yield both single-lined and double-lined conclusions of
  both polarities, breaking bilateral `MetaSequent.dual` closure.
- `derivable_dual_iff_of_isSymmetric`: exact bilateral `MetaSequent.dual` equivariance for every
  symmetric rule configuration, covering both Option 1 (Section 4.3.1: `unifiedConjunction`,
  `unifiedS12`, `unifiedFull`) and Option 2 (Section 4.3.2: `independent`).
- `unifiedS12_dual_self_iff`: in Option 1 (`unifiedS12` / `unifiedFull`), every meta-sequent is
  interderivable with its bilateral dual (`paper.md:212,247`).
- `independent_preserves_line`, `independent_preserves_sign`, and
  `independent_rejects_coord_rules`: in Option 2 (`independent`, Section 4.3.2), both meta-line
  and polarity are invariant, restoring complete symmetry while rejecting all four coordination
  rules `S₁ₐ`, `S₁ᵦ`, `S₂ₐ`, `S₂ᵦ` (`paper.md:266–271`).
-/

public section

namespace Papers.arxiv_2510_14619

open Cslib.Logic Cslib.Logic.PL Cslib.Logic.InferenceSystem

universe u

/-- Derivation trees in the doubly bilateral meta-sequent calculus of Sections 3–4
(`paper.md:78–175, 244, 268`), parameterized by a `RuleConfig` and a set `init` of initial
meta-sequents. -/
inductive MetaDerivation {Atom : Type u} (cfg : RuleConfig) (init : Set (MetaSequent Atom)) :
    MetaSequent Atom → Type u where
  /-- Initial meta-sequent from `init`. -/
  | base {m : MetaSequent Atom} (h : m ∈ init) : MetaDerivation cfg init m
  /-- Pure rule `∧R₁⁺` (`paper.md:79`): single `⊢⁺ A`, single `⊢⁺ B` ⟹ single `⊢⁺ A ∧ B`. -/
  | andR1Pos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      MetaDerivation cfg init (.mkSingle ctx .pos A) →
      MetaDerivation cfg init (.mkSingle ctx .pos B) →
      MetaDerivation cfg init (.mkSingle ctx .pos (.and A B))
  /-- Pure rule `∧R₁ₐ⁻` (`paper.md:80`): single `⊢⁻ A` ⟹ single `⊢⁻ A ∧ B`. -/
  | andR1aNeg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      MetaDerivation cfg init (.mkSingle ctx .neg A) →
      MetaDerivation cfg init (.mkSingle ctx .neg (.and A B))
  /-- Pure rule `∧R₁ᵦ⁻` (`paper.md:80`): single `⊢⁻ B` ⟹ single `⊢⁻ A ∧ B`. -/
  | andR1bNeg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      MetaDerivation cfg init (.mkSingle ctx .neg B) →
      MetaDerivation cfg init (.mkSingle ctx .neg (.and A B))
  /-- Pure rule `∧R₃ₐ⁺` (`paper.md:115`): double `⊢⁺ A` ⟹ double `⊢⁺ A ∧ B`. -/
  | andR3aPos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      MetaDerivation cfg init (.mkDouble ctx .pos A) →
      MetaDerivation cfg init (.mkDouble ctx .pos (.and A B))
  /-- Pure rule `∧R₃ᵦ⁺` (`paper.md:115`): double `⊢⁺ B` ⟹ double `⊢⁺ A ∧ B`. -/
  | andR3bPos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      MetaDerivation cfg init (.mkDouble ctx .pos B) →
      MetaDerivation cfg init (.mkDouble ctx .pos (.and A B))
  /-- Pure rule `∧R₄⁻` (`paper.md:140`): double `⊢⁻ A`, double `⊢⁻ B` ⟹ double `⊢⁻ A ∧ B`. -/
  | andR4Neg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      MetaDerivation cfg init (.mkDouble ctx .neg A) →
      MetaDerivation cfg init (.mkDouble ctx .neg B) →
      MetaDerivation cfg init (.mkDouble ctx .neg (.and A B))
  /-- Dependency rule `∧R₂ₐ⁺` (`paper.md:107`): single `⊢⁻ A` ⟹ double `⊢⁺ A ∧ B`. -/
  | andR2aPos {ctx : BilateralCtx Atom} {A B : Proposition Atom} (h : cfg.allowDepAnd = true) :
      MetaDerivation cfg init (.mkSingle ctx .neg A) →
      MetaDerivation cfg init (.mkDouble ctx .pos (.and A B))
  /-- Dependency rule `∧R₂ᵦ⁺` (`paper.md:107`): single `⊢⁻ B` ⟹ double `⊢⁺ A ∧ B`. -/
  | andR2bPos {ctx : BilateralCtx Atom} {A B : Proposition Atom} (h : cfg.allowDepAnd = true) :
      MetaDerivation cfg init (.mkSingle ctx .neg B) →
      MetaDerivation cfg init (.mkDouble ctx .pos (.and A B))
  /-- Dependency rule `∧R₃⁻` (`paper.md:133`): single `⊢⁺ A`, single `⊢⁺ B` ⟹ double
  `⊢⁻ A ∧ B`. -/
  | andR3Neg {ctx : BilateralCtx Atom} {A B : Proposition Atom} (h : cfg.allowDepAnd = true) :
      MetaDerivation cfg init (.mkSingle ctx .pos A) →
      MetaDerivation cfg init (.mkSingle ctx .pos B) →
      MetaDerivation cfg init (.mkDouble ctx .neg (.and A B))
  /-- Problematic (`⚡`) rule `∧R_⚡⁺` (`paper.md:122`): double `⊢⁻ A`, double `⊢⁻ B` ⟹ single
  `⊢⁺ A ∧ B`. -/
  | andRZapPos {ctx : BilateralCtx Atom} {A B : Proposition Atom} (h : cfg.allowZapAnd = true) :
      MetaDerivation cfg init (.mkDouble ctx .neg A) →
      MetaDerivation cfg init (.mkDouble ctx .neg B) →
      MetaDerivation cfg init (.mkSingle ctx .pos (.and A B))
  /-- Problematic (`⚡`) rule `∧R_⚡ₐ⁻` (`paper.md:145`): double `⊢⁺ A` ⟹ single `⊢⁻ A ∧ B`. -/
  | andRZapANeg {ctx : BilateralCtx Atom} {A B : Proposition Atom} (h : cfg.allowZapAnd = true) :
      MetaDerivation cfg init (.mkDouble ctx .pos A) →
      MetaDerivation cfg init (.mkSingle ctx .neg (.and A B))
  /-- Problematic (`⚡`) rule `∧R_⚡ᵦ⁻` (`paper.md:145`): double `⊢⁺ B` ⟹ single `⊢⁻ A ∧ B`. -/
  | andRZapBNeg {ctx : BilateralCtx Atom} {A B : Proposition Atom} (h : cfg.allowZapAnd = true) :
      MetaDerivation cfg init (.mkDouble ctx .pos B) →
      MetaDerivation cfg init (.mkSingle ctx .neg (.and A B))
  /-- Structural coordination rule `S₁ₐ` (`paper.md:165`): single `⊢⁺ A` ⟹ double `⊢⁻ A`. -/
  | s1a {ctx : BilateralCtx Atom} {A : Proposition Atom} (h : cfg.allowS1 = true) :
      MetaDerivation cfg init (.mkSingle ctx .pos A) →
      MetaDerivation cfg init (.mkDouble ctx .neg A)
  /-- Structural coordination rule `S₁ᵦ` (`paper.md:165`): single `⊢⁻ A` ⟹ double `⊢⁺ A`. -/
  | s1b {ctx : BilateralCtx Atom} {A : Proposition Atom} (h : cfg.allowS1 = true) :
      MetaDerivation cfg init (.mkSingle ctx .neg A) →
      MetaDerivation cfg init (.mkDouble ctx .pos A)
  /-- Structural coordination rule `S₂ₐ` (`paper.md:172,244`): double `⊢⁺ A` ⟹ single `⊢⁻ A`. -/
  | s2a {ctx : BilateralCtx Atom} {A : Proposition Atom} (h : cfg.allowS2 = true) :
      MetaDerivation cfg init (.mkDouble ctx .pos A) →
      MetaDerivation cfg init (.mkSingle ctx .neg A)
  /-- Structural coordination rule `S₂ᵦ` (`paper.md:172,244`): double `⊢⁻ A` ⟹ single `⊢⁺ A`. -/
  | s2b {ctx : BilateralCtx Atom} {A : Proposition Atom} (h : cfg.allowS2 = true) :
      MetaDerivation cfg init (.mkDouble ctx .neg A) →
      MetaDerivation cfg init (.mkSingle ctx .pos A)

/-- Tag type identifying the bilateral meta-sequent system `(cfg, init)` for
`Cslib.Logic.InferenceSystem`. -/
inductive MetaSystemTag {Atom : Type u} (cfg : RuleConfig)
    (init : Set (MetaSequent Atom)) : Type where
  /-- Unique tag for `(cfg, init)`. -/
  | mk

/-- `Cslib.Logic.InferenceSystem` instance for the bilateral meta-sequent calculus. -/
instance instInferenceSystemMeta {Atom : Type u} (cfg : RuleConfig)
    (init : Set (MetaSequent Atom)) :
    InferenceSystem (MetaSystemTag cfg init) (MetaSequent Atom) where
  derivation m := MetaDerivation cfg init m

namespace MetaDerivation

variable {Atom : Type u}

/-- Monotonicity of meta-derivations in both rule enablement and initial meta-sequents. -/
def mono {cfg₁ cfg₂ : RuleConfig} {init₁ init₂ : Set (MetaSequent Atom)}
    (hDep : cfg₁.allowDepAnd = true → cfg₂.allowDepAnd = true)
    (hZap : cfg₁.allowZapAnd = true → cfg₂.allowZapAnd = true)
    (hS1 : cfg₁.allowS1 = true → cfg₂.allowS1 = true)
    (hS2 : cfg₁.allowS2 = true → cfg₂.allowS2 = true)
    (hInit : init₁ ⊆ init₂) :
    ∀ {m : MetaSequent Atom}, MetaDerivation cfg₁ init₁ m → MetaDerivation cfg₂ init₂ m
  | _, .base h => .base (hInit h)
  | _, .andR1Pos d₁ d₂ =>
    .andR1Pos (mono hDep hZap hS1 hS2 hInit d₁) (mono hDep hZap hS1 hS2 hInit d₂)
  | _, .andR1aNeg d => .andR1aNeg (mono hDep hZap hS1 hS2 hInit d)
  | _, .andR1bNeg d => .andR1bNeg (mono hDep hZap hS1 hS2 hInit d)
  | _, .andR3aPos d => .andR3aPos (mono hDep hZap hS1 hS2 hInit d)
  | _, .andR3bPos d => .andR3bPos (mono hDep hZap hS1 hS2 hInit d)
  | _, .andR4Neg d₁ d₂ =>
    .andR4Neg (mono hDep hZap hS1 hS2 hInit d₁) (mono hDep hZap hS1 hS2 hInit d₂)
  | _, .andR2aPos h d => .andR2aPos (hDep h) (mono hDep hZap hS1 hS2 hInit d)
  | _, .andR2bPos h d => .andR2bPos (hDep h) (mono hDep hZap hS1 hS2 hInit d)
  | _, .andR3Neg h d₁ d₂ =>
    .andR3Neg (hDep h) (mono hDep hZap hS1 hS2 hInit d₁) (mono hDep hZap hS1 hS2 hInit d₂)
  | _, .andRZapPos h d₁ d₂ =>
    .andRZapPos (hZap h) (mono hDep hZap hS1 hS2 hInit d₁) (mono hDep hZap hS1 hS2 hInit d₂)
  | _, .andRZapANeg h d => .andRZapANeg (hZap h) (mono hDep hZap hS1 hS2 hInit d)
  | _, .andRZapBNeg h d => .andRZapBNeg (hZap h) (mono hDep hZap hS1 hS2 hInit d)
  | _, .s1a h d => .s1a (hS1 h) (mono hDep hZap hS1 hS2 hInit d)
  | _, .s1b h d => .s1b (hS1 h) (mono hDep hZap hS1 hS2 hInit d)
  | _, .s2a h d => .s2a (hS2 h) (mono hDep hZap hS1 hS2 hInit d)
  | _, .s2b h d => .s2b (hS2 h) (mono hDep hZap hS1 hS2 hInit d)

/-! ### Derivability of Cross-Polarity Conjunction Rules from `S₁` and `S₂` -/

/-- `∧R₂ₐ⁺` is derivable from the pure rule `∧R₁ₐ⁻` followed by `S₁ᵦ` (and equally from `S₁ᵦ`
followed by `∧R₃ₐ⁺`). -/
def andR2aPos_of_s1 {cfg : RuleConfig} {init : Set (MetaSequent Atom)}
    (hS1 : cfg.allowS1 = true) {ctx : BilateralCtx Atom} {A B : Proposition Atom}
    (d : MetaDerivation cfg init (.mkSingle ctx .neg A)) :
    MetaDerivation cfg init (.mkDouble ctx .pos (.and A B)) :=
  .s1b hS1 (.andR1aNeg d)

/-- `∧R₂ᵦ⁺` is derivable from the pure rule `∧R₁ᵦ⁻` followed by `S₁ᵦ`. -/
def andR2bPos_of_s1 {cfg : RuleConfig} {init : Set (MetaSequent Atom)}
    (hS1 : cfg.allowS1 = true) {ctx : BilateralCtx Atom} {A B : Proposition Atom}
    (d : MetaDerivation cfg init (.mkSingle ctx .neg B)) :
    MetaDerivation cfg init (.mkDouble ctx .pos (.and A B)) :=
  .s1b hS1 (.andR1bNeg d)

/-- `∧R₃⁻` is derivable from the pure rule `∧R₁⁺` followed by `S₁ₐ`. -/
def andR3Neg_of_s1 {cfg : RuleConfig} {init : Set (MetaSequent Atom)}
    (hS1 : cfg.allowS1 = true) {ctx : BilateralCtx Atom} {A B : Proposition Atom}
    (d₁ : MetaDerivation cfg init (.mkSingle ctx .pos A))
    (d₂ : MetaDerivation cfg init (.mkSingle ctx .pos B)) :
    MetaDerivation cfg init (.mkDouble ctx .neg (.and A B)) :=
  .s1a hS1 (.andR1Pos d₁ d₂)

/-- `∧R_⚡⁺` is derivable from the pure rule `∧R₄⁻` followed by `S₂ᵦ`. -/
def andRZapPos_of_s2 {cfg : RuleConfig} {init : Set (MetaSequent Atom)}
    (hS2 : cfg.allowS2 = true) {ctx : BilateralCtx Atom} {A B : Proposition Atom}
    (d₁ : MetaDerivation cfg init (.mkDouble ctx .neg A))
    (d₂ : MetaDerivation cfg init (.mkDouble ctx .neg B)) :
    MetaDerivation cfg init (.mkSingle ctx .pos (.and A B)) :=
  .s2b hS2 (.andR4Neg d₁ d₂)

/-- `∧R_⚡ₐ⁻` is derivable from the pure rule `∧R₃ₐ⁺` followed by `S₂ₐ`. -/
def andRZapANeg_of_s2 {cfg : RuleConfig} {init : Set (MetaSequent Atom)}
    (hS2 : cfg.allowS2 = true) {ctx : BilateralCtx Atom} {A B : Proposition Atom}
    (d : MetaDerivation cfg init (.mkDouble ctx .pos A)) :
    MetaDerivation cfg init (.mkSingle ctx .neg (.and A B)) :=
  .s2a hS2 (.andR3aPos d)

/-- `∧R_⚡ᵦ⁻` is derivable from the pure rule `∧R₃ᵦ⁺` followed by `S₂ₐ`. -/
def andRZapBNeg_of_s2 {cfg : RuleConfig} {init : Set (MetaSequent Atom)}
    (hS2 : cfg.allowS2 = true) {ctx : BilateralCtx Atom} {A B : Proposition Atom}
    (d : MetaDerivation cfg init (.mkDouble ctx .pos B)) :
    MetaDerivation cfg init (.mkSingle ctx .neg (.and A B)) :=
  .s2a hS2 (.andR3bPos d)

/-- Eliminate `∧R₂ₐ⁺`, `∧R₂ᵦ⁺`, `∧R₃⁻` in favor of the pure rules plus `S₁ₐ`, `S₁ᵦ`. -/
def elimDepAnd_of_s1 {init : Set (MetaSequent Atom)} :
    ∀ {m : MetaSequent Atom},
      MetaDerivation .asymmetricFull init m → MetaDerivation .asymmetricS1 init m
  | _, .base h => .base h
  | _, .andR1Pos d₁ d₂ => .andR1Pos (elimDepAnd_of_s1 d₁) (elimDepAnd_of_s1 d₂)
  | _, .andR1aNeg d => .andR1aNeg (elimDepAnd_of_s1 d)
  | _, .andR1bNeg d => .andR1bNeg (elimDepAnd_of_s1 d)
  | _, .andR3aPos d => .andR3aPos (elimDepAnd_of_s1 d)
  | _, .andR3bPos d => .andR3bPos (elimDepAnd_of_s1 d)
  | _, .andR4Neg d₁ d₂ => .andR4Neg (elimDepAnd_of_s1 d₁) (elimDepAnd_of_s1 d₂)
  | _, .andR2aPos _ d => andR2aPos_of_s1 rfl (elimDepAnd_of_s1 d)
  | _, .andR2bPos _ d => andR2bPos_of_s1 rfl (elimDepAnd_of_s1 d)
  | _, .andR3Neg _ d₁ d₂ => andR3Neg_of_s1 rfl (elimDepAnd_of_s1 d₁) (elimDepAnd_of_s1 d₂)
  | _, .andRZapPos h _ _ => Bool.noConfusion h
  | _, .andRZapANeg h _ => Bool.noConfusion h
  | _, .andRZapBNeg h _ => Bool.noConfusion h
  | _, .s1a _ d => .s1a rfl (elimDepAnd_of_s1 d)
  | _, .s1b _ d => .s1b rfl (elimDepAnd_of_s1 d)
  | _, .s2a h _ => Bool.noConfusion h
  | _, .s2b h _ => Bool.noConfusion h

/-- Eliminate all 6 cross-polarity conjunction rules in favor of the 6 pure rules plus all 4
coordination rules `S₁ₐ`, `S₁ᵦ`, `S₂ₐ`, `S₂ᵦ`. -/
def elimCrossAnd_of_s12 {init : Set (MetaSequent Atom)} :
    ∀ {m : MetaSequent Atom},
      MetaDerivation .unifiedFull init m → MetaDerivation .unifiedS12 init m
  | _, .base h => .base h
  | _, .andR1Pos d₁ d₂ => .andR1Pos (elimCrossAnd_of_s12 d₁) (elimCrossAnd_of_s12 d₂)
  | _, .andR1aNeg d => .andR1aNeg (elimCrossAnd_of_s12 d)
  | _, .andR1bNeg d => .andR1bNeg (elimCrossAnd_of_s12 d)
  | _, .andR3aPos d => .andR3aPos (elimCrossAnd_of_s12 d)
  | _, .andR3bPos d => .andR3bPos (elimCrossAnd_of_s12 d)
  | _, .andR4Neg d₁ d₂ => .andR4Neg (elimCrossAnd_of_s12 d₁) (elimCrossAnd_of_s12 d₂)
  | _, .andR2aPos _ d => andR2aPos_of_s1 rfl (elimCrossAnd_of_s12 d)
  | _, .andR2bPos _ d => andR2bPos_of_s1 rfl (elimCrossAnd_of_s12 d)
  | _, .andR3Neg _ d₁ d₂ => andR3Neg_of_s1 rfl (elimCrossAnd_of_s12 d₁) (elimCrossAnd_of_s12 d₂)
  | _, .andRZapPos _ d₁ d₂ =>
    andRZapPos_of_s2 rfl (elimCrossAnd_of_s12 d₁) (elimCrossAnd_of_s12 d₂)
  | _, .andRZapANeg _ d => andRZapANeg_of_s2 rfl (elimCrossAnd_of_s12 d)
  | _, .andRZapBNeg _ d => andRZapBNeg_of_s2 rfl (elimCrossAnd_of_s12 d)
  | _, .s1a _ d => .s1a rfl (elimCrossAnd_of_s12 d)
  | _, .s1b _ d => .s1b rfl (elimCrossAnd_of_s12 d)
  | _, .s2a _ d => .s2a rfl (elimCrossAnd_of_s12 d)
  | _, .s2b _ d => .s2b rfl (elimCrossAnd_of_s12 d)

/-- Bilateral dualization of derivations for any symmetric rule configuration (`cfg.IsSymmetric`,
covering both Section 4.3.1's unified systems and Section 4.3.2's independent system). -/
def dual {cfg : RuleConfig} (hSym : cfg.IsSymmetric) {init : Set (MetaSequent Atom)} :
    ∀ {m : MetaSequent Atom},
      MetaDerivation cfg init m → MetaDerivation cfg (MetaSequent.dual '' init) m.dual
  | _, .base h => .base ⟨_, h, rfl⟩
  | _, .andR1Pos d₁ d₂ => .andR4Neg (dual hSym d₁) (dual hSym d₂)
  | _, .andR1aNeg d => .andR3aPos (dual hSym d)
  | _, .andR1bNeg d => .andR3bPos (dual hSym d)
  | _, .andR3aPos d => .andR1aNeg (dual hSym d)
  | _, .andR3bPos d => .andR1bNeg (dual hSym d)
  | _, .andR4Neg d₁ d₂ => .andR1Pos (dual hSym d₁) (dual hSym d₂)
  | _, .andR2aPos h d => .andRZapANeg ((RuleConfig.isSymmetric_iff.mp hSym).1 ▸ h) (dual hSym d)
  | _, .andR2bPos h d => .andRZapBNeg ((RuleConfig.isSymmetric_iff.mp hSym).1 ▸ h) (dual hSym d)
  | _, .andR3Neg h d₁ d₂ =>
    .andRZapPos ((RuleConfig.isSymmetric_iff.mp hSym).1 ▸ h) (dual hSym d₁) (dual hSym d₂)
  | _, .andRZapPos h d₁ d₂ =>
    .andR3Neg ((RuleConfig.isSymmetric_iff.mp hSym).1.symm ▸ h) (dual hSym d₁) (dual hSym d₂)
  | _, .andRZapANeg h d =>
    .andR2aPos ((RuleConfig.isSymmetric_iff.mp hSym).1.symm ▸ h) (dual hSym d)
  | _, .andRZapBNeg h d =>
    .andR2bPos ((RuleConfig.isSymmetric_iff.mp hSym).1.symm ▸ h) (dual hSym d)
  | _, .s1a h d => .s2b ((RuleConfig.isSymmetric_iff.mp hSym).2 ▸ h) (dual hSym d)
  | _, .s1b h d => .s2a ((RuleConfig.isSymmetric_iff.mp hSym).2 ▸ h) (dual hSym d)
  | _, .s2a h d => .s1b ((RuleConfig.isSymmetric_iff.mp hSym).2.symm ▸ h) (dual hSym d)
  | _, .s2b h d => .s1a ((RuleConfig.isSymmetric_iff.mp hSym).2.symm ▸ h) (dual hSym d)

end MetaDerivation

section SyntacticTheorems

variable {Atom : Type u}

/-- Sections 3 & 4.1: adding the 3 dependency conjunction rules (`∧R₂ₐ⁺`, `∧R₂ᵦ⁺`, `∧R₃⁻`) to
`asymmetricS1` (pure rules + `S₁ₐ`, `S₁ᵦ`) yields the exact same derivable meta-sequents. -/
theorem derivable_asymmetricFull_iff_asymmetricS1 (init : Set (MetaSequent Atom))
    (m : MetaSequent Atom) :
    DerivableIn (MetaSystemTag .asymmetricFull init) m ↔
      DerivableIn (MetaSystemTag .asymmetricS1 init) m := by
  constructor
  · rintro ⟨d⟩; exact ⟨MetaDerivation.elimDepAnd_of_s1 d⟩
  · rintro ⟨d⟩
    exact ⟨MetaDerivation.mono (fun h ↦ Bool.noConfusion h) (fun h ↦ Bool.noConfusion h)
      (fun _ ↦ rfl) (fun h ↦ Bool.noConfusion h) Set.Subset.rfl d⟩

/-- Section 4.3.1: adding all 6 cross-polarity conjunction rules to `unifiedS12` (pure rules +
all 4 coordination rules `S₁ₐ`, `S₁ᵦ`, `S₂ₐ`, `S₂ᵦ`) yields the exact same derivable
meta-sequents. -/
theorem derivable_unifiedFull_iff_unifiedS12 (init : Set (MetaSequent Atom))
    (m : MetaSequent Atom) :
    DerivableIn (MetaSystemTag .unifiedFull init) m ↔
      DerivableIn (MetaSystemTag .unifiedS12 init) m := by
  constructor
  · rintro ⟨d⟩; exact ⟨MetaDerivation.elimCrossAnd_of_s12 d⟩
  · rintro ⟨d⟩
    exact ⟨MetaDerivation.mono (fun h ↦ Bool.noConfusion h) (fun h ↦ Bool.noConfusion h)
      (fun _ ↦ rfl) (fun _ ↦ rfl) Set.Subset.rfl d⟩

/-- **Double-to-Single Barrier (Section 3 Asymmetry Theorem, `paper.md:125,150`)**: in any
configuration without `⚡`-rules or `S₂` (in particular `asymmetric`, `asymmetricS1`,
`asymmetricFull`, and `independent`), if all initial meta-sequents are double-lined, then EVERY
derivable meta-sequent is double-lined; no single-lined sequent (of either `⊢⁺` or `⊢⁻`) can
ever be derived. -/
theorem double_premises_only_double_conclusions {cfg : RuleConfig}
    (hNoZap : cfg.allowZapAnd = false) (hNoS2 : cfg.allowS2 = false)
    {init : Set (MetaSequent Atom)} (hInit : ∀ m ∈ init, m.line = .double)
    {m : MetaSequent Atom} (h : DerivableIn (MetaSystemTag cfg init) m) :
    m.line = .double := by
  rcases h with ⟨d⟩
  induction d with
  | base hm => exact hInit _ hm
  | andR1Pos _ _ ih₁ _ => exact MetaLine.noConfusion ih₁
  | andR1aNeg _ ih => exact MetaLine.noConfusion ih
  | andR1bNeg _ ih => exact MetaLine.noConfusion ih
  | andR3aPos _ _ => rfl
  | andR3bPos _ _ => rfl
  | andR4Neg _ _ _ _ => rfl
  | andR2aPos _ _ _ => rfl
  | andR2bPos _ _ _ => rfl
  | andR3Neg _ _ _ _ _ => rfl
  | andRZapPos hz _ _ _ _ => rw [hNoZap] at hz; exact Bool.noConfusion hz
  | andRZapANeg hz _ _ => rw [hNoZap] at hz; exact Bool.noConfusion hz
  | andRZapBNeg hz _ _ => rw [hNoZap] at hz; exact Bool.noConfusion hz
  | s1a _ _ _ => rfl
  | s1b _ _ _ => rfl
  | s2a hs _ _ => rw [hNoS2] at hs; exact Bool.noConfusion hs
  | s2b hs _ _ => rw [hNoS2] at hs; exact Bool.noConfusion hs

/-- Corollary of the Section 3 Asymmetry Theorem: in `asymmetric` (the 9 non-`⚡` rules) and in
`asymmetricS1` / `asymmetricFull`, no single-lined sequent of either polarity `⊢⁺` or `⊢⁻` is
derivable from purely double-lined premises (`paper.md:125,150`). -/
theorem asymmetric_no_single_from_double {cfg : RuleConfig}
    (hNoZap : cfg.allowZapAnd = false) (hNoS2 : cfg.allowS2 = false)
    {init : Set (MetaSequent Atom)} (hInit : ∀ m ∈ init, m.line = .double)
    (ctx : BilateralCtx Atom) (s : Polarity) (C : Proposition Atom) :
    ¬ DerivableIn (MetaSystemTag cfg init) (MetaSequent.mkSingle ctx s C) := by
  intro h
  have hline := double_premises_only_double_conclusions hNoZap hNoS2 hInit h
  exact MetaLine.noConfusion hline

/-- Canonical set of single-lined premises `{single (ctx ⊢⁺ A), single (ctx ⊢⁺ B),
single (ctx ⊢⁻ A)}` used to witness Section 3's single-to-both-lines reachability. -/
@[expose]
def singleConjPremises (ctx : BilateralCtx Atom) (A B : Proposition Atom) :
    Set (MetaSequent Atom) :=
  { MetaSequent.mkSingle ctx .pos A,
    MetaSequent.mkSingle ctx .pos B,
    MetaSequent.mkSingle ctx .neg A }

/-- Contrast half of the Section 3 Asymmetry (`paper.md:125,150`): in `asymmetric` (and hence
`asymmetricFull`), purely single-lined premises derive ALL FOUR combinations of `(single/double)`
and `(⊢⁺ / ⊢⁻)` for `A ∧ B`. -/
theorem asymmetric_single_premises_reach_all_four (ctx : BilateralCtx Atom)
    (A B : Proposition Atom) :
    (∀ m ∈ singleConjPremises ctx A B, m.line = .single) ∧
    DerivableIn (MetaSystemTag .asymmetric (singleConjPremises ctx A B))
      (MetaSequent.mkSingle ctx .pos (.and A B)) ∧
    DerivableIn (MetaSystemTag .asymmetric (singleConjPremises ctx A B))
      (MetaSequent.mkDouble ctx .pos (.and A B)) ∧
    DerivableIn (MetaSystemTag .asymmetric (singleConjPremises ctx A B))
      (MetaSequent.mkSingle ctx .neg (.and A B)) ∧
    DerivableIn (MetaSystemTag .asymmetric (singleConjPremises ctx A B))
      (MetaSequent.mkDouble ctx .neg (.and A B)) := by
  have hPA : MetaSequent.mkSingle ctx .pos A ∈ singleConjPremises ctx A B := by
    simp [singleConjPremises]
  have hPB : MetaSequent.mkSingle ctx .pos B ∈ singleConjPremises ctx A B := by
    simp [singleConjPremises]
  have hNA : MetaSequent.mkSingle ctx .neg A ∈ singleConjPremises ctx A B := by
    simp [singleConjPremises]
  refine ⟨?_, ⟨MetaDerivation.andR1Pos (.base hPA) (.base hPB)⟩,
    ⟨MetaDerivation.andR2aPos rfl (.base hNA)⟩,
    ⟨MetaDerivation.andR1aNeg (.base hNA)⟩,
    ⟨MetaDerivation.andR3Neg rfl (.base hPA) (.base hPB)⟩⟩
  intro m hm
  rcases hm with rfl | rfl | rfl <;> rfl

/-- Failure of bilateral dualization closure in Section 3's `asymmetric` system:
`single (ctx ⊢⁻ A)` derives `double (ctx ⊢⁺ A ∧ B)`, yet its dual `double (ctx ⊢⁺ A)` does NOT
derive `single (ctx ⊢⁻ A ∧ B)`. -/
theorem asymmetric_not_dual_closed (ctx : BilateralCtx Atom) (A B : Proposition Atom) :
    DerivableIn (MetaSystemTag .asymmetric {MetaSequent.mkSingle ctx .neg A})
      (MetaSequent.mkDouble ctx .pos (.and A B)) ∧
    ¬ DerivableIn (MetaSystemTag .asymmetric
        (MetaSequent.dual '' {MetaSequent.mkSingle ctx .neg A}))
      (MetaSequent.mkDouble ctx .pos (.and A B)).dual := by
  refine ⟨⟨MetaDerivation.andR2aPos rfl (.base rfl)⟩, ?_⟩
  have hInit : ∀ m ∈ MetaSequent.dual ''
      ({MetaSequent.mkSingle ctx .neg A} : Set (MetaSequent Atom)),
      m.line = .double := by
    rintro m ⟨x, hx, rfl⟩
    rcases hx with rfl
    rfl
  exact asymmetric_no_single_from_double rfl rfl hInit ctx .neg (.and A B)

/-- Failure of bilateral dualization closure in Section 4.1's `asymmetricS1` system:
`single (ctx ⊢⁻ A)` derives `double (ctx ⊢⁺ A)`, yet its dual `double (ctx ⊢⁺ A)` does NOT
derive `single (ctx ⊢⁻ A)`. -/
theorem asymmetricS1_not_dual_closed (ctx : BilateralCtx Atom) (A : Proposition Atom) :
    DerivableIn (MetaSystemTag .asymmetricS1 {MetaSequent.mkSingle ctx .neg A})
      (MetaSequent.mkDouble ctx .pos A) ∧
    ¬ DerivableIn (MetaSystemTag .asymmetricS1
        (MetaSequent.dual '' {MetaSequent.mkSingle ctx .neg A}))
      (MetaSequent.mkDouble ctx .pos A).dual := by
  refine ⟨⟨MetaDerivation.s1b rfl (.base rfl)⟩, ?_⟩
  have hInit : ∀ m ∈ MetaSequent.dual ''
      ({MetaSequent.mkSingle ctx .neg A} : Set (MetaSequent Atom)),
      m.line = .double := by
    rintro m ⟨x, hx, rfl⟩
    rcases hx with rfl
    rfl
  exact asymmetric_no_single_from_double rfl rfl hInit ctx .neg A

/-- **Bilateral Symmetry Restoration Theorem (Sections 4.3.1 & 4.3.2)**: for EVERY bilaterally
symmetric rule configuration (`cfg.IsSymmetric`, covering `unifiedConjunction`, `unifiedS12`,
`unifiedFull`, and `independent`), derivability is strictly equivariant under `MetaSequent.dual`.
-/
theorem derivable_dual_iff_of_isSymmetric {cfg : RuleConfig} (hSym : cfg.IsSymmetric)
    (init : Set (MetaSequent Atom)) (m : MetaSequent Atom) :
    DerivableIn (MetaSystemTag cfg init) m ↔
      DerivableIn (MetaSystemTag cfg (MetaSequent.dual '' init)) m.dual := by
  constructor
  · rintro ⟨d⟩; exact ⟨MetaDerivation.dual hSym d⟩
  · rintro ⟨d⟩
    have hImage : MetaSequent.dual '' (MetaSequent.dual '' init) = init := by
      ext x
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hx
        exact ⟨x.dual, ⟨x, hx, rfl⟩, MetaSequent.dual_dual x⟩
    have d' : MetaDerivation cfg (MetaSequent.dual '' (MetaSequent.dual '' init)) m.dual.dual :=
      MetaDerivation.dual hSym d
    rw [hImage, MetaSequent.dual_dual] at d'
    exact ⟨d'⟩

/-- **Option 1 Self-Duality (Section 4.3.1, `paper.md:212,247`)**: in `unifiedS12` (and hence
`unifiedFull`), every meta-sequent is interderivable with its bilateral dual (`single ⊢⁺ ↔
double ⊢⁻` and `single ⊢⁻ ↔ double ⊢⁺`). -/
theorem unifiedS12_dual_self_iff (init : Set (MetaSequent Atom)) (m : MetaSequent Atom) :
    DerivableIn (MetaSystemTag .unifiedS12 init) m ↔
      DerivableIn (MetaSystemTag .unifiedS12 init) m.dual := by
  rcases m with ⟨line, ⟨ctx, sign, A⟩⟩
  cases line <;> cases sign
  · exact ⟨fun ⟨d⟩ ↦ ⟨.s1a rfl d⟩, fun ⟨d⟩ ↦ ⟨.s2b rfl d⟩⟩
  · exact ⟨fun ⟨d⟩ ↦ ⟨.s1b rfl d⟩, fun ⟨d⟩ ↦ ⟨.s2a rfl d⟩⟩
  · exact ⟨fun ⟨d⟩ ↦ ⟨.s2a rfl d⟩, fun ⟨d⟩ ↦ ⟨.s1b rfl d⟩⟩
  · exact ⟨fun ⟨d⟩ ↦ ⟨.s2b rfl d⟩, fun ⟨d⟩ ↦ ⟨.s1a rfl d⟩⟩

/-- Canonical set of double-lined premises `{double (ctx ⊢⁺ A), double (ctx ⊢⁻ A),
double (ctx ⊢⁻ B)}` used to witness Option 1's resolution of the double-to-single barrier. -/
@[expose]
def doubleConjPremises (ctx : BilateralCtx Atom) (A B : Proposition Atom) :
    Set (MetaSequent Atom) :=
  { MetaSequent.mkDouble ctx .pos A,
    MetaSequent.mkDouble ctx .neg A,
    MetaSequent.mkDouble ctx .neg B }

/-- Option 1 resolves the Section 3 barrier: in `unifiedConjunction` (and `unifiedS12`),
double-lined premises derive single-lined conclusions of BOTH polarities `⊢⁺` and `⊢⁻`. -/
theorem unifiedConjunction_double_premises_reach_single (ctx : BilateralCtx Atom)
    (A B : Proposition Atom) :
    (∀ m ∈ doubleConjPremises ctx A B, m.line = .double) ∧
    DerivableIn (MetaSystemTag .unifiedConjunction (doubleConjPremises ctx A B))
      (MetaSequent.mkSingle ctx .pos (.and A B)) ∧
    DerivableIn (MetaSystemTag .unifiedConjunction (doubleConjPremises ctx A B))
      (MetaSequent.mkSingle ctx .neg (.and A B)) := by
  have hPA : MetaSequent.mkDouble ctx .pos A ∈ doubleConjPremises ctx A B := by
    simp [doubleConjPremises]
  have hNA : MetaSequent.mkDouble ctx .neg A ∈ doubleConjPremises ctx A B := by
    simp [doubleConjPremises]
  have hNB : MetaSequent.mkDouble ctx .neg B ∈ doubleConjPremises ctx A B := by
    simp [doubleConjPremises]
  refine ⟨?_, ⟨MetaDerivation.andRZapPos rfl (.base hNA) (.base hNB)⟩,
    ⟨MetaDerivation.andRZapANeg rfl (.base hPA)⟩⟩
  intro m hm
  rcases hm with rfl | rfl | rfl <;> rfl

/-- **Option 2 Meta-Line Preservation (Section 4.3.2, `paper.md:266–271`)**: in `independent`
(rejecting all coordination rules and cross-polarity conjunction rules), if every initial sequent
has meta-line `l` (whether `single` or `double`), then EVERY derivable meta-sequent has meta-line
`l`. Single-lined and double-lined derivations are completely symmetric. -/
theorem independent_preserves_line {init : Set (MetaSequent Atom)} {l : MetaLine}
    (hInit : ∀ m ∈ init, m.line = l) {m : MetaSequent Atom}
    (h : DerivableIn (MetaSystemTag .independent init) m) : m.line = l := by
  rcases h with ⟨d⟩
  induction d with
  | base hm => exact hInit _ hm
  | andR1Pos _ _ ih₁ _ => exact ih₁
  | andR1aNeg _ ih => exact ih
  | andR1bNeg _ ih => exact ih
  | andR3aPos _ ih => exact ih
  | andR3bPos _ ih => exact ih
  | andR4Neg _ _ ih₁ _ => exact ih₁
  | andR2aPos hz _ _ => exact Bool.noConfusion hz
  | andR2bPos hz _ _ => exact Bool.noConfusion hz
  | andR3Neg hz _ _ _ _ => exact Bool.noConfusion hz
  | andRZapPos hz _ _ _ _ => exact Bool.noConfusion hz
  | andRZapANeg hz _ _ => exact Bool.noConfusion hz
  | andRZapBNeg hz _ _ => exact Bool.noConfusion hz
  | s1a hs _ _ => exact Bool.noConfusion hs
  | s1b hs _ _ => exact Bool.noConfusion hs
  | s2a hs _ _ => exact Bool.noConfusion hs
  | s2b hs _ _ => exact Bool.noConfusion hs

/-- **Option 2 Polarity Preservation (Section 4.3.2)**: in `independent`, if every initial sequent
has object-level polarity `s` (whether `pos` or `neg`), then EVERY derivable meta-sequent has
polarity `s` — proofs and refutations never cross-pollinate. -/
theorem independent_preserves_sign {init : Set (MetaSequent Atom)} {s : Polarity}
    (hInit : ∀ m ∈ init, m.sequent.sign = s) {m : MetaSequent Atom}
    (h : DerivableIn (MetaSystemTag .independent init) m) : m.sequent.sign = s := by
  rcases h with ⟨d⟩
  induction d with
  | base hm => exact hInit _ hm
  | andR1Pos _ _ ih₁ _ => exact ih₁
  | andR1aNeg _ ih => exact ih
  | andR1bNeg _ ih => exact ih
  | andR3aPos _ ih => exact ih
  | andR3bPos _ ih => exact ih
  | andR4Neg _ _ ih₁ _ => exact ih₁
  | andR2aPos hz _ _ => exact Bool.noConfusion hz
  | andR2bPos hz _ _ => exact Bool.noConfusion hz
  | andR3Neg hz _ _ _ _ => exact Bool.noConfusion hz
  | andRZapPos hz _ _ _ _ => exact Bool.noConfusion hz
  | andRZapANeg hz _ _ => exact Bool.noConfusion hz
  | andRZapBNeg hz _ _ => exact Bool.noConfusion hz
  | s1a hs _ _ => exact Bool.noConfusion hs
  | s1b hs _ _ => exact Bool.noConfusion hs
  | s2a hs _ _ => exact Bool.noConfusion hs
  | s2b hs _ _ => exact Bool.noConfusion hs

/-- **Option 2 Rejection of All Four Coordination Rules (Section 4.3.2, `paper.md:266–271`)**:
none of `S₁ₐ`, `S₁ᵦ`, `S₂ₐ`, or `S₂ᵦ` is derivable in `independent`. -/
theorem independent_rejects_all_coord_rules (ctx : BilateralCtx Atom) (A : Proposition Atom) :
    ¬ DerivableIn (MetaSystemTag .independent {MetaSequent.mkSingle ctx .pos A})
        (MetaSequent.mkDouble ctx .neg A) ∧
    ¬ DerivableIn (MetaSystemTag .independent {MetaSequent.mkSingle ctx .neg A})
        (MetaSequent.mkDouble ctx .pos A) ∧
    ¬ DerivableIn (MetaSystemTag .independent {MetaSequent.mkDouble ctx .pos A})
        (MetaSequent.mkSingle ctx .neg A) ∧
    ¬ DerivableIn (MetaSystemTag .independent {MetaSequent.mkDouble ctx .neg A})
        (MetaSequent.mkSingle ctx .pos A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hl := independent_preserves_line (l := .single) (by rintro _ rfl; rfl) h
    exact MetaLine.noConfusion hl
  · intro h
    have hl := independent_preserves_line (l := .single) (by rintro _ rfl; rfl) h
    exact MetaLine.noConfusion hl
  · intro h
    have hl := independent_preserves_line (l := .double) (by rintro _ rfl; rfl) h
    exact MetaLine.noConfusion hl
  · intro h
    have hl := independent_preserves_line (l := .double) (by rintro _ rfl; rfl) h
    exact MetaLine.noConfusion hl

end SyntacticTheorems

end Papers.arxiv_2510_14619
