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
public import Cslib.Logics.Kleene.Basic
public import Cslib.Logics.Propositional.Defs
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2510_14619.BHK
public import Papers.arxiv_2510_14619.Bilateral2Int
public import Papers.arxiv_2510_14619.Defs
public import Papers.arxiv_2510_14619.MetaCalculus

/-! # Meta-Semantic Analysis of All Three Bilateral Regimes

Semantic soundness, refutation, characterization, and non-vacuity theorems for the three
conceptions of meta-provability and meta-refutability analyzed in Sections 3 and 4 of Sara Ayhan,
*Problems and Consequences of Bilateral Notions of (Meta-)Derivability* (`arXiv:2510.14619`):

1. **Non-constructive meta-refutation (Sections 3, 4.1, 4.3 `paper.md:189`, Footnote 16
   `paper.md:192`)**: single-lined sequents denote constructive provability/refutability (either in
   `SC2Int` or under BHK/dual-BHK), while double-lined sequents denote non-derivability ("there
   is no derivation"). We prove exact soundness of `asymmetricFull` (all 9 non-`⚡` conjunction
   rules + `S₁ₐ`, `S₁ᵦ`) on empty-context sequents, concrete refutations of `S₂ₐ`, `S₂ᵦ`, and all
   3 `⚡` conjunction rules, and exact equivalence between validating `S₂` and bivalence
   (decidability, `paper.md:170`).
2. **Option 1 — Unified constructive meta-semantics (Section 4.3.1 `paper.md:201–248` &
   Footnote 21 `paper.md:233`)**: proofs and refutations share the same underlying construction
   (`UnifiedMetaVal` via López-Escobar BHK clauses `iii)` / `iii)^d`, and `ConnexiveMetaVal` via
   Footnote 21's connexive implication refutation). We prove constructive (`Type`-valued)
   realizability of all 16 rules in `unifiedFull`, preservation of mutual exclusivity and
   non-bivalence (`paper.md:247`), and exact reduction to `BHKProof`/`BHKRefut` on empty contexts.
3. **Option 2 — Independent constructive meta-semantics (Section 4.3.2 `paper.md:249–272`)**:
   proofs and refutations have completely independent underlying constructions
   (`IndependentMetaModel`). We prove constructive realizability of all 6 pure rules in
   `RuleConfig.independent`, concrete countermodels refuting all 4 coordination rules
   `S₁ₐ`, `S₁ᵦ`, `S₂ₐ`, `S₂ᵦ` and all 6 cross-polarity conjunction rules, and non-triviality of
   glutty independent models.

## Main definitions

- `SC2IntNonConstructiveSat` and `BHKNonConstructiveSat`: non-constructive meta-refutation
  semantics (Footnote 16 & Section 4.3).
- `UnifiedMetaVal` and `ConnexiveMetaVal`: Section 4.3.1 and Footnote 21 unified constructive
  semantics.
- `IndependentMetaModel` and `IndependentMetaModel.eval`: Section 4.3.2 independent constructive
  semantics.

## Main results

- `asymmetricFull_sc2Int_nonConstructive_sound` and
  `sc2Int_nonConstructive_refutes_s2_and_zap`: exact semantic separation of the 11 accepted rules
  from the 5 rejected rules in `SC2Int` categorical derivability.
- `asymmetricFull_bhk_nonConstructive_sound` and `bhk_nonConstructive_s2_iff_bivalent`: exact
  characterization linking `S₂ₐ`/`S₂ᵦ` to bivalence under non-constructive meta-refutation.
- `unifiedFull_bhk_sound`, `unifiedFull_connexive_sound`, `unifiedMetaVal_consistent`, and
  `unifiedMetaVal_preserves_gaps`: complete soundness, consistency, and gap-preservation of
  Option 1.
- `independent_sound`, `independent_countermodels_all_coord_and_cross_rules`, and
  `independent_glut_and_gap_nontrivial`: complete soundness and refutation of every coordination
  and cross-polarity rule under Option 2.
- `nonvacuity_bilateral_systems`: joint unconditional non-degenerate witness on `Fin 2`.
-/

public section

namespace Papers.arxiv_2510_14619

open Cslib.Logic Cslib.Logic.PL Cslib.Logic.Kleene Cslib.Logic.InferenceSystem

universe u v

/-! ### Regime 1: Non-Constructive Meta-Refutation Semantics (§3, §4.1, §4.3, fn. 16) -/

/-- Non-constructive meta-refutation interpretation over `SC2Int` derivability (Footnote 16,
`paper.md:192`; Section 4.3, `paper.md:189`): a single-lined sequent holds iff it is derivable in
`SC2Int`, whereas a double-lined sequent holds iff there is NO derivation of it in `SC2Int`. -/
def SC2IntNonConstructiveSat {Atom : Type u} [DecidableEq Atom] (m : MetaSequent Atom) : Prop :=
  match m.line with
  | .single => DerivableIn SC2IntTag m.sequent
  | .double => ¬ DerivableIn SC2IntTag m.sequent

/-- Characterization of `SC2IntNonConstructiveSat` on single-lined sequents. -/
theorem sc2IntNonConstructiveSat_single_iff {Atom : Type u} [DecidableEq Atom]
    (s : BilateralSequent Atom) :
    SC2IntNonConstructiveSat ⟨.single, s⟩ ↔ DerivableIn SC2IntTag s :=
  Iff.rfl

/-- Characterization of `SC2IntNonConstructiveSat` on double-lined sequents. -/
theorem sc2IntNonConstructiveSat_double_iff {Atom : Type u} [DecidableEq Atom]
    (s : BilateralSequent Atom) :
    SC2IntNonConstructiveSat ⟨.double, s⟩ ↔ ¬ DerivableIn SC2IntTag s :=
  Iff.rfl

/-- Soundness of `asymmetricFull` (all 9 non-`⚡` conjunction rules + `S₁ₐ` + `S₁ᵦ`) under
non-constructive meta-refutation over categorical (`(∅; ∅)`) `SC2Int` derivability. -/
theorem asymmetricFull_sc2Int_nonConstructive_sound {Atom : Type u} [DecidableEq Atom]
    {init : Set (MetaSequent Atom)}
    (hEmpty : ∀ m ∈ init, m.sequent.ctx = .empty)
    (hInit : ∀ m ∈ init, SC2IntNonConstructiveSat m)
    {m : MetaSequent Atom} (d : MetaDerivation .asymmetricFull init m) :
    m.sequent.ctx = .empty ∧ SC2IntNonConstructiveSat m := by
  induction d with
  | base hm => exact ⟨hEmpty _ hm, hInit _ hm⟩
  | andR1Pos _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨hc, h₁⟩
    rcases ih₂ with ⟨_, h₂⟩
    rw [MetaSequent.mkSingle_ctx] at hc
    subst hc
    exact ⟨rfl, (sc2Int_conjunction_provability_iff _ _).mpr ⟨h₁, h₂⟩⟩
  | andR1aNeg _ ih =>
    rcases ih with ⟨hc, h₁⟩
    rw [MetaSequent.mkSingle_ctx] at hc
    subst hc
    exact ⟨rfl, (sc2Int_conjunction_refutability_iff _ _).mpr (Or.inl h₁)⟩
  | andR1bNeg _ ih =>
    rcases ih with ⟨hc, h₁⟩
    rw [MetaSequent.mkSingle_ctx] at hc
    subst hc
    exact ⟨rfl, (sc2Int_conjunction_refutability_iff _ _).mpr (Or.inr h₁)⟩
  | andR3aPos _ ih =>
    rcases ih with ⟨hc, h₁⟩
    rw [MetaSequent.mkDouble_ctx] at hc
    subst hc
    exact ⟨rfl, fun hAB ↦ h₁ ((sc2Int_conjunction_provability_iff _ _).mp hAB).1⟩
  | andR3bPos _ ih =>
    rcases ih with ⟨hc, h₁⟩
    rw [MetaSequent.mkDouble_ctx] at hc
    subst hc
    exact ⟨rfl, fun hAB ↦ h₁ ((sc2Int_conjunction_provability_iff _ _).mp hAB).2⟩
  | andR4Neg _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨hc, h₁⟩
    rcases ih₂ with ⟨_, h₂⟩
    rw [MetaSequent.mkDouble_ctx] at hc
    subst hc
    refine ⟨rfl, fun hAB ↦ ?_⟩
    rcases sc2Int_dual_conjunction_property hAB with hA | hB
    · exact h₁ hA
    · exact h₂ hB
  | andR2aPos _ _ ih =>
    rcases ih with ⟨hc, h₁⟩
    rw [MetaSequent.mkSingle_ctx] at hc
    subst hc
    exact ⟨rfl, fun hAB ↦
      sc2Int_empty_consistent _ ⟨((sc2Int_conjunction_provability_iff _ _).mp hAB).1, h₁⟩⟩
  | andR2bPos _ _ ih =>
    rcases ih with ⟨hc, h₁⟩
    rw [MetaSequent.mkSingle_ctx] at hc
    subst hc
    exact ⟨rfl, fun hAB ↦
      sc2Int_empty_consistent _ ⟨((sc2Int_conjunction_provability_iff _ _).mp hAB).2, h₁⟩⟩
  | andR3Neg _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨hc, h₁⟩
    rcases ih₂ with ⟨_, h₂⟩
    rw [MetaSequent.mkSingle_ctx] at hc
    subst hc
    refine ⟨rfl, fun hAB ↦ ?_⟩
    rcases sc2Int_dual_conjunction_property hAB with hA | hB
    · exact sc2Int_empty_consistent _ ⟨h₁, hA⟩
    · exact sc2Int_empty_consistent _ ⟨h₂, hB⟩
  | andRZapPos hz _ _ _ _ => exact Bool.noConfusion hz
  | andRZapANeg hz _ _ => exact Bool.noConfusion hz
  | andRZapBNeg hz _ _ => exact Bool.noConfusion hz
  | s1a _ _ ih =>
    rcases ih with ⟨hc, h₁⟩
    rw [MetaSequent.mkSingle_ctx] at hc
    subst hc
    exact ⟨rfl, fun hNeg ↦ sc2Int_empty_consistent _ ⟨h₁, hNeg⟩⟩
  | s1b _ _ ih =>
    rcases ih with ⟨hc, h₁⟩
    rw [MetaSequent.mkSingle_ctx] at hc
    subst hc
    exact ⟨rfl, fun hPos ↦ sc2Int_empty_consistent _ ⟨hPos, h₁⟩⟩
  | s2a hs _ _ => exact Bool.noConfusion hs
  | s2b hs _ _ => exact Bool.noConfusion hs

/-- On any propositional atom `p`, categorical `SC2Int` derives neither `(∅; ∅) ⊢⁺ p` nor
`(∅; ∅) ⊢⁻ p`; consequently, under `SC2IntNonConstructiveSat`, all 5 rejected rules (`S₂ₐ⚡`,
`S₂ᵦ⚡`, `∧R_⚡⁺`, `∧R_⚡ₐ⁻`, `∧R_⚡ᵦ⁻`) fail on `A = B = atom p` (`paper.md:122–149, 170–175`). -/
theorem sc2Int_nonConstructive_refutes_s2_and_zap {Atom : Type u} [DecidableEq Atom] (p : Atom) :
    SC2IntNonConstructiveSat (MetaSequent.mkDouble .empty .pos (.atom p)) ∧
    SC2IntNonConstructiveSat (MetaSequent.mkDouble .empty .neg (.atom p)) ∧
    ¬ SC2IntNonConstructiveSat (MetaSequent.mkSingle .empty .pos (.atom p)) ∧
    ¬ SC2IntNonConstructiveSat (MetaSequent.mkSingle .empty .neg (.atom p)) ∧
    ¬ SC2IntNonConstructiveSat (MetaSequent.mkSingle .empty .pos (.and (.atom p) (.atom p))) ∧
    ¬ SC2IntNonConstructiveSat (MetaSequent.mkSingle .empty .neg (.and (.atom p) (.atom p))) := by
  let I : BilateralInterp.{u, 0} Atom := { proof := fun _ ↦ PEmpty, refut := fun _ ↦ PEmpty }
  have hNoPos : ¬ DerivableIn SC2IntTag (BilateralSequent.mk .empty .pos (.atom p)) := by
    rintro ⟨d⟩
    exact PEmpty.elim (sc2Int_bhk_sound I d CtxProof.empty)
  have hNoNeg : ¬ DerivableIn SC2IntTag (BilateralSequent.mk .empty .neg (.atom p)) := by
    rintro ⟨d⟩
    exact PEmpty.elim (sc2Int_bhk_sound I d CtxProof.empty)
  refine ⟨hNoPos, hNoNeg, hNoPos, hNoNeg, ?_, ?_⟩
  · intro h
    exact hNoPos ((sc2Int_conjunction_provability_iff _ _).mp h).1
  · intro h
    rcases sc2Int_dual_conjunction_property h with h' | h' <;> exact hNoNeg h'

/-- Non-constructive meta-refutation interpretation over a bilateral BHK interpretation `I`
(matching Section 4.1 & Section 4.3 `paper.md:158–175, 189`): single-lined sequents assert
existence of a BHK proof/refutation, whereas double-lined sequents assert non-existence. -/
def BHKNonConstructiveSat {Atom : Type u} (I : BilateralInterp.{u, v} Atom)
    (m : MetaSequent Atom) : Prop :=
  match m.line, m.sequent.sign with
  | .single, .pos => Nonempty (BHKProof I m.sequent.formula)
  | .single, .neg => Nonempty (BHKRefut I m.sequent.formula)
  | .double, .pos => ¬ Nonempty (BHKProof I m.sequent.formula)
  | .double, .neg => ¬ Nonempty (BHKRefut I m.sequent.formula)

/-- Soundness of `asymmetricFull` under `BHKNonConstructiveSat` for every consistent bilateral
interpretation `I`. -/
theorem asymmetricFull_bhk_nonConstructive_sound {Atom : Type u}
    {I : BilateralInterp.{u, v} Atom} (hI : I.IsConsistent)
    {init : Set (MetaSequent Atom)} (hInit : ∀ m ∈ init, BHKNonConstructiveSat I m)
    {m : MetaSequent Atom} (d : MetaDerivation .asymmetricFull init m) :
    BHKNonConstructiveSat I m := by
  induction d with
  | base hm => exact hInit _ hm
  | andR1Pos _ _ ih₁ ih₂ => exact (bhk_conjunction_proof_iff I _ _).mpr ⟨ih₁, ih₂⟩
  | andR1aNeg _ ih => exact (bhk_dual_conjunction_property I _ _).mpr (Or.inl ih)
  | andR1bNeg _ ih => exact (bhk_dual_conjunction_property I _ _).mpr (Or.inr ih)
  | andR3aPos _ ih => exact fun h ↦ ih ((bhk_conjunction_proof_iff I _ _).mp h).1
  | andR3bPos _ ih => exact fun h ↦ ih ((bhk_conjunction_proof_iff I _ _).mp h).2
  | andR4Neg _ _ ih₁ ih₂ =>
    intro h
    rcases (bhk_dual_conjunction_property I _ _).mp h with hA | hB
    · exact ih₁ hA
    · exact ih₂ hB
  | andR2aPos _ _ ih =>
    intro h
    exact bhk_consistent_of_atomic hI _ ⟨((bhk_conjunction_proof_iff I _ _).mp h).1, ih⟩
  | andR2bPos _ _ ih =>
    intro h
    exact bhk_consistent_of_atomic hI _ ⟨((bhk_conjunction_proof_iff I _ _).mp h).2, ih⟩
  | andR3Neg _ _ _ ih₁ ih₂ =>
    intro h
    rcases (bhk_dual_conjunction_property I _ _).mp h with hA | hB
    · exact bhk_consistent_of_atomic hI _ ⟨ih₁, hA⟩
    · exact bhk_consistent_of_atomic hI _ ⟨ih₂, hB⟩
  | andRZapPos hz _ _ _ _ => exact Bool.noConfusion hz
  | andRZapANeg hz _ _ => exact Bool.noConfusion hz
  | andRZapBNeg hz _ _ => exact Bool.noConfusion hz
  | s1a _ _ ih => exact fun h ↦ bhk_consistent_of_atomic hI _ ⟨ih, h⟩
  | s1b _ _ ih => exact fun h ↦ bhk_consistent_of_atomic hI _ ⟨h, ih⟩
  | s2a hs _ _ => exact Bool.noConfusion hs
  | s2b hs _ _ => exact Bool.noConfusion hs

/-- Exact characterization of Background Assumption 2 (Section 4.1, `paper.md:170`): under
non-constructive meta-refutation, validating `S₂ₐ` (equivalently `S₂ᵦ`) for all formulas is
equivalent to bivalence / decidability (every formula is either proved or refuted). -/
theorem bhk_nonConstructive_s2_iff_bivalent {Atom : Type u}
    (I : BilateralInterp.{u, v} Atom) :
    (∀ A : Proposition Atom,
      BHKNonConstructiveSat I (MetaSequent.mkDouble .empty .pos A) →
      BHKNonConstructiveSat I (MetaSequent.mkSingle .empty .neg A)) ↔
    (∀ A : Proposition Atom, Nonempty (BHKProof I A) ∨ Nonempty (BHKRefut I A)) := by
  classical
  constructor
  · intro hS2 A
    by_cases hp : Nonempty (BHKProof I A)
    · exact Or.inl hp
    · exact Or.inr (hS2 A hp)
  · intro hBiv A hNotP
    exact (hBiv A).resolve_left hNotP

/-! ### Regime 2: Unified Constructive Meta-Semantics (Section 4.3.1 & Footnote 21) -/

/-- Option 1 (Section 4.3.1, `paper.md:214–247`): unified constructive interpretation of
meta-sequents via the BHK/López-Escobar clauses `iii)` and `iii)^d`.
- Single-lined `(Γ; Δ) ⊢⁺ A` and double-lined `(Γ; Δ) ⊢⁻ A` share the same underlying
  construction `CtxProof I (Γ; Δ) → BHKProof I A`.
- Single-lined `(Γ; Δ) ⊢⁻ A` and double-lined `(Γ; Δ) ⊢⁺ A` share the same underlying
  construction `CtxProof I (Γ; Δ) × BHKRefut I A`. -/
@[expose]
def UnifiedMetaVal {Atom : Type u} (I : BilateralInterp.{u, v} Atom)
    (m : MetaSequent Atom) : Type (max u v) :=
  match m.line, m.sequent.sign with
  | .single, .pos => CtxProof I m.sequent.ctx → BHKProof I m.sequent.formula
  | .double, .neg => CtxProof I m.sequent.ctx → BHKProof I m.sequent.formula
  | .single, .neg => CtxProof I m.sequent.ctx × BHKRefut I m.sequent.formula
  | .double, .pos => CtxProof I m.sequent.ctx × BHKRefut I m.sequent.formula

/-- In Option 1, a meta-sequent and its bilateral dual have the EXACT same type of underlying
constructions (`paper.md:199,221,235,247`). -/
theorem unifiedMetaVal_dual_eq {Atom : Type u} (I : BilateralInterp.{u, v} Atom)
    (m : MetaSequent Atom) :
    UnifiedMetaVal I m.dual = UnifiedMetaVal I m := by
  rcases m with ⟨line, ⟨ctx, sign, A⟩⟩
  cases line <;> cases sign <;> rfl

/-- **Constructive Realizability of Option 1 (Section 4.3.1, `paper.md:214–247`)**: ALL 16 rules
of `unifiedFull` (all 12 conjunction rules AND all 4 coordination rules `S₁ₐ`, `S₁ᵦ`, `S₂ₐ`,
`S₂ᵦ`) are constructively realizable in `Type (max u v)` under `UnifiedMetaVal`. -/
def unifiedFull_bhk_sound {Atom : Type u} (I : BilateralInterp.{u, v} Atom)
    {init : Set (MetaSequent Atom)} (hInit : ∀ m, m ∈ init → UnifiedMetaVal I m) :
    ∀ {m : MetaSequent Atom}, MetaDerivation .unifiedFull init m → UnifiedMetaVal I m
  | _, .base hm => hInit _ hm
  | _, .andR1Pos d₁ d₂ => fun c ↦
    (unifiedFull_bhk_sound I hInit d₁ c, unifiedFull_bhk_sound I hInit d₂ c)
  | _, .andR1aNeg d =>
    let p := unifiedFull_bhk_sound I hInit d
    (p.1, Sum.inl p.2)
  | _, .andR1bNeg d =>
    let p := unifiedFull_bhk_sound I hInit d
    (p.1, Sum.inr p.2)
  | _, .andR3aPos d =>
    let p := unifiedFull_bhk_sound I hInit d
    (p.1, Sum.inl p.2)
  | _, .andR3bPos d =>
    let p := unifiedFull_bhk_sound I hInit d
    (p.1, Sum.inr p.2)
  | _, .andR4Neg d₁ d₂ => fun c ↦
    (unifiedFull_bhk_sound I hInit d₁ c, unifiedFull_bhk_sound I hInit d₂ c)
  | _, .andR2aPos _ d =>
    let p := unifiedFull_bhk_sound I hInit d
    (p.1, Sum.inl p.2)
  | _, .andR2bPos _ d =>
    let p := unifiedFull_bhk_sound I hInit d
    (p.1, Sum.inr p.2)
  | _, .andR3Neg _ d₁ d₂ => fun c ↦
    (unifiedFull_bhk_sound I hInit d₁ c, unifiedFull_bhk_sound I hInit d₂ c)
  | _, .andRZapPos _ d₁ d₂ => fun c ↦
    (unifiedFull_bhk_sound I hInit d₁ c, unifiedFull_bhk_sound I hInit d₂ c)
  | _, .andRZapANeg _ d =>
    let p := unifiedFull_bhk_sound I hInit d
    (p.1, Sum.inl p.2)
  | _, .andRZapBNeg _ d =>
    let p := unifiedFull_bhk_sound I hInit d
    (p.1, Sum.inr p.2)
  | _, .s1a _ d =>
    let f : CtxProof I _ → BHKProof I _ := unifiedFull_bhk_sound I hInit d
    f
  | _, .s1b _ d =>
    let p : CtxProof I _ × BHKRefut I _ := unifiedFull_bhk_sound I hInit d
    p
  | _, .s2a _ d =>
    let p : CtxProof I _ × BHKRefut I _ := unifiedFull_bhk_sound I hInit d
    p
  | _, .s2b _ d =>
    let f : CtxProof I _ → BHKProof I _ := unifiedFull_bhk_sound I hInit d
    f

/-- Under atomic mutual exclusivity `I.IsConsistent`, `UnifiedMetaVal` preserves mutual
exclusivity between meta-proof (`single`) and meta-refutation (`double`) of EVERY sequent `s`
(even with arbitrary open contexts `(Γ; Δ)`). -/
theorem unifiedMetaVal_consistent {Atom : Type u} {I : BilateralInterp.{u, v} Atom}
    (hI : I.IsConsistent) (s : BilateralSequent Atom) :
    ¬ (Nonempty (UnifiedMetaVal I ⟨.single, s⟩) ∧ Nonempty (UnifiedMetaVal I ⟨.double, s⟩)) := by
  rcases s with ⟨ctx, sign, A⟩
  cases sign with
  | pos =>
    rintro ⟨⟨f⟩, ⟨⟨c, rA⟩⟩⟩
    exact bhk_consistent_of_atomic hI A ⟨⟨f c⟩, ⟨rA⟩⟩
  | neg =>
    rintro ⟨⟨⟨c, rA⟩⟩, ⟨f⟩⟩
    exact bhk_consistent_of_atomic hI A ⟨⟨f c⟩, ⟨rA⟩⟩

/-- Section 4.3.1 (`paper.md:247`): Option 1 restores full symmetry (`S₁` + `S₂`) while STILL
preserving Background Assumption 2 (non-bivalence): there exists a consistent interpretation `I`
and sequent `s` possessing NEITHER a meta-proof nor a meta-refutation under `UnifiedMetaVal`. -/
theorem unifiedMetaVal_preserves_gaps :
    ∃ (I : BilateralInterp.{0, 0} (Fin 2)) (s : BilateralSequent (Fin 2)),
      I.IsConsistent ∧
      ¬ Nonempty (UnifiedMetaVal I ⟨.single, s⟩) ∧
      ¬ Nonempty (UnifiedMetaVal I ⟨.double, s⟩) := by
  rcases exists_consistent_gap with ⟨I, hI, _, hNoP, hNoR⟩
  refine ⟨I, BilateralSequent.mk .empty .pos (.atom 1), hI, ?_, ?_⟩
  · rintro ⟨f⟩
    exact hNoP ⟨f CtxProof.empty⟩
  · rintro ⟨⟨_, r⟩⟩
    exact hNoR ⟨r⟩

/-- On the empty context `(∅; ∅)`, `UnifiedMetaVal` for `single ⊢⁺ A` (and `double ⊢⁻ A`) is
canonically equivalent to `BHKProof I A`. -/
def unifiedMetaVal_empty_pos_equiv {Atom : Type u} (I : BilateralInterp.{u, v} Atom)
    (A : Proposition Atom) :
    UnifiedMetaVal I (MetaSequent.mkSingle .empty .pos A) ≃ BHKProof I A where
  toFun f := f CtxProof.empty
  invFun p _ := p
  left_inv f := by
    funext c
    have hc : c = CtxProof.empty := by
      ext X hX
      · exact False.elim (Finset.notMem_empty _ hX)
      · exact False.elim (Finset.notMem_empty _ hX)
    rw [hc]
  right_inv _ := rfl

/-- On the empty context `(∅; ∅)`, `UnifiedMetaVal` for `single ⊢⁻ A` (and `double ⊢⁺ A`) is
canonically equivalent to `BHKRefut I A`. -/
def unifiedMetaVal_empty_neg_equiv {Atom : Type u} (I : BilateralInterp.{u, v} Atom)
    (A : Proposition Atom) :
    UnifiedMetaVal I (MetaSequent.mkSingle .empty .neg A) ≃ BHKRefut I A where
  toFun p := p.2
  invFun r := (CtxProof.empty, r)
  left_inv p := by
    rcases p with ⟨c, r⟩
    have hc : c = CtxProof.empty := by
      ext X hX
      · exact False.elim (Finset.notMem_empty _ hX)
      · exact False.elim (Finset.notMem_empty _ hX)
    rw [hc]
  right_inv _ := rfl

/-- Footnote 21 (`paper.md:233`): connexive unified constructive meta-semantics, interpreting
both positive and negative inferences as functions from context proofs (`CtxConnexiveProof`). -/
@[expose]
def ConnexiveMetaVal {Atom : Type u} (I : BilateralInterp.{u, v} Atom)
    (m : MetaSequent Atom) : Type (max u v) :=
  match m.line, m.sequent.sign with
  | .single, .pos => CtxConnexiveProof I m.sequent.ctx → BHKProof I m.sequent.formula
  | .double, .neg => CtxConnexiveProof I m.sequent.ctx → BHKProof I m.sequent.formula
  | .single, .neg => CtxConnexiveProof I m.sequent.ctx → ConnexiveRefut I m.sequent.formula
  | .double, .pos => CtxConnexiveProof I m.sequent.ctx → ConnexiveRefut I m.sequent.formula

/-- Footnote 21 (`paper.md:233`): symmetry holds equally under the connexive unified
interpretation — ALL 16 rules of `unifiedFull` are constructively realizable under
`ConnexiveMetaVal`. -/
def unifiedFull_connexive_sound {Atom : Type u} (I : BilateralInterp.{u, v} Atom)
    {init : Set (MetaSequent Atom)} (hInit : ∀ m, m ∈ init → ConnexiveMetaVal I m) :
    ∀ {m : MetaSequent Atom}, MetaDerivation .unifiedFull init m → ConnexiveMetaVal I m
  | _, .base hm => hInit _ hm
  | _, .andR1Pos d₁ d₂ => fun c ↦
    (unifiedFull_connexive_sound I hInit d₁ c, unifiedFull_connexive_sound I hInit d₂ c)
  | _, .andR1aNeg d => fun c ↦ Sum.inl (unifiedFull_connexive_sound I hInit d c)
  | _, .andR1bNeg d => fun c ↦ Sum.inr (unifiedFull_connexive_sound I hInit d c)
  | _, .andR3aPos d => fun c ↦ Sum.inl (unifiedFull_connexive_sound I hInit d c)
  | _, .andR3bPos d => fun c ↦ Sum.inr (unifiedFull_connexive_sound I hInit d c)
  | _, .andR4Neg d₁ d₂ => fun c ↦
    (unifiedFull_connexive_sound I hInit d₁ c, unifiedFull_connexive_sound I hInit d₂ c)
  | _, .andR2aPos _ d => fun c ↦ Sum.inl (unifiedFull_connexive_sound I hInit d c)
  | _, .andR2bPos _ d => fun c ↦ Sum.inr (unifiedFull_connexive_sound I hInit d c)
  | _, .andR3Neg _ d₁ d₂ => fun c ↦
    (unifiedFull_connexive_sound I hInit d₁ c, unifiedFull_connexive_sound I hInit d₂ c)
  | _, .andRZapPos _ d₁ d₂ => fun c ↦
    (unifiedFull_connexive_sound I hInit d₁ c, unifiedFull_connexive_sound I hInit d₂ c)
  | _, .andRZapANeg _ d => fun c ↦ Sum.inl (unifiedFull_connexive_sound I hInit d c)
  | _, .andRZapBNeg _ d => fun c ↦ Sum.inr (unifiedFull_connexive_sound I hInit d c)
  | _, .s1a _ d =>
    let f : CtxConnexiveProof I _ → BHKProof I _ := unifiedFull_connexive_sound I hInit d
    f
  | _, .s1b _ d =>
    let f : CtxConnexiveProof I _ → ConnexiveRefut I _ := unifiedFull_connexive_sound I hInit d
    f
  | _, .s2a _ d =>
    let f : CtxConnexiveProof I _ → ConnexiveRefut I _ := unifiedFull_connexive_sound I hInit d
    f
  | _, .s2b _ d =>
    let f : CtxConnexiveProof I _ → BHKProof I _ := unifiedFull_connexive_sound I hInit d
    f

/-! ### Regime 3: Independent Constructive Meta-Semantics (Section 4.3.2) -/

/-- Option 2 (Section 4.3.2, `paper.md:249–272`): independent constructive meta-semantics in
which meta-proofs and meta-refutations of positive and negative sequents have four completely
independent atomic construction types, composed over conjunction via the 6 pure rules. -/
@[ext]
structure IndependentMetaModel (Atom : Type u) : Type (max u (v + 1)) where
  /-- Atomic constructions for single-lined `⊢⁺`. -/
  singlePos : Atom → Type v
  /-- Atomic constructions for double-lined `⊢⁺`. -/
  doublePos : Atom → Type v
  /-- Atomic constructions for single-lined `⊢⁻`. -/
  singleNeg : Atom → Type v
  /-- Atomic constructions for double-lined `⊢⁻`. -/
  doubleNeg : Atom → Type v

namespace IndependentMetaModel

/-- Compositional evaluation of single-lined `⊢⁺ A` in an independent meta-model. -/
@[expose]
def evalSinglePos {Atom : Type u} (M : IndependentMetaModel.{u, v} Atom) :
    Proposition Atom → Type v
  | .atom p => M.singlePos p
  | .falsum => PEmpty
  | .and A B => evalSinglePos M A × evalSinglePos M B
  | .or A B => evalSinglePos M A ⊕ evalSinglePos M B
  | .imp A B => evalSinglePos M A → evalSinglePos M B

/-- Compositional evaluation of double-lined `⊢⁺ A` in an independent meta-model. -/
@[expose]
def evalDoublePos {Atom : Type u} (M : IndependentMetaModel.{u, v} Atom) :
    Proposition Atom → Type v
  | .atom p => M.doublePos p
  | .falsum => PUnit
  | .and A B => evalDoublePos M A ⊕ evalDoublePos M B
  | .or A B => evalDoublePos M A × evalDoublePos M B
  | .imp A B => M.evalSinglePos A × evalDoublePos M B

/-- Compositional evaluation of single-lined `⊢⁻ A` in an independent meta-model. -/
@[expose]
def evalSingleNeg {Atom : Type u} (M : IndependentMetaModel.{u, v} Atom) :
    Proposition Atom → Type v
  | .atom p => M.singleNeg p
  | .falsum => PUnit
  | .and A B => evalSingleNeg M A ⊕ evalSingleNeg M B
  | .or A B => evalSingleNeg M A × evalSingleNeg M B
  | .imp A B => M.evalSinglePos A × evalSingleNeg M B

/-- Compositional evaluation of double-lined `⊢⁻ A` in an independent meta-model. -/
@[expose]
def evalDoubleNeg {Atom : Type u} (M : IndependentMetaModel.{u, v} Atom) :
    Proposition Atom → Type v
  | .atom p => M.doubleNeg p
  | .falsum => PEmpty
  | .and A B => evalDoubleNeg M A × evalDoubleNeg M B
  | .or A B => evalDoubleNeg M A ⊕ evalDoubleNeg M B
  | .imp A B => M.evalSingleNeg A → evalDoubleNeg M B

/-- Evaluation of any meta-sequent in an `IndependentMetaModel`. -/
@[expose]
def eval {Atom : Type u} (M : IndependentMetaModel.{u, v} Atom)
    (m : MetaSequent Atom) : Type v :=
  match m.line, m.sequent.sign with
  | .single, .pos => M.evalSinglePos m.sequent.formula
  | .double, .pos => M.evalDoublePos m.sequent.formula
  | .single, .neg => M.evalSingleNeg m.sequent.formula
  | .double, .neg => M.evalDoubleNeg m.sequent.formula

end IndependentMetaModel

/-- **Constructive Realizability of Option 2 (Section 4.3.2, `paper.md:266–271`)**: ALL 6 pure
conjunction rules of `RuleConfig.independent` are constructively realizable under every
`IndependentMetaModel`. -/
def independent_sound {Atom : Type u} (M : IndependentMetaModel.{u, v} Atom)
    {init : Set (MetaSequent Atom)} (hInit : ∀ m, m ∈ init → M.eval m) :
    ∀ {m : MetaSequent Atom}, MetaDerivation .independent init m → M.eval m
  | _, .base hm => hInit _ hm
  | _, .andR1Pos d₁ d₂ => (independent_sound M hInit d₁, independent_sound M hInit d₂)
  | _, .andR1aNeg d => Sum.inl (independent_sound M hInit d)
  | _, .andR1bNeg d => Sum.inr (independent_sound M hInit d)
  | _, .andR3aPos d => Sum.inl (independent_sound M hInit d)
  | _, .andR3bPos d => Sum.inr (independent_sound M hInit d)
  | _, .andR4Neg d₁ d₂ => (independent_sound M hInit d₁, independent_sound M hInit d₂)
  | _, .andR2aPos hz _ => Bool.noConfusion hz
  | _, .andR2bPos hz _ => Bool.noConfusion hz
  | _, .andR3Neg hz _ _ => Bool.noConfusion hz
  | _, .andRZapPos hz _ _ => Bool.noConfusion hz
  | _, .andRZapANeg hz _ => Bool.noConfusion hz
  | _, .andRZapBNeg hz _ => Bool.noConfusion hz
  | _, .s1a hs _ => Bool.noConfusion hs
  | _, .s1b hs _ => Bool.noConfusion hs
  | _, .s2a hs _ => Bool.noConfusion hs
  | _, .s2b hs _ => Bool.noConfusion hs

/-- **Section 4.3.2 Semantic Refutation of ALL Four Coordination Rules (`S₁ₐ`, `S₁ᵦ`, `S₂ₐ`,
`S₂ᵦ`, `paper.md:266–271`)**: there exist concrete `IndependentMetaModel`s on `Fin 2` falsifying
each of `S₁ₐ`, `S₁ᵦ`, `S₂ₐ`, and `S₂ᵦ` (and simultaneously all 6 cross-polarity conjunction rules
`∧R₂ₐ⁺`, `∧R₂ᵦ⁺`, `∧R₃⁻`, `∧R_⚡⁺`, `∧R_⚡ₐ⁻`, `∧R_⚡ᵦ⁻`)! -/
theorem independent_countermodels_all_coord_and_cross_rules :
    (∃ M : IndependentMetaModel.{0, 0} (Fin 2),
      Nonempty (M.eval (MetaSequent.mkSingle .empty .pos (.atom 0))) ∧
      ¬ Nonempty (M.eval (MetaSequent.mkDouble .empty .neg (.atom 0))) ∧
      ¬ Nonempty (M.eval (MetaSequent.mkDouble .empty .neg (.and (.atom 0) (.atom 0))))) ∧
    (∃ M : IndependentMetaModel.{0, 0} (Fin 2),
      Nonempty (M.eval (MetaSequent.mkSingle .empty .neg (.atom 0))) ∧
      ¬ Nonempty (M.eval (MetaSequent.mkDouble .empty .pos (.atom 0))) ∧
      ¬ Nonempty (M.eval (MetaSequent.mkDouble .empty .pos (.and (.atom 0) (.atom 0))))) ∧
    (∃ M : IndependentMetaModel.{0, 0} (Fin 2),
      Nonempty (M.eval (MetaSequent.mkDouble .empty .pos (.atom 0))) ∧
      ¬ Nonempty (M.eval (MetaSequent.mkSingle .empty .neg (.atom 0))) ∧
      ¬ Nonempty (M.eval (MetaSequent.mkSingle .empty .neg (.and (.atom 0) (.atom 0))))) ∧
    (∃ M : IndependentMetaModel.{0, 0} (Fin 2),
      Nonempty (M.eval (MetaSequent.mkDouble .empty .neg (.atom 0))) ∧
      ¬ Nonempty (M.eval (MetaSequent.mkSingle .empty .pos (.atom 0))) ∧
      ¬ Nonempty (M.eval (MetaSequent.mkSingle .empty .pos (.and (.atom 0) (.atom 0))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Countermodel to `S₁ₐ` and `∧R₃⁻`: only `singlePos` is inhabited on atom `0`.
    let M : IndependentMetaModel.{0, 0} (Fin 2) :=
      { singlePos := fun i ↦ PLift (i = 0)
        doublePos := fun _ ↦ PEmpty
        singleNeg := fun _ ↦ PEmpty
        doubleNeg := fun _ ↦ PEmpty }
    refine ⟨M, ⟨⟨rfl⟩⟩, fun ⟨h⟩ ↦ PEmpty.elim h, fun ⟨⟨h, _⟩⟩ ↦ PEmpty.elim h⟩
  · -- Countermodel to `S₁ᵦ`, `∧R₂ₐ⁺`, `∧R₂ᵦ⁺`: only `singleNeg` is inhabited on atom `0`.
    let M : IndependentMetaModel.{0, 0} (Fin 2) :=
      { singlePos := fun _ ↦ PEmpty
        doublePos := fun _ ↦ PEmpty
        singleNeg := fun i ↦ PLift (i = 0)
        doubleNeg := fun _ ↦ PEmpty }
    refine ⟨M, ⟨⟨rfl⟩⟩, fun ⟨h⟩ ↦ PEmpty.elim h, ?_⟩
    rintro ⟨h | h⟩ <;> exact PEmpty.elim h
  · -- Countermodel to `S₂ₐ`, `∧R_⚡ₐ⁻`, `∧R_⚡ᵦ⁻`: only `doublePos` is inhabited on atom `0`.
    let M : IndependentMetaModel.{0, 0} (Fin 2) :=
      { singlePos := fun _ ↦ PEmpty
        doublePos := fun i ↦ PLift (i = 0)
        singleNeg := fun _ ↦ PEmpty
        doubleNeg := fun _ ↦ PEmpty }
    refine ⟨M, ⟨⟨rfl⟩⟩, fun ⟨h⟩ ↦ PEmpty.elim h, ?_⟩
    rintro ⟨h | h⟩ <;> exact PEmpty.elim h
  · -- Countermodel to `S₂ᵦ` and `∧R_⚡⁺`: only `doubleNeg` is inhabited on atom `0`.
    let M : IndependentMetaModel.{0, 0} (Fin 2) :=
      { singlePos := fun _ ↦ PEmpty
        doublePos := fun _ ↦ PEmpty
        singleNeg := fun _ ↦ PEmpty
        doubleNeg := fun i ↦ PLift (i = 0) }
    refine ⟨M, ⟨⟨rfl⟩⟩, fun ⟨h⟩ ↦ PEmpty.elim h, fun ⟨⟨h, _⟩⟩ ↦ PEmpty.elim h⟩

/-- Section 4.3.2 (`paper.md:258`): a single non-degenerate `IndependentMetaModel` on `Fin 2`
supports a glut on atom `0` (both `singlePos` and `singleNeg` inhabited) and a gap on atom `1`
(all four quadrants empty), demonstrating paraconsistent non-triviality. -/
theorem independent_glut_and_gap_nontrivial :
    ∃ M : IndependentMetaModel.{0, 0} (Fin 2),
      Nonempty (M.eval (MetaSequent.mkSingle .empty .pos (.atom 0))) ∧
      Nonempty (M.eval (MetaSequent.mkSingle .empty .neg (.atom 0))) ∧
      ¬ Nonempty (M.eval (MetaSequent.mkSingle .empty .pos (.atom 1))) ∧
      ¬ Nonempty (M.eval (MetaSequent.mkSingle .empty .neg (.atom 1))) := by
  let M : IndependentMetaModel.{0, 0} (Fin 2) :=
    { singlePos := fun i ↦ PLift (i = 0)
      doublePos := fun _ ↦ PEmpty
      singleNeg := fun i ↦ PLift (i = 0)
      doubleNeg := fun _ ↦ PEmpty }
  refine ⟨M, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨⟨h⟩⟩; exact Fin.zero_ne_one h.symm
  · rintro ⟨⟨h⟩⟩; exact Fin.zero_ne_one h.symm

/-! ### Joint Unconditional Non-Degenerate Witness -/

/-- Joint unconditional non-degenerate witness on `Fin 2` demonstrating simultaneous
satisfiability of all principal structures, predicates, and proof systems in this formalization
(consistent `BilateralInterp` with Kleene bridge, consistent `KripkeModel2Int`, `SC2Int` and
`N2Int` derivations, and bilateral meta-derivations in `asymmetric`, `unifiedS12`, and
`independent`). -/
theorem nonvacuity_bilateral_systems :
    ∃ (I : BilateralInterp.{0, 0} (Fin 2)) (M : KripkeModel2Int.{0, 0} (Fin 2)),
      I.IsConsistent ∧
      M.IsConsistent ∧
      I.toKleene (.and (.atom 0) (.atom 1)) = .unknown ∧
      DerivableIn SC2IntTag (BilateralSequent.mk (.empty : BilateralCtx (Fin 2)) .pos ⊤) ∧
      DerivableIn SC2IntTag (BilateralSequent.mk (.empty : BilateralCtx (Fin 2)) .neg ⊥) ∧
      DerivableIn N2IntTag (BilateralSequent.mk (contradictoryCtx (0 : Fin 2)) .pos (.atom 0)) ∧
      DerivableIn (MetaSystemTag .unifiedS12 {MetaSequent.mkDouble .empty .neg (.atom 0)})
        (MetaSequent.mkSingle .empty .pos (.atom 0)) ∧
      DerivableIn (MetaSystemTag .independent {MetaSequent.mkSingle .empty .neg (.atom 0)})
        (MetaSequent.mkSingle .empty .neg (.and (.atom 0) (.atom 1))) := by
  let v : Fin 2 → Value := fun i ↦ if i = 0 then .true else .unknown
  let I : BilateralInterp.{0, 0} (Fin 2) := BilateralInterp.ofKleene v
  have hI : I.IsConsistent := BilateralInterp.ofKleene_isConsistent v
  let M : KripkeModel2Int.{0, 0} (Fin 2) :=
    { World := Fin 2
      preorder := inferInstance
      valPos := fun w ↦ {i | w = 1 ∧ i = 0}
      valNeg := fun w ↦ {i | w = 1 ∧ i = 1}
      valPos_mono := fun hle ⟨hw, hi⟩ ↦ ⟨le_antisymm (Fin.le_last _) (hw ▸ hle), hi⟩
      valNeg_mono := fun hle ⟨hw, hi⟩ ↦ ⟨le_antisymm (Fin.le_last _) (hw ▸ hle), hi⟩ }
  have hM : M.IsConsistent := (KripkeModel2Int.isConsistent_iff M).mpr <| by
    intro w p ⟨⟨_, h0⟩, ⟨_, h1⟩⟩
    rw [h0] at h1
    exact Fin.zero_ne_one h1
  have hAnd : I.toKleene (.and (.atom 0) (.atom 1)) = .unknown := by
    rw [BilateralInterp.toKleene_and hI,
      BilateralInterp.toKleene_ofKleene_atom, BilateralInterp.toKleene_ofKleene_atom]
    decide
  refine ⟨I, M, hI, hM, hAnd, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨SC2IntDerivation.impRPos (SC2IntDerivation.idPos (Finset.mem_insert_self _ _))⟩
  · exact ⟨SC2IntDerivation.botRNeg⟩
  · exact ⟨N2IntDerivation.assPos (Finset.mem_singleton_self _)⟩
  · exact ⟨MetaDerivation.s2b rfl (.base rfl)⟩
  · exact ⟨MetaDerivation.andR1aNeg (.base rfl)⟩

end Papers.arxiv_2510_14619
