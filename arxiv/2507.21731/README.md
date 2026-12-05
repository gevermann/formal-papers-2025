# Formalization of arXiv:2507.21731

Lean 4 (`v4.36.0`) formalization of Michiel Marcus, Frank Westers, and Anne Nijsten,
*"Modelling Arbitrary Computations in the Symbolic Model using an Equational Theory for Bounded Binary Circuits"* (`arXiv:2507.21731`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

**Scope summary:** Lemma 1 and Theorems 1–3 (`L_0`, `L_1`, `L_2` completeness), soundness and unconditional `B`-termination for all systems `E₀`–`E₃`, the Finite Variant Property (FVP) for `E₀`, non-FVP of unrestricted Boolean distributivity modulo AC, and the Section 5 small-circuit protocol are proved in full under standard Lean axioms. **Theorem 4** (`main.tex:519-521`, claiming completeness of `(Σ, B₃, Δ₃)` for `L_3`) is **refuted** as stated via an 18-element order-sorted countermodel and explicit size-3 XOR and MUX counterexamples, and its sharp **single-rule repair** `(Σ, B₃, Δ₃Repair)` (adding `¬(¬(b₀ ∨ b₁) ∨ ¬(¬b₀ ∨ b₂)) → ¬(b₀ ∨ ¬b₁) ∨ ¬(¬b₀ ∨ ¬b₂)`) is proved sound, `B₃`-terminating, and complete for `L_3`.

## Source & Attribution

- **Title**: *Modelling Arbitrary Computations in the Symbolic Model using an Equational Theory for Bounded Binary Circuits*
- **Author(s)**: Michiel Marcus, Frank Westers, Anne Nijsten
- **Copyright**: Copyright © 2025 Michiel Marcus, Frank Westers, Anne Nijsten (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.21731 (`arXiv:2507.21731`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2507_21731` and are re-exported by `Papers/arxiv_2507_21731.lean`.

| Module | Contents |
| :--- | :--- |
| `Syntax.lean` | Order-sorted signature `Σ` (`bit ≤ circuit`), terms, `BitCircuit`, size (`Lang k`), `eval`, `LogEquiv`, `Subst`, `Equation` properties, `Lit` |
| `Rewriting.lean` | `CongrEquiv`, `Step`, `StepMod`, `StepModStar`, `BConfluent`, `BCoherent`, `IsSoundOn`, `IsCompleteOn`, Lemma 1 (`lem:nf`), `HasFVP` |
| `Systems.lean` | `B₀`–`B₃`, `Δ₀`–`Δ₃`, `Δ₃Repair`, regularity, sort-preservation, sort-decreasingness, soundness, and unconditional `B`-termination |
| `CompletenessL0L1.lean` | Theorem 1 (`complete_L0`), `bConfluent_E0`, Theorem 2 (`complete_L1`), and `⊤`-elimination (`top_elimination_E1`) |
| `CompletenessL2.lean` | Normal forms `IsNF2`, reduction, semantic separation, and Theorem 3 (`complete_L2`, `sound_and_complete_L2`) |
| `RefutationL3.lean` | 18-element countermodel `CounterElem`, refutation of Theorem 4 (`not_complete_L3`, XOR & MUX counterexamples), Table 7 entry 3.6 reducibility |
| `RepairL3Normal.lean` | 21 normal-form shapes (`IsNF3Repair`) for `(Σ, B₃, Δ₃Repair)`, irreducibility (`isNF3Repair_normal`), and `normal_E3_xorPos`/`normal_E3_xorNeg` |
| `RepairL3Reduce.lean` | Full reduction of `L_3` circuits to `IsNF3Repair` modulo `B₃` (`reduce_L3_repair`) |
| `RepairL3SepSmall.lean` | 4-variable truth-table weights (`trueCount4`), 4-element AC permutations, and separation of `≤ 3`-variable shapes (`xor2`, `dual31`, `mux34`) |
| `RepairL3Sep.lean` | Separation of all 4-variable shapes and full `IsNF3Repair` set (`sep_NF3Repair`), plus repaired completeness (`complete_L3_repair`) |
| `ProtocolAndFVP.lean` | FVP for `E₀` (`hasFVP_E0`), non-FVP for unrestricted distributivity (`not_hasFVP_unrestricted_distr`), Section 5 protocol, and concrete `ℕ` witnesses |

## Main Formalized Results

| Source claim (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Section 4.1–4.2 soundness (`main.tex:346`) | `Papers.arxiv_2507_21731.sound_E0`, `sound_E1`, `sound_E2`, `sound_E3`, `sound_E3Repair` | Proved |
| Section 4.3 `B`-termination (`main.tex:577`) | `Papers.arxiv_2507_21731.terminating_E0`..`terminating_E3`, `terminating_E3Repair` | Proved |
| Lemma 1 (`lem:nf`, `main.tex:349-366`) | `Papers.arxiv_2507_21731.unique_normalForm_of_nf_criterion`, `completeness_of_nf_criterion`, `sound_and_complete_of_nf_criterion` | Proved |
| Theorem 1 (`L_0`, `main.tex:382-387`) | `Papers.arxiv_2507_21731.complete_L0`, `sound_and_complete_L0`, `bConfluent_E0` | Proved |
| Theorem 2 (`L_1`, `main.tex:415-417`) | `Papers.arxiv_2507_21731.complete_L1`, `sound_and_complete_L1`, `top_elimination_E1` | Proved |
| Theorem 3 (`L_2`, `main.tex:464-466`) | `Papers.arxiv_2507_21731.complete_L2`, `sound_and_complete_L2` | Proved |
| Theorem 4 (`L_3`, `main.tex:519-521`) | `Papers.arxiv_2507_21731.not_complete_L3`, `not_complete_L3_nat`, `not_eqvComplete_L3`, `not_congrEquiv_E3_xor`, `not_congrEquiv_E3_mux` | Refuted (see below) |
| Repaired `L_3` system (`Δ₃Repair`) | `Papers.arxiv_2507_21731.complete_L3_repair`, `sound_and_complete_L3_repair`, `xor_rewritesToSameNF_E3Repair` | Proved |
| Section 4.3 FVP for `E₀` (`main.tex:577`) | `Papers.arxiv_2507_21731.hasFVP_E0` | Proved |
| Section 3 / 4.2 non-FVP of unrestricted distributivity (`main.tex:289,334-344`) | `Papers.arxiv_2507_21731.not_hasFVP_unrestricted_distr` | Proved |
| Section 5 small-circuit protocol (`main.tex:580-622`) | `Papers.arxiv_2507_21731.adversary_knows_secret_E1`..`adversary_knows_secret_E3Repair`, `not_adversary_knows_secret_E0` | Proved |

## Refuted Key Results

- **Theorem 4 (`main.tex:519-521`, `arXiv:2507.21731`)**: The stated claim that `(Σ, B₃, Δ₃)` (Table 6 / Listing 5) is complete for `L_3` does not hold for any bit-variable type with at least two distinct variables (in particular for `X_bit = ℕ`); even undirected equational completeness in `B₃ ∪ Δ₃` fails on size-3 XOR and MUX circuits. Refuted under standard Lean axioms by `Papers.arxiv_2507_21731.not_complete_L3`, `Papers.arxiv_2507_21731.not_complete_L3_nat`, `Papers.arxiv_2507_21731.not_eqvComplete_L3`, `Papers.arxiv_2507_21731.not_congrEquiv_E3_xor`, and `Papers.arxiv_2507_21731.not_congrEquiv_E3_mux`.

Downstream results not formalized (depend on refuted Theorem 4): None (no subsequent formal theorem in the compiled paper depends on Theorem 4).

## Formalization Notes

1. **Incompleteness of `(Σ, B₃, Δ₃)` on `L_3` and its single-rule repair (`main.tex:519-521`, Appendix B `main.tex:911-962`, `arXiv:2507.21731`)**:
   In `L_3`, the two logically equivalent 2-variable XOR circuits `xorPos b₀ b₁ = ¬(¬b₀ ∨ b₁) ∨ ¬(b₀ ∨ ¬b₁)` and `xorNeg b₀ b₁ = ¬(¬(b₀ ∨ b₁) ∨ ¬(¬b₀ ∨ ¬b₁))` (and similarly the 3-variable multiplexer pair `muxPos b₀ b₁ b₂ = ¬(b₀ ∨ ¬b₁) ∨ ¬(¬b₀ ∨ ¬b₂)` and `muxNeg b₀ b₁ b₂ = ¬(¬(b₀ ∨ b₁) ∨ ¬(¬b₀ ∨ b₂))`) are both irreducible normal forms of `(Σ, B₃, Δ₃)` (`Papers.arxiv_2507_21731.normal_E3_xorPos`, `Papers.arxiv_2507_21731.normal_E3_xorNeg`) and remain distinct even in the full undirected equational theory `E₃ = B₃ ∪ Δ₃`. This is witnessed by the 18-element order-sorted `Σ`-algebra `Papers.arxiv_2507_21731.CounterElem`, which models every equation in `B₃` and every rule in `Δ₃` while separating `xorPos` from `xorNeg` (`Papers.arxiv_2507_21731.not_congrEquiv_E3_xor`) and `muxPos` from `muxNeg` (`Papers.arxiv_2507_21731.not_congrEquiv_E3_mux`), refuting completeness of `(Σ, B₃, Δ₃)` on `L_3` (`Papers.arxiv_2507_21731.not_complete_L3`, `Papers.arxiv_2507_21731.not_complete_L3_nat`, `Papers.arxiv_2507_21731.not_eqvComplete_L3`).

   The omission corresponds to a single outer-negation case on Table 7 entries 3.3 and 3.4: adding the sound, sort-decreasing, `B₃`-terminating rule
   `ruleNegComplDistr : ¬(¬(b₀ ∨ b₁) ∨ ¬(¬b₀ ∨ b₂)) → ¬(b₀ ∨ ¬b₁) ∨ ¬(¬b₀ ∨ ¬b₂)`
   to `Δ₃` yields `Δ₃Repair`, which we prove is sound (`Papers.arxiv_2507_21731.sound_E3Repair`), unconditionally `B₃`-terminating (`Papers.arxiv_2507_21731.terminating_E3Repair`), and complete for `L_3` across all 21 canonical normal-form shapes (`Papers.arxiv_2507_21731.complete_L3_repair`, `Papers.arxiv_2507_21731.sound_and_complete_L3_repair`).

2. **Reducibility of Table 7 entry 3.6 (`main.tex:545`, `arXiv:2507.21731`)**:
   Table 7 lists `nf36Term b₀ b₁ b₂ b₃ = ¬(¬(b₀ ∨ b₁) ∨ b₂) ∨ b₃` as a normal form of `E₃`. Under `(Σ, B₃, Δ₃)`, however, its subterm `¬(¬(b₀ ∨ b₁) ∨ b₂)` matches `ruleDistr` modulo `eqComm`, rewriting to `(¬(b₂ ∨ ¬b₀) ∨ ¬(b₂ ∨ ¬b₁)) ∨ b₃` (`Papers.arxiv_2507_21731.not_normal_E3_nf36Term`). This 4-variable shape (`IsNF3Pos4.dual31Or`) is included in the 21-shape normal-form classification `IsNF3Repair`.

3. **FVP scope (`main.tex:246-268, 577`)**:
   In Section 4.3, the paper reports automated verification of confluence, coherence, termination, and the FVP for `E₀`–`E₃` using Maude-NPA / MFE / AProVE. Here we formalize and prove in Lean: regularity, sort-preservation, top-sort variables, sort-decreasingness, `B`-coherence, and unconditional `B`-termination for `E₀`–`E₃` and `E₃Repair`; `B₀`-confluence and the FVP for `E₀` (`Papers.arxiv_2507_21731.bConfluent_E0`, `Papers.arxiv_2507_21731.hasFVP_E0`); and failure of FVP for unrestricted circuit-sort Boolean distributivity modulo AC (`Papers.arxiv_2507_21731.not_hasFVP_unrestricted_distr`). Notice also that `IsCompleteVariantSet` quantifies over `(B, R)`-normalized substitutions (`IsNormalizedSubstOn`), matching Escobar–Meseguer–Sasse cited in Section 2.1.5.

## Upstream Reuse

This formalization builds on `Mathlib` (`Mathlib.Logic.Relation`, `Mathlib.Data.Finset.*`, `Mathlib.Data.Multiset.*`, `Mathlib.Data.Fintype.*`, `Mathlib.Data.Set.Finite.*`, `Mathlib.Data.Prod.Lex`) and `Cslib` (`Cslib.Foundations.Relation.Defs` and `Cslib.Foundations.Relation.Termination`: `Relation.Normal`, `Relation.Terminating`, `Relation.Normalizing`, `Relation.Terminating.to_normalizing`, `Relation.Terminating.of_le`).
