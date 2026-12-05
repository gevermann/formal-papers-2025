module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Liu, "An Algorithmic
   Information-Theoretic Perspective on the Symbol Grounding Problem", arXiv:2510.05153 (v1),
   https://arxiv.org/abs/2510.05153. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.KolmogorovComplexity.ChainInequality

import PaperLib.Computability.AlgorithmicRandomness.Schnorr
import PaperLib.Computability.KolmogorovComplexity.Incompleteness
import PaperLib.Computability.KolmogorovComplexity.UpperBound

/-!
# The Algorithmic Information-Theoretic Framework and Incompleteness of Static Grounding

This module formalizes Section 2 (*The Algorithmic Information-Theoretic Framework*) and Section 3
(*The Incompleteness of Statically Grounded Systems*) of Zhangchi Liu, *An Algorithmic
Information-Theoretic Perspective on the Symbol Grounding Problem* (`arXiv:2510.05153v1`):

- **Section 2 (Definitions 2.1–2.2 and Theorem 2.3)**:
  - Worlds and symbolic systems modeled on canonical binary words `List Bool`, with conditional and
    unconditional plain ($C$) and prefix-free ($K$) Kolmogorov complexities
    (`Computability.plainComplexityCond`, `Computability.prefixComplexityCond`,
    `Computability.plainComplexity`, `Computability.prefixComplexity`).
  - Grounding as compression (`PlainGrounds`, `PrefixGrounds`), finite grounded and incompressible
    level sets of length $n$ (`plainGroundedWorldsOfLength`, `prefixGroundedWorldsOfLength`,
    `plainIncompressibleWorldsOfLength`, `prefixIncompressibleWorldsOfLength`), and uniform
    fractions (`plainGroundedFraction`, `prefixGroundedFraction`, `plainIncompressibleFraction`,
    `prefixIncompressibleFraction`).
  - Purely symbolic systems (`IsPurelySymbolicPlain`, `IsPurelySymbolicPrefix`) with bounded
    algorithmic mutual information (`plainMutualInfo_le_of_isPurelySymbolicPlain`,
    `prefixMutualInfo_le_of_isPurelySymbolicPrefix`) and bounded conditional-vs-unconditional shift
    in both plain and prefix-free models (`plainComplexityCond_le_plainComplexity_pure`,
    `plainComplexity_le_plainComplexityCond_add_pure`,
    `exists_abs_plainComplexityCond_sub_plainComplexity_le`,
    `prefixComplexityCond_le_prefixComplexity_pure`,
    `prefixComplexity_le_prefixComplexityCond_add_pure`,
    `exists_abs_prefixComplexityCond_sub_prefixComplexity_le`).
  - **Impossibility of Self-Grounding (Theorem 2.3)**: exponential sublevel counting bounds
    $< 2^{n - c}$ (`card_plainGroundedWorldsOfLength_le`, `card_plainGroundedWorldsOfLength_lt`,
    `card_prefixGroundedWorldsOfLength_lt`), uniform grounded density bounds $< 2^{-c}$ and
    incompressible-majority lower bounds $> 1 - 2^{-c}$ (`plainGroundedFraction_lt_two_inv_pow`,
    `prefixGroundedFraction_lt_two_inv_pow`, `one_sub_two_inv_pow_lt_plainIncompressibleFraction`,
    `one_sub_two_inv_pow_lt_prefixIncompressibleFraction`), asymptotic limits across fixed and
    growing threshold schedules (`tendsto_plainGroundedFraction_atTop_zero`,
    `tendsto_prefixGroundedFraction_atTop_zero`, `tendsto_plainGroundedFraction_comp_atTop_zero`,
    `tendsto_prefixGroundedFraction_comp_atTop_zero`,
    `tendsto_plainIncompressibleFraction_atTop_one`,
    `tendsto_prefixIncompressibleFraction_atTop_one`), and $\mathcal{S}_{\mathrm{pure}}$-relative
    fair-coin measure zero and unit asymptotic complexity rate on Cantor space `ℕ → Bool`
    (`not_frequently_prefixGrounds_of_isMartinLofRandom`,
    `not_frequently_plainGrounds_log_of_isMartinLofRandom`,
    `prefixGrounds_exists_threshold_frequently_measure_zero`,
    `plainGrounds_exists_threshold_frequently_measure_zero`,
    `ae_tendsto_prefixComplexityCond_div_length`,
    `ae_tendsto_plainComplexityCond_div_length`,
    `impossibility_of_self_grounding_cantor_measure_zero`).
- **Section 3 (Definition 3.1 and Theorem 3.2)**:
  - Statically grounded systems (`IsStaticallyGrounded`, `IsPrefixStaticallyGrounded`) specialized
    to compress a specific world $g$, with self and non-self (`S_g ≠ g`) intended-domain witnesses
    (`exists_self_plainComplexityCond_le`, `exists_self_prefixComplexityCond_le`,
    `exists_isStaticallyGrounded`, `exists_isPrefixStaticallyGrounded`,
    `exists_non_self_isStaticallyGrounded`, `exists_non_self_isPrefixStaticallyGrounded`).
  - **Limitation of Static Grounding (Theorem 3.2)**: two-sided conditional upper and lower bounds
    ($C(g' \mid \mathcal{S}_g) \approx |g'|$ and $K(g' \mid \mathcal{S}_g) \approx |g'|$) for
    adversarial worlds `g'` relative to `S_g` (`plainComplexityCond_le_length_add`,
    `prefixComplexityCond_le_length_add_two_log`, `limitation_of_static_grounding_plain`,
    `limitation_of_static_grounding_prefix`, `static_grounding_inductive_bias_blind_spot_plain`,
    `static_grounding_inductive_bias_blind_spot_prefix`).

## Main declarations

- `Papers.arxiv_2510_05153.PlainGrounds`, `Papers.arxiv_2510_05153.PrefixGrounds`,
  `Papers.arxiv_2510_05153.plainGroundedWorldsOfLength`,
  `Papers.arxiv_2510_05153.prefixGroundedWorldsOfLength`,
  `Papers.arxiv_2510_05153.plainIncompressibleWorldsOfLength`,
  `Papers.arxiv_2510_05153.prefixIncompressibleWorldsOfLength`,
  `Papers.arxiv_2510_05153.plainGroundedFraction`,
  `Papers.arxiv_2510_05153.prefixGroundedFraction`,
  `Papers.arxiv_2510_05153.IsPurelySymbolicPlain`,
  `Papers.arxiv_2510_05153.IsPurelySymbolicPrefix`: grounding predicates, finite level sets,
  fractions, and purely symbolic systems.
- `Papers.arxiv_2510_05153.card_plainGroundedWorldsOfLength_lt`,
  `Papers.arxiv_2510_05153.card_prefixGroundedWorldsOfLength_lt`,
  `Papers.arxiv_2510_05153.plainGroundedFraction_lt_two_inv_pow`,
  `Papers.arxiv_2510_05153.prefixGroundedFraction_lt_two_inv_pow`,
  `Papers.arxiv_2510_05153.tendsto_plainGroundedFraction_atTop_zero`,
  `Papers.arxiv_2510_05153.tendsto_prefixGroundedFraction_atTop_zero`,
  `Papers.arxiv_2510_05153.ae_tendsto_prefixComplexityCond_div_length`,
  `Papers.arxiv_2510_05153.ae_tendsto_plainComplexityCond_div_length`,
  `Papers.arxiv_2510_05153.impossibility_of_self_grounding_cantor_measure_zero`: Theorem 2.3
  (*Impossibility of Self-Grounding (AIT)*).
- `Papers.arxiv_2510_05153.IsStaticallyGrounded`,
  `Papers.arxiv_2510_05153.IsPrefixStaticallyGrounded`,
  `Papers.arxiv_2510_05153.exists_non_self_isStaticallyGrounded`,
  `Papers.arxiv_2510_05153.exists_non_self_isPrefixStaticallyGrounded`,
  `Papers.arxiv_2510_05153.limitation_of_static_grounding_plain`,
  `Papers.arxiv_2510_05153.limitation_of_static_grounding_prefix`,
  `Papers.arxiv_2510_05153.static_grounding_inductive_bias_blind_spot_plain`,
  `Papers.arxiv_2510_05153.static_grounding_inductive_bias_blind_spot_prefix`: Definition 3.1
  and Theorem 3.2 (*Limitation of Static Grounding (AIT)*).

## Source correspondence

Corresponds to
`arXiv:2510.05153`
`An_Algorithmic_Information-Theoretic_Perspective_on_the_Symbol_Grounding_Problem.tex`
(`arXiv:2510.05153v1`, Sections 2–3):
- Section 2, Definition 2.1 (`System, World, and Grounding`, lines 70–77): `PlainGrounds`,
  `plainGrounds_def`, `plainGrounds_iff`, `plainGrounds_iff_lt_sub`, `PrefixGrounds`,
  `prefixGrounds_def`, `prefixGrounds_iff`, `prefixGrounds_iff_lt_sub`,
  `plainGroundedWorldsOfLength`, `prefixGroundedWorldsOfLength`,
  `plainIncompressibleWorldsOfLength`, `prefixIncompressibleWorldsOfLength`,
  `plainGroundedFraction`, `prefixGroundedFraction`, `plainIncompressibleFraction`,
  `prefixIncompressibleFraction`.
- Section 2, Definition 2.2 (`Purely Symbolic System`, lines 79–81) and Theorem 2.3 proof steps
  3–4 (lines 90–91): `IsPurelySymbolicPlain`, `isPurelySymbolicPlain_def`,
  `isPurelySymbolicPlain_iff`, `exists_isPurelySymbolicPlain`, `IsPurelySymbolicPrefix`,
  `isPurelySymbolicPrefix_def`, `isPurelySymbolicPrefix_iff`, `exists_isPurelySymbolicPrefix`,
  `plainComplexityCond_le_plainComplexity_pure`,
  `plainComplexity_le_plainComplexityCond_add_pure`,
  `exists_abs_plainComplexityCond_sub_plainComplexity_le`,
  `plainComplexity_cond_approx_of_isPurelySymbolicPlain`,
  `plainMutualInfo_le_of_isPurelySymbolicPlain`,
  `prefixComplexityCond_le_prefixComplexity_pure`,
  `prefixComplexity_le_prefixComplexityCond_add_pure`,
  `exists_abs_prefixComplexityCond_sub_prefixComplexity_le`,
  `prefixComplexity_cond_approx_of_isPurelySymbolicPrefix`,
  `prefixMutualInfo_le_of_isPurelySymbolicPrefix`.
- Section 2, Theorem 2.3 (`Impossibility of Self-Grounding (AIT)`, lines 83–94):
  `card_plainGroundedWorldsOfLength_le`, `card_plainGroundedWorldsOfLength_lt`,
  `card_prefixGroundedWorldsOfLength_lt`, `plainGroundedFraction_lt_two_inv_pow`,
  `prefixGroundedFraction_lt_two_inv_pow`, `one_sub_two_inv_pow_lt_plainIncompressibleFraction`,
  `one_sub_two_inv_pow_lt_prefixIncompressibleFraction`, `tendsto_plainGroundedFraction_atTop_zero`,
  `tendsto_prefixGroundedFraction_atTop_zero`, `tendsto_plainGroundedFraction_comp_atTop_zero`,
  `tendsto_prefixGroundedFraction_comp_atTop_zero`,
  `tendsto_plainIncompressibleFraction_atTop_one`,
  `tendsto_prefixIncompressibleFraction_atTop_one`,
  `not_frequently_prefixGrounds_of_isMartinLofRandom`,
  `not_frequently_plainGrounds_log_of_isMartinLofRandom`,
  `prefixGrounds_frequently_measure_zero`, `prefixGrounds_exists_threshold_frequently_measure_zero`,
  `plainGrounds_frequently_measure_zero`, `plainGrounds_exists_threshold_frequently_measure_zero`,
  `ae_tendsto_prefixComplexityCond_div_length`, `ae_tendsto_plainComplexityCond_div_length`,
  `impossibility_of_self_grounding_cantor_measure_zero`.
- Section 3, Definition 3.1 (`Statically Grounded System`, lines 100–102): `IsStaticallyGrounded`,
  `isStaticallyGrounded_def`, `isStaticallyGrounded_iff`, `IsPrefixStaticallyGrounded`,
  `isPrefixStaticallyGrounded_def`, `isPrefixStaticallyGrounded_iff`,
  `exists_self_plainComplexityCond_le`, `exists_self_prefixComplexityCond_le`,
  `exists_isStaticallyGrounded`, `exists_isPrefixStaticallyGrounded`,
  `exists_non_self_isStaticallyGrounded`, `exists_non_self_isPrefixStaticallyGrounded`.
- Section 3, Theorem 3.2 (`Limitation of Static Grounding (AIT)`, lines 104–115):
  `plainComplexityCond_le_length_add`, `prefixComplexityCond_le_length_add_two_log`,
  `limitation_of_static_grounding_plain`, `limitation_of_static_grounding_prefix`,
  `static_grounding_inductive_bias_blind_spot_plain`,
  `static_grounding_inductive_bias_blind_spot_prefix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_05153

open Computability InformationTheory Filter MeasureTheory

section GroundingDefinitions

/-- A symbolic system `S : List Bool` grounds (compresses) a world `g : List Bool` by more than
`c : ℕ` bits in plain Kolmogorov complexity if `plainComplexityCond g S + c < g.length`. -/
@[expose]
def PlainGrounds (S : List Bool) (c : ℕ) (g : List Bool) : Prop :=
  plainComplexityCond g S + c < g.length

/-- Definitional characterization of `PlainGrounds`. -/
lemma plainGrounds_def (S : List Bool) (c : ℕ) (g : List Bool) :
    PlainGrounds S c g = (plainComplexityCond g S + c < g.length) := rfl

/-- Logical characterization of `PlainGrounds`. -/
@[simp, grind =]
lemma plainGrounds_iff {S : List Bool} {c : ℕ} {g : List Bool} :
    PlainGrounds S c g ↔ plainComplexityCond g S + c < g.length := Iff.rfl

/-- Classical decidability of `PlainGrounds`. -/
noncomputable instance instDecidablePlainGrounds (S : List Bool) (c : ℕ) (g : List Bool) :
    Decidable (PlainGrounds S c g) :=
  Classical.propDecidable _

/-- If `S` grounds `g` at threshold `c` in plain Kolmogorov complexity, then `c < g.length`. -/
lemma PlainGrounds.lt_length {S : List Bool} {c : ℕ} {g : List Bool}
    (h : PlainGrounds S c g) : c < g.length := by
  rw [plainGrounds_iff] at h
  omega

/-- Monotonicity of `PlainGrounds` in the compression threshold: if `c₁ ≤ c₂` and
`PlainGrounds S c₂ g`, then `PlainGrounds S c₁ g`. -/
lemma PlainGrounds.mono_threshold {S : List Bool} {c₁ c₂ : ℕ} {g : List Bool}
    (hc : c₁ ≤ c₂) (h : PlainGrounds S c₂ g) : PlainGrounds S c₁ g := by
  rw [plainGrounds_iff] at h ⊢
  omega

/-- When `c ≤ g.length`, `PlainGrounds S c g` is equivalent to
`plainComplexityCond g S < g.length - c`. -/
lemma plainGrounds_iff_lt_sub {S : List Bool} {c : ℕ} {g : List Bool} (hc : c ≤ g.length) :
    PlainGrounds S c g ↔ plainComplexityCond g S < g.length - c := by
  rw [plainGrounds_iff]
  omega

/-- A symbolic system `S : List Bool` grounds (compresses) a world `g : List Bool` by more than
`c : ℕ` bits in prefix-free Kolmogorov complexity if `prefixComplexityCond g S + c < g.length`. -/
@[expose]
def PrefixGrounds (S : List Bool) (c : ℕ) (g : List Bool) : Prop :=
  prefixComplexityCond g S + c < g.length

/-- Definitional characterization of `PrefixGrounds`. -/
lemma prefixGrounds_def (S : List Bool) (c : ℕ) (g : List Bool) :
    PrefixGrounds S c g = (prefixComplexityCond g S + c < g.length) := rfl

/-- Logical characterization of `PrefixGrounds`. -/
@[simp, grind =]
lemma prefixGrounds_iff {S : List Bool} {c : ℕ} {g : List Bool} :
    PrefixGrounds S c g ↔ prefixComplexityCond g S + c < g.length := Iff.rfl

/-- Classical decidability of `PrefixGrounds`. -/
noncomputable instance instDecidablePrefixGrounds (S : List Bool) (c : ℕ) (g : List Bool) :
    Decidable (PrefixGrounds S c g) :=
  Classical.propDecidable _

/-- If `S` grounds `g` at threshold `c` in prefix-free Kolmogorov complexity, then
`c < g.length`. -/
lemma PrefixGrounds.lt_length {S : List Bool} {c : ℕ} {g : List Bool}
    (h : PrefixGrounds S c g) : c < g.length := by
  rw [prefixGrounds_iff] at h
  omega

/-- Monotonicity of `PrefixGrounds` in the compression threshold: if `c₁ ≤ c₂` and
`PrefixGrounds S c₂ g`, then `PrefixGrounds S c₁ g`. -/
lemma PrefixGrounds.mono_threshold {S : List Bool} {c₁ c₂ : ℕ} {g : List Bool}
    (hc : c₁ ≤ c₂) (h : PrefixGrounds S c₂ g) : PrefixGrounds S c₁ g := by
  rw [prefixGrounds_iff] at h ⊢
  omega

/-- When `c ≤ g.length`, `PrefixGrounds S c g` is equivalent to
`prefixComplexityCond g S < g.length - c`. -/
lemma prefixGrounds_iff_lt_sub {S : List Bool} {c : ℕ} {g : List Bool} (hc : c ≤ g.length) :
    PrefixGrounds S c g ↔ prefixComplexityCond g S < g.length - c := by
  rw [prefixGrounds_iff]
  omega

/-- The finite set of all binary worlds `g ∈ stringsOfLength n` of length `n` that a symbolic
system `S` grounds by more than `c` bits in plain Kolmogorov complexity. -/
@[expose]
noncomputable def plainGroundedWorldsOfLength (S : List Bool) (c n : ℕ) : Finset (List Bool) :=
  (stringsOfLength n).filter (fun g ↦ PlainGrounds S c g)

/-- Definitional characterization of `plainGroundedWorldsOfLength`. -/
lemma plainGroundedWorldsOfLength_def (S : List Bool) (c n : ℕ) :
    plainGroundedWorldsOfLength S c n =
      (stringsOfLength n).filter (fun g ↦ PlainGrounds S c g) := rfl

/-- Membership characterization for `plainGroundedWorldsOfLength S c n`. -/
@[simp, grind =]
lemma mem_plainGroundedWorldsOfLength_iff {S : List Bool} {c n : ℕ} {g : List Bool} :
    g ∈ plainGroundedWorldsOfLength S c n ↔ g.length = n ∧ PlainGrounds S c g := by
  simp [plainGroundedWorldsOfLength]

/-- `plainGroundedWorldsOfLength S c n` is a subset of `stringsOfLength n`. -/
lemma plainGroundedWorldsOfLength_subset_stringsOfLength (S : List Bool) (c n : ℕ) :
    plainGroundedWorldsOfLength S c n ⊆ stringsOfLength n :=
  Finset.filter_subset _ _

/-- When `n ≤ c`, no world of length `n` can be grounded by more than `c` bits in plain Kolmogorov
complexity (`plainGroundedWorldsOfLength S c n = ∅`). -/
lemma plainGroundedWorldsOfLength_eq_empty_of_le (S : List Bool) {c n : ℕ} (h : n ≤ c) :
    plainGroundedWorldsOfLength S c n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro g hg
  rcases mem_plainGroundedWorldsOfLength_iff.mp hg with ⟨hlen, hgr⟩
  have hlt := hgr.lt_length
  omega

/-- The finite set of all binary worlds `g ∈ stringsOfLength n` of length `n` that a symbolic
system `S` grounds by more than `c` bits in prefix-free Kolmogorov complexity. -/
@[expose]
noncomputable def prefixGroundedWorldsOfLength (S : List Bool) (c n : ℕ) : Finset (List Bool) :=
  (stringsOfLength n).filter (fun g ↦ PrefixGrounds S c g)

/-- Definitional characterization of `prefixGroundedWorldsOfLength`. -/
lemma prefixGroundedWorldsOfLength_def (S : List Bool) (c n : ℕ) :
    prefixGroundedWorldsOfLength S c n =
      (stringsOfLength n).filter (fun g ↦ PrefixGrounds S c g) := rfl

/-- Membership characterization for `prefixGroundedWorldsOfLength S c n`. -/
@[simp, grind =]
lemma mem_prefixGroundedWorldsOfLength_iff {S : List Bool} {c n : ℕ} {g : List Bool} :
    g ∈ prefixGroundedWorldsOfLength S c n ↔ g.length = n ∧ PrefixGrounds S c g := by
  simp [prefixGroundedWorldsOfLength]

/-- `prefixGroundedWorldsOfLength S c n` is a subset of `stringsOfLength n`. -/
lemma prefixGroundedWorldsOfLength_subset_stringsOfLength (S : List Bool) (c n : ℕ) :
    prefixGroundedWorldsOfLength S c n ⊆ stringsOfLength n :=
  Finset.filter_subset _ _

/-- When `n ≤ c`, no world of length `n` can be grounded by more than `c` bits in prefix-free
Kolmogorov complexity (`prefixGroundedWorldsOfLength S c n = ∅`). -/
lemma prefixGroundedWorldsOfLength_eq_empty_of_le (S : List Bool) {c n : ℕ} (h : n ≤ c) :
    prefixGroundedWorldsOfLength S c n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro g hg
  rcases mem_prefixGroundedWorldsOfLength_iff.mp hg with ⟨hlen, hgr⟩
  have hlt := hgr.lt_length
  omega

/-- The finite set of all binary worlds `g ∈ stringsOfLength n` of length `n` that `S` fails to
compress by more than `c` bits in plain Kolmogorov complexity (`g.length - c ≤ C(g ∣ S)`). -/
@[expose]
noncomputable def plainIncompressibleWorldsOfLength (S : List Bool) (c n : ℕ) :
    Finset (List Bool) :=
  (stringsOfLength n).filter (fun g ↦ ¬ PlainGrounds S c g)

/-- Definitional characterization of `plainIncompressibleWorldsOfLength`. -/
lemma plainIncompressibleWorldsOfLength_def (S : List Bool) (c n : ℕ) :
    plainIncompressibleWorldsOfLength S c n =
      (stringsOfLength n).filter (fun g ↦ ¬ PlainGrounds S c g) := rfl

/-- Membership characterization for `plainIncompressibleWorldsOfLength S c n`. -/
@[simp, grind =]
lemma mem_plainIncompressibleWorldsOfLength_iff {S : List Bool} {c n : ℕ} {g : List Bool} :
    g ∈ plainIncompressibleWorldsOfLength S c n ↔
      g.length = n ∧ ¬ PlainGrounds S c g := by
  simp [plainIncompressibleWorldsOfLength]

/-- `plainIncompressibleWorldsOfLength S c n` is a subset of `stringsOfLength n`. -/
lemma plainIncompressibleWorldsOfLength_subset_stringsOfLength (S : List Bool) (c n : ℕ) :
    plainIncompressibleWorldsOfLength S c n ⊆ stringsOfLength n :=
  Finset.filter_subset _ _

/-- Partition of `stringsOfLength n` into plain-incompressible and plain-grounded worlds at
threshold `c`. -/
lemma card_plainIncompressibleWorldsOfLength_add_card_grounded_eq
    (S : List Bool) (c n : ℕ) :
    (plainIncompressibleWorldsOfLength S c n).card +
        (plainGroundedWorldsOfLength S c n).card = 2 ^ n := by
  classical
  rw [plainIncompressibleWorldsOfLength_def, plainGroundedWorldsOfLength_def,
    Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    ∑ x ∈ stringsOfLength n,
        ((if ¬ PlainGrounds S c x then 1 else 0) + (if PlainGrounds S c x then 1 else 0)) =
      ∑ _x ∈ stringsOfLength n, (1 : ℕ) :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> omega
    _ = (stringsOfLength n).card := by simp
    _ = 2 ^ n := card_stringsOfLength n

/-- The finite set of all binary worlds `g ∈ stringsOfLength n` of length `n` that `S` fails to
compress by more than `c` bits in prefix-free Kolmogorov complexity (`g.length - c ≤ K(g ∣ S)`). -/
@[expose]
noncomputable def prefixIncompressibleWorldsOfLength (S : List Bool) (c n : ℕ) :
    Finset (List Bool) :=
  (stringsOfLength n).filter (fun g ↦ ¬ PrefixGrounds S c g)

/-- Definitional characterization of `prefixIncompressibleWorldsOfLength`. -/
lemma prefixIncompressibleWorldsOfLength_def (S : List Bool) (c n : ℕ) :
    prefixIncompressibleWorldsOfLength S c n =
      (stringsOfLength n).filter (fun g ↦ ¬ PrefixGrounds S c g) := rfl

/-- Membership characterization for `prefixIncompressibleWorldsOfLength S c n`. -/
@[simp, grind =]
lemma mem_prefixIncompressibleWorldsOfLength_iff {S : List Bool} {c n : ℕ} {g : List Bool} :
    g ∈ prefixIncompressibleWorldsOfLength S c n ↔
      g.length = n ∧ ¬ PrefixGrounds S c g := by
  simp [prefixIncompressibleWorldsOfLength]

/-- `prefixIncompressibleWorldsOfLength S c n` is a subset of `stringsOfLength n`. -/
lemma prefixIncompressibleWorldsOfLength_subset_stringsOfLength (S : List Bool) (c n : ℕ) :
    prefixIncompressibleWorldsOfLength S c n ⊆ stringsOfLength n :=
  Finset.filter_subset _ _

/-- Partition of `stringsOfLength n` into prefix-incompressible and prefix-grounded worlds at
threshold `c`. -/
lemma card_prefixIncompressibleWorldsOfLength_add_card_grounded_eq
    (S : List Bool) (c n : ℕ) :
    (prefixIncompressibleWorldsOfLength S c n).card +
        (prefixGroundedWorldsOfLength S c n).card = 2 ^ n := by
  classical
  rw [prefixIncompressibleWorldsOfLength_def, prefixGroundedWorldsOfLength_def,
    Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    ∑ x ∈ stringsOfLength n,
        ((if ¬ PrefixGrounds S c x then 1 else 0) + (if PrefixGrounds S c x then 1 else 0)) =
      ∑ _x ∈ stringsOfLength n, (1 : ℕ) :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> omega
    _ = (stringsOfLength n).card := by simp
    _ = 2 ^ n := card_stringsOfLength n

end GroundingDefinitions

section PurelySymbolicAndSelfGrounding

/-- A symbolic system `S_pure : List Bool` is purely symbolic at plain complexity budget `b : ℕ`
if its unconditional plain Kolmogorov complexity satisfies `plainComplexity S_pure ≤ b` (a fixed
syntactic program of bounded information content independent of arbitrary worlds `g`). -/
@[expose]
def IsPurelySymbolicPlain (b : ℕ) (S_pure : List Bool) : Prop :=
  plainComplexity S_pure ≤ b

/-- Definitional characterization of `IsPurelySymbolicPlain`. -/
lemma isPurelySymbolicPlain_def (b : ℕ) (S_pure : List Bool) :
    IsPurelySymbolicPlain b S_pure = (plainComplexity S_pure ≤ b) := rfl

/-- Logical characterization of `IsPurelySymbolicPlain`. -/
@[simp, grind =]
lemma isPurelySymbolicPlain_iff {b : ℕ} {S_pure : List Bool} :
    IsPurelySymbolicPlain b S_pure ↔ plainComplexity S_pure ≤ b := Iff.rfl

/-- Intended-domain existence of purely symbolic systems in the plain complexity model: for every
complexity budget `b ≥ plainComplexity []`, the empty syntactic program `[]` satisfies
`IsPurelySymbolicPlain b []`. -/
theorem exists_isPurelySymbolicPlain :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ S_pure : List Bool, IsPurelySymbolicPlain b S_pure :=
  ⟨plainComplexity [], fun _ hb ↦ ⟨[], hb⟩⟩

/-- A symbolic system `S_pure : List Bool` is purely symbolic at prefix-free complexity budget
`b : ℕ` if its unconditional prefix-free Kolmogorov complexity satisfies
`prefixComplexity S_pure ≤ b`. -/
@[expose]
def IsPurelySymbolicPrefix (b : ℕ) (S_pure : List Bool) : Prop :=
  prefixComplexity S_pure ≤ b

/-- Definitional characterization of `IsPurelySymbolicPrefix`. -/
lemma isPurelySymbolicPrefix_def (b : ℕ) (S_pure : List Bool) :
    IsPurelySymbolicPrefix b S_pure = (prefixComplexity S_pure ≤ b) := rfl

/-- Logical characterization of `IsPurelySymbolicPrefix`. -/
@[simp, grind =]
lemma isPurelySymbolicPrefix_iff {b : ℕ} {S_pure : List Bool} :
    IsPurelySymbolicPrefix b S_pure ↔ prefixComplexity S_pure ≤ b := Iff.rfl

/-- Intended-domain existence of purely symbolic systems in the prefix-free complexity model: for
every complexity budget `b ≥ prefixComplexity []`, the empty syntactic program `[]` satisfies
`IsPurelySymbolicPrefix b []`. -/
theorem exists_isPurelySymbolicPrefix :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ S_pure : List Bool, IsPurelySymbolicPrefix b S_pure :=
  ⟨prefixComplexity [], fun _ hb ↦ ⟨[], hb⟩⟩

/-- Conditioning on a fixed purely symbolic system `S_pure : List Bool` never increases plain
Kolmogorov complexity by more than a universal additive constant:
`∃ c₀ : ℕ, ∀ S_pure g : List Bool, C(g ∣ S_pure) ≤ C(g) + c₀`. -/
theorem plainComplexityCond_le_plainComplexity_pure :
    ∃ c₀ : ℕ, ∀ S_pure g : List Bool,
      plainComplexityCond g S_pure ≤ plainComplexity g + c₀ := by
  obtain ⟨c₀, hc₀⟩ := plainComplexityCond_le_plainComplexity
  exact ⟨c₀, fun S_pure g ↦ hc₀ g S_pure⟩

/-- Conditioning on a fixed purely symbolic system `S_pure : List Bool` can reduce the plain
Kolmogorov complexity of a world `g` by at most `C(S_pure) + 2 ⌊log₂ C(S_pure)⌋ + c₁`. -/
theorem plainComplexity_le_plainComplexityCond_add_pure :
    ∃ c₁ : ℕ, ∀ S_pure g : List Bool,
      plainComplexity g ≤
        plainComplexityCond g S_pure + plainComplexity S_pure +
          2 * Nat.log2 (plainComplexity S_pure) + c₁ := by
  obtain ⟨c₁, hc₁⟩ := plainComplexity_le_add_cond
  refine ⟨c₁, fun S_pure g ↦ ?_⟩
  have h := hc₁ S_pure g
  omega

/-- For any fixed purely symbolic system `S_pure : List Bool`, the difference
`|(C(g ∣ S_pure) : ℤ) - (C(g) : ℤ)|` between conditional and unconditional plain complexity is
uniformly bounded across all possible worlds `g : List Bool` by a constant depending only on
`S_pure`. -/
theorem exists_abs_plainComplexityCond_sub_plainComplexity_le (S_pure : List Bool) :
    ∃ B : ℕ, ∀ g : List Bool,
      |(plainComplexityCond g S_pure : ℤ) - (plainComplexity g : ℤ)| ≤ (B : ℤ) := by
  obtain ⟨c₀, hc₀⟩ := plainComplexityCond_le_plainComplexity_pure
  obtain ⟨c₁, hc₁⟩ := plainComplexity_le_plainComplexityCond_add_pure
  refine ⟨max c₀ (plainComplexity S_pure + 2 * Nat.log2 (plainComplexity S_pure) + c₁),
    fun g ↦ ?_⟩
  have h₀ := hc₀ S_pure g
  have h₁ := hc₁ S_pure g
  have hm₀ : c₀ ≤ max c₀ (plainComplexity S_pure + 2 * Nat.log2 (plainComplexity S_pure) + c₁) :=
    le_max_left _ _
  have hm₁ : plainComplexity S_pure + 2 * Nat.log2 (plainComplexity S_pure) + c₁ ≤
      max c₀ (plainComplexity S_pure + 2 * Nat.log2 (plainComplexity S_pure) + c₁) :=
    le_max_right _ _
  rw [abs_le]
  omega

private lemma natLog2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (((Nat.le_log2 ha).mp le_rfl).trans h)

/-- Budget-uniform plain complexity approximation for purely symbolic systems: there exists `c₀ : ℕ`
such that whenever `IsPurelySymbolicPlain b S_pure`, every world `g` satisfies
`|(C(g ∣ S_pure) : ℤ) - (C(g) : ℤ)| ≤ b + 2 ⌊log₂ b⌋ + c₀`. -/
theorem plainComplexity_cond_approx_of_isPurelySymbolicPlain :
    ∃ c₀ : ℕ, ∀ {b : ℕ} {S_pure : List Bool},
      IsPurelySymbolicPlain b S_pure → ∀ g : List Bool,
        |(plainComplexityCond g S_pure : ℤ) - (plainComplexity g : ℤ)| ≤
          (b : ℤ) + 2 * (Nat.log2 b : ℤ) + (c₀ : ℤ) := by
  obtain ⟨c₁, hc₁⟩ := plainComplexityCond_le_plainComplexity_pure
  obtain ⟨c₂, hc₂⟩ := plainComplexity_le_plainComplexityCond_add_pure
  refine ⟨max c₁ c₂, fun {b} {S_pure} hS g ↦ ?_⟩
  rw [isPurelySymbolicPlain_iff] at hS
  have hlog : Nat.log2 (plainComplexity S_pure) ≤ Nat.log2 b := natLog2_mono hS
  have h₁ := hc₁ S_pure g
  have h₂ := hc₂ S_pure g
  rw [abs_le]
  omega

/-- Any purely symbolic system `S_pure` of plain complexity at most `b` shares at most
`b + 2 ⌊log₂ b⌋ + c₀` bits of plain algorithmic mutual information with any world `g`. -/
theorem plainMutualInfo_le_of_isPurelySymbolicPlain :
    ∃ c₀ : ℕ, ∀ {b : ℕ} {S_pure : List Bool},
      IsPurelySymbolicPlain b S_pure → ∀ g : List Bool,
        plainMutualInfo S_pure g ≤ (b : ℤ) + 2 * (Nat.log2 b : ℤ) + (c₀ : ℤ) := by
  obtain ⟨c₀, hc₀⟩ := plainComplexity_cond_approx_of_isPurelySymbolicPlain
  refine ⟨c₀, fun {b} {S_pure} hS g ↦ ?_⟩
  rw [plainMutualInfo_def]
  have h := hc₀ hS g
  rw [abs_le] at h
  omega

/-- Conditioning on a fixed purely symbolic system `S_pure : List Bool` never increases prefix-free
Kolmogorov complexity by more than a universal additive constant:
`∃ c₀ : ℕ, ∀ S_pure g : List Bool, K(g ∣ S_pure) ≤ K(g) + c₀`. -/
theorem prefixComplexityCond_le_prefixComplexity_pure :
    ∃ c₀ : ℕ, ∀ S_pure g : List Bool,
      prefixComplexityCond g S_pure ≤ prefixComplexity g + c₀ := by
  obtain ⟨c₀, hc₀⟩ := prefixComplexityCond_le_prefixComplexity
  exact ⟨c₀, fun S_pure g ↦ hc₀ g S_pure⟩

/-- Conditioning on a fixed purely symbolic system `S_pure : List Bool` can reduce the prefix-free
Kolmogorov complexity of a world `g` by at most `K(S_pure) + c₁`. -/
theorem prefixComplexity_le_prefixComplexityCond_add_pure :
    ∃ c₁ : ℕ, ∀ S_pure g : List Bool,
      prefixComplexity g ≤ prefixComplexityCond g S_pure + prefixComplexity S_pure + c₁ := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_le_add_cond
  refine ⟨c₁, fun S_pure g ↦ ?_⟩
  have h := hc₁ S_pure g
  omega

/-- For any fixed purely symbolic system `S_pure : List Bool`, the difference
`|(K(g ∣ S_pure) : ℤ) - (K(g) : ℤ)|` between conditional and unconditional prefix-free complexity
is uniformly bounded across all worlds `g : List Bool` by a constant depending only on `S_pure`. -/
theorem exists_abs_prefixComplexityCond_sub_prefixComplexity_le (S_pure : List Bool) :
    ∃ B : ℕ, ∀ g : List Bool,
      |(prefixComplexityCond g S_pure : ℤ) - (prefixComplexity g : ℤ)| ≤ (B : ℤ) := by
  obtain ⟨c₀, hc₀⟩ := prefixComplexityCond_le_prefixComplexity_pure
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_le_prefixComplexityCond_add_pure
  refine ⟨max c₀ (prefixComplexity S_pure + c₁), fun g ↦ ?_⟩
  have h₀ := hc₀ S_pure g
  have h₁ := hc₁ S_pure g
  have hm₀ : c₀ ≤ max c₀ (prefixComplexity S_pure + c₁) := le_max_left _ _
  have hm₁ : prefixComplexity S_pure + c₁ ≤ max c₀ (prefixComplexity S_pure + c₁) :=
    le_max_right _ _
  rw [abs_le]
  omega

/-- Budget-uniform prefix-free complexity approximation for purely symbolic systems: there exists
`c₀ : ℕ` such that whenever `IsPurelySymbolicPrefix b S_pure`, every world `g` satisfies
`|(K(g ∣ S_pure) : ℤ) - (K(g) : ℤ)| ≤ b + c₀`. -/
theorem prefixComplexity_cond_approx_of_isPurelySymbolicPrefix :
    ∃ c₀ : ℕ, ∀ {b : ℕ} {S_pure : List Bool},
      IsPurelySymbolicPrefix b S_pure → ∀ g : List Bool,
        |(prefixComplexityCond g S_pure : ℤ) - (prefixComplexity g : ℤ)| ≤
          (b : ℤ) + (c₀ : ℤ) := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexityCond_le_prefixComplexity_pure
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_le_prefixComplexityCond_add_pure
  refine ⟨max c₁ c₂, fun {b} {S_pure} hS g ↦ ?_⟩
  rw [isPurelySymbolicPrefix_iff] at hS
  have h₁ := hc₁ S_pure g
  have h₂ := hc₂ S_pure g
  rw [abs_le]
  omega

/-- Any purely symbolic system `S_pure` of prefix-free complexity at most `b` shares at most
`b + c₀` bits of prefix-free algorithmic mutual information with any world `g`. -/
theorem prefixMutualInfo_le_of_isPurelySymbolicPrefix :
    ∃ c₀ : ℕ, ∀ {b : ℕ} {S_pure : List Bool},
      IsPurelySymbolicPrefix b S_pure → ∀ g : List Bool,
        prefixMutualInfo S_pure g ≤ (b : ℤ) + (c₀ : ℤ) := by
  obtain ⟨c₀, hc₀⟩ := prefixComplexity_cond_approx_of_isPurelySymbolicPrefix
  refine ⟨c₀, fun {b} {S_pure} hS g ↦ ?_⟩
  rw [prefixMutualInfo_def]
  have h := hc₀ hS g
  rw [abs_le] at h
  omega

/-- Fundamental counting bound of AIT for plain grounding: for any symbolic system
`S : List Bool`, length `n : ℕ`, and compression threshold `c ≤ n`, the number of worlds of
length `n` that `S` grounds by more than `c` bits is at most `2 ^ (n - c) - 1`. -/
theorem card_plainGroundedWorldsOfLength_le (S : List Bool) {c n : ℕ} (hc : c ≤ n) :
    (plainGroundedWorldsOfLength S c n).card ≤ 2 ^ (n - c) - 1 := by
  have : Finite {g : List Bool | plainComplexityCond g S < n - c} :=
    (finite_plainComplexityCond_lt S (n - c)).to_subtype
  let f : {g : List Bool // g ∈ plainGroundedWorldsOfLength S c n} →
      {g : List Bool | plainComplexityCond g S < n - c} :=
    fun g ↦ ⟨g.1, by
      rcases mem_plainGroundedWorldsOfLength_iff.mp g.2 with ⟨hlen, hgr⟩
      rw [plainGrounds_iff, hlen] at hgr
      simp only [Set.mem_ofPred_eq]
      omega⟩
  have hinj : Function.Injective f := by
    intro x₁ x₂ hxy
    have hval : (f x₁).1 = (f x₂).1 := congr_arg Subtype.val hxy
    exact Subtype.ext hval
  have hle : Nat.card {g : List Bool // g ∈ plainGroundedWorldsOfLength S c n} ≤
      2 ^ (n - c) - 1 :=
    (Nat.card_le_card_of_injective f hinj).trans (card_plainComplexityCond_lt S (n - c))
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hle

/-- Strict exponential counting bound for plain grounding: for any symbolic system
`S : List Bool`, length `n : ℕ`, and compression threshold `c ≤ n`, the number of worlds of
length `n` that `S` compresses by more than `c` bits is strictly less than `2 ^ (n - c)`. -/
theorem card_plainGroundedWorldsOfLength_lt (S : List Bool) {c n : ℕ} (hc : c ≤ n) :
    (plainGroundedWorldsOfLength S c n).card < 2 ^ (n - c) := by
  have hle := card_plainGroundedWorldsOfLength_le S hc
  have hpos : 1 ≤ 2 ^ (n - c) := Nat.one_le_two_pow
  omega

/-- Strict exponential counting bound for prefix-free grounding: for any symbolic system
`S : List Bool`, length `n : ℕ`, and compression threshold `c ≤ n`, the number of worlds of
length `n` that `S` compresses by more than `c` bits in prefix-free complexity is strictly less
than `2 ^ (n - c)`. -/
theorem card_prefixGroundedWorldsOfLength_lt (S : List Bool) {c n : ℕ} (hc : c ≤ n) :
    (prefixGroundedWorldsOfLength S c n).card < 2 ^ (n - c) := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · rw [prefixGroundedWorldsOfLength_eq_empty_of_le S le_rfl, Finset.card_empty, Nat.sub_self,
      Nat.pow_zero]
    exact Nat.zero_lt_one
  · let r := n - c - 1
    have hr_succ : r + 1 = n - c := by omega
    have : Finite {g : List Bool | prefixComplexityCond g S ≤ r} :=
      (finite_prefixComplexityCond_le S r).to_subtype
    let f : {g : List Bool // g ∈ prefixGroundedWorldsOfLength S c n} →
        {g : List Bool | prefixComplexityCond g S ≤ r} :=
      fun g ↦ ⟨g.1, by
        rcases mem_prefixGroundedWorldsOfLength_iff.mp g.2 with ⟨hlen, hgr⟩
        rw [prefixGrounds_iff, hlen] at hgr
        simp only [Set.mem_ofPred_eq]
        omega⟩
    have hinj : Function.Injective f := by
      intro x₁ x₂ hxy
      have hval : (f x₁).1 = (f x₂).1 := congr_arg Subtype.val hxy
      exact Subtype.ext hval
    have hle : Nat.card {g : List Bool // g ∈ prefixGroundedWorldsOfLength S c n} ≤ 2 ^ r :=
      (Nat.card_le_card_of_injective f hinj).trans (card_prefixComplexityCond_le S r)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
    have hpow : 2 ^ (n - c) = 2 * 2 ^ r := by
      rw [← hr_succ, Nat.pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega

/-- Uniform proportion of worlds of length `n` grounded by `S` at compression threshold `c` in
plain Kolmogorov complexity. -/
@[expose]
noncomputable def plainGroundedFraction (S : List Bool) (c n : ℕ) : ℝ :=
  ((plainGroundedWorldsOfLength S c n).card : ℝ) / ((stringsOfLength n).card : ℝ)

/-- Definitional characterization of `plainGroundedFraction`. -/
lemma plainGroundedFraction_def (S : List Bool) (c n : ℕ) :
    plainGroundedFraction S c n =
      ((plainGroundedWorldsOfLength S c n).card : ℝ) / ((stringsOfLength n).card : ℝ) := rfl

/-- Uniform proportion of worlds of length `n` grounded by `S` at compression threshold `c`
in prefix-free Kolmogorov complexity. -/
@[expose]
noncomputable def prefixGroundedFraction (S : List Bool) (c n : ℕ) : ℝ :=
  ((prefixGroundedWorldsOfLength S c n).card : ℝ) / ((stringsOfLength n).card : ℝ)

/-- Definitional characterization of `prefixGroundedFraction`. -/
lemma prefixGroundedFraction_def (S : List Bool) (c n : ℕ) :
    prefixGroundedFraction S c n =
      ((prefixGroundedWorldsOfLength S c n).card : ℝ) / ((stringsOfLength n).card : ℝ) := rfl

/-- Uniform proportion of worlds of length `n` that `S` fails to ground by more than `c` bits in
plain Kolmogorov complexity. -/
@[expose]
noncomputable def plainIncompressibleFraction (S : List Bool) (c n : ℕ) : ℝ :=
  ((plainIncompressibleWorldsOfLength S c n).card : ℝ) / ((stringsOfLength n).card : ℝ)

/-- Definitional characterization of `plainIncompressibleFraction`. -/
lemma plainIncompressibleFraction_def (S : List Bool) (c n : ℕ) :
    plainIncompressibleFraction S c n =
      ((plainIncompressibleWorldsOfLength S c n).card : ℝ) / ((stringsOfLength n).card : ℝ) := rfl

/-- Uniform proportion of worlds of length `n` that `S` fails to ground by more than `c` bits
in prefix-free Kolmogorov complexity. -/
@[expose]
noncomputable def prefixIncompressibleFraction (S : List Bool) (c n : ℕ) : ℝ :=
  ((prefixIncompressibleWorldsOfLength S c n).card : ℝ) / ((stringsOfLength n).card : ℝ)

/-- Definitional characterization of `prefixIncompressibleFraction`. -/
lemma prefixIncompressibleFraction_def (S : List Bool) (c n : ℕ) :
    prefixIncompressibleFraction S c n =
      ((prefixIncompressibleWorldsOfLength S c n).card : ℝ) /
        ((stringsOfLength n).card : ℝ) := rfl

/-- The uniform plain grounded fraction `plainGroundedFraction S c n` is always non-negative. -/
theorem plainGroundedFraction_nonneg (S : List Bool) (c n : ℕ) :
    0 ≤ plainGroundedFraction S c n := by
  rw [plainGroundedFraction_def]
  positivity

/-- The uniform prefix-free grounded fraction `prefixGroundedFraction S c n` is always
non-negative. -/
theorem prefixGroundedFraction_nonneg (S : List Bool) (c n : ℕ) :
    0 ≤ prefixGroundedFraction S c n := by
  rw [prefixGroundedFraction_def]
  positivity

/-- The uniform plain incompressible fraction `plainIncompressibleFraction S c n` is always
non-negative. -/
theorem plainIncompressibleFraction_nonneg (S : List Bool) (c n : ℕ) :
    0 ≤ plainIncompressibleFraction S c n := by
  rw [plainIncompressibleFraction_def]
  positivity

/-- The uniform prefix-free incompressible fraction `prefixIncompressibleFraction S c n` is always
non-negative. -/
theorem prefixIncompressibleFraction_nonneg (S : List Bool) (c n : ℕ) :
    0 ≤ prefixIncompressibleFraction S c n := by
  rw [prefixIncompressibleFraction_def]
  positivity

/-- The plain incompressible and grounded fractions of length `n` sum to `1`. -/
theorem plainIncompressibleFraction_add_groundedFraction_eq_one (S : List Bool) (c n : ℕ) :
    plainIncompressibleFraction S c n + plainGroundedFraction S c n = 1 := by
  rw [plainIncompressibleFraction_def, plainGroundedFraction_def, ← add_div]
  have hcard :
      ((plainIncompressibleWorldsOfLength S c n).card : ℝ) +
        ((plainGroundedWorldsOfLength S c n).card : ℝ) = ((stringsOfLength n).card : ℝ) := by
    exact_mod_cast (card_plainIncompressibleWorldsOfLength_add_card_grounded_eq S c n).trans
      (card_stringsOfLength n).symm
  rw [hcard, div_self]
  rw [card_stringsOfLength]
  positivity

/-- The prefix-free incompressible and grounded fractions of length `n` sum to `1`. -/
theorem prefixIncompressibleFraction_add_groundedFraction_eq_one (S : List Bool) (c n : ℕ) :
    prefixIncompressibleFraction S c n + prefixGroundedFraction S c n = 1 := by
  rw [prefixIncompressibleFraction_def, prefixGroundedFraction_def, ← add_div]
  have hcard :
      ((prefixIncompressibleWorldsOfLength S c n).card : ℝ) +
        ((prefixGroundedWorldsOfLength S c n).card : ℝ) = ((stringsOfLength n).card : ℝ) := by
    exact_mod_cast (card_prefixIncompressibleWorldsOfLength_add_card_grounded_eq S c n).trans
      (card_stringsOfLength n).symm
  rw [hcard, div_self]
  rw [card_stringsOfLength]
  positivity

/-- Uniform exponential decay of the plain grounded fraction: for every symbolic system
`S : List Bool`, every compression threshold `c : ℕ`, and every world length `n : ℕ`, the
fraction of worlds of length `n` that `S` grounds by more than `c` bits is strictly less than
`2⁻¹ ^ c`. -/
theorem plainGroundedFraction_lt_two_inv_pow (S : List Bool) (c n : ℕ) :
    plainGroundedFraction S c n < (2 : ℝ)⁻¹ ^ c := by
  rw [plainGroundedFraction_def, card_stringsOfLength, Nat.cast_pow, Nat.cast_ofNat]
  by_cases hc : c ≤ n
  · have hlt_nat := card_plainGroundedWorldsOfLength_lt S hc
    have hlt_real : ((plainGroundedWorldsOfLength S c n).card : ℝ) < (2 : ℝ) ^ (n - c) := by
      exact_mod_cast hlt_nat
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_lt_iff₀ hpow_pos]
    have hsplit : (2 : ℝ)⁻¹ ^ c * (2 : ℝ) ^ n = (2 : ℝ) ^ (n - c) := by
      have hn : n = c + (n - c) := (Nat.add_sub_of_le hc).symm
      conv_lhs => rw [hn, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero,
        one_pow, one_mul]
    linarith
  · have hle : n ≤ c := Nat.le_of_not_ge hc
    rw [plainGroundedWorldsOfLength_eq_empty_of_le S hle, Finset.card_empty, Nat.cast_zero,
      zero_div]
    positivity

/-- Uniform exponential decay of the prefix-free grounded fraction: for every symbolic system
`S : List Bool`, every compression threshold `c : ℕ`, and every world length `n : ℕ`, the
fraction of worlds of length `n` that `S` grounds by more than `c` bits in prefix-free complexity
is strictly less than `2⁻¹ ^ c`. -/
theorem prefixGroundedFraction_lt_two_inv_pow (S : List Bool) (c n : ℕ) :
    prefixGroundedFraction S c n < (2 : ℝ)⁻¹ ^ c := by
  rw [prefixGroundedFraction_def, card_stringsOfLength, Nat.cast_pow, Nat.cast_ofNat]
  by_cases hc : c ≤ n
  · have hlt_nat := card_prefixGroundedWorldsOfLength_lt S hc
    have hlt_real : ((prefixGroundedWorldsOfLength S c n).card : ℝ) < (2 : ℝ) ^ (n - c) := by
      exact_mod_cast hlt_nat
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_lt_iff₀ hpow_pos]
    have hsplit : (2 : ℝ)⁻¹ ^ c * (2 : ℝ) ^ n = (2 : ℝ) ^ (n - c) := by
      have hn : n = c + (n - c) := (Nat.add_sub_of_le hc).symm
      conv_lhs => rw [hn, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero,
        one_pow, one_mul]
    linarith
  · have hle : n ≤ c := Nat.le_of_not_ge hc
    rw [prefixGroundedWorldsOfLength_eq_empty_of_le S hle, Finset.card_empty, Nat.cast_zero,
      zero_div]
    positivity

/-- Incompressible-majority lower bound in plain Kolmogorov complexity: strictly more than
`1 - 2⁻¹ ^ c` of all worlds of length `n` cannot be grounded by `S` at threshold `c`. -/
theorem one_sub_two_inv_pow_lt_plainIncompressibleFraction (S : List Bool) (c n : ℕ) :
    1 - (2 : ℝ)⁻¹ ^ c < plainIncompressibleFraction S c n := by
  have hsum := plainIncompressibleFraction_add_groundedFraction_eq_one S c n
  have hlt := plainGroundedFraction_lt_two_inv_pow S c n
  linarith

/-- Incompressible-majority lower bound in prefix-free Kolmogorov complexity: strictly more than
`1 - 2⁻¹ ^ c` of all worlds of length `n` cannot be grounded by `S` at threshold `c`. -/
theorem one_sub_two_inv_pow_lt_prefixIncompressibleFraction (S : List Bool) (c n : ℕ) :
    1 - (2 : ℝ)⁻¹ ^ c < prefixIncompressibleFraction S c n := by
  have hsum := prefixIncompressibleFraction_add_groundedFraction_eq_one S c n
  have hlt := prefixGroundedFraction_lt_two_inv_pow S c n
  linarith

/-- Impossibility of Self-Grounding — asymptotic vanishing of plain grounded density across
finite world lengths: for any purely symbolic system `S_pure : List Bool` and any world-length
schedule `n : ℕ → ℕ`, `plainGroundedFraction S_pure c (n c) → 0` as `c → ∞`. -/
theorem tendsto_plainGroundedFraction_atTop_zero (S_pure : List Bool) (n : ℕ → ℕ) :
    Tendsto (fun c : ℕ ↦ plainGroundedFraction S_pure c (n c)) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    (fun c ↦ plainGroundedFraction_nonneg S_pure c (n c))
    (fun c ↦ (plainGroundedFraction_lt_two_inv_pow S_pure c (n c)).le)

/-- Impossibility of Self-Grounding — asymptotic vanishing of prefix-free grounded density across
finite world lengths: for any purely symbolic system `S_pure : List Bool` and any world-length
schedule `n : ℕ → ℕ`, `prefixGroundedFraction S_pure c (n c) → 0` as `c → ∞`. -/
theorem tendsto_prefixGroundedFraction_atTop_zero (S_pure : List Bool) (n : ℕ → ℕ) :
    Tendsto (fun c : ℕ ↦ prefixGroundedFraction S_pure c (n c)) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    (fun c ↦ prefixGroundedFraction_nonneg S_pure c (n c))
    (fun c ↦ (prefixGroundedFraction_lt_two_inv_pow S_pure c (n c)).le)

/-- General growing-threshold vanishing of plain grounded density: for any purely symbolic system
`S_pure : List Bool`, any threshold schedule `c : ℕ → ℕ` diverging to `atTop`, and any length
schedule `n : ℕ → ℕ`, `plainGroundedFraction S_pure (c k) (n k) → 0` as `k → ∞`. -/
theorem tendsto_plainGroundedFraction_comp_atTop_zero (S_pure : List Bool)
    {c n : ℕ → ℕ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun k : ℕ ↦ plainGroundedFraction S_pure (c k) (n k)) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hc)
    (fun k ↦ plainGroundedFraction_nonneg S_pure (c k) (n k))
    (fun k ↦ (plainGroundedFraction_lt_two_inv_pow S_pure (c k) (n k)).le)

/-- General growing-threshold vanishing of prefix-free grounded density: for any purely symbolic
system `S_pure : List Bool`, any threshold schedule `c : ℕ → ℕ` diverging to `atTop`, and any
length schedule `n : ℕ → ℕ`, `prefixGroundedFraction S_pure (c k) (n k) → 0` as `k → ∞`. -/
theorem tendsto_prefixGroundedFraction_comp_atTop_zero (S_pure : List Bool)
    {c n : ℕ → ℕ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun k : ℕ ↦ prefixGroundedFraction S_pure (c k) (n k)) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hc)
    (fun k ↦ prefixGroundedFraction_nonneg S_pure (c k) (n k))
    (fun k ↦ (prefixGroundedFraction_lt_two_inv_pow S_pure (c k) (n k)).le)

/-- Asymptotic unit density of plain-incompressible worlds: for any purely symbolic system
`S_pure : List Bool` and world-length schedule `n : ℕ → ℕ`,
`plainIncompressibleFraction S_pure c (n c) → 1` as `c → ∞`. -/
theorem tendsto_plainIncompressibleFraction_atTop_one (S_pure : List Bool) (n : ℕ → ℕ) :
    Tendsto (fun c : ℕ ↦ plainIncompressibleFraction S_pure c (n c)) atTop (nhds 1) := by
  have hsub : (fun c : ℕ ↦ plainIncompressibleFraction S_pure c (n c)) =
      fun c : ℕ ↦ 1 - plainGroundedFraction S_pure c (n c) := by
    ext c
    linarith [plainIncompressibleFraction_add_groundedFraction_eq_one S_pure c (n c)]
  rw [hsub]
  simpa using tendsto_const_nhds.sub (tendsto_plainGroundedFraction_atTop_zero S_pure n)

/-- Asymptotic unit density of prefix-incompressible worlds: for any purely symbolic system
`S_pure : List Bool` and world-length schedule `n : ℕ → ℕ`,
`prefixIncompressibleFraction S_pure c (n c) → 1` as `c → ∞`. -/
theorem tendsto_prefixIncompressibleFraction_atTop_one (S_pure : List Bool) (n : ℕ → ℕ) :
    Tendsto (fun c : ℕ ↦ prefixIncompressibleFraction S_pure c (n c)) atTop (nhds 1) := by
  have hsub : (fun c : ℕ ↦ prefixIncompressibleFraction S_pure c (n c)) =
      fun c : ℕ ↦ 1 - prefixGroundedFraction S_pure c (n c) := by
    ext c
    linarith [prefixIncompressibleFraction_add_groundedFraction_eq_one S_pure c (n c)]
  rw [hsub]
  simpa using tendsto_const_nhds.sub (tendsto_prefixGroundedFraction_atTop_zero S_pure n)

/-- No Martin-Löf random infinite binary world `X : ℕ → Bool` can be prefix-grounded infinitely
often at any threshold `c : ℕ` by any fixed purely symbolic system `S_pure : List Bool`. -/
theorem not_frequently_prefixGrounds_of_isMartinLofRandom {X : ℕ → Bool}
    (hX : IsMartinLofRandom X) (S_pure : List Bool) (c : ℕ) :
    ¬ ∃ᶠ n in atTop, PrefixGrounds S_pure c (prefixWord X n) := by
  intro hfreq
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_le_add_cond
  have hsub : {n : ℕ | PrefixGrounds S_pure c (prefixWord X n)} ⊆
      {n : ℕ | prefixComplexity (prefixWord X n) ≤ n + (prefixComplexity S_pure + c₁)} := by
    intro n hn
    simp only [Set.mem_ofPred_eq, prefixGrounds_iff, length_prefixWord] at hn ⊢
    have h := hc₁ S_pure (prefixWord X n)
    omega
  have hfin : {n : ℕ | PrefixGrounds S_pure c (prefixWord X n)}.Finite :=
    (finite_prefixComplexity_prefixWord_le_add_of_isMartinLofRandom hX
      (prefixComplexity S_pure + c₁)).subset hsub
  exact (Nat.frequently_atTop_iff_infinite.mp hfreq) hfin

/-- For every fixed purely symbolic system `S_pure : List Bool` and compression threshold `c : ℕ`,
the set of infinite binary worlds `X : ℕ → Bool` whose prefixes are infinitely
often prefix-grounded by `S_pure` at threshold `c` has fair-coin measure `0`. -/
theorem prefixGrounds_frequently_measure_zero (S_pure : List Bool) (c : ℕ) :
    fairCoinMeasure
      {X : ℕ → Bool | ∃ᶠ n in atTop, PrefixGrounds S_pure c (prefixWord X n)} = 0 := by
  have hsub :
      {X : ℕ → Bool | ∃ᶠ n in atTop, PrefixGrounds S_pure c (prefixWord X n)} ⊆
        {X : ℕ → Bool | ¬ IsMartinLofRandom X} :=
    fun _ hX hML ↦ not_frequently_prefixGrounds_of_isMartinLofRandom hML S_pure c hX
  exact measure_mono_null hsub fairCoinMeasure_not_isMartinLofRandom

/-- For every fixed purely symbolic system `S_pure : List Bool`, the set of infinite binary worlds
`X : ℕ → Bool` that `S_pure` infinitely often prefix-grounds at some threshold `c : ℕ` has
fair-coin measure `0`. -/
theorem prefixGrounds_exists_threshold_frequently_measure_zero (S_pure : List Bool) :
    fairCoinMeasure
      {X : ℕ → Bool | ∃ c : ℕ, ∃ᶠ n in atTop, PrefixGrounds S_pure c (prefixWord X n)} = 0 := by
  have hsub :
      {X : ℕ → Bool | ∃ c : ℕ, ∃ᶠ n in atTop, PrefixGrounds S_pure c (prefixWord X n)} ⊆
        {X : ℕ → Bool | ¬ IsMartinLofRandom X} :=
    fun _ ⟨c, hX⟩ hML ↦ not_frequently_prefixGrounds_of_isMartinLofRandom hML S_pure c hX
  exact measure_mono_null hsub fairCoinMeasure_not_isMartinLofRandom

/-- No Martin-Löf random infinite binary world `X : ℕ → Bool` can be plain-grounded infinitely
often beyond `5 * Nat.log2 n + c` bits by any fixed purely symbolic system `S_pure : List Bool`. -/
theorem not_frequently_plainGrounds_log_of_isMartinLofRandom {X : ℕ → Bool}
    (hX : IsMartinLofRandom X) (S_pure : List Bool) (c : ℕ) :
    ¬ ∃ᶠ n in atTop, PlainGrounds S_pure (5 * Nat.log2 n + c) (prefixWord X n) := by
  intro hfreq
  obtain ⟨b₁, hb₁⟩ := exists_le_plainComplexity_add_four_mul_log2_of_isMartinLofRandom hX
  obtain ⟨b₂, hb₂⟩ := plainComplexity_le_add_cond
  let B := b₁ + plainComplexity S_pure + 2 * Nat.log2 (plainComplexity S_pure) + b₂
  obtain ⟨n, hn_ge, hn_gr⟩ := Filter.frequently_atTop.mp hfreq (2 ^ (B + 1))
  rw [plainGrounds_iff, length_prefixWord] at hn_gr
  have h₁ := hb₁ n
  have h₂ := hb₂ S_pure (prefixWord X n)
  have hlog : Nat.log2 n ≤ B := by omega
  have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hpow : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (B + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- For every fixed purely symbolic system `S_pure : List Bool` and offset `c : ℕ`, the set of
infinite binary worlds `X : ℕ → Bool` whose prefixes are infinitely often plain-grounded by
`S_pure` beyond `5 * Nat.log2 n + c` bits has fair-coin measure `0`. -/
theorem plainGrounds_frequently_measure_zero (S_pure : List Bool) (c : ℕ) :
    fairCoinMeasure
      {X : ℕ → Bool |
        ∃ᶠ n in atTop, PlainGrounds S_pure (5 * Nat.log2 n + c) (prefixWord X n)} = 0 := by
  have hsub :
      {X : ℕ → Bool |
          ∃ᶠ n in atTop, PlainGrounds S_pure (5 * Nat.log2 n + c) (prefixWord X n)} ⊆
        {X : ℕ → Bool | ¬ IsMartinLofRandom X} :=
    fun _ hX hML ↦ not_frequently_plainGrounds_log_of_isMartinLofRandom hML S_pure c hX
  exact measure_mono_null hsub fairCoinMeasure_not_isMartinLofRandom

/-- For every fixed purely symbolic system `S_pure : List Bool`, the set of infinite binary worlds
`X : ℕ → Bool` whose prefixes are infinitely often plain-grounded beyond `5 * Nat.log2 n + c` bits
for some `c : ℕ` has fair-coin measure `0`. -/
theorem plainGrounds_exists_threshold_frequently_measure_zero (S_pure : List Bool) :
    fairCoinMeasure
      {X : ℕ → Bool |
        ∃ c : ℕ, ∃ᶠ n in atTop,
          PlainGrounds S_pure (5 * Nat.log2 n + c) (prefixWord X n)} = 0 := by
  have hsub :
      {X : ℕ → Bool |
          ∃ c : ℕ, ∃ᶠ n in atTop,
            PlainGrounds S_pure (5 * Nat.log2 n + c) (prefixWord X n)} ⊆
        {X : ℕ → Bool | ¬ IsMartinLofRandom X} :=
    fun _ ⟨c, hX⟩ hML ↦ not_frequently_plainGrounds_log_of_isMartinLofRandom hML S_pure c hX
  exact measure_mono_null hsub fairCoinMeasure_not_isMartinLofRandom

private lemma two_mul_add_one_le_four_mul_two_pow (m : ℕ) : 2 * m + 1 ≤ 4 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

private lemma sq_le_four_mul_two_pow (m : ℕ) : m ^ 2 ≤ 4 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hlin := two_mul_add_one_le_four_mul_two_pow m
    have hsq : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
    have hpow : 4 * 2 ^ (m + 1) = 4 * 2 ^ m + 4 * 2 ^ m := by
      rw [Nat.pow_succ]
      ring
    omega

private lemma tendsto_natLog2_div_atTop_zero :
    Tendsto (fun n : ℕ ↦ (Nat.log2 n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn0 : n ≠ 0 := by omega
  have hNn : N ≤ n := (le_max_left N 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hN_real : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have hgt : 4 / ε ^ 2 < (n : ℝ) := hN.trans_le hN_real
  have hpow_le : 2 ^ Nat.log2 n ≤ n := (Nat.le_log2 hn0).mp le_rfl
  have hsq_nat : (Nat.log2 n) ^ 2 ≤ 4 * n :=
    (sq_le_four_mul_two_pow (Nat.log2 n)).trans (Nat.mul_le_mul_left 4 hpow_le)
  have hsq_real : (Nat.log2 n : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast hsq_nat
  have hmul : 4 < ε ^ 2 * (n : ℝ) := by
    have h := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hgt
    linarith
  have hstrict : (Nat.log2 n : ℝ) ^ 2 < (ε * (n : ℝ)) ^ 2 := by
    have h1 : 4 * (n : ℝ) < ε ^ 2 * (n : ℝ) * (n : ℝ) := by nlinarith
    linarith
  have hlt : (Nat.log2 n : ℝ) < ε * (n : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (Nat.log2 n : ℝ) := Nat.cast_nonneg _
    have hpos : (0 : ℝ) < ε * (n : ℝ) := mul_pos hε hn_pos
    nlinarith
  have hdiv : (Nat.log2 n : ℝ) / (n : ℝ) < ε := (div_lt_iff₀ hn_pos).mpr hlt
  have hnonneg : 0 ≤ (Nat.log2 n : ℝ) / (n : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hdiv

private lemma tendsto_const_div_nat_zero (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Almost every infinite binary world `X : ℕ → Bool` satisfies
`K(prefixWord X n ∣ S_pure) / n → 1` as `n → ∞`, so a fixed purely symbolic system `S_pure`
achieves zero asymptotic compression rate on almost all worlds. -/
theorem ae_tendsto_prefixComplexityCond_div_length (S_pure : List Bool) :
    ∀ᵐ X ∂fairCoinMeasure,
      Tendsto (fun n : ℕ ↦ (prefixComplexityCond (prefixWord X n) S_pure : ℝ) / (n : ℝ))
        atTop (nhds 1) := by
  filter_upwards [ae_isMartinLofRandom] with X hX
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_le_add_cond
  obtain ⟨c₂, hc₂⟩ := isPrefixComplexRandom_iff.mp hX.isPrefixComplexRandom
  obtain ⟨c₃, hc₃⟩ := prefixComplexityCond_le_prefixComplexity
  obtain ⟨c₄, hc₄⟩ := prefixComplexity_le_length_add_two_log
  let loN := prefixComplexity S_pure + c₁ + c₂
  let hiN := c₃ + c₄
  have hlo : ∀ᶠ n : ℕ in atTop,
      1 - (loN : ℝ) / (n : ℝ) ≤
        (prefixComplexityCond (prefixWord X n) S_pure : ℝ) / (n : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 := hc₁ S_pure (prefixWord X n)
    have h2 := hc₂ n
    have hnat : n ≤ prefixComplexityCond (prefixWord X n) S_pure + loN := by omega
    have hreal : (n : ℝ) ≤
        (prefixComplexityCond (prefixWord X n) S_pure : ℝ) + (loN : ℝ) := by
      exact_mod_cast hnat
    have hle : (n : ℝ) - (loN : ℝ) ≤
        (prefixComplexityCond (prefixWord X n) S_pure : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hle hn_pos.le
    simpa [sub_div, div_self hn_pos.ne'] using hdiv
  have hhi : ∀ᶠ n : ℕ in atTop,
      (prefixComplexityCond (prefixWord X n) S_pure : ℝ) / (n : ℝ) ≤
        1 + 2 * ((Nat.log2 n : ℝ) / (n : ℝ)) + (hiN : ℝ) / (n : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h3 := hc₃ (prefixWord X n) S_pure
    have h4 := hc₄ (prefixWord X n)
    rw [length_prefixWord] at h4
    have hnat : prefixComplexityCond (prefixWord X n) S_pure ≤
        n + 2 * Nat.log2 n + hiN := by omega
    have hreal : (prefixComplexityCond (prefixWord X n) S_pure : ℝ) ≤
        (n : ℝ) + 2 * (Nat.log2 n : ℝ) + (hiN : ℝ) := by
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hreal hn_pos.le
    simpa [add_div, mul_div_assoc, div_self hn_pos.ne'] using hdiv
  have ht_lo : Tendsto (fun n : ℕ ↦ 1 - (loN : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_nat_zero (loN : ℝ))
  have ht_hi : Tendsto
      (fun n : ℕ ↦ 1 + 2 * ((Nat.log2 n : ℝ) / (n : ℝ)) + (hiN : ℝ) / (n : ℝ))
      atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds.add
      (tendsto_const_nhds.mul tendsto_natLog2_div_atTop_zero)).add
        (tendsto_const_div_nat_zero (hiN : ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi hlo hhi

/-- Almost every infinite binary world `X : ℕ → Bool` satisfies
`C(prefixWord X n ∣ S_pure) / n → 1` as `n → ∞`, so a fixed purely symbolic system `S_pure`
achieves zero asymptotic compression rate in plain complexity on almost all worlds. -/
theorem ae_tendsto_plainComplexityCond_div_length (S_pure : List Bool) :
    ∀ᵐ X ∂fairCoinMeasure,
      Tendsto (fun n : ℕ ↦ (plainComplexityCond (prefixWord X n) S_pure : ℝ) / (n : ℝ))
        atTop (nhds 1) := by
  filter_upwards [ae_isMartinLofRandom] with X hX
  obtain ⟨c₁, hc₁⟩ := exists_le_plainComplexity_add_four_mul_log2_of_isMartinLofRandom hX
  obtain ⟨c₂, hc₂⟩ := plainComplexity_le_add_cond
  obtain ⟨c₃, hc₃⟩ := plainComplexityCond_le_plainComplexity
  obtain ⟨c₄, hc₄⟩ := plainComplexity_le_length
  let loN := c₁ + plainComplexity S_pure + 2 * Nat.log2 (plainComplexity S_pure) + c₂
  let hiN := c₃ + c₄
  have hlo : ∀ᶠ n : ℕ in atTop,
      1 - 4 * ((Nat.log2 n : ℝ) / (n : ℝ)) - (loN : ℝ) / (n : ℝ) ≤
        (plainComplexityCond (prefixWord X n) S_pure : ℝ) / (n : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 := hc₁ n
    have h2 := hc₂ S_pure (prefixWord X n)
    have hnat : n ≤ plainComplexityCond (prefixWord X n) S_pure + 4 * Nat.log2 n + loN := by
      omega
    have hreal : (n : ℝ) ≤ (plainComplexityCond (prefixWord X n) S_pure : ℝ) +
        4 * (Nat.log2 n : ℝ) + (loN : ℝ) := by
      exact_mod_cast hnat
    have hle : (n : ℝ) - 4 * (Nat.log2 n : ℝ) - (loN : ℝ) ≤
        (plainComplexityCond (prefixWord X n) S_pure : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hle hn_pos.le
    simpa [sub_div, mul_div_assoc, div_self hn_pos.ne'] using hdiv
  have hhi : ∀ᶠ n : ℕ in atTop,
      (plainComplexityCond (prefixWord X n) S_pure : ℝ) / (n : ℝ) ≤
        1 + (hiN : ℝ) / (n : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h3 := hc₃ (prefixWord X n) S_pure
    have h4 := hc₄ (prefixWord X n)
    rw [length_prefixWord] at h4
    have hnat : plainComplexityCond (prefixWord X n) S_pure ≤ n + hiN := by omega
    have hreal : (plainComplexityCond (prefixWord X n) S_pure : ℝ) ≤ (n : ℝ) + (hiN : ℝ) := by
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hreal hn_pos.le
    simpa [add_div, div_self hn_pos.ne'] using hdiv
  have ht_lo : Tendsto
      (fun n : ℕ ↦ 1 - 4 * ((Nat.log2 n : ℝ) / (n : ℝ)) - (loN : ℝ) / (n : ℝ))
      atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds.sub
      (tendsto_const_nhds.mul tendsto_natLog2_div_atTop_zero)).sub
        (tendsto_const_div_nat_zero (loN : ℝ)))
  have ht_hi : Tendsto (fun n : ℕ ↦ 1 + (hiN : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_nat_zero (hiN : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi hlo hhi

/-- Impossibility of Self-Grounding on infinite binary worlds in Cantor space `ℕ → Bool` relative
to any purely symbolic system `S_pure : List Bool` and threshold `c : ℕ`:
1. The sets of worlds infinitely often grounded by `S_pure` (at threshold `c` or at any threshold
   in prefix-free complexity, and beyond `5 * Nat.log2 n + c` in plain complexity) have
   `fairCoinMeasure` equal to `0`.
2. Non-Martin-Löf-random worlds have measure `0` and Martin-Löf-random worlds have measure `1`.
3. Almost everywhere, `K(prefixWord X n ∣ S_pure) / n → 1` and `C(prefixWord X n ∣ S_pure) / n → 1`
   as `n → ∞`. -/
theorem impossibility_of_self_grounding_cantor_measure_zero (S_pure : List Bool) (c : ℕ) :
    fairCoinMeasure
      {X : ℕ → Bool | ∃ c' : ℕ, ∃ᶠ n in atTop, PrefixGrounds S_pure c' (prefixWord X n)} = 0 ∧
    fairCoinMeasure
      {X : ℕ → Bool | ∃ᶠ n in atTop, PrefixGrounds S_pure c (prefixWord X n)} = 0 ∧
    fairCoinMeasure
      {X : ℕ → Bool |
        ∃ᶠ n in atTop, PlainGrounds S_pure (5 * Nat.log2 n + c) (prefixWord X n)} = 0 ∧
    fairCoinMeasure {X : ℕ → Bool | ¬ IsMartinLofRandom X} = 0 ∧
    fairCoinMeasure {X : ℕ → Bool | IsMartinLofRandom X} = 1 ∧
    (∀ᵐ X ∂fairCoinMeasure,
      Tendsto (fun n : ℕ ↦ (prefixComplexityCond (prefixWord X n) S_pure : ℝ) / (n : ℝ))
        atTop (nhds 1)) ∧
    (∀ᵐ X ∂fairCoinMeasure,
      Tendsto (fun n : ℕ ↦ (plainComplexityCond (prefixWord X n) S_pure : ℝ) / (n : ℝ))
        atTop (nhds 1)) :=
  ⟨prefixGrounds_exists_threshold_frequently_measure_zero S_pure,
    prefixGrounds_frequently_measure_zero S_pure c,
    plainGrounds_frequently_measure_zero S_pure c,
    fairCoinMeasure_not_isMartinLofRandom,
    fairCoinMeasure_isMartinLofRandom,
    ae_tendsto_prefixComplexityCond_div_length S_pure,
    ae_tendsto_plainComplexityCond_div_length S_pure⟩

end PurelySymbolicAndSelfGrounding

section StaticallyGroundedSystems

/-- A symbolic system `S_g : List Bool` is statically grounded for a specific world `g : List Bool`
at compression threshold `c : ℕ` in plain Kolmogorov complexity if it compresses `g` by more than
`c` bits (`PlainGrounds S_g c g`). -/
@[expose]
def IsStaticallyGrounded (S_g : List Bool) (c : ℕ) (g : List Bool) : Prop :=
  PlainGrounds S_g c g

/-- Definitional characterization of `IsStaticallyGrounded`. -/
lemma isStaticallyGrounded_def (S_g : List Bool) (c : ℕ) (g : List Bool) :
    IsStaticallyGrounded S_g c g = PlainGrounds S_g c g := rfl

/-- Logical characterization of `IsStaticallyGrounded`. -/
@[simp, grind =]
lemma isStaticallyGrounded_iff {S_g : List Bool} {c : ℕ} {g : List Bool} :
    IsStaticallyGrounded S_g c g ↔ plainComplexityCond g S_g + c < g.length := Iff.rfl

/-- A symbolic system `S_g : List Bool` is statically grounded for a specific world `g : List Bool`
at compression threshold `c : ℕ` in prefix-free Kolmogorov complexity if it compresses `g` by more
than `c` bits (`PrefixGrounds S_g c g`). -/
@[expose]
def IsPrefixStaticallyGrounded (S_g : List Bool) (c : ℕ) (g : List Bool) : Prop :=
  PrefixGrounds S_g c g

/-- Definitional characterization of `IsPrefixStaticallyGrounded`. -/
lemma isPrefixStaticallyGrounded_def (S_g : List Bool) (c : ℕ) (g : List Bool) :
    IsPrefixStaticallyGrounded S_g c g = PrefixGrounds S_g c g := rfl

/-- Logical characterization of `IsPrefixStaticallyGrounded`. -/
@[simp, grind =]
lemma isPrefixStaticallyGrounded_iff {S_g : List Bool} {c : ℕ} {g : List Bool} :
    IsPrefixStaticallyGrounded S_g c g ↔ prefixComplexityCond g S_g + c < g.length := Iff.rfl

/-- Self-conditioning upper bound for plain Kolmogorov complexity: there exists a universal
constant `c₀ : ℕ` such that `plainComplexityCond g g ≤ c₀` for every world `g : List Bool`. -/
theorem exists_self_plainComplexityCond_le :
    ∃ c₀ : ℕ, ∀ g : List Bool, plainComplexityCond g g ≤ c₀ := by
  have hM : IsPlainMachine (fun _ y ↦ Part.some y) :=
    isPlainMachine_iff.mpr Computable.snd.partrec
  obtain ⟨c₀, hc₀⟩ := plainComplexityCond_le_of_isPlainMachine hM
  refine ⟨c₀, fun g ↦ ?_⟩
  simpa using hc₀ [] g g (Part.mem_some g)

/-- Self-conditioning upper bound for prefix-free Kolmogorov complexity: there exists a universal
constant `c₀ : ℕ` such that `prefixComplexityCond g g ≤ c₀` for every world `g : List Bool`. -/
theorem exists_self_prefixComplexityCond_le :
    ∃ c₀ : ℕ, ∀ g : List Bool, prefixComplexityCond g g ≤ c₀ := by
  have hprim : Primrec (fun py : List Bool × List Bool ↦
      if py.1 = [] then some py.2 else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const []))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  have hM : IsPrefixFreeMachine (fun p y ↦ Part.ofOption (if p = [] then some y else none)) := by
    refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr hprim.to_comp.ofOption, fun y ↦ ?_⟩
    have hsub : {p : List Bool |
        (Part.ofOption (if p = [] then some y else none)).Dom} ⊆ {[]} := by
      intro p hp
      simp only [Set.mem_ofPred_eq, Part.ofOption_dom] at hp
      split_ifs at hp with hp_nil
      · exact Set.mem_singleton_iff.mpr hp_nil
      · simp at hp
    exact (isPrefixFree_singleton []).anti hsub
  obtain ⟨c₀, hc₀⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hM
  refine ⟨c₀, fun g ↦ ?_⟩
  simpa using hc₀ [] g g (by simp)

/-- Intended-domain existence of statically grounded systems in the plain complexity model: there
exists a universal constant `c₀ : ℕ` such that for every compression threshold `c : ℕ` and every
world `g : List Bool` of length `c₀ + c < g.length`, the specialized system `S_g := g` statically
grounds `g` at threshold `c` (`IsStaticallyGrounded g c g`). -/
theorem exists_isStaticallyGrounded :
    ∃ c₀ : ℕ, ∀ (c : ℕ) (g : List Bool),
      c₀ + c < g.length → IsStaticallyGrounded g c g := by
  obtain ⟨c₀, hc₀⟩ := exists_self_plainComplexityCond_le
  refine ⟨c₀, fun c g hlen ↦ ?_⟩
  rw [isStaticallyGrounded_iff]
  have hle := hc₀ g
  omega

/-- Intended-domain existence of statically grounded systems in the prefix-free complexity model:
there exists a universal constant `c₀ : ℕ` such that for every compression threshold `c : ℕ` and
every world `g : List Bool` of length `c₀ + c < g.length`, the specialized system `S_g := g`
statically grounds `g` at threshold `c` (`IsPrefixStaticallyGrounded g c g`). -/
theorem exists_isPrefixStaticallyGrounded :
    ∃ c₀ : ℕ, ∀ (c : ℕ) (g : List Bool),
      c₀ + c < g.length → IsPrefixStaticallyGrounded g c g := by
  obtain ⟨c₀, hc₀⟩ := exists_self_prefixComplexityCond_le
  refine ⟨c₀, fun c g hlen ↦ ?_⟩
  rw [isPrefixStaticallyGrounded_iff]
  have hle := hc₀ g
  omega

private def flipHeadFalse (y : List Bool) : List Bool :=
  if y.length = 0 then [] else false :: y.drop 1

private lemma primrec_flipHeadFalse : Primrec flipHeadFalse :=
  Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0))
    (Primrec.const [])
    (Primrec.list_cons.comp (Primrec.const false)
      (Primrec.list_drop.comp (Primrec.const 1) Primrec.id))

private lemma flipHeadFalse_true_cons (xs : List Bool) :
    flipHeadFalse (true :: xs) = false :: xs := rfl

/-- Non-self intended-domain existence of statically grounded systems in the plain complexity model:
there exists a universal constant `c₀ : ℕ` such that for every threshold `c : ℕ` and length
`n ≥ c₀ + c`, there exist a distinct system `S_g` and world `g` of length `n + 1` with `S_g ≠ g`
and `IsStaticallyGrounded S_g c g`. -/
theorem exists_non_self_isStaticallyGrounded :
    ∃ c₀ : ℕ, ∀ c n : ℕ, c₀ + c ≤ n →
      ∃ S_g g : List Bool,
        g.length = n + 1 ∧ S_g ≠ g ∧ IsStaticallyGrounded S_g c g := by
  have hM : IsPlainMachine (fun _ y ↦ Part.some (flipHeadFalse y)) :=
    isPlainMachine_iff.mpr (primrec_flipHeadFalse.comp Primrec.snd).to_comp.partrec
  obtain ⟨c₀, hc₀⟩ := plainComplexityCond_le_of_isPlainMachine hM
  refine ⟨c₀, fun c n hlen ↦ ?_⟩
  let S_g := true :: List.replicate n false
  let g := false :: List.replicate n false
  have hne : S_g ≠ g := by
    intro h
    have := congr_arg List.head? h
    simp [S_g, g] at this
  have hle : plainComplexityCond g S_g ≤ c₀ := by
    have hmem : g ∈ Part.some (flipHeadFalse S_g) := by
      rw [Part.mem_some_iff, show flipHeadFalse S_g = g from flipHeadFalse_true_cons _]
    simpa using hc₀ [] g S_g hmem
  have hglen : g.length = n + 1 := by simp [g]
  refine ⟨S_g, g, hglen, hne, ?_⟩
  rw [isStaticallyGrounded_iff, hglen]
  omega

/-- Non-self intended-domain existence of statically grounded systems in the prefix-free complexity
model: there exists a universal constant `c₀ : ℕ` such that for every threshold `c : ℕ` and length
`n ≥ c₀ + c`, there exist a distinct system `S_g` and world `g` of length `n + 1` with `S_g ≠ g`
and `IsPrefixStaticallyGrounded S_g c g`. -/
theorem exists_non_self_isPrefixStaticallyGrounded :
    ∃ c₀ : ℕ, ∀ c n : ℕ, c₀ + c ≤ n →
      ∃ S_g g : List Bool,
        g.length = n + 1 ∧ S_g ≠ g ∧ IsPrefixStaticallyGrounded S_g c g := by
  have hprim : Primrec (fun py : List Bool × List Bool ↦
      if py.1 = [] then some (flipHeadFalse py.2) else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const []))
      (Primrec.option_some.comp (primrec_flipHeadFalse.comp Primrec.snd)) (Primrec.const none)
  have hM : IsPrefixFreeMachine
      (fun p y ↦ Part.ofOption (if p = [] then some (flipHeadFalse y) else none)) := by
    refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr hprim.to_comp.ofOption, fun y ↦ ?_⟩
    have hsub : {p : List Bool |
        (Part.ofOption (if p = [] then some (flipHeadFalse y) else none)).Dom} ⊆ {[]} := by
      intro p hp
      simp only [Set.mem_ofPred_eq, Part.ofOption_dom] at hp
      split_ifs at hp with hp_nil
      · exact Set.mem_singleton_iff.mpr hp_nil
      · simp at hp
    exact (isPrefixFree_singleton []).anti hsub
  obtain ⟨c₀, hc₀⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hM
  refine ⟨c₀, fun c n hlen ↦ ?_⟩
  let S_g := true :: List.replicate n false
  let g := false :: List.replicate n false
  have hne : S_g ≠ g := by
    intro h
    have := congr_arg List.head? h
    simp [S_g, g] at this
  have hle : prefixComplexityCond g S_g ≤ c₀ := by
    have hmem : g ∈ Part.ofOption (if ([] : List Bool) = [] then some (flipHeadFalse S_g)
        else none) := by
      simp [show flipHeadFalse S_g = g from flipHeadFalse_true_cons _]
    simpa using hc₀ [] g S_g hmem
  have hglen : g.length = n + 1 := by simp [g]
  refine ⟨S_g, g, hglen, hne, ?_⟩
  rw [isPrefixStaticallyGrounded_iff, hglen]
  omega

/-- Conditional plain Kolmogorov complexity upper bound by string length up to a uniform additive
constant: `∃ c₀ : ℕ, ∀ x y : List Bool, C(x ∣ y) ≤ |x| + c₀`. -/
theorem plainComplexityCond_le_length_add :
    ∃ c₀ : ℕ, ∀ x y : List Bool, plainComplexityCond x y ≤ x.length + c₀ := by
  obtain ⟨c₁, hc₁⟩ := plainComplexityCond_le_plainComplexity
  obtain ⟨c₂, hc₂⟩ := plainComplexity_le_length
  refine ⟨c₁ + c₂, fun x y ↦ ?_⟩
  have h₁ := hc₁ x y
  have h₂ := hc₂ x
  omega

/-- Conditional prefix-free Kolmogorov complexity upper bound by string length plus logarithmic
delimiter overhead up to a uniform additive constant:
`∃ c₀ : ℕ, ∀ x y : List Bool, K(x ∣ y) ≤ |x| + 2 ⌊log₂ |x|⌋ + c₀`. -/
theorem prefixComplexityCond_le_length_add_two_log :
    ∃ c₀ : ℕ, ∀ x y : List Bool,
      prefixComplexityCond x y ≤ x.length + 2 * Nat.log2 x.length + c₀ := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexityCond_le_prefixComplexity
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_le_length_add_two_log
  refine ⟨c₁ + c₂, fun x y ↦ ?_⟩
  have h₁ := hc₁ x y
  have h₂ := hc₂ x
  omega

/-- Limitation of Static Grounding in plain Kolmogorov complexity: for every symbolic system
`S_g : List Bool` and every world length `n : ℕ`, there exists an adversarial world
`g' : List Bool` of length `n` that is incompressible relative to `S_g`
(`n ≤ plainComplexityCond g' S_g`) and therefore cannot be grounded by `S_g` at any threshold
`c : ℕ`. -/
theorem limitation_of_static_grounding_plain (S_g : List Bool) (n : ℕ) :
    ∃ g' : List Bool,
      g'.length = n ∧ n ≤ plainComplexityCond g' S_g ∧ ∀ c : ℕ, ¬ PlainGrounds S_g c g' := by
  obtain ⟨g', hlen, hge⟩ := exists_length_eq_and_le_plainComplexityCond n S_g
  refine ⟨g', hlen, hge, fun c hgr ↦ ?_⟩
  rw [plainGrounds_iff] at hgr
  omega

/-- Limitation of Static Grounding in prefix-free Kolmogorov complexity: for every symbolic system
`S_g : List Bool` and every world length `n : ℕ`, there exists an adversarial world
`g' : List Bool` of length `n` that is incompressible relative to `S_g`
(`n ≤ prefixComplexityCond g' S_g`) and therefore cannot be grounded by `S_g` at any threshold
`c : ℕ`. -/
theorem limitation_of_static_grounding_prefix (S_g : List Bool) (n : ℕ) :
    ∃ g' : List Bool,
      g'.length = n ∧ n ≤ prefixComplexityCond g' S_g ∧ ∀ c : ℕ, ¬ PrefixGrounds S_g c g' := by
  obtain ⟨g', hlen, hge⟩ := exists_length_eq_and_le_prefixComplexityCond n S_g
  refine ⟨g', hlen, hge, fun c hgr ↦ ?_⟩
  rw [prefixGrounds_iff] at hgr
  omega

/-- Inductive-bias and blind-spot trade-off for static grounding in plain Kolmogorov complexity:
there exists a universal constant `c₀ : ℕ` such that for any statically grounded system `S_g`
grounding a world `g` at threshold `c` (`IsStaticallyGrounded S_g c g`), there exists a distinct
adversarial world `g'` of the same length `g.length` such that `g' ≠ g`,
`g.length ≤ plainComplexityCond g' S_g ≤ g.length + c₀` (`C(g' ∣ S_g) ≈ |g'|`), and `S_g` offers
zero compression for `g'` (`∀ c' : ℕ, ¬ IsStaticallyGrounded S_g c' g'`). -/
theorem static_grounding_inductive_bias_blind_spot_plain :
    ∃ c₀ : ℕ, ∀ {S_g g : List Bool} {c : ℕ},
      IsStaticallyGrounded S_g c g →
      ∃ g' : List Bool,
        g'.length = g.length ∧
        g' ≠ g ∧
        g.length ≤ plainComplexityCond g' S_g ∧
        plainComplexityCond g' S_g ≤ g.length + c₀ ∧
        ∀ c' : ℕ, ¬ IsStaticallyGrounded S_g c' g' := by
  obtain ⟨c₀, hc₀⟩ := plainComplexityCond_le_length_add
  refine ⟨c₀, fun {S_g g c} hS ↦ ?_⟩
  obtain ⟨g', hlen, hge, hnot⟩ := limitation_of_static_grounding_plain S_g g.length
  have hne : g' ≠ g := by
    rintro rfl
    exact hnot c hS
  have hup : plainComplexityCond g' S_g ≤ g.length + c₀ := by
    simpa [hlen] using hc₀ g' S_g
  exact ⟨g', hlen, hne, hge, hup, hnot⟩

/-- Inductive-bias and blind-spot trade-off for static grounding in prefix-free Kolmogorov
complexity: there exists a universal constant `c₀ : ℕ` such that for any statically grounded
system `S_g` grounding a world `g` at threshold `c` (`IsPrefixStaticallyGrounded S_g c g`), there
exists a distinct adversarial world `g'` of the same length `g.length` such that `g' ≠ g`,
`g.length ≤ prefixComplexityCond g' S_g ≤ g.length + 2 ⌊log₂ g.length⌋ + c₀`
(`K(g' ∣ S_g) ≈ |g'|`), and `S_g` offers zero compression for `g'`
(`∀ c' : ℕ, ¬ IsPrefixStaticallyGrounded S_g c' g'`). -/
theorem static_grounding_inductive_bias_blind_spot_prefix :
    ∃ c₀ : ℕ, ∀ {S_g g : List Bool} {c : ℕ},
      IsPrefixStaticallyGrounded S_g c g →
      ∃ g' : List Bool,
        g'.length = g.length ∧
        g' ≠ g ∧
        g.length ≤ prefixComplexityCond g' S_g ∧
        prefixComplexityCond g' S_g ≤ g.length + 2 * Nat.log2 g.length + c₀ ∧
        ∀ c' : ℕ, ¬ IsPrefixStaticallyGrounded S_g c' g' := by
  obtain ⟨c₀, hc₀⟩ := prefixComplexityCond_le_length_add_two_log
  refine ⟨c₀, fun {S_g g c} hS ↦ ?_⟩
  obtain ⟨g', hlen, hge, hnot⟩ := limitation_of_static_grounding_prefix S_g g.length
  have hne : g' ≠ g := by
    rintro rfl
    exact hnot c hS
  have hup : prefixComplexityCond g' S_g ≤ g.length + 2 * Nat.log2 g.length + c₀ := by
    simpa [hlen] using hc₀ g' S_g
  exact ⟨g', hlen, hne, hge, hup, hnot⟩

end StaticallyGroundedSystems

end Papers.arxiv_2510_05153

end
