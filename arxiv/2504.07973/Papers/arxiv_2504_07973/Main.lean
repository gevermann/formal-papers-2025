module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel A. N. Vargas, "Dynamical structure of AGM over finite fields with order congruent to
5 mod 8", arXiv:2504.07973 (submission-with-bbl.tex, 2025-03-25),
https://arxiv.org/abs/2504.07973. Original paper copyright (c) 2025 Daniel A. N. Vargas, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2504_07973/README.md. -/

public import Papers.arxiv_2504_07973.Jellyfish

import Mathlib.Tactic.NormNum

/-!
# Main Theorems for the Dynamical Structure of the AGM over Finite Fields

This module assembles the headline structural, enumerative, and reversal-symmetry theorems from
Sections 1 and 7 of Daniel A. N. Vargas, *"Dynamical structure of AGM over finite fields with order
congruent to $5 \bmod 8$"* (arXiv:2504.07973), together with concrete intended-domain instantiations
over $\mathbb{F}_7$, $\mathbb{F}_5$, $\mathbb{F}_{13}$, and $\mathbb{F}_{29}$:

1. **The $q \equiv 3 \bmod 4$ structure theorem**:
   `AGM.theorem_3mod4results` (stabilization at `1` step, quadratic-residue characterization,
   cardinality $(q - 1)(q - 3)/2$, unique advancement on $S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}$,
   and depth-1 jellyfish decomposition via `AGM.depthOneJellyfish`).
2. **The $q \equiv 5 \bmod 8$ advancement structure theorem**:
   `AGM.theorem_5mod8results` (stabilization at `2` steps, fourth-power characterization
   $4ab(a+b)^2 \in (\mathbb{F}_q^\times)^4$, nonemptiness iff $q \neq 5, 13$, cardinality
   $(q - 1)(q - 7 - a_q)/4$ via the congruent-number elliptic curve $y^2 = x^3 - x$, unique
   advancement, and depth-2 Y-shaped jellyfish decomposition via `AGM.depthTwoJellyfish`).
3. **The $q \equiv 5 \bmod 8$ backtracking structure theorem**:
   `AGM.theorem_5mod8backtrackingresults` (stabilization at `2` steps, fourth-power characterization
   $a^2(a^2 - b^2) \in (\mathbb{F}_q^\times)^4$, nonemptiness iff $q \neq 5, 13$, cardinality
   $(q - 1)(q - 7 - a_q)/4$, unique backtracking, and reversed depth-2 Y-shaped jellyfish
   decomposition).
4. **Contravariant isomorphism for odd $q \not\equiv 1 \bmod 8$**:
   `AGM.corollary_introduction_reversal`.
5. **Population and stabilization reversal symmetries for all odd $q$**:
`AGM.theorem_population_reversal`.
6. **Cyclic node fraction for $q \equiv 5 \bmod 8$**:
   `AGM.proposition_cycle_fractions`.

## Main declarations

- `AGM.theorem_3mod4results`
- `AGM.theorem_5mod8results`
- `AGM.theorem_5mod8backtrackingresults`
- `AGM.corollary_introduction_reversal`
- `AGM.theorem_population_reversal`
- `AGM.proposition_cycle_fractions`
- `AGM.sanity_check_f7_3mod4`, `AGM.sanity_check_f29_5mod8`, `AGM.sanity_check_f5_empty`,
  `AGM.sanity_check_f13_empty`

## Source correspondence

- Compiled TeX source (`submission-with-bbl.tex`):
  - Section 1 Theorem `\label{3mod4results}` (lines 239–248): `AGM.theorem_3mod4results`.
  - Section 1 Theorem `\label{5mod8results}` & Section 7.1 (lines 258–268, 795–798):
    `AGM.theorem_5mod8results`.
  - Section 1 Theorem `\label{5mod8backtrackingresults}` & Section 7.3 (lines 285–300, 805–808):
    `AGM.theorem_5mod8backtrackingresults`.
  - Section 1 Corollary `\label{introduction reversal}` & Section 7.2 (lines 307–309, 800–803):
    `AGM.corollary_introduction_reversal`.
  - Section 1 Theorem `\label{population reversal main theorem}` & Section 7.4 (lines 326–333,
    810–813): `AGM.theorem_population_reversal`.
  - Section 1 Proposition `\label{cycle fractions}` & Section 7.5 (lines 338–341, 815–818):
    `AGM.proposition_cycle_fractions`.

## Formalization Notes

None in the assembled main theorem statements. See `Papers/arxiv_2504_07973/Errata.lean` and
`README.md#formalization-notes` for four minor discrepancies in intermediate proof steps,
auxiliary ratio-set notation, and a lemma statement.
-/

@[expose] public section

namespace Papers.arxiv_2504_07973

namespace AGM

section MainTheorems

variable {F : Type*} [Field F] [Finite F]

/-- **Theorem `\ref{3mod4results}`**: structural, enumerative, and depth-1 jellyfish
classification of the AGM graph over any finite field `F` with `|F| ≡ 3 (mod 4)`. -/
theorem theorem_3mod4results (hq : Nat.card F % 4 = 3) :
    let _ : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
    advInfSet F = advSet F 1 ∧
      advInfSet F = {u : nodeSet F | IsSquare (u.1.1 * u.1.2)} ∧
      Nat.card (advInfSet F) = (Nat.card F - 1) * (Nat.card F - 3) / 2 ∧
      (∀ u : advInfSet F, ∃! v : advInfSet F, (advInfGraph F).Adj u v) ∧
      Nonempty ((advInfGraph F).Iso (depthOneJellyfish (cycSuccPermThreeModFour hq))) := by
  refine ⟨advInfSet_eq_advSet_one_of_mod_four_eq_three hq,
    advInfSet_eq_isSquare_of_mod_four_eq_three hq,
    card_advInfSet_of_mod_four_eq_three hq,
    existsUnique_adj_advInfGraph_of_mod_four_eq_three hq,
    ⟨advInfGraphIsoDepthOneJellyfish hq⟩⟩

/-- **Theorem `\ref{5mod8results}`** (Section 7.1): structural, enumerative (via the
congruent-number elliptic curve `y² = x³ - x`), and depth-2 Y-shaped jellyfish classification of
`F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` for `q ≡ 5 (mod 8)`. -/
theorem theorem_5mod8results (hq : Nat.card F % 8 = 5) :
    (advInfSet F = advSet F 2) ∧
      (advInfSet F = {u : nodeSet F | IsFourthPower (4 * u.1.1 * u.1.2 * (u.1.1 + u.1.2) ^ 2)} ∧
        ((advInfSet F).Nonempty ↔ Nat.card F ≠ 5 ∧ Nat.card F ≠ 13)) ∧
      ((Nat.card (advInfSet F) : ℤ) =
        ((Nat.card F : ℤ) - 1) *
          ((Nat.card F : ℤ) - (TauCeti.CurveX3SubX.curve F).frobeniusTrace - 7) / 4) ∧
      (∀ u : advInfSet F, ∃! v : advInfSet F, (advInfGraph F).Adj u v) ∧
      Nonempty ((advInfGraph F).Iso (depthTwoJellyfish (cycSuccPermFiveModEight hq))) := by
  refine ⟨advInfSet_eq_advSet_two_of_mod_eight_eq_five hq,
    ⟨advInfSet_eq_isFourthPower_four_mul_of_mod_eight_eq_five hq,
      advInfSet_nonempty_iff hq⟩,
    card_advInfSet_of_mod_eight_eq_five hq,
    existsUnique_adj_advInfGraph_of_mod_eight_eq_five hq,
    ⟨advInfGraphIsoDepthTwoJellyfish hq⟩⟩

/-- **Theorem `\ref{5mod8backtrackingresults}`** (Section 7.3): structural, enumerative (via
`y² = x³ - x`), and reversed depth-2 Y-shaped jellyfish (colon) classification of
`F_{\mathbb{F}_q}^{\mathrm{back}_\infty}` for `q ≡ 5 (mod 8)`. -/
theorem theorem_5mod8backtrackingresults (hq : Nat.card F % 8 = 5) :
    (backInfSet F = backSet F 2) ∧
      (backInfSet F = {u : nodeSet F | IsFourthPower (u.1.1 ^ 2 * (u.1.1 ^ 2 - u.1.2 ^ 2))} ∧
        ((backInfSet F).Nonempty ↔ Nat.card F ≠ 5 ∧ Nat.card F ≠ 13)) ∧
      ((Nat.card (backInfSet F) : ℤ) =
        ((Nat.card F : ℤ) - 1) *
          ((Nat.card F : ℤ) - (TauCeti.CurveX3SubX.curve F).frobeniusTrace - 7) / 4) ∧
      (∀ u : backInfSet F, ∃! v : backInfSet F, (backInfGraph F).Adj v u) ∧
      Nonempty ((backInfGraph F).Iso (depthTwoJellyfish (cycSuccPermFiveModEight hq)).reverse) := by
  refine ⟨backInfSet_eq_backSet_two_of_mod_eight_eq_five hq,
    ⟨backInfSet_eq_isFourthPower_of_mod_eight_eq_five hq,
      Set.nonempty_iff_ne_empty.trans (by rw [ne_eq, backInfSet_eq_empty_iff hq, not_or])⟩,
    card_backInfSet_of_mod_eight_eq_five hq,
    existsUnique_adj_backInfGraph_of_mod_eight_eq_five hq,
    ⟨backInfGraphIsoDepthTwoJellyfishReverse hq⟩⟩

/-- **Corollary `\ref{introduction reversal}`** (Section 7.2): for any finite field `F` with
`|F| ≡ 3 (mod 4)` or `|F| ≡ 5 (mod 8)`, the reversal of `F_{\mathbb{F}_q}^{\mathrm{back}_\infty}`
is isomorphic as a directed graph to `F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}`. -/
theorem corollary_introduction_reversal (hq : Nat.card F % 4 = 3 ∨ Nat.card F % 8 = 5) :
    Nonempty ((backInfGraph F).reverse.Iso (advInfGraph F)) := by
  have hodd : Nat.card F % 2 = 1 := by omega
  have hnot1 : Nat.card F % 8 ≠ 1 := by omega
  exact ⟨backInfGraphReverseIsoAdvInfGraph hodd hnot1⟩

/-- **Theorem `\ref{population reversal main theorem}`** (Section 7.4): for every finite field `F`
of odd order, stabilization levels, maximal tentacle/colon depths, and all finite-step and
indefinite advanceability/backtrackability cardinalities agree. -/
theorem theorem_population_reversal (hq : Nat.card F % 2 = 1) :
    (∀ n : ℕ, advSet F n = advInfSet F ↔ backSet F n = backInfSet F) ∧
      (∀ n : ℕ,
        advSet F n ∩ backInfSet F = cycSet F ↔ backSet F n ∩ advInfSet F = cycSet F) ∧
      (Nat.card (advInfSet F) = Nat.card (backInfSet F) ∧
        ∀ n : ℕ, Nat.card (advSet F n) = Nat.card (backSet F n)) :=
  population_reversal_main_theorem F hq

/-- **Proposition `\ref{cycle fractions}`** (Section 7.5): for `q ≡ 5 (mod 8)`, cyclic nodes
form exactly one quarter of `S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` (both as `4 * |S^{cyc}| =
|S^{adv_∞}|` and as `|S^{cyc}| = |S^{adv_∞}| / 4`). -/
theorem proposition_cycle_fractions (hq : Nat.card F % 8 = 5) :
    4 * Nat.card (cycSet F) = Nat.card (advInfSet F) ∧
      Nat.card (cycSet F) = Nat.card (advInfSet F) / 4 :=
  ⟨four_mul_card_cycSet_eq_card_advInfSet_of_mod_eight_eq_five hq,
    card_cycSet_eq_card_advInfSet_div_four_of_mod_eight_eq_five hq⟩

end MainTheorems

/-! ### Intended-Domain Instantiation Checks -/

section SanityChecks

/-- Concrete instantiation over `𝔽₇` (`7 ≡ 3 (mod 4)`): `|S_{𝔽₇}^{adv_∞}| = 12` and
`F_{𝔽₇}^{back_∞}` is contravariantly isomorphic to `F_{𝔽₇}^{adv_∞}`. -/
theorem sanity_check_f7_3mod4 :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    Nat.card (advInfSet (ZMod 7)) = 12 ∧
      Nonempty ((backInfGraph (ZMod 7)).reverse.Iso (advInfGraph (ZMod 7))) := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard : Nat.card (ZMod 7) = 7 := Nat.card_zmod 7
  have h3 : Nat.card (ZMod 7) % 4 = 3 := by omega
  refine ⟨?_, corollary_introduction_reversal (.inl h3)⟩
  rw [card_advInfSet_of_mod_four_eq_three h3, hcard]

/-- Concrete instantiation over `𝔽₂₉` (`29 ≡ 5 (mod 8)`): `S_{𝔽₂₉}^{adv_∞}` is nonempty of size
`224`, `S_{𝔽₂₉}^{cyc}` has size `56`, and `F_{𝔽₂₉}^{back_∞}` is contravariantly isomorphic to
`F_{𝔽₂₉}^{adv_∞}`. -/
theorem sanity_check_f29_5mod8 :
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    (advInfSet (ZMod 29)).Nonempty ∧
      Nat.card (advInfSet (ZMod 29)) = 224 ∧
      Nat.card (cycSet (ZMod 29)) = 56 ∧
      Nonempty ((backInfGraph (ZMod 29)).reverse.Iso (advInfGraph (ZMod 29))) := by
  have _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hcard : Nat.card (ZMod 29) = 29 := Nat.card_zmod 29
  have h5 : Nat.card (ZMod 29) % 8 = 5 := by omega
  have htr : (TauCeti.CurveX3SubX.curve (ZMod 29)).frobeniusTrace = -10 :=
    WeierstrassCurve.frobeniusTrace_curveX3SubX_zmod_twentyNine_witness
  have hadv_int : (Nat.card (advInfSet (ZMod 29)) : ℤ) = 224 := by
    rw [card_advInfSet_of_mod_eight_eq_five h5, hcard, htr]
    norm_num
  have hadv : Nat.card (advInfSet (ZMod 29)) = 224 := Int.ofNat_inj.mp hadv_int
  have hcyc : Nat.card (cycSet (ZMod 29)) = 56 := by
    rw [(proposition_cycle_fractions h5).2, hadv]
  refine ⟨(advInfSet_nonempty_iff h5).mpr ⟨by omega, by omega⟩, hadv, hcyc,
    corollary_introduction_reversal (.inr h5)⟩

/-- Boundary instantiation over `𝔽₅` (`5 ≡ 5 (mod 8)`): `S_{𝔽₅}^{adv_∞} = ∅`. -/
theorem sanity_check_f5_empty :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    advInfSet (ZMod 5) = ∅ := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  exact (advInfSet_eq_empty_iff (by omega)).mpr (.inl hcard)

/-- Boundary instantiation over `𝔽₁₃` (`13 ≡ 5 (mod 8)`): `S_{𝔽₁₃}^{adv_∞} = ∅`. -/
theorem sanity_check_f13_empty :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    advInfSet (ZMod 13) = ∅ := by
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hcard : Nat.card (ZMod 13) = 13 := Nat.card_zmod 13
  exact (advInfSet_eq_empty_iff (by omega)).mpr (.inr hcard)

end SanityChecks

end AGM

end Papers.arxiv_2504_07973

end
