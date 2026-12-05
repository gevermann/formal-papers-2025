module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Maximal Palindromes in
   MPC: Simple and Optimal", arXiv:2511.13014, https://arxiv.org/abs/2511.13014. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13014.AMPCAlgorithm
public import Papers.arxiv_2511_13014.BlockDecomp
public import Papers.arxiv_2511_13014.DataReplication
public import Papers.arxiv_2511_13014.KarpRabin
public import Papers.arxiv_2511_13014.LcpReduction
public import Papers.arxiv_2511_13014.MPCAlgorithm
public import Papers.arxiv_2511_13014.MPCLcpSlot
public import Papers.arxiv_2511_13014.Palindromes
public import Papers.arxiv_2511_13014.ParallelModels
public import Papers.arxiv_2511_13014.PrefixSum

/-!
# Maximal Palindromes in MPC: Simple and Optimal

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Solon P. Pissis, *Maximal Palindromes in MPC: Simple and
Optimal* (`arXiv:2511.13014`).

## Modules

* `Papers.arxiv_2511_13014.Palindromes`: palindromic periodicity (Fact 2.1 `fct:per-pal`),
  LCP-to-palindrome reduction on `S · S^R`, structural periodicity lemma (Lemma 3.1
  `lem:structural`), periodic extension (Fact 3.3 `fct:ext`), and maximal periodic run
  maximality (Fact 3.4 `fct:max`).
* `Papers.arxiv_2511_13014.KarpRabin`: Karp–Rabin fingerprints on `ZMod p`, `O(1)` concat/prefix/
  suffix composition (Fact 2.3 `fct:fastKR`), collision-freeness w.h.p. bounds (Fact 2.2 `fct:KR`),
  and Bertrand's-postulate prime selection.
* `Papers.arxiv_2511_13014.LcpReduction`: explicit 2-phase `≤ 3` LCP-query reduction for all
  centers in a block `B₂` (Lemma 3.2 `lem:LCPs`), local Manacher step/space accounting, and
  concrete witnesses for boundary clamping and `+p` right-extension length.
* `Papers.arxiv_2511_13014.ParallelModels`: operational MPC and AMPC protocol models with
  explicit round count, local memory, total/shared memory, work/time, and success probability.
* `Papers.arxiv_2511_13014.DataReplication`: 3-round constant-round MPC data-replication
  primitive (Bateni–Behnezhad–Derakhshan–Hajiaghayi–Kiveris–Lattanzi–Mirrokni / Goodrich–
  Sitchinava–Zhang).
* `Papers.arxiv_2511_13014.PrefixSum`: `2h`-round `s`-ary tree AMPC prefix-product primitive.
* `Papers.arxiv_2511_13014.BlockDecomp`: integer block-decomposition geometry (`ε ∈ (0, 1/2]`
  and `ε ∈ (0, 1)`), superblock covering of all `2n + 1` centers, boundary soundness, and
  modular-decomposition two-stage LCP answering.
* `Papers.arxiv_2511_13014.MPCLcpSlot`: concrete MPC state/message types, lifted 3-round data
  replication, rolling Fact 2.3 modular-decomposition setup round, and 17-round batched LCP slot.
* `Papers.arxiv_2511_13014.MPCAlgorithm`: concrete `O(1)`-round MPC protocol
  (`mpcMaximalPalindromes`), **Theorem 3.6 (`the:main`)**, and Longest Palindromic Substring (LPS)
  extraction.
* `Papers.arxiv_2511_13014.AMPCAlgorithm`: concrete `O(1)`-round AMPC protocol
  (`ampcMaximalPalindromes`) using `KRFingerprint` monoid prefix products and adaptive binary
  search, proving **Corollary 3.7 (`coro:main`)**.
-/

public section

namespace Papers.arxiv_2511_13014

open Cslib.Algorithms.Lean.Palindrome

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness exercising Lemma 3.1 (`lem:structural`) and Lemma 3.2 (`lem:LCPs`) on a
non-constant length-9 string `S = [0, 1, 0, 1, 0, 1, 0, 0, 1]` with `i = 0, ℓ' = 2`, where
`𝒫_F = {5, 7}` has cardinality `2` and minimal period `2`. -/
theorem witness_structural_and_lcpReduction :
    let S : List ℕ := [0, 1, 0, 1, 0, 1, 0, 0, 1]
    let F : Array ℕ := (S.extract 0 8).toArray
    2 ≤ (prefixPalLengths S 0 2).card ∧
    (∀ m ∈ prefixPalLengths S 0 2, IsPeriod (S.extract 0 m) 2) ∧
    (∀ c, centerInB2 0 2 c →
      blockRadiusFromAnswers F S.length 0 2
        ((phase1LcpQueries F S.length 0 2).map fun q => lcpAt (doubled S) q.1 q.2)
        ((phase2LcpQueries F S.length 0 2
          ((phase1LcpQueries F S.length 0 2).map fun q => lcpAt (doubled S) q.1 q.2)).map
          fun q => lcpAt (doubled S) q.1 q.2) c = radius S c) := by
  dsimp only
  set S : List ℕ := [0, 1, 0, 1, 0, 1, 0, 0, 1]
  have h5 : 5 ∈ prefixPalLengths S 0 2 := by
    rw [mem_prefixPalLengths]
    refine ⟨by omega, by omega, ?_⟩
    decide
  have h7 : 7 ∈ prefixPalLengths S 0 2 := by
    rw [mem_prefixPalLengths]
    refine ⟨by omega, by omega, ?_⟩
    decide
  have hcard : 2 ≤ (prefixPalLengths S 0 2).card := by
    have hsub : ({5, 7} : Finset ℕ) ⊆ prefixPalLengths S 0 2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (by decide : 2 ≤ ({5, 7} : Finset ℕ).card).trans (Finset.card_le_card hsub)
  have hper : ∀ m ∈ prefixPalLengths S 0 2, IsPeriod (S.extract 0 m) 2 := by
    have hstr := (lemma_structural (S := S) (i := 0) (ℓ' := 2) (by decide)).2.2 hcard
    dsimp only at hstr
    obtain ⟨hper_all, m₂, hm₂_in, hm₂_max, hp_eq⟩ := hstr
    have hmax7 : (prefixPalLengths S 0 2).max' (Finset.card_pos.mp (by omega)) = 7 := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun m hm => ?_
        have hmem := mem_prefixPalLengths.mp hm
        have hm8 : m ≤ 8 := hmem.2.1
        have hne8 : m ≠ 8 := by
          intro h8; subst h8
          exact absurd hmem.2.2 (by decide)
        omega
      · exact Finset.le_max' _ 7 h7
    have hm₂_eq : m₂ = 5 := by
      apply le_antisymm
      · rw [Finset.mem_erase, hmax7] at hm₂_in
        have hmem := mem_prefixPalLengths.mp hm₂_in.2
        have hne6 : m₂ ≠ 6 := by
          intro h6; subst h6; exact absurd hmem.2.2 (by decide)
        have hne8 : m₂ ≠ 8 := by
          intro h8; subst h8; exact absurd hmem.2.2 (by decide)
        omega
      · exact hm₂_max 5 (Finset.mem_erase.mpr ⟨by rw [hmax7]; omega, h5⟩)
    have hp2 : Cslib.Algorithms.Lean.KMP.minPeriod
        (S.extract 0 ((prefixPalLengths S 0 2).max' (Finset.card_pos.mp (by omega)))) = 2 := by
      rw [← Nat.zero_add ((prefixPalLengths S 0 2).max' _), hp_eq, hmax7, hm₂_eq]
    intro m hm
    simpa only [Nat.zero_add, hp2] using (hper_all m hm).1
  refine ⟨hcard, hper, fun c hc => ?_⟩
  exact lemma_LCPs_correct (S := S) (F := (S.extract 0 8).toArray) rfl (by decide) hc

/-- Non-degenerate witness instantiating `theorem_main_mpc` (`ε = 1/2`, `c = 1`) on
`S = [0, 1, 0, 1, 0, 1, 0, 0, 1]` over alphabet `σ = 2`. -/
theorem witness_theorem_main_mpc :
    let S : List ℕ := [0, 1, 0, 1, 0, 1, 0, 0, 1]
    ∃ (R : ℕ) (C_loc C_mem C_time : ℝ) (M p : ℕ) (_ : Fact p.Prime)
      (P : RandomizedMPCProtocol M (ZMod p)ˣ (List ℕ) (ℕ → ℕ)
        (PalMPCState M p) (PalMPCMsg M p)),
      0 < C_loc ∧ 0 < C_mem ∧ 0 < C_time ∧
      (∀ x, (P.protocol x).numRounds ≤ R) ∧
      (∀ x, ((P.protocol x).maxLocalMem S : ℝ) ≤ C_loc * (S.length : ℝ) ^ (1 - (1 / 2 : ℝ))) ∧
      (∀ x, ((P.protocol x).maxTotalMem S : ℝ) ≤ C_mem * (S.length : ℝ)) ∧
      (∀ x, ((P.protocol x).totalTime S : ℝ) ≤ C_time * (S.length : ℝ)) ∧
      1 - (S.length : ℝ) ^ (-(1 : ℝ)) ≤ P.successProb S (radius S) := by
  dsimp only
  set S : List ℕ := [0, 1, 0, 1, 0, 1, 0, 0, 1]
  obtain ⟨R, Cl, Cm, Ct, hCl, hCm, hCt, hall⟩ :=
    theorem_main_mpc (ε := 1 / 2) (c := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M, p, hp, P, h1, h2, h3, h4, h5⟩ := hall (σ := 2) S (by decide) (by decide)
  exact ⟨R, Cl, Cm, Ct, M, p, hp, P, hCl, hCm, hCt, h1, h2, h3, h4, h5⟩

/-- Non-degenerate witness instantiating `corollary_main_ampc` (`ε = 3/4`, `c = 1`) on
`S = [0, 1, 0, 1, 0, 1, 0, 0, 1]` over alphabet `σ = 2`. -/
theorem witness_corollary_main_ampc :
    let S : List ℕ := [0, 1, 0, 1, 0, 1, 0, 0, 1]
    ∃ (R : ℕ) (C_loc C_mem C_time : ℝ) (M p : ℕ) (_ : Fact p.Prime)
      (P : RandomizedAMPCProtocol M (ZMod p)ˣ (List ℕ) (ℕ → ℕ)
        PalAMPCState TreeAddr (KRFingerprint p)),
      0 < C_loc ∧ 0 < C_mem ∧ 0 < C_time ∧
      (∀ x, (P.protocol x).numRounds ≤ R) ∧
      (∀ x, ((P.protocol x).maxLocalMem S : ℝ) ≤ C_loc * (S.length : ℝ) ^ (1 - (3 / 4 : ℝ))) ∧
      (∀ x, ((P.protocol x).totalMem S : ℝ) ≤ C_mem * (S.length : ℝ)) ∧
      (∀ x, ((P.protocol x).totalTime S : ℝ) ≤ C_time * (S.length : ℝ)) ∧
      1 - (S.length : ℝ) ^ (-(1 : ℝ)) ≤ P.successProb S (radius S) := by
  dsimp only
  set S : List ℕ := [0, 1, 0, 1, 0, 1, 0, 0, 1]
  obtain ⟨R, Cl, Cm, Ct, hCl, hCm, hCt, hall⟩ :=
    corollary_main_ampc (ε := 3 / 4) (c := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M, p, hp, P, h1, h2, h3, h4, h5⟩ := hall (σ := 2) S (by decide) (by decide)
  exact ⟨R, Cl, Cm, Ct, M, p, hp, P, hCl, hCm, hCt, h1, h2, h3, h4, h5⟩

end Papers.arxiv_2511_13014
