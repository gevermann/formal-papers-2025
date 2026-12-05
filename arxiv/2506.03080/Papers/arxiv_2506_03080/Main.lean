module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Bjarne Schülke, "Hypergraphs
   accumulate infinitely often", arXiv:2506.03080, https://arxiv.org/abs/2506.03080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03080.PartOne
public import Papers.arxiv_2506_03080.PartTwo
public import Mathlib.Topology.ClusterPt

import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Hypergraphs Accumulate Infinitely Often (`arXiv:2506.03080`)

Main theorems of Conlon–Schülke (`arXiv:2506.03080`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **`turanDensity_glzFamily_eq_alphaLimit`**: for every `3 ≤ k < s`, the infinite glued
   ladder-zycle family `glzFamily k s` has Turán density `alphaLimit k s ∈ [0, 1)`.
2. **`infinite_exists_seq_turanDensity_accPt`** and
   **`infinite_exists_seq_and_family_turanDensity_accPt`**: for every `k ≥ 3`, there are
   infinitely many `α ∈ [0, 1)` approached strictly from below by single-hypergraph Turán
   densities `π(F_i) → α`, approached from above (or equal) by `π(G_i)` within `α + ε`, and
   attained as the Turán density `π(ℱ) = α` of a family `ℱ`.
3. **`infinite_accPt_turanDensitySpectrum`** and
   **`exists_accPt_turanDensitySpectrum`**: for every `k ≥ 3`, the
   single-hypergraph Turán density spectrum `turanDensitySpectrum k` has infinitely many (and
   in particular at least one) accumulation points in `[0, 1)`.
4. **`alphaLimit_three_four_mem_Ioo`**: non-vacuity domain witness showing
   `alphaLimit 3 4 ∈ Set.Ioo (2 / 9) 1` and `turanDensity 3 (glzFamily 3 4) = alphaLimit 3 4`.

## Source correspondence

- `main.tex`:
  - Section 1: `\label{thm:old}`, `\label{it:thm:lim}`.
  - Section 2: `\label{thm:supersaturation}` proved in
    `PaperLib.Combinatorics.Hypergraph.Supersaturation`;
    `\label{thm:expansion}` proved in `PaperLib.Combinatorics.Hypergraph.Expansion`.
  - Section 3: family limit `\pi(\{GLZ(s, i, m)\}) = \alpha_s` and deduction of
    `\label{thm:extended}` and `\label{thm:main}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03080

open Finset Filter TauCeti TauCeti.UniformHypergraph

section MainTheorems

/-- For `3 ≤ k < s`, the infinite family `glzFamily k s = {GLZ^{(k)}(s, i, m) : i ≥ 1, m ≥ 2}`
has Turán density equal to `alphaLimit k s`. -/
theorem turanDensity_glzFamily_eq_alphaLimit {k s : ℕ} (hk : 3 ≤ k) (hks : k < s) :
    turanDensity k (glzFamily k s) = alphaLimit k s :=
  turanDensity_glzFamily_eq hk hks (alphaLimit_nonneg k s)
    (fun _ hℓ ↦ singleTuranDensity_uniformGluedLadder_lt_alphaLimit hk hks hℓ)
    (tendsto_singleTuranDensity_uniformGluedLadder hk hks)

/-- For `3 ≤ k < s`, `alphaLimit k s` lies in `[0, 1)`. -/
theorem alphaLimit_mem_Ico {k s : ℕ} (hk : 3 ≤ k) (hks : k < s) :
    alphaLimit k s ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨alphaLimit_nonneg k s, alphaLimit_lt_one hk hks⟩

private noncomputable def seqF (k s i : ℕ) : Σ m : ℕ, UniformHypergraph k (Fin m) :=
  ⟨Fintype.card (GluedLadderVertex k s (fun _ ↦ i + 1)),
    (uniformGluedLadder k s (i + 1)).mapEquiv (Fintype.equivFin _)⟩

private lemma singleTuranDensity_seqF {k s i : ℕ} :
    singleTuranDensity (seqF k s i).2 = singleTuranDensity (uniformGluedLadder k s (i + 1)) :=
  (singleTuranDensity_congr
    (isIso_iff.mpr ⟨(uniformGluedLadder k s (i + 1)).isoMapEquiv (Fintype.equivFin _)⟩)).symm

private noncomputable def seqG (k s j : ℕ) : Σ m : ℕ, UniformHypergraph k (Fin m) :=
  glzMember k s ((j + k + 1).choose (k - 1) + 1) ((j + k + 1).choose (k - 1)).factorial

private lemma two_le_factorial_choose_add {k j : ℕ} (hk : 3 ≤ k) :
    2 ≤ ((j + k + 1).choose (k - 1)).factorial := by
  have h1 : (k + 1).choose (k - 1) ≤ (j + k + 1).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have h2 : (k + 1).choose (k - 1) = (k + 1).choose 2 := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ k + 1)]
    congr 1; omega
  have h3 : (4 : ℕ).choose 2 ≤ (k + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  have h4 : (4 : ℕ).choose 2 = 6 := by decide
  calc 2 = (2 : ℕ).factorial := by decide
    _ ≤ ((j + k + 1).choose (k - 1)).factorial := Nat.factorial_le (by omega)

private lemma singleTuranDensity_seqG {k s j : ℕ} :
    singleTuranDensity (seqG k s j).2 =
      singleTuranDensity (gluedLadderZycle k s
        ((j + k + 1).choose (k - 1) + 1) ((j + k + 1).choose (k - 1)).factorial) :=
  (singleTuranDensity_congr (glzMember_isIso k s _ _)).symm

/-- For every `3 ≤ k < s`, the sequences `F_i ≅ GL(s, i + 1)` and
`G_j ≅ GLZ(s, binom(j + k + 1, k - 1) + 1, binom(j + k + 1, k - 1)!)` satisfy Properties I and II
of `\label{thm:extended}` at `α = alphaLimit k s`. -/
theorem exists_seq_turanDensity_of_alphaLimit {k s : ℕ} (hk : 3 ≤ k) (hks : k < s) :
    ∃ (F G : ℕ → Σ m : ℕ, UniformHypergraph k (Fin m)),
      (Filter.Tendsto (fun i ↦ singleTuranDensity (F i).2) Filter.atTop (nhds (alphaLimit k s)) ∧
        ∀ i : ℕ, singleTuranDensity (F i).2 < alphaLimit k s) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ i : ℕ, alphaLimit k s ≤ singleTuranDensity (G i).2 ∧
          singleTuranDensity (G i).2 ≤ alphaLimit k s + ε) := by
  refine ⟨seqF k s, seqG k s, ⟨?_, ?_⟩, fun ε hε ↦ ?_⟩
  · simpa only [singleTuranDensity_seqF] using
      tendsto_singleTuranDensity_uniformGluedLadder hk hks
  · intro i
    rw [singleTuranDensity_seqF]
    exact singleTuranDensity_uniformGluedLadder_lt_alphaLimit hk hks (Nat.succ_pos _)
  · obtain ⟨t, hkt, _, hdens⟩ := exists_singleTuranDensity_gluedLadderZycle_le hk hks
      (alphaLimit_nonneg k s) hε
      (fun _ hℓ ↦ singleTuranDensity_uniformGluedLadder_lt_alphaLimit hk hks hℓ)
    refine ⟨t - (k + 1), ?_, ?_⟩
    · rw [singleTuranDensity_seqG]
      refine le_of_tendsto (tendsto_singleTuranDensity_uniformGluedLadder hk hks) ?_
      exact Filter.Eventually.of_forall fun ℓ ↦
        singleTuranDensity_uniformGluedLadder_le_gluedLadderZycle hk (Nat.succ_pos _)
          (Nat.succ_pos _) (two_le_factorial_choose_add hk)
    · rw [singleTuranDensity_seqG, show t - (k + 1) + k + 1 = t by omega]
      exact hdens

/-- For every `3 ≤ k < s`, `alphaLimit k s` is an accumulation point of
`turanDensitySpectrum k`. -/
theorem alphaLimit_accPt_turanDensitySpectrum {k s : ℕ} (hk : 3 ≤ k) (hks : k < s) :
    AccPt (alphaLimit k s) (Filter.principal (turanDensitySpectrum k)) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨F, -, ⟨htend, hlt⟩, -⟩ := exists_seq_turanDensity_of_alphaLimit hk hks
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop'.mp htend U hU
  exact ⟨singleTuranDensity (F N).2,
    ⟨hN N le_rfl, singleTuranDensity_mem_turanDensitySpectrum (F N).2⟩, (hlt N).ne⟩

private noncomputable def strictIncS {k : ℕ} (hk : 3 ≤ k) : ℕ → {s : ℕ // k < s}
  | 0 => ⟨k + 1, Nat.lt_succ_self k⟩
  | n + 1 =>
    let prev := strictIncS hk n
    let hex := exists_alphaLimit_lt_alphaLimit hk prev.2
    ⟨hex.choose, lt_trans prev.2 hex.choose_spec.1⟩

private lemma strictMono_alphaLimit_strictIncS {k : ℕ} (hk : 3 ≤ k) :
    StrictMono (fun n : ℕ ↦ alphaLimit k (strictIncS hk n).1) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [strictIncS]
    exact (exists_alphaLimit_lt_alphaLimit hk (strictIncS hk n).2).choose_spec.2

/-- **Main extended theorem**: for every `k ≥ 3`, there are infinitely
many `α ∈ [0, 1)` with sequences of `k`-graphs `{F_i}` and `{G_i}` such that `π(F_i) → α` with
`π(F_i) < α` for all `i`, and for all `ε > 0` some `G_i` satisfies `α ≤ π(G_i) ≤ α + ε`. -/
theorem infinite_exists_seq_turanDensity_accPt {k : ℕ} (hk : 3 ≤ k) :
    Set.Infinite
      {α ∈ Set.Ico (0 : ℝ) 1 |
        ∃ (F G : ℕ → Σ m : ℕ, UniformHypergraph k (Fin m)),
          (Filter.Tendsto (fun i ↦ singleTuranDensity (F i).2) Filter.atTop (nhds α) ∧
            ∀ i : ℕ, singleTuranDensity (F i).2 < α) ∧
          (∀ ε : ℝ, 0 < ε →
            ∃ i : ℕ, α ≤ singleTuranDensity (G i).2 ∧ singleTuranDensity (G i).2 ≤ α + ε)} := by
  refine (Set.infinite_range_of_injective
    (strictMono_alphaLimit_strictIncS hk).injective).mono ?_
  rintro α ⟨n, rfl⟩
  have hks := (strictIncS hk n).2
  exact ⟨alphaLimit_mem_Ico hk hks, exists_seq_turanDensity_of_alphaLimit hk hks⟩

/-- **Extended theorem with witnessing family** (`\label{thm:extended}` and Section 3 family
identity): in addition to sequences `{F_i}` and `{G_i}` satisfying Properties I and II, each
accumulation point `α` is attained as `turanDensity k ℱ = α` for a family `ℱ`. -/
theorem infinite_exists_seq_and_family_turanDensity_accPt {k : ℕ} (hk : 3 ≤ k) :
    Set.Infinite
      {α ∈ Set.Ico (0 : ℝ) 1 |
        ∃ (F G : ℕ → Σ m : ℕ, UniformHypergraph k (Fin m)),
          (Filter.Tendsto (fun i ↦ singleTuranDensity (F i).2) Filter.atTop (nhds α) ∧
            ∀ i : ℕ, singleTuranDensity (F i).2 < α) ∧
          (∀ ε : ℝ, 0 < ε →
            ∃ i : ℕ, α ≤ singleTuranDensity (G i).2 ∧ singleTuranDensity (G i).2 ≤ α + ε) ∧
          ∃ ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m)), turanDensity k ℱ = α} := by
  refine (Set.infinite_range_of_injective
    (strictMono_alphaLimit_strictIncS hk).injective).mono ?_
  rintro α ⟨n, rfl⟩
  have hks := (strictIncS hk n).2
  obtain ⟨F, G, hI, hII⟩ := exists_seq_turanDensity_of_alphaLimit hk hks
  exact ⟨alphaLimit_mem_Ico hk hks, F, G, hI, hII, glzFamily k (strictIncS hk n).1,
    turanDensity_glzFamily_eq_alphaLimit hk hks⟩

/-- **Main theorem**: for every `k ≥ 3`, the single-hypergraph Turán density
spectrum `Π^{(k)}` (`turanDensitySpectrum k`) has infinitely many accumulation points in
`[0, 1)`. -/
theorem infinite_accPt_turanDensitySpectrum {k : ℕ} (hk : 3 ≤ k) :
    Set.Infinite {α ∈ Set.Ico (0 : ℝ) 1 | AccPt α (Filter.principal (turanDensitySpectrum k))} := by
  refine (infinite_exists_seq_turanDensity_accPt hk).mono ?_
  rintro α ⟨hIco, F, -, ⟨htend, hlt⟩, -⟩
  refine ⟨hIco, accPt_iff_nhds.mpr fun U hU ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop'.mp htend U hU
  exact ⟨singleTuranDensity (F N).2,
    ⟨hN N le_rfl, singleTuranDensity_mem_turanDensitySpectrum (F N).2⟩, (hlt N).ne⟩

/-- **Earlier accumulation theorem**: for every `k ≥ 3`, the
single-hypergraph Turán density spectrum `Π^{(k)}` (`turanDensitySpectrum k`) has at least one
accumulation point in `[0, 1)`. -/
theorem exists_accPt_turanDensitySpectrum {k : ℕ} (hk : 3 ≤ k) :
    ∃ α ∈ Set.Ico (0 : ℝ) 1, AccPt α (Filter.principal (turanDensitySpectrum k)) :=
  (infinite_accPt_turanDensitySpectrum hk).nonempty

/-- Concrete non-vacuity domain witness at `k = 3, s = 4`: `alphaLimit 3 4` lies strictly in
`(2 / 9, 1)` and equals `turanDensity 3 (glzFamily 3 4)`. -/
theorem alphaLimit_three_four_mem_Ioo :
    alphaLimit 3 4 ∈ Set.Ioo (2 / 9 : ℝ) 1 ∧ turanDensity 3 (glzFamily 3 4) = alphaLimit 3 4 := by
  have hk : (3 : ℕ) ≤ 3 := le_rfl
  have hks : (3 : ℕ) < 4 := by decide
  have h1 : singleTuranDensity (uniformGluedLadder 3 4 1) = (2 / 9 : ℝ) := by
    rw [singleTuranDensity_uniformGluedLadder_one hk hks, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have hlo : (2 / 9 : ℝ) < alphaLimit 3 4 :=
    h1 ▸ singleTuranDensity_uniformGluedLadder_lt_alphaLimit hk hks le_rfl
  exact ⟨⟨hlo, alphaLimit_lt_one hk hks⟩, turanDensity_glzFamily_eq_alphaLimit hk hks⟩

end MainTheorems

end Papers.arxiv_2506_03080
