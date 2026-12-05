module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Artem Kornosov, "Degree
   Sequence of Albertson and σ-Indices on Trees of Order n ≥ 3", arXiv:2506.08213,
   https://arxiv.org/abs/2506.08213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08213.CaterpillarExtremal
public import Papers.arxiv_2506_08213.SpectralBounds
public import Papers.arxiv_2506_08213.TreeBounds

import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Refuted Source Claims and Standing-Hypothesis Witness in `arXiv:2506.08213v3`

Standing-hypothesis non-vacuity witness (`standing_hypotheses_nonempty`) and explicit compiling
counterexamples on genuine `SimpleGraph` carriers (`SimpleGraph.starGraph`, `balancedCaterpillar`,
and `spineDegreeCaterpillar`) verifying every mathematical discrepancy documented in
`Papers/arxiv_2506_08213/README.md` (`## Refuted Key Results` and `## Formalization Notes`) for
Hamoud and Kornosov (`arXiv:2506.08213v3`, `Conference67finall.tex`).
-/

namespace Papers.arxiv_2506_08213

public section

open SimpleGraph

section ErrataCounterexamples

/-- **Standing-hypothesis non-vacuity**: the balanced caterpillar $C(3, 3)$
(`balancedCaterpillar 3 3`) provides a genuine `SimpleGraph` on $12 \ge 3$ vertices that is
connected, a tree, and a caterpillar. -/
theorem standing_hypotheses_nonempty :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      3 ≤ Fintype.card V ∧ G.Connected ∧ G.IsTree ∧ G.IsCaterpillar := by
  have htree : (balancedCaterpillar 3 3).IsTree := isTree_caterpillarGraph _ (by decide)
  refine ⟨_, inferInstance, balancedCaterpillar 3 3, inferInstance, ?_, htree.connected, htree,
    isCaterpillar_caterpillarGraph _ (by decide)⟩
  rw [card_caterpillarGraph_vertex]
  decide

/-- **Counterexample to Proposition 2.1**:
On the connected star tree $S_3 = K_{1,2}$ (`starGraph (0 : Fin 3)`),
$\mathrm{irr}(S_3) = 2$, whereas the Collatz--Sinogowitz spectral irregularity satisfies
$\lambda_1(S_3) - \bar{d}(S_3) \le 1 / 3$ (Bell's odd-$n$ bound $3/4 - 1/2 + 1/(4 \cdot 3)$),
and the claimed odd-$n$ bound $n / 4 - 1 / 2 + 1 / (4n) = 1 / 3$ fails for
$\mathrm{irr}(S_3) = 2$. -/
theorem erratum_prop_2_1 :
    (starGraph (0 : Fin 3)).IsTree ∧
      albertsonIndex (starGraph (0 : Fin 3)) = 2 ∧
      collatzSinogowitzIrregularity (starGraph (0 : Fin 3)) ≤ 1 / 3 ∧
      (albertsonIndex (starGraph (0 : Fin 3)) : ℝ) ≠
        collatzSinogowitzIrregularity (starGraph (0 : Fin 3)) ∧
      ¬ ((albertsonIndex (starGraph (0 : Fin 3)) : ℝ) ≤
        (3 : ℝ) / 4 - 1 / 2 + 1 / (4 * 3)) := by
  have hirr : albertsonIndex (starGraph (0 : Fin 3)) = 2 :=
    albertsonIndex_starGraph (by decide) (0 : Fin 3)
  have hcs : collatzSinogowitzIrregularity (starGraph (0 : Fin 3)) ≤ 1 / 3 := by
    have hbound := collatzSinogowitzIrregularity_le_bell (starGraph (0 : Fin 3)) (by simp)
    simp only [Fintype.card_fin] at hbound
    have hnot : ¬ Even 3 := by decide
    simp only [hnot, ↓reduceIte] at hbound
    norm_num at hbound
    exact hbound
  refine ⟨isTree_starGraph (0 : Fin 3), hirr, hcs, ?_, ?_⟩
  · have hirrR : (albertsonIndex (starGraph (0 : Fin 3)) : ℝ) = 2 := by
      rw [hirr]; norm_num
    linarith
  · have hirrR : (albertsonIndex (starGraph (0 : Fin 3)) : ℝ) = 2 := by
      rw [hirr]; norm_num
    linarith

/-- **Counterexample to Proposition 2.1 (even-$n$ branch)**:
On the connected star tree $S_4 = K_{1,3}$ (`starGraph (0 : Fin 4)`), $\mathrm{irr}(S_4) = 6$,
whereas the Collatz--Sinogowitz spectral irregularity satisfies $\lambda_1(S_4) - \bar{d}(S_4)
\le 1 / 2$ (Bell's even-$n$ bound $4 / 4 - 1 / 2$), and the claimed bound $4 / 4 - 1 / 2 = 1 / 2$
fails for $\mathrm{irr}(S_4) = 6$. -/
theorem erratum_prop_2_1_even :
    (starGraph (0 : Fin 4)).IsTree ∧
      (starGraph (0 : Fin 4)).Connected ∧
      albertsonIndex (starGraph (0 : Fin 4)) = 6 ∧
      collatzSinogowitzIrregularity (starGraph (0 : Fin 4)) ≤ 1 / 2 ∧
      ¬ ((albertsonIndex (starGraph (0 : Fin 4)) : ℝ) ≤ (4 : ℝ) / 4 - 1 / 2) := by
  have hirr : albertsonIndex (starGraph (0 : Fin 4)) = 6 :=
    albertsonIndex_starGraph (by decide) (0 : Fin 4)
  have hcs : collatzSinogowitzIrregularity (starGraph (0 : Fin 4)) ≤ 1 / 2 := by
    have hbound := collatzSinogowitzIrregularity_le_bell (starGraph (0 : Fin 4)) (by simp)
    simp only [Fintype.card_fin] at hbound
    have heven : Even 4 := by decide
    simp only [heven, ↓reduceIte] at hbound
    norm_num at hbound
    exact hbound
  refine ⟨isTree_starGraph (0 : Fin 4), connected_starGraph (0 : Fin 4), hirr, hcs, ?_⟩
  have hirrR : (albertsonIndex (starGraph (0 : Fin 4)) : ℝ) = 6 := by
    rw [hirr]; norm_num
  linarith

/-- **Universal negation of the Proposition 2.1 identification**:
the identity $\mathrm{irr}(G) = \lambda_1(G) - \bar{d}(G)$ does not hold for all connected
$3$-vertex finite simple graphs (`starGraph (0 : Fin 3)` refutes it). -/
theorem erratum_prop_2_1_not_forall :
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → Fintype.card V = 3 →
        (albertsonIndex G : ℝ) = collatzSinogowitzIrregularity G) := by
  intro h
  exact erratum_prop_2_1.2.2.2.1
    (h (Fin 3) (starGraph (0 : Fin 3)) (connected_starGraph (0 : Fin 3)) (Fintype.card_fin 3))

/-- **Counterexample to Lemma 2.5**:
On the connected star tree $S_4$ (`starGraph (0 : Fin 4)`), $\sigma(S_4) = 12 \ne 6 =
(4 - 1)(4 - 2)$ and $\sigma(S_4) = 12 \ne 2 = 4 - 2$, refuting both the un-squared formula
$\sigma_{\max}(\mathcal{T}) = (n - 1)(n - 2)$ and the remark $\sigma_{\max}(T) = n - 2$
in favor of $\sigma(S_n) = (n - 1)(n - 2)^2$. -/
theorem erratum_lemma_2_5 :
    (starGraph (0 : Fin 4)).IsTree ∧
      sigmaIndex (starGraph (0 : Fin 4)) = 12 ∧
      sigmaIndex (starGraph (0 : Fin 4)) ≠ (4 - 1) * (4 - 2) ∧
      sigmaIndex (starGraph (0 : Fin 4)) ≠ 4 - 2 := by
  refine ⟨isTree_starGraph (0 : Fin 4), ?_, ?_, ?_⟩ <;>
    rw [sigmaIndex_starGraph (by decide) (0 : Fin 4)] <;>
    decide

/-- **Universal negation of the un-squared Lemma 2.5 upper bound**:
neither $\sigma(T) \le (n - 1)(n - 2)$ nor $\sigma(T) = (n - 1)(n - 2)$ holds for all finite
trees $T$ of order $n \ge 3$ (`starGraph (0 : Fin 4)` has $\sigma(S_4) = 12 > 6$). -/
theorem erratum_lemma_2_5_not_forall :
    ¬ (∀ (V : Type) [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
      T.IsTree → 3 ≤ Fintype.card V →
        sigmaIndex T ≤ (Fintype.card V - 1) * (Fintype.card V - 2)) := by
  intro h
  have hle := h (Fin 4) (starGraph (0 : Fin 4)) (isTree_starGraph (0 : Fin 4)) (by simp)
  rw [Fintype.card_fin] at hle
  have heq := erratum_lemma_2_5.2.1
  omega

/-- **Counterexample to Proposition 3.3**:
On the balanced caterpillar tree $C(3, 3)$ (`balancedCaterpillar 3 3`),
$\sigma(C(3, 3)) = 104 \ne 55 = 2 \cdot 3^3 + 3 - 2$, refuting the claim $\sigma(C(n, m)) =
2m^3 + m - 2$ for $n \ge 3$. -/
theorem erratum_prop_3_3 :
    (balancedCaterpillar 3 3).IsTree ∧
      sigmaIndex (balancedCaterpillar 3 3) = 104 ∧
      sigmaIndex (balancedCaterpillar 3 3) ≠ 2 * 3 ^ 3 + 3 - 2 := by
  refine ⟨isTree_caterpillarGraph _ (by decide), ?_, ?_⟩ <;>
    rw [sigmaIndex_balancedCaterpillar_of_three_le (by decide) 3] <;>
    decide

/-- **Universal negation of Proposition 3.3**:
$\sigma(C(n, m)) = 2m^3 + m - 2$ does not hold for all $n \ge 2$ and $m$
(`balancedCaterpillar 3 3` has $\sigma = 104 \ne 55$). -/
theorem erratum_prop_3_3_not_forall :
    ¬ (∀ n m : ℕ, 2 ≤ n →
      sigmaIndex (balancedCaterpillar n m) = 2 * m ^ 3 + m - 2) := by
  intro h
  exact erratum_prop_3_3.2.2 (h 3 3 (by decide))

/-- **Counterexamples to Hypothesize 1**:
1. For $n = 5$ on $\{6, 5, 4, 3, 2\}$, $d = (5, 4, 3, 2, 6)$ satisfies
   $d_5 = 6 > d_1 = 5 > d_2 = 4 > d_3 = 3 > d_4 = 2$ and gives $\mathrm{irr} = 56$, whereas
   $(4, 2, 6, 3, 5)$ gives $\mathrm{irr} = 58 > 56$.
2. For $n = 7$ on $\{8, 7, 6, 5, 4, 3, 2\}$, $d = (7, 3, 6, 5, 4, 2, 8)$ satisfies the nested
   ellipsis ordering $d_7 > d_1 > d_3 > d_4 > d_5 > d_2 > d_6$ and gives $\mathrm{irr} = 142$,
   whereas the permuted sequence $(5, 3, 7, 2, 8, 4, 6)$ gives $\mathrm{irr} = 144 > 142$. -/
theorem erratum_hypothesize_1 :
    IsSpineDegreeSeq (![5, 4, 3, 2, 6] : Fin 5 → ℕ) ∧
      IsSpineDegreeSeq (![4, 2, 6, 3, 5] : Fin 5 → ℕ) ∧
      (spineDegreeCaterpillar (![5, 4, 3, 2, 6] : Fin 5 → ℕ)).IsTree ∧
      (spineDegreeCaterpillar (![4, 2, 6, 3, 5] : Fin 5 → ℕ)).IsTree ∧
      ((![5, 4, 3, 2, 6] : Fin 5 → ℕ) 4 > (![5, 4, 3, 2, 6] : Fin 5 → ℕ) 0 ∧
        (![5, 4, 3, 2, 6] : Fin 5 → ℕ) 0 > (![5, 4, 3, 2, 6] : Fin 5 → ℕ) 1 ∧
        (![5, 4, 3, 2, 6] : Fin 5 → ℕ) 1 > (![5, 4, 3, 2, 6] : Fin 5 → ℕ) 2 ∧
        (![5, 4, 3, 2, 6] : Fin 5 → ℕ) 2 > (![5, 4, 3, 2, 6] : Fin 5 → ℕ) 3) ∧
      (∃ σ : Equiv.Perm (Fin 5), (![5, 4, 3, 2, 6] : Fin 5 → ℕ) ∘ σ = ![4, 2, 6, 3, 5]) ∧
      albertsonIndex (spineDegreeCaterpillar (![5, 4, 3, 2, 6] : Fin 5 → ℕ)) = 56 ∧
      albertsonIndex (spineDegreeCaterpillar (![4, 2, 6, 3, 5] : Fin 5 → ℕ)) = 58 ∧
      albertsonIndex (spineDegreeCaterpillar (![5, 4, 3, 2, 6] : Fin 5 → ℕ)) <
        albertsonIndex (spineDegreeCaterpillar (![4, 2, 6, 3, 5] : Fin 5 → ℕ)) ∧
      IsSpineDegreeSeq (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) ∧
      IsSpineDegreeSeq (![5, 3, 7, 2, 8, 4, 6] : Fin 7 → ℕ) ∧
      (spineDegreeCaterpillar (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ)).IsTree ∧
      (spineDegreeCaterpillar (![5, 3, 7, 2, 8, 4, 6] : Fin 7 → ℕ)).IsTree ∧
      ((![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) 6 > (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) 0 ∧
        (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) 0 > (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) 2 ∧
        (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) 2 > (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) 3 ∧
        (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) 3 > (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) 4 ∧
        (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) 4 > (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) 1 ∧
        (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) 1 > (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) 5) ∧
      (∃ τ : Equiv.Perm (Fin 7),
        (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) ∘ τ = ![5, 3, 7, 2, 8, 4, 6]) ∧
      albertsonIndex (spineDegreeCaterpillar (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ)) = 142 ∧
      albertsonIndex (spineDegreeCaterpillar (![5, 3, 7, 2, 8, 4, 6] : Fin 7 → ℕ)) = 144 ∧
      albertsonIndex (spineDegreeCaterpillar (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ)) <
        albertsonIndex (spineDegreeCaterpillar (![5, 3, 7, 2, 8, 4, 6] : Fin 7 → ℕ)) := by
  have h1 : IsSpineDegreeSeq (![5, 4, 3, 2, 6] : Fin 5 → ℕ) := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have h2 : IsSpineDegreeSeq (![4, 2, 6, 3, 5] : Fin 5 → ℕ) := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have hv1 : albertsonIndex (spineDegreeCaterpillar (![5, 4, 3, 2, 6] : Fin 5 → ℕ)) = 56 := by
    rw [albertsonIndex_spineDegreeCaterpillar h1, Fin.sum_univ_three, Fin.sum_univ_four]
    simp
  have hv2 : albertsonIndex (spineDegreeCaterpillar (![4, 2, 6, 3, 5] : Fin 5 → ℕ)) = 58 := by
    rw [albertsonIndex_spineDegreeCaterpillar h2, Fin.sum_univ_three, Fin.sum_univ_four]
    simp
  have hperm : ∃ σ : Equiv.Perm (Fin 5),
      (![5, 4, 3, 2, 6] : Fin 5 → ℕ) ∘ σ = ![4, 2, 6, 3, 5] := by
    let σ : Equiv.Perm (Fin 5) :=
      ⟨![1, 3, 4, 2, 0], ![4, 0, 3, 1, 2],
        fun i ↦ by fin_cases i <;> rfl,
        fun i ↦ by fin_cases i <;> rfl⟩
    refine ⟨σ, ?_⟩
    ext i
    fin_cases i <;> rfl
  have h3 : IsSpineDegreeSeq (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have h4 : IsSpineDegreeSeq (![5, 3, 7, 2, 8, 4, 6] : Fin 7 → ℕ) := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have hv3 :
      albertsonIndex (spineDegreeCaterpillar (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ)) = 142 := by
    rw [albertsonIndex_spineDegreeCaterpillar h3, Fin.sum_univ_five, Fin.sum_univ_six]
    simp
  have hv4 :
      albertsonIndex (spineDegreeCaterpillar (![5, 3, 7, 2, 8, 4, 6] : Fin 7 → ℕ)) = 144 := by
    rw [albertsonIndex_spineDegreeCaterpillar h4, Fin.sum_univ_five, Fin.sum_univ_six]
    simp
  have hperm7 : ∃ τ : Equiv.Perm (Fin 7),
      (![7, 3, 6, 5, 4, 2, 8] : Fin 7 → ℕ) ∘ τ = ![5, 3, 7, 2, 8, 4, 6] := by
    let τ : Equiv.Perm (Fin 7) :=
      ⟨![3, 1, 0, 5, 6, 4, 2], ![2, 1, 6, 0, 5, 3, 4],
        fun i ↦ by fin_cases i <;> rfl,
        fun i ↦ by fin_cases i <;> rfl⟩
    refine ⟨τ, ?_⟩
    ext i
    fin_cases i <;> rfl
  exact ⟨h1, h2, isTree_caterpillarGraph _ (by decide), isTree_caterpillarGraph _ (by decide),
    by decide, hperm, hv1, hv2, by rw [hv1, hv2]; decide,
    h3, h4, isTree_caterpillarGraph _ (by decide), isTree_caterpillarGraph _ (by decide),
    by decide, hperm7, hv3, hv4, by rw [hv3, hv4]; decide⟩

/-- Universal refutation of **Hypothesize 1** at $n = 5$: the ordering
$d_4 > d_0 > d_1 > d_2 > d_3$ does not maximize `albertsonIndex (spineDegreeCaterpillar d)`
over all spine permutations. -/
theorem erratum_hypothesize_1_not_forall :
    ¬ (∀ (d : Fin 5 → ℕ), IsSpineDegreeSeq d →
      d 4 > d 0 → d 0 > d 1 → d 1 > d 2 → d 2 > d 3 →
      ∀ σ : Equiv.Perm (Fin 5),
        albertsonIndex (spineDegreeCaterpillar (d ∘ σ)) ≤
          albertsonIndex (spineDegreeCaterpillar d)) := by
  intro h
  obtain ⟨h1, _, _, _, ⟨h40, h01, h12, h23⟩, ⟨σ, hσ⟩, hv1, hv2, hlt, _⟩ := erratum_hypothesize_1
  have hle := h ![5, 4, 3, 2, 6] h1 h40 h01 h12 h23 σ
  rw [hσ, hv1, hv2] at hle
  omega

/-- **Counterexample to Hypothesize 2**:
For the $3$-spine caterpillars with spine degrees $(2, 3, 4)$ ($2 \le 3 \le 4$) and $(3, 2, 4)$,
the true $\sigma$-indices are $\sigma = 34$ and $\sigma = 40$ respectively, both refuting the
claimed value $(2 - 1)^3 + \sum_{i=1}^3 (d_i - 1)(d_i - 2) + (4 - 1)^3 = 36$. -/
theorem erratum_hypothesize_2 :
    (spineDegreeCaterpillar (![2, 3, 4] : Fin 3 → ℕ)).IsTree ∧
      sigmaIndex (spineDegreeCaterpillar (![2, 3, 4] : Fin 3 → ℕ)) = 34 ∧
      sigmaIndex (spineDegreeCaterpillar (![2, 3, 4] : Fin 3 → ℕ)) ≠
        (2 - 1) ^ 3 + ((2 - 1) * (2 - 2) + (3 - 1) * (3 - 2) + (4 - 1) * (4 - 2)) +
          (4 - 1) ^ 3 ∧
      (spineDegreeCaterpillar (![3, 2, 4] : Fin 3 → ℕ)).IsTree ∧
      sigmaIndex (spineDegreeCaterpillar (![3, 2, 4] : Fin 3 → ℕ)) = 40 ∧
      sigmaIndex (spineDegreeCaterpillar (![3, 2, 4] : Fin 3 → ℕ)) ≠
        (2 - 1) ^ 3 + ((2 - 1) * (2 - 2) + (3 - 1) * (3 - 2) + (4 - 1) * (4 - 2)) +
          (4 - 1) ^ 3 := by
  refine ⟨isTree_caterpillarGraph _ (by decide), ?_, ?_,
    isTree_caterpillarGraph _ (by decide), ?_, ?_⟩ <;>
    rw [sigmaIndex_spineDegreeCaterpillar_three (by decide) (by decide) (by decide)] <;>
    decide

/-- **Counterexample to Hypothesize 2 (descending ordering)**:
For the descending $3$-spine caterpillar $(4, 3, 2)$ ($4 \ge 3 \ge 2$) and its permutation
$(4, 2, 3)$, the true $\sigma$-indices are $\sigma = 34$ and $\sigma = 40$ respectively, both
refuting the claimed formula
$(4 - 1)^3 + \sum_{i=1}^3 (d_i - 1)(d_i - 2) + (2 - 1)^3 = 36$. -/
theorem erratum_hypothesize_2_descending :
    (spineDegreeCaterpillar (![4, 3, 2] : Fin 3 → ℕ)).IsTree ∧
      sigmaIndex (spineDegreeCaterpillar (![4, 3, 2] : Fin 3 → ℕ)) = 34 ∧
      sigmaIndex (spineDegreeCaterpillar (![4, 3, 2] : Fin 3 → ℕ)) ≠
        (4 - 1) ^ 3 + ((4 - 1) * (4 - 2) + (3 - 1) * (3 - 2) + (2 - 1) * (2 - 2)) +
          (2 - 1) ^ 3 ∧
      (spineDegreeCaterpillar (![4, 2, 3] : Fin 3 → ℕ)).IsTree ∧
      sigmaIndex (spineDegreeCaterpillar (![4, 2, 3] : Fin 3 → ℕ)) = 40 ∧
      sigmaIndex (spineDegreeCaterpillar (![4, 2, 3] : Fin 3 → ℕ)) ≠
        (4 - 1) ^ 3 + ((4 - 1) * (4 - 2) + (3 - 1) * (3 - 2) + (2 - 1) * (2 - 2)) +
          (2 - 1) ^ 3 := by
  refine ⟨isTree_caterpillarGraph _ (by decide), ?_, ?_,
    isTree_caterpillarGraph _ (by decide), ?_, ?_⟩ <;>
    rw [sigmaIndex_spineDegreeCaterpillar_three (by decide) (by decide) (by decide)] <;>
    decide

/-- **Counterexamples to Hypothesize 3 and Hypothesize 4**:
1. On the descending $4$-spine caterpillar $(5, 4, 3, 2)$ ($d_1 \ge d_2 \ge d_3 \ge d_4$ and
   $(a, b, c, d) = (4, 3, 2, 5)$ with $d > a \ge b \ge c$), $\mathrm{irr}(T) = 28 \ne 43$,
   refuting the literal $\sum_{i=1}^3 (d_i - 1)^2$ reading of Hypothesize 3; on its
   permutations $(5, 3, 2, 4)$ and $(4, 3, 2, 5)$ (matching $(a, b, c, d)$ directly),
   $\mathrm{irr}(T) = 32 \ne 28$ (and $\ne 43$), refuting every reading of Hypothesize 3.
2. On the ascending consecutive $4$-spine caterpillar $(2, 3, 4, 5)$, $\sigma(T) = 90 \ne 270$,
   refuting Hypothesize 4 under all ordering and unit-increment hypotheses. -/
theorem erratum_hypothesize_3_and_4 :
    IsSpineDegreeSeq (![5, 4, 3, 2] : Fin 4 → ℕ) ∧
      (spineDegreeCaterpillar (![5, 4, 3, 2] : Fin 4 → ℕ)).IsTree ∧
      ((![5, 4, 3, 2] : Fin 4 → ℕ) 0 ≥ (![5, 4, 3, 2] : Fin 4 → ℕ) 1 ∧
        (![5, 4, 3, 2] : Fin 4 → ℕ) 1 ≥ (![5, 4, 3, 2] : Fin 4 → ℕ) 2 ∧
        (![5, 4, 3, 2] : Fin 4 → ℕ) 2 ≥ (![5, 4, 3, 2] : Fin 4 → ℕ) 3) ∧
      albertsonIndex (spineDegreeCaterpillar (![5, 4, 3, 2] : Fin 4 → ℕ)) = 28 ∧
      albertsonIndex (spineDegreeCaterpillar (![5, 4, 3, 2] : Fin 4 → ℕ)) ≠
        ((5 - 1) ^ 2 + (4 - 1) ^ 2 + (3 - 1) ^ 2) + (5 - 4) + (5 - 3) + (5 - 2) +
          (5 - 1) * (5 - 3) ∧
      IsSpineDegreeSeq (![5, 3, 2, 4] : Fin 4 → ℕ) ∧
      (spineDegreeCaterpillar (![5, 3, 2, 4] : Fin 4 → ℕ)).IsTree ∧
      (∃ σ : Equiv.Perm (Fin 4), (![5, 4, 3, 2] : Fin 4 → ℕ) ∘ σ = ![5, 3, 2, 4]) ∧
      albertsonIndex (spineDegreeCaterpillar (![5, 3, 2, 4] : Fin 4 → ℕ)) = 32 ∧
      albertsonIndex (spineDegreeCaterpillar (![5, 3, 2, 4] : Fin 4 → ℕ)) ≠
        ((4 - 1) ^ 2 + (3 - 1) ^ 2 + (2 - 1) ^ 2) + (5 - 4) + (5 - 3) + (5 - 2) +
          (5 - 1) * (5 - 3) ∧
      (spineDegreeCaterpillar (![2, 3, 4, 5] : Fin 4 → ℕ)).IsTree ∧
      sigmaIndex (spineDegreeCaterpillar (![2, 3, 4, 5] : Fin 4 → ℕ)) = 90 ∧
      sigmaIndex (spineDegreeCaterpillar (![2, 3, 4, 5] : Fin 4 → ℕ)) ≠
        (2 ^ 3 + 3 ^ 3 + 4 ^ 3 + 5 ^ 3) + 2 * (2 ^ 2 + 3 ^ 2 + 4 ^ 2 + 5 ^ 2) +
          (2 + 3 + 4 + 5) - 2 * (2 * 3 + 3 * 4 + 4 * 5) ∧
      IsSpineDegreeSeq (![4, 3, 2, 5] : Fin 4 → ℕ) ∧
      (spineDegreeCaterpillar (![4, 3, 2, 5] : Fin 4 → ℕ)).IsTree ∧
      ((![4, 3, 2, 5] : Fin 4 → ℕ) 3 > (![4, 3, 2, 5] : Fin 4 → ℕ) 0 ∧
        (![4, 3, 2, 5] : Fin 4 → ℕ) 0 ≥ (![4, 3, 2, 5] : Fin 4 → ℕ) 1 ∧
        (![4, 3, 2, 5] : Fin 4 → ℕ) 1 ≥ (![4, 3, 2, 5] : Fin 4 → ℕ) 2) ∧
      (∃ τ : Equiv.Perm (Fin 4), (![5, 4, 3, 2] : Fin 4 → ℕ) ∘ τ = ![4, 3, 2, 5]) ∧
      albertsonIndex (spineDegreeCaterpillar (![4, 3, 2, 5] : Fin 4 → ℕ)) = 32 ∧
      albertsonIndex (spineDegreeCaterpillar (![4, 3, 2, 5] : Fin 4 → ℕ)) ≠
        ((4 - 1) ^ 2 + (3 - 1) ^ 2 + (2 - 1) ^ 2) + (5 - 4) + (5 - 3) + (5 - 2) +
          (5 - 1) * (5 - 3) ∧
      albertsonIndex (spineDegreeCaterpillar (![4, 3, 2, 5] : Fin 4 → ℕ)) ≠
        ((5 - 1) ^ 2 + (4 - 1) ^ 2 + (3 - 1) ^ 2) + (5 - 4) + (5 - 3) + (5 - 2) +
          (5 - 1) * (5 - 3) := by
  have hd1 : IsSpineDegreeSeq (![5, 4, 3, 2] : Fin 4 → ℕ) := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have hd2 : IsSpineDegreeSeq (![5, 3, 2, 4] : Fin 4 → ℕ) := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have hperm4 : ∃ σ : Equiv.Perm (Fin 4),
      (![5, 4, 3, 2] : Fin 4 → ℕ) ∘ σ = ![5, 3, 2, 4] := by
    let σ : Equiv.Perm (Fin 4) :=
      ⟨![0, 2, 3, 1], ![0, 3, 1, 2],
        fun i ↦ by fin_cases i <;> rfl,
        fun i ↦ by fin_cases i <;> rfl⟩
    refine ⟨σ, ?_⟩
    ext i
    fin_cases i <;> rfl
  have hd3 : IsSpineDegreeSeq (![4, 3, 2, 5] : Fin 4 → ℕ) := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have hperm4' : ∃ τ : Equiv.Perm (Fin 4),
      (![5, 4, 3, 2] : Fin 4 → ℕ) ∘ τ = ![4, 3, 2, 5] := by
    let τ : Equiv.Perm (Fin 4) :=
      ⟨![1, 2, 3, 0], ![3, 0, 1, 2],
        fun i ↦ by fin_cases i <;> rfl,
        fun i ↦ by fin_cases i <;> rfl⟩
    refine ⟨τ, ?_⟩
    ext i
    fin_cases i <;> rfl
  refine ⟨hd1, isTree_caterpillarGraph _ (by decide), by decide, ?_, ?_,
    hd2, isTree_caterpillarGraph _ (by decide), hperm4, ?_, ?_,
    isTree_caterpillarGraph _ (by decide), ?_, ?_,
    hd3, isTree_caterpillarGraph _ (by decide), by decide, hperm4', ?_, ?_, ?_⟩
  · rw [albertsonIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [albertsonIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [albertsonIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [albertsonIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [sigmaIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [sigmaIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [albertsonIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [albertsonIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [albertsonIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide) (by decide)]
    decide

/-- **Counterexample to Hypothesize 4 (all $4!$ permutations)**:
For every permutation $\tau \in S_4$ of the consecutive spine degrees $(2, 3, 4, 5)$, every
entry lies in $[2, 5]$, so $\sigma(\mathrm{Cat}(d \circ \tau)) \le 251 < 270$, refuting
Hypothesize 4 under every ordering of $(2, 3, 4, 5)$. -/
theorem erratum_hypothesize_4_all_perms (τ : Equiv.Perm (Fin 4)) :
    sigmaIndex (spineDegreeCaterpillar (![2, 3, 4, 5] ∘ τ)) ≠
      (2 ^ 3 + 3 ^ 3 + 4 ^ 3 + 5 ^ 3) + 2 * (2 ^ 2 + 3 ^ 2 + 4 ^ 2 + 5 ^ 2) +
        (2 + 3 + 4 + 5) - 2 * (2 * 3 + 3 * 4 + 4 * 5) := by
  set d₀ : ℕ := (![2, 3, 4, 5] ∘ τ) 0
  set d₁ : ℕ := (![2, 3, 4, 5] ∘ τ) 1
  set d₂ : ℕ := (![2, 3, 4, 5] ∘ τ) 2
  set d₃ : ℕ := (![2, 3, 4, 5] ∘ τ) 3
  have hvec : (![2, 3, 4, 5] ∘ τ) = ![d₀, d₁, d₂, d₃] := by
    ext i
    fin_cases i <;> rfl
  have hbounds : ∀ j : Fin 4,
      2 ≤ (![2, 3, 4, 5] : Fin 4 → ℕ) j ∧ (![2, 3, 4, 5] : Fin 4 → ℕ) j ≤ 5 := fun j ↦ by
    fin_cases j <;> decide
  have hb0 : 2 ≤ d₀ ∧ d₀ ≤ 5 := hbounds (τ 0)
  have hb1 : 2 ≤ d₁ ∧ d₁ ≤ 5 := hbounds (τ 1)
  have hb2 : 2 ≤ d₂ ∧ d₂ ≤ 5 := hbounds (τ 2)
  have hb3 : 2 ≤ d₃ ∧ d₃ ≤ 5 := hbounds (τ 3)
  have hp0 : (d₀ - 1) ^ 3 ≤ 64 := by
    have : (d₀ - 1) ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hp1 : (d₁ - 2) * (d₁ - 1) ^ 2 ≤ 48 := by
    have hmul : (d₁ - 2) * (d₁ - 1) ^ 2 ≤ 3 * 4 ^ 2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    omega
  have hp2 : (d₂ - 2) * (d₂ - 1) ^ 2 ≤ 48 := by
    have hmul : (d₂ - 2) * (d₂ - 1) ^ 2 ≤ 3 * 4 ^ 2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    omega
  have hp3 : (d₃ - 1) ^ 3 ≤ 64 := by
    have : (d₃ - 1) ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have he01 : ((d₀ - d₁) + (d₁ - d₀)) ^ 2 ≤ 9 := by
    have : ((d₀ - d₁) + (d₁ - d₀)) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have he12 : ((d₁ - d₂) + (d₂ - d₁)) ^ 2 ≤ 9 := by
    have : ((d₁ - d₂) + (d₂ - d₁)) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have he23 : ((d₂ - d₃) + (d₃ - d₂)) ^ 2 ≤ 9 := by
    have : ((d₂ - d₃) + (d₃ - d₂)) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  rw [hvec, sigmaIndex_spineDegreeCaterpillar_four (by omega) (by omega) (by omega) (by omega)]
  omega

/-- **Counterexamples to Corollary 4.2 and Example 1**:
1. At $(n, m) = (7, 5)$, $\mathrm{irr}(C(7, 5)) = 202 < 253 = \mathrm{paperSigmaExpr}(5)$
   (and $\mathrm{irr}(C(7, 5)) = 202 < 1152 = \sigma(C(7, 5))$), contradicting the inclusion
   of $(7, 5)$ in the $\max(\mathrm{irr}, \sigma) = \mathrm{irr}$ branch of Corollary 4.2.
2. In Example 1, on permutations of $(10, 8, 3, 2)$:
   $(10, 8, 3, 2)$ has $\sigma = 1058 \ne 1036$; $(8, 10, 3, 2)$ has $\sigma = 1050 \ne 1048$;
   $(3, 10, 8, 2)$ has $\mathrm{irr} = 134 \ne 144$ and $\sigma = 1040 \ne 1148$; and
   $(2, 10, 8, 3)$ has $\mathrm{irr} = 134 \ne 146$ and $\sigma = 1044 \ne 1156$. -/
theorem erratum_cor_4_2_and_example_1 :
    albertsonIndex (balancedCaterpillar 7 5) = 202 ∧
      paperSigmaExpr 5 = 253 ∧
      sigmaIndex (balancedCaterpillar 7 5) = 1152 ∧
      sigmaIndex (spineDegreeCaterpillar (![10, 8, 3, 2] : Fin 4 → ℕ)) = 1058 ∧
      sigmaIndex (spineDegreeCaterpillar (![10, 8, 3, 2] : Fin 4 → ℕ)) ≠ 1036 ∧
      sigmaIndex (spineDegreeCaterpillar (![8, 10, 3, 2] : Fin 4 → ℕ)) = 1050 ∧
      sigmaIndex (spineDegreeCaterpillar (![8, 10, 3, 2] : Fin 4 → ℕ)) ≠ 1048 ∧
      albertsonIndex (spineDegreeCaterpillar (![3, 10, 8, 2] : Fin 4 → ℕ)) = 134 ∧
      albertsonIndex (spineDegreeCaterpillar (![3, 10, 8, 2] : Fin 4 → ℕ)) ≠ 144 ∧
      sigmaIndex (spineDegreeCaterpillar (![3, 10, 8, 2] : Fin 4 → ℕ)) = 1040 ∧
      sigmaIndex (spineDegreeCaterpillar (![3, 10, 8, 2] : Fin 4 → ℕ)) ≠ 1148 ∧
      albertsonIndex (spineDegreeCaterpillar (![2, 10, 8, 3] : Fin 4 → ℕ)) = 134 ∧
      albertsonIndex (spineDegreeCaterpillar (![2, 10, 8, 3] : Fin 4 → ℕ)) ≠ 146 ∧
      sigmaIndex (spineDegreeCaterpillar (![2, 10, 8, 3] : Fin 4 → ℕ)) = 1044 ∧
      sigmaIndex (spineDegreeCaterpillar (![2, 10, 8, 3] : Fin 4 → ℕ)) ≠ 1156 := by
  refine ⟨?_, rfl, ?_, example1_sigmaIndex_cases.1, ?_, example1_sigmaIndex_cases.2.1, ?_,
    example1_albertsonIndex_cases.2.2.1, ?_, example1_sigmaIndex_cases.2.2.1, ?_,
    example1_albertsonIndex_cases.2.2.2, ?_, example1_sigmaIndex_cases.2.2.2, ?_⟩
  · rw [albertsonIndex_balancedCaterpillar_of_three_le (by decide) 5]
  · rw [sigmaIndex_balancedCaterpillar_of_three_le (by decide) 5]
    decide
  · rw [example1_sigmaIndex_cases.1]; decide
  · rw [example1_sigmaIndex_cases.2.1]; decide
  · rw [example1_albertsonIndex_cases.2.2.1]; decide
  · rw [example1_sigmaIndex_cases.2.2.1]; decide
  · rw [example1_albertsonIndex_cases.2.2.2]; decide
  · rw [example1_sigmaIndex_cases.2.2.2]; decide

end ErrataCounterexamples

end

end Papers.arxiv_2506_08213
