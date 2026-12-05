module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mo Li, "Understanding the Monty Hall
   Problem Through a Quantum Measurement Analogy", arXiv:2506.00012 (v1),
   https://arxiv.org/abs/2506.00012v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2506_00012.InformedHost
public import Papers.arxiv_2506_00012.RandomHost

/-!
# Concrete Specializations of the Generalized Monty Hall Formulas

This module constructs an explicit deterministic informed-host policy and evaluates the
informed-host and random-host winning probabilities on the two concrete scenarios analyzed in
Section 5 of the paper:

1. **Classic 3-door, 1-prize problem** (`N = 3, m = 1, k = 1, r = 0`):
   - Informed host: `P(stay) = 1 / 3`, `P(switch) = 2 / 3`.
   - Random host: `P(stay) = 1 / 2`, `P(switch) = 1 / 2`.
2. **100-door, 37-prize problem** (`N = 100, m = 37, k = 3, r = 2`):
   - Informed host: `P(stay) = 37 / 100`, `P(switch) = 3463 / 9600`.
   - Random host: `P(stay) = 35 / 97`, `P(switch) = 35 / 97`.

## Main declarations

- `Papers.arxiv_2506_00012.canonicalInformedPolicy`: explicit constructive host policy
  selecting the smallest `r` unchosen prize doors and smallest `k - r` unchosen non-prize doors.
- `Papers.arxiv_2506_00012.isInformedPolicy_canonicalInformedPolicy`: proof that
  `canonicalInformedPolicy` satisfies `IsInformedPolicy` on all valid parameters.
- `Papers.arxiv_2506_00012.classic_informed_stay_prob`,
  `Papers.arxiv_2506_00012.classic_informed_switch_prob`,
  `Papers.arxiv_2506_00012.classic_informed_switch_gt_stay`,
  `Papers.arxiv_2506_00012.classic_random_stay_prob`,
  `Papers.arxiv_2506_00012.classic_random_switch_prob`: Section 5.1 exact probabilities.
- `Papers.arxiv_2506_00012.example100_informed_stay_prob`,
  `Papers.arxiv_2506_00012.example100_informed_switch_prob`,
  `Papers.arxiv_2506_00012.example100_informed_stay_gt_switch`,
  `Papers.arxiv_2506_00012.example100_random_stay_prob`,
  `Papers.arxiv_2506_00012.example100_random_switch_prob`,
  `Papers.arxiv_2506_00012.example100_random_stay_eq_switch`: Section 5.2 exact probabilities.

## Source correspondence

- `main.tex` (`arXiv:2506.00012v1`), Section 2.1 (lines 44–55),
  Section 5.1 (lines 384–420), and Section 5.2 (lines 421–460).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2506_00012

open Finset MeasureTheory ProbabilityTheory

public section

/-- Constructive informed host policy: given prize set `P`, opens the `r` smallest doors in
`P \ {c}` together with the `k - r` smallest doors in `(Finset.univ \ {c}) \ P`. -/
def canonicalInformedPolicy (N k r : ℕ) (c : Fin N) (P : Finset (Fin N)) : Finset (Fin N) :=
  (((P.erase c).sort (· ≤ ·)).take r).toFinset ∪
    ((((Finset.univ.erase c) \ P).sort (· ≤ ·)).take (k - r)).toFinset

/-- `canonicalInformedPolicy` is a valid informed policy for every `(N, m, k, r, c)` with
`r ≤ k`, `r + 1 ≤ m`, and `k - r + 1 ≤ N - m`. -/
theorem isInformedPolicy_canonicalInformedPolicy {N m k r : ℕ} (c : Fin N) (hrk : r ≤ k)
    (hrm : r + 1 ≤ m) (hkNm : k - r + 1 ≤ N - m) :
    IsInformedPolicy N m k r c (canonicalInformedPolicy N k r c) := by
  rw [isInformedPolicy_iff]
  intro P hP
  have hPcard : P.card = m := mem_prizeConfigs_iff.mp hP
  let L₁ := ((P.erase c).sort (· ≤ ·)).take r
  let L₂ := (((Finset.univ.erase c) \ P).sort (· ≤ ·)).take (k - r)
  have hnodup₁ : L₁.Nodup := ((P.erase c).sort_nodup (· ≤ ·)).take
  have hnodup₂ : L₂.Nodup := (((Finset.univ.erase c) \ P).sort_nodup (· ≤ ·)).take
  have hlen₁ : L₁.length = r := by
    rw [List.length_take, length_sort, card_erase_eq_ite, hPcard]
    split_ifs <;> omega
  have hlen₂ : L₂.length = k - r := by
    have heq : (Finset.univ.erase c) \ P = (Finset.univ \ P).erase c := by
      ext x; simp
    rw [List.length_take, length_sort, heq, card_erase_eq_ite,
      card_sdiff_of_subset (subset_univ P), card_univ, Fintype.card_fin, hPcard]
    split_ifs <;> omega
  have hsub₁ : L₁.toFinset ⊆ P.erase c := by
    intro x hx
    rw [← mem_sort (· ≤ ·)]
    exact List.mem_of_mem_take (List.mem_toFinset.mp hx)
  have hsub₂ : L₂.toFinset ⊆ (Finset.univ.erase c) \ P := by
    intro x hx
    rw [← mem_sort (· ≤ ·)]
    exact List.mem_of_mem_take (List.mem_toFinset.mp hx)
  have hdisj : Disjoint L₁.toFinset L₂.toFinset := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact (mem_sdiff.mp (hsub₂ hx2)).2 (mem_of_mem_erase (hsub₁ hx1))
  rw [mem_revealChoices_iff, mem_hostChoices_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hc
    rcases mem_union.mp hc with hc1 | hc2
    · exact notMem_erase c P (hsub₁ hc1)
    · exact notMem_erase c Finset.univ (mem_sdiff.mp (hsub₂ hc2)).1
  · change (L₁.toFinset ∪ L₂.toFinset).card = k
    rw [card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hnodup₁,
      List.toFinset_card_of_nodup hnodup₂, hlen₁, hlen₂]
    omega
  · have hinter : (L₁.toFinset ∪ L₂.toFinset) ∩ P = L₁.toFinset := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxP⟩
        · exact hx1
        · exact False.elim ((mem_sdiff.mp (hsub₂ hx2)).2 hxP)
      · intro hx1
        exact ⟨Or.inl hx1, mem_of_mem_erase (hsub₁ hx1)⟩
    change ((L₁.toFinset ∪ L₂.toFinset) ∩ P).card = r
    rw [hinter, List.toFinset_card_of_nodup hnodup₁, hlen₁]

/-- Classic 3-door, 1-prize problem (`N = 3, m = 1, k = 1, r = 0`) with an informed host:
staying wins with probability `1 / 3` (`main.tex` line 392). -/
theorem classic_informed_stay_prob (c : Fin 3) :
    ((informedMeasure 3 1 c (canonicalInformedPolicy 3 1 0 c))[|
        informedReveal 3 1 0 c (canonicalInformedPolicy 3 1 0 c)]).real
      (informedStayWin c) = 1 / 3 := by
  have hpol := isInformedPolicy_canonicalInformedPolicy (N := 3) (m := 1) (k := 1) (r := 0)
    c (by omega) (by omega) (by omega)
  rw [informed_host_stay (by omega) (by omega) (by omega) c hpol]
  norm_num

/-- Classic 3-door, 1-prize problem (`N = 3, m = 1, k = 1, r = 0`) with an informed host:
switching wins with probability `2 / 3` (`main.tex` line 399). -/
theorem classic_informed_switch_prob (c : Fin 3) :
    ((informedMeasure 3 1 c (canonicalInformedPolicy 3 1 0 c))[|
        informedReveal 3 1 0 c (canonicalInformedPolicy 3 1 0 c)]).real
      informedSwitchWin = 2 / 3 := by
  have hpol := isInformedPolicy_canonicalInformedPolicy (N := 3) (m := 1) (k := 1) (r := 0)
    c (by omega) (by omega) (by omega)
  rw [informed_host_switch (by omega) (by omega) c hpol]
  norm_num

/-- Classic 3-door, 1-prize problem (`N = 3, m = 1, k = 1, r = 0`) with an informed host:
switching strictly outperforms staying (`main.tex` line 402). -/
theorem classic_informed_switch_gt_stay (c : Fin 3) :
    ((informedMeasure 3 1 c (canonicalInformedPolicy 3 1 0 c))[|
        informedReveal 3 1 0 c (canonicalInformedPolicy 3 1 0 c)]).real
      (informedStayWin c) <
      ((informedMeasure 3 1 c (canonicalInformedPolicy 3 1 0 c))[|
          informedReveal 3 1 0 c (canonicalInformedPolicy 3 1 0 c)]).real
        informedSwitchWin := by
  rw [classic_informed_stay_prob c, classic_informed_switch_prob c]
  norm_num

/-- Classic 3-door, 1-prize problem (`N = 3, m = 1, k = 1, r = 0`) with a random host:
staying wins with probability `1 / 2` (`main.tex` line 409). -/
theorem classic_random_stay_prob (c : Fin 3) :
    ((randomMeasure 3 1 1 c)[|randomReveal 0]).real (randomStayWin c) = 1 / 2 := by
  rw [random_host_stay (by omega) (by omega) (by omega) c]
  norm_num

/-- Classic 3-door, 1-prize problem (`N = 3, m = 1, k = 1, r = 0`) with a random host:
switching wins with probability `1 / 2` (`main.tex` line 416). -/
theorem classic_random_switch_prob (c : Fin 3) :
    ((randomMeasure 3 1 1 c)[|randomReveal 0]).real randomSwitchWin = 1 / 2 := by
  rw [random_host_switch (by omega) (by omega) (by omega) c]
  norm_num

/-- 100-door, 37-prize problem (`N = 100, m = 37, k = 3, r = 2`) with an informed host:
staying wins with probability `37 / 100` (`main.tex` line 429). -/
theorem example100_informed_stay_prob (c : Fin 100) :
    ((informedMeasure 100 37 c (canonicalInformedPolicy 100 3 2 c))[|
        informedReveal 100 3 2 c (canonicalInformedPolicy 100 3 2 c)]).real
      (informedStayWin c) = 37 / 100 := by
  have hpol := isInformedPolicy_canonicalInformedPolicy (N := 100) (m := 37) (k := 3) (r := 2)
    c (by omega) (by omega) (by omega)
  rw [informed_host_stay (by omega) (by omega) (by omega) c hpol]
  norm_num

/-- 100-door, 37-prize problem (`N = 100, m = 37, k = 3, r = 2`) with an informed host:
switching wins with probability `3463 / 9600` (`main.tex` line 437). -/
theorem example100_informed_switch_prob (c : Fin 100) :
    ((informedMeasure 100 37 c (canonicalInformedPolicy 100 3 2 c))[|
        informedReveal 100 3 2 c (canonicalInformedPolicy 100 3 2 c)]).real
      informedSwitchWin = 3463 / 9600 := by
  have hpol := isInformedPolicy_canonicalInformedPolicy (N := 100) (m := 37) (k := 3) (r := 2)
    c (by omega) (by omega) (by omega)
  rw [informed_host_switch (by omega) (by omega) c hpol]
  norm_num

/-- 100-door, 37-prize problem (`N = 100, m = 37, k = 3, r = 2`) with an informed host:
staying strictly outperforms switching (`main.tex` line 440). -/
theorem example100_informed_stay_gt_switch (c : Fin 100) :
    ((informedMeasure 100 37 c (canonicalInformedPolicy 100 3 2 c))[|
        informedReveal 100 3 2 c (canonicalInformedPolicy 100 3 2 c)]).real
      informedSwitchWin <
      ((informedMeasure 100 37 c (canonicalInformedPolicy 100 3 2 c))[|
          informedReveal 100 3 2 c (canonicalInformedPolicy 100 3 2 c)]).real
        (informedStayWin c) := by
  rw [example100_informed_switch_prob c, example100_informed_stay_prob c]
  norm_num

/-- 100-door, 37-prize problem (`N = 100, m = 37, k = 3, r = 2`) with a random host:
staying wins with probability `35 / 97` (`main.tex` line 448). -/
theorem example100_random_stay_prob (c : Fin 100) :
    ((randomMeasure 100 37 3 c)[|randomReveal 2]).real (randomStayWin c) = 35 / 97 := by
  rw [random_host_stay (by omega) (by omega) (by omega) c]
  norm_num

/-- 100-door, 37-prize problem (`N = 100, m = 37, k = 3, r = 2`) with a random host:
switching wins with probability `35 / 97` (`main.tex` line 455). -/
theorem example100_random_switch_prob (c : Fin 100) :
    ((randomMeasure 100 37 3 c)[|randomReveal 2]).real randomSwitchWin = 35 / 97 := by
  rw [random_host_switch (by omega) (by omega) (by omega) c]
  norm_num

/-- 100-door, 37-prize problem (`N = 100, m = 37, k = 3, r = 2`) with a random host:
staying and switching yield the same winning probability (`main.tex` lines 451–458). -/
theorem example100_random_stay_eq_switch (c : Fin 100) :
    ((randomMeasure 100 37 3 c)[|randomReveal 2]).real randomSwitchWin =
      ((randomMeasure 100 37 3 c)[|randomReveal 2]).real (randomStayWin c) :=
  random_switch_eq_stay (by omega) (by omega) (by omega) c

end

end Papers.arxiv_2506_00012
