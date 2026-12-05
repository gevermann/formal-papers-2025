module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Bautista-Ramos, "Multiple breaks of
   log-concavity in the independence polynomials of trees", arXiv:2511.00334,
   https://arxiv.org/abs/2511.00334. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00334.AsymptoticEstimates

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiple Breaks of Log-Concavity in Tree Independence Polynomials

This file proves the main theorem of `arXiv:2511.00334` (*Multiple breaks of
log-concavity in the independence polynomials of trees*, César Bautista-Ramos): for every positive
integer `m` and every sufficiently large integer `t`, the independence polynomial of the tree
`TG_{m,t}` breaks log-concavity at `m` explicit distinct indices
`3 * (t + 1) * m - 2 * j` (`0 ≤ j < m`), answering D. Galvin's question affirmatively.

## Main declarations

- `Papers.arxiv_2511_00334.reflectedCoeff_mul_isTheta`:
  `c_{2j}(m,t) * c_{2j+2}(m,t) = Θ(2^((6j + 3) t))` for `j < m`.
- `Papers.arxiv_2511_00334.reflectedCoeff_sq_isTheta`:
  `c_{2j+1}(m,t)^2 = Θ(2^((6j + 2) t))` for `j < m`.
- `Papers.arxiv_2511_00334.reflectedCoeff_break_diff_isTheta`:
  `c_{2j}(m,t) * c_{2j+2}(m,t) - c_{2j+1}(m,t)^2 = Θ(2^((6j + 3) t))` for `j < m`.
- `Papers.arxiv_2511_00334.tgTree_isLogConcaveBrokenAt_eventually`:
  for `1 ≤ m`, eventually in `t`, `TG_{m,t}` breaks log-concavity at every index
  `3 * (t + 1) * m - 2 * j` (`j < m`).
- `Papers.arxiv_2511_00334.tgTree_multiple_breaks_of_logConcavity`:
  main theorem: for `1 ≤ m`, there exists `T₀` such that for all `t ≥ T₀`,
  `TG_{m,t}` is a tree with a finset `S` of `m` indices at which log-concavity is broken.
- `Papers.arxiv_2511_00334.tgTree_not_isLogConcaveIndepSeq_eventually`:
  for `1 ≤ m`, eventually in `t`, the independence sequence of `TG_{m,t}` is not log-concave.
- `Papers.arxiv_2511_00334.exists_tree_logConcavity_broken_at_card`:
  for every `m : ℕ`, there exists a finite tree whose independence polynomial breaks log-concavity
  at `m` distinct indices.

## Source correspondence

Corresponds to `TreeMultipleBLCarXiv.tex`, Theorem
(`\label{thm:main}`, lines 350–362), and the Introduction (lines 55–60).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for the `m = 0` boundary discrepancy in
Lemma 1 formalized in `Trees.lean`).
-/

public section

namespace Papers.arxiv_2511_00334

open Asymptotics Filter

private lemma exp_even (j : ℕ) : 2 * j + (2 * j) / 2 = 3 * j := by omega

private lemma exp_odd (j : ℕ) : 2 * j + 1 + (2 * j + 1) / 2 = 3 * j + 1 := by omega

private lemma exp_even_succ (j : ℕ) : 2 * j + 2 + (2 * j + 2) / 2 = 3 * j + 3 := by omega

/-- For `j < m`, the reflected-coefficient product `c_{2j}(m,t) * c_{2j+2}(m,t)` has exact
asymptotic order `Θ(2^((6j + 3) t))` as `t → ∞`. -/
theorem reflectedCoeff_mul_isTheta {m j : ℕ} (hj : j < m) :
    (fun t ↦ (reflectedCoeff m t (2 * j) : ℝ) * (reflectedCoeff m t (2 * j + 2) : ℝ)) =Θ[atTop]
      fun t ↦ (2 : ℝ) ^ ((6 * j + 3) * t) := by
  have h0 := reflectedCoeff_isTheta m (k := 2 * j) (by omega)
  have h2 := reflectedCoeff_isTheta m (k := 2 * j + 2) (by omega)
  rw [exp_even] at h0
  rw [exp_even_succ] at h2
  have hmul := h0.mul h2
  have hpow : (fun t ↦ (2 : ℝ) ^ (3 * j * t) * (2 : ℝ) ^ ((3 * j + 3) * t)) =
      fun t ↦ (2 : ℝ) ^ ((6 * j + 3) * t) := by
    funext t
    rw [← pow_add]
    congr 1
    ring
  rwa [hpow] at hmul

/-- For `j < m`, the squared reflected coefficient `c_{2j+1}(m,t)^2` has exact asymptotic order
`Θ(2^((6j + 2) t))` as `t → ∞`. -/
theorem reflectedCoeff_sq_isTheta {m j : ℕ} (hj : j < m) :
    (fun t ↦ (reflectedCoeff m t (2 * j + 1) : ℝ) ^ 2) =Θ[atTop]
      fun t ↦ (2 : ℝ) ^ ((6 * j + 2) * t) := by
  have h1 := reflectedCoeff_isTheta m (k := 2 * j + 1) (by omega)
  rw [exp_odd] at h1
  have hsq : (fun t ↦ (reflectedCoeff m t (2 * j + 1) : ℝ) ^ 2) =Θ[atTop]
      fun t ↦ ((2 : ℝ) ^ ((3 * j + 1) * t)) ^ 2 := by
    simpa only [sq] using h1.mul h1
  have hpow : (fun t ↦ ((2 : ℝ) ^ ((3 * j + 1) * t)) ^ 2) =
      fun t ↦ (2 : ℝ) ^ ((6 * j + 2) * t) := by
    funext t
    rw [← pow_mul]
    congr 1
    ring
  rwa [hpow] at hsq

/-- For `j < m`, the log-concavity failure margin
`c_{2j}(m,t) * c_{2j+2}(m,t) - c_{2j+1}(m,t)^2` has exact asymptotic order
`Θ(2^((6j + 3) t))` as `t → ∞`. -/
theorem reflectedCoeff_break_diff_isTheta {m j : ℕ} (hj : j < m) :
    (fun t ↦ (reflectedCoeff m t (2 * j) : ℝ) * (reflectedCoeff m t (2 * j + 2) : ℝ) -
        (reflectedCoeff m t (2 * j + 1) : ℝ) ^ 2) =Θ[atTop]
      fun t ↦ (2 : ℝ) ^ ((6 * j + 3) * t) :=
  isTheta_sub_of_isTheta_two_pow_of_lt (by omega)
    (reflectedCoeff_mul_isTheta hj)
    (reflectedCoeff_sq_isTheta hj).isBigO

private lemma tgTree_isLogConcaveBrokenAt_single {m j : ℕ} (hj : j < m) :
    ∀ᶠ t in atTop, (tgTree m t).IsLogConcaveBrokenAt (3 * (t + 1) * m - 2 * j) := by
  have hnn : ∀ᶠ t in atTop,
      0 ≤ (reflectedCoeff m t (2 * j) : ℝ) * (reflectedCoeff m t (2 * j + 2) : ℝ) :=
    Eventually.of_forall fun t ↦ mul_nonneg
      (by exact_mod_cast reflectedCoeff_nonneg m t (2 * j))
      (by exact_mod_cast reflectedCoeff_nonneg m t (2 * j + 2))
  have hpos := eventually_sub_pos_of_isTheta_two_pow_of_lt (by omega)
    (reflectedCoeff_mul_isTheta hj) hnn (reflectedCoeff_sq_isTheta hj).isBigO
  filter_upwards [hpos] with t ht
  have h2m : 2 * j + 2 ≤ 3 * (t + 1) * m := by
    have hm1 : 1 ≤ t + 1 := Nat.succ_pos t
    have : 2 * j + 2 ≤ 2 * m := by omega
    nlinarith
  have hk0 : 2 * j ≤ 3 * (t + 1) * m + 1 := by omega
  have hk1 : 2 * j + 1 ≤ 3 * (t + 1) * m + 1 := by omega
  have hk2 : 2 * j + 2 ≤ 3 * (t + 1) * m + 1 := by omega
  have h0 := reflectedCoeff_eq_indepSetCount hk0
  have h1 := reflectedCoeff_eq_indepSetCount hk1
  have h2 := reflectedCoeff_eq_indepSetCount hk2
  have hi0 : 3 * (t + 1) * m + 1 - 2 * j = (3 * (t + 1) * m - 2 * j) + 1 := by omega
  have hi1 : 3 * (t + 1) * m + 1 - (2 * j + 1) = 3 * (t + 1) * m - 2 * j := by omega
  have hi2 : 3 * (t + 1) * m + 1 - (2 * j + 2) = (3 * (t + 1) * m - 2 * j) - 1 := by omega
  rw [hi0] at h0
  rw [hi1] at h1
  rw [hi2] at h2
  rw [h0, h1, h2] at ht
  have hltR : (((tgTree m t).indepSetCount (3 * (t + 1) * m - 2 * j) : ℝ) ^ 2) <
      ((tgTree m t).indepSetCount (3 * (t + 1) * m - 2 * j - 1) : ℝ) *
        ((tgTree m t).indepSetCount (3 * (t + 1) * m - 2 * j + 1) : ℝ) := by
    push_cast at ht
    linarith
  have hlt : (tgTree m t).indepSetCount (3 * (t + 1) * m - 2 * j) ^ 2 <
      (tgTree m t).indepSetCount (3 * (t + 1) * m - 2 * j - 1) *
        (tgTree m t).indepSetCount (3 * (t + 1) * m - 2 * j + 1) := by
    exact_mod_cast hltR
  rw [PaperLib.SimpleGraph.isLogConcaveBrokenAt_iff, indepNum_tgTree]
  exact ⟨by omega, by omega, hlt⟩

/-- For every `m : ℕ`, for all sufficiently large `t`, the independence polynomial of `TG_{m,t}`
breaks log-concavity at each of the `m` explicit indices `3 * (t + 1) * m - 2 * j` (`j < m`). -/
theorem tgTree_isLogConcaveBrokenAt_eventually (m : ℕ) :
    ∀ᶠ t in atTop, ∀ j < m, (tgTree m t).IsLogConcaveBrokenAt (3 * (t + 1) * m - 2 * j) := by
  have hall : ∀ j ∈ Finset.range m,
      ∀ᶠ t in atTop, (tgTree m t).IsLogConcaveBrokenAt (3 * (t + 1) * m - 2 * j) :=
    fun j hj ↦ tgTree_isLogConcaveBrokenAt_single (Finset.mem_range.mp hj)
  filter_upwards [(Filter.eventually_all_finset (Finset.range m)).mpr hall] with t ht j hj
  exact ht j (Finset.mem_range.mpr hj)

/-- For every positive integer `m` and every sufficiently large integer `t`, `TG_{m,t}` is a tree
whose independence polynomial breaks log-concavity at `m` distinct indices. -/
theorem tgTree_multiple_breaks_of_logConcavity {m : ℕ} (hm : 1 ≤ m) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      (tgTree m t).IsTree ∧
      ∃ S : Finset ℕ, S.card = m ∧ ∀ k ∈ S, (tgTree m t).IsLogConcaveBrokenAt k := by
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (tgTree_isLogConcaveBrokenAt_eventually m)
  refine ⟨T₀, fun t ht ↦ ⟨isTree_tgTree m t, ?_⟩⟩
  let f : ℕ → ℕ := fun j ↦ 3 * (t + 1) * m - 2 * j
  refine ⟨(Finset.range m).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have ha' : a < m := Finset.mem_range.mp ha
    have hb' : b < m := Finset.mem_range.mp hb
    have hleA : 2 * a ≤ 3 * (t + 1) * m := by nlinarith
    have hleB : 2 * b ≤ 3 * (t + 1) * m := by nlinarith
    dsimp only [f] at hab
    omega
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact hT₀ t ht j (Finset.mem_range.mp hj)

/-- For every positive integer `m`, the independence sequence of `TG_{m,t}` fails to be log-concave
for all sufficiently large `t`. -/
theorem tgTree_not_isLogConcaveIndepSeq_eventually {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ t in atTop, ¬ (tgTree m t).IsLogConcaveIndepSeq := by
  filter_upwards [tgTree_isLogConcaveBrokenAt_eventually m] with t ht
  exact (ht 0 (by omega)).not_isLogConcaveIndepSeq

/-- Answering D. Galvin's question: for every `m : ℕ`, there exists a finite tree whose
independence polynomial breaks log-concavity at `m` distinct indices. -/
theorem exists_tree_logConcavity_broken_at_card (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V) (S : Finset ℕ),
      T.IsTree ∧ S.card = m ∧ ∀ k ∈ S, T.IsLogConcaveBrokenAt k := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨Fin 1, inferInstance, SimpleGraph.pathGraph 1, ∅, isTree_pathGraph_one, rfl,
      fun _ hk ↦ (Finset.notMem_empty _ hk).elim⟩
  · obtain ⟨T₀, hT₀⟩ := tgTree_multiple_breaks_of_logConcavity (Nat.one_le_iff_ne_zero.mpr hm)
    obtain ⟨htree, S, hcard, hbreaks⟩ := hT₀ T₀ le_rfl
    exact ⟨_, inferInstance, tgTree m T₀, S, htree, hcard, hbreaks⟩

end Papers.arxiv_2511_00334
