module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Daniel M. Kane, Jackson
   Morris, Anthony Ostuni, Kewen Wu, "Quantum Advantage from Sampling Shallow Circuits: Beyond
   Hardness of Marginals", arXiv:2510.07808, https://arxiv.org/abs/2510.07808. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2510_07808.ClassicalLowerBoundTools
public import Papers.arxiv_2510_07808.Defs
public import Papers.arxiv_2510_07808.ProbabilityTools
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type-2 Potential Analysis and Weak `NC⁰` Lower Bound (`thm:nc0`)

This module completes Section 5.1 of `arXiv:2510.07808` unconditionally under standard Lean axioms.

## Main results

* `clm_nc0_type2_q_sq` (`clm:lem:nc0_type-2_1`): `𝔼_σ[q_{σ, i}²] ≤ 1 - 2^{-3t}` for every
  Type-2 index `i`.
* `lem_nc0_type2` (sharp repaired `lem:nc0_type-2`):
  `‖𝔼_{f_ρ(Π)}[h]‖ ≤ 2 exp (- min (r / 2^{3t+7}) (r² / (m d² 2^{3t+9})))`.
* `lem_nc0_type2_of_large_m`: recovers the paper's exact formula `2 exp (- r² / (m d² 2^{3t+9}))`
  under `r ≤ 4 m d²`.
* `lem_nc0_type2_counterexample`: unconditional counterexample showing that the literal
  uncapped bound of `lem:nc0_type-2` fails for small `m` (`d = 1, t = 1, m = 1, n = r = 10000`).
* `thm_nc0_sharp`, `thm_nc0` (`thm:nc0`): any `d`-local distribution (`d ≥ 1`) has total variation
  distance at least `0.24` from `dHardBits n m` whenever `n ≥ tow (30 d)` and
  `m ≤ n² / tow (30 d)` (sharpened to `tow (7 d + 12)` in `thm_nc0_sharp`).
-/

public section

namespace Papers.arxiv_2510_07808

open Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Auxiliary Greedy Selection for `lem:nc0_type-2` -/

/-- Auxiliary greedy selection: given `I₂ ⊆ I` (`|I₂| ≥ |I| / 2`), a `d`-local function `f`,
and non-connected `x`-neighborhoods on `I`, selects `C = min (|I| / 4) (|I|² / (16 m d²))`
indices `K ⊆ I₂` whose `y`-neighborhoods `T'(i)` are pairwise disjoint. -/
private theorem exists_disjoint_yNbhd_subset {d n m k : ℕ} (_hd : 1 ≤ d) (_hm : 0 < m)
    (f : (Fin k → Bool) → (Fin n ⊕ Fin m) → Bool) (hf : IsLocal d f)
    (S : Finset (Fin k)) (I I₂ : Finset (Fin n)) (hI₂_sub : I₂ ⊆ I)
    (hI₂_card : (I.card : ℝ) / 2 ≤ (I₂.card : ℝ))
    (hnc : let G := BipartiteDepGraph.ofFun (fun z (i : Fin n) ↦ f z (.inl i))
      ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬(G.deleteRight S).NbhdConnected i₁ i₂) :
    let G := BipartiteDepGraph.ofFun (fun z (i : Fin n) ↦ f z (.inl i))
    let G' := G.deleteRight S
    let T' : Fin n → Finset (Fin m) := fun i ↦
      Finset.univ.filter fun j : Fin m ↦ (G'.adj i ∩ (depInputs f (.inr j) \ S)).Nonempty
    ∃ K : Finset (Fin n),
      K ⊆ I₂ ∧
      K.card = min (I.card / 4) (I.card ^ 2 / (16 * m * d ^ 2)) ∧
      ∀ i₁ ∈ K, ∀ i₂ ∈ K, i₁ ≠ i₂ → Disjoint (T' i₁) (T' i₂) := by
  classical
  intro G G' T'
  set C : ℕ := min (I.card / 4) (I.card ^ 2 / (16 * m * d ^ 2))
  rcases Nat.eq_zero_or_pos C with hC0 | hC_pos
  · exact ⟨∅, Finset.empty_subset _, by simp [hC0], by simp⟩
  have h4C_le : 4 * C ≤ I.card := by
    have := min_le_left (I.card / 4) (I.card ^ 2 / (16 * m * d ^ 2)); omega
  have h16_le : 16 * m * d ^ 2 * C ≤ I.card ^ 2 := by
    have h := (Nat.mul_le_mul_right (16 * m * d ^ 2) (min_le_right (I.card / 4)
      (I.card ^ 2 / (16 * m * d ^ 2)))).trans (Nat.div_mul_le_self (I.card ^ 2) (16 * m * d ^ 2))
    change C * (16 * m * d ^ 2) ≤ I.card ^ 2 at h
    linarith
  have hI_pos : 0 < I.card := by omega
  have hdegR (j : Fin m) : (I₂.filter fun i ↦ j ∈ T' i).card ≤ d := by
    have hchoose : ∀ i ∈ I₂.filter (fun i ↦ j ∈ T' i),
        ∃ e : Fin k, e ∈ G'.adj i ∧ e ∈ depInputs f (.inr j) \ S := by
      intro i hi
      have hjT : j ∈ T' i := (Finset.mem_filter.mp hi).2
      obtain ⟨e, he⟩ := (Finset.mem_filter.mp hjT).2
      exact ⟨e, Finset.mem_inter.mp he⟩
    rcases (I₂.filter fun i ↦ j ∈ T' i).eq_empty_or_nonempty with hempty | ⟨i₀, hi₀⟩
    · simp [hempty]
    obtain ⟨e₀, _⟩ := hchoose i₀ hi₀
    have hcard : (I₂.filter fun i ↦ j ∈ T' i).card ≤ (depInputs f (.inr j)).card := by
      refine Finset.card_le_card_of_injOn
        (fun i ↦ if h : i ∈ I₂.filter (fun i ↦ j ∈ T' i) then (hchoose i h).choose else e₀) ?_ ?_
      · intro i hi
        have hi' : i ∈ I₂.filter (fun i ↦ j ∈ T' i) := Finset.mem_coe.mp hi
        change (if h : i ∈ I₂.filter (fun i ↦ j ∈ T' i) then (hchoose i h).choose else e₀) ∈
          depInputs f (.inr j)
        rw [dite_eq_left hi']
        exact (Finset.mem_sdiff.mp (hchoose i hi').choose_spec.2).1
      · intro i₁ hi₁ i₂ hi₂ heq
        have hi₁' : i₁ ∈ I₂.filter (fun i ↦ j ∈ T' i) := Finset.mem_coe.mp hi₁
        have hi₂' : i₂ ∈ I₂.filter (fun i ↦ j ∈ T' i) := Finset.mem_coe.mp hi₂
        change (if h : i₁ ∈ I₂.filter (fun i ↦ j ∈ T' i) then (hchoose i₁ h).choose else e₀) =
          (if h : i₂ ∈ I₂.filter (fun i ↦ j ∈ T' i) then (hchoose i₂ h).choose else e₀) at heq
        rw [dite_eq_left hi₁', dite_eq_left hi₂'] at heq
        by_contra hne
        have h1 := (hchoose i₁ hi₁').choose_spec.1
        have h2 := (hchoose i₂ hi₂').choose_spec.1
        rw [heq] at h1
        exact hnc i₁ (hI₂_sub (Finset.mem_filter.mp hi₁').1)
          i₂ (hI₂_sub (Finset.mem_filter.mp hi₂').1) hne
          (BipartiteDepGraph.nbhdConnected_iff.mpr
            ⟨i₁, G'.mem_leftNbhd_self i₁, i₂, G'.mem_leftNbhd_self i₂,
              ⟨(hchoose i₂ hi₂').choose, Finset.mem_inter.mpr ⟨h1, h2⟩⟩⟩)
    exact hcard.trans (isLocal_iff_card_depInputs.mp hf (.inr j))
  have hsum_T' : ∑ i ∈ I₂, (T' i).card ≤ d * m := by
    have hdouble : ∑ i ∈ I₂, (T' i).card = ∑ j : Fin m, (I₂.filter fun i ↦ j ∈ T' i).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    rw [hdouble]
    calc ∑ j : Fin m, (I₂.filter fun i ↦ j ∈ T' i).card
        ≤ ∑ _j : Fin m, d := Finset.sum_le_sum fun j _ ↦ hdegR j
      _ = d * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_comm]
  let I₂_low : Finset (Fin n) := I₂.filter fun i ↦ 4 * d * C * (T' i).card ≤ I.card
  let I₂_high : Finset (Fin n) := I₂.filter fun i ↦ I.card < 4 * d * C * (T' i).card
  have hhigh_card : 4 * I₂_high.card < I.card := by
    have h1 : I₂_high.card * (I.card + 1) ≤ 4 * d * C * (d * m) := by
      calc I₂_high.card * (I.card + 1)
          = ∑ _i ∈ I₂_high, (I.card + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ I₂_high, 4 * d * C * (T' i).card :=
            Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = 4 * d * C * ∑ i ∈ I₂_high, (T' i).card := (Finset.mul_sum ..).symm
        _ ≤ 4 * d * C * ∑ i ∈ I₂, (T' i).card :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ ≤ 4 * d * C * (d * m) := Nat.mul_le_mul_left _ hsum_T'
    have h2 : 4 * I₂_high.card * (I.card + 1) ≤ I.card ^ 2 := by
      have : 4 * (4 * d * C * (d * m)) = 16 * m * d ^ 2 * C := by ring
      nlinarith
    nlinarith
  have hI₂_nat : I.card ≤ 2 * I₂.card := by
    have : (I.card : ℝ) ≤ (2 * I₂.card : ℝ) := by linarith
    exact_mod_cast this
  have hlow_sum : I₂_low.card + I₂_high.card = I₂.card := by
    simpa [I₂_low, I₂_high, not_le] using Finset.card_filter_add_card_filter_not (s := I₂)
      (p := fun i ↦ 4 * d * C * (T' i).card ≤ I.card)
  have hlow_card : I.card < 4 * I₂_low.card := by omega
  suffices ∀ s : ℕ, s ≤ C →
      ∃ K : Finset (Fin n),
        K ⊆ I₂_low ∧ K.card = s ∧
        ∀ i₁ ∈ K, ∀ i₂ ∈ K, i₁ ≠ i₂ → Disjoint (T' i₁) (T' i₂) by
    obtain ⟨K, hK_sub, hK_card, hK_disj⟩ := this C le_rfl
    exact ⟨K, hK_sub.trans (Finset.filter_subset _ _), hK_card, hK_disj⟩
  intro s
  induction s with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ s ih =>
    intro hs
    obtain ⟨K, hK_sub, hK_card, hK_disj⟩ := ih (by omega)
    let bad : Finset (Fin n) := K ∪ I₂_low.filter fun i' ↦ ∃ i ∈ K, (T' i ∩ T' i').Nonempty
    have hbad_le : bad.card ≤ ∑ i ∈ K, max 1 ((T' i).card * d) := by
      have hcov : bad ⊆ K.biUnion fun i ↦
          insert i (I₂.filter fun i' ↦ (T' i ∩ T' i').Nonempty) := by
        intro i' hi'
        rcases Finset.mem_union.mp hi' with h1 | h2
        · exact Finset.mem_biUnion.mpr ⟨i', h1, Finset.mem_insert_self _ _⟩
        · obtain ⟨hi'low, i, hiK, hinter⟩ := Finset.mem_filter.mp h2
          exact Finset.mem_biUnion.mpr ⟨i, hiK, Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi'low).1, hinter⟩)⟩
      refine (Finset.card_le_card hcov).trans ((Finset.card_biUnion_le).trans ?_)
      refine Finset.sum_le_sum fun i hiK ↦ ?_
      by_cases hT0 : (T' i).Nonempty
      · have hmem_self : i ∈ I₂.filter fun i' ↦ (T' i ∩ T' i').Nonempty := by
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hK_sub hiK)).1, ?_⟩
          simpa using hT0
        rw [Finset.insert_eq_of_mem hmem_self]
        have hbi : (I₂.filter fun i' ↦ (T' i ∩ T' i').Nonempty) ⊆
            (T' i).biUnion fun j ↦ I₂.filter fun i' ↦ j ∈ T' i' := by
          intro i' hi'
          obtain ⟨hi'2, j, hj⟩ := Finset.mem_filter.mp hi'
          exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_inter.mp hj).1,
            Finset.mem_filter.mpr ⟨hi'2, (Finset.mem_inter.mp hj).2⟩⟩
        calc (I₂.filter fun i' ↦ (T' i ∩ T' i').Nonempty).card
            ≤ ∑ j ∈ T' i, (I₂.filter fun i' ↦ j ∈ T' i').card :=
              (Finset.card_le_card hbi).trans Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ T' i, d := Finset.sum_le_sum fun j _ ↦ hdegR j
          _ = (T' i).card * d := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ max 1 ((T' i).card * d) := le_max_right _ _
      · rw [Finset.not_nonempty_iff_eq_empty] at hT0
        have hempty : (I₂.filter fun i' ↦ (T' i ∩ T' i').Nonempty) = ∅ := by
          ext i'; simp [hT0]
        rw [hempty, Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty]
        exact le_max_left _ _
    have hbad_lt : bad.card < I₂_low.card := by
      have hterm (i : Fin n) (hiK : i ∈ K) : 4 * C * max 1 ((T' i).card * d) ≤ I.card := by
        have hlow := (Finset.mem_filter.mp (hK_sub hiK)).2
        rcases max_choice 1 ((T' i).card * d) with hmax | hmax
        · rw [hmax, mul_one]; exact h4C_le
        · rw [hmax]; linarith
      have h4C : 4 * C * bad.card ≤ s * I.card := by
        calc 4 * C * bad.card
            ≤ 4 * C * ∑ i ∈ K, max 1 ((T' i).card * d) := Nat.mul_le_mul_left _ hbad_le
          _ = ∑ i ∈ K, 4 * C * max 1 ((T' i).card * d) := Finset.mul_sum ..
          _ ≤ ∑ _i ∈ K, I.card := Finset.sum_le_sum fun i hi ↦ hterm i hi
          _ = s * I.card := by rw [Finset.sum_const, hK_card, smul_eq_mul]
      have hsC : s < C := by omega
      nlinarith
    have hne_sdiff : (I₂_low \ bad).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact absurd (Finset.card_le_card hempty) (not_le.mpr hbad_lt)
    obtain ⟨i₀, hi₀⟩ := hne_sdiff
    obtain ⟨hi₀_low, hi₀_notbad⟩ := Finset.mem_sdiff.mp hi₀
    have hi₀_notK : i₀ ∉ K := fun h ↦ hi₀_notbad (Finset.mem_union_left _ h)
    have hi₀_disj : ∀ i ∈ K, Disjoint (T' i) (T' i₀) := by
      intro i hiK
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      intro hinter
      exact hi₀_notbad (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hi₀_low, i, hiK, hinter⟩))
    refine ⟨insert i₀ K, Finset.insert_subset hi₀_low hK_sub,
      by rw [Finset.card_insert_of_notMem hi₀_notK, hK_card], ?_⟩
    intro i₁ hi₁ i₂ hi₂ hne
    rcases Finset.mem_insert.mp hi₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hi₂ with rfl | h2
    · exact absurd rfl hne
    · exact (hi₀_disj i₂ h2).symm
    · exact hi₀_disj i₁ h1
    · exact hK_disj i₁ h1 i₂ h2 hne

/-! ### Claim 5.7 (`clm:lem:nc0_type-2_1`): Second Moment of Conditional Parity Bias -/

/-- **Claim 5.7 (`clm:lem:nc0_type-2_1`)**: for a Type-2 index `i` with `|N_S(i) ∩ [n]| ≤ t`,
conditioning on all inputs outside `I_S(i)` gives `𝔼_τ[q_{τ, i}²] ≤ 1 - 2^{-3t}`, where
`q_{τ, i} = max_{b : Bool} Pr[parityBool (X_i) = b | τ]`. -/
theorem clm_nc0_type2_q_sq {n m k t : ℕ}
    (f : (Fin k → Bool) → (Fin n ⊕ Fin m) → Bool)
    (p : Fin k → PMF Bool) (S : Finset (Fin k)) (ρ : S → Bool)
    (i : Fin n)
    (hcard : let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
      ((G.deleteRight S).leftNbhd i).card ≤ t)
    (htype2 :
      let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
      let μρ := (pi fun j : {j : Fin k // j ∉ S} ↦ p j.1).map (restrictFun f S ρ)
      dist (μρ.map fun y (u : (G.deleteRight S).leftNbhd i) ↦ y (.inl u.1))
        (quarterProductDist ((G.deleteRight S).leftNbhd i)) ≤ ((2 : ℝ) ^ (5 * t))⁻¹) :
    let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
    let G' := G.deleteRight S
    let T := G'.leftNbhd i
    let B : Finset {j : Fin k // j ∉ S} := Finset.univ.filter fun j ↦ j.1 ∈ G'.adj i
    let pOut : {j : {j : Fin k // j ∉ S} // j ∉ B} → PMF Bool := fun j ↦ p j.1.1
    let pIn : {j : {j : Fin k // j ∉ S} // j ∈ B} → PMF Bool := fun j ↦ p j.1.1
    let combine (τ : {j : {j : Fin k // j ∉ S} // j ∉ B} → Bool)
        (z : {j : {j : Fin k // j ∉ S} // j ∈ B} → Bool) :
        {j : Fin k // j ∉ S} → Bool := fun j ↦ if h : j ∈ B then z ⟨j, h⟩ else τ ⟨j, h⟩
    let Xi (τ : {j : {j : Fin k // j ∉ S} // j ∉ B} → Bool)
        (z : {j : {j : Fin k // j ∉ S} // j ∈ B} → Bool) : T → Bool :=
      fun u ↦ restrictFun f S ρ (combine τ z) (.inl u.1)
    let q (τ : {j : {j : Fin k // j ∉ S} // j ∉ B} → Bool) : ℝ :=
      max (((pi pIn).toOuterMeasure {z | parityBool (Xi τ z) = false}).toReal)
          (((pi pIn).toOuterMeasure {z | parityBool (Xi τ z) = true}).toReal)
    expectReal (pi pOut) (fun τ ↦ (q τ) ^ 2) ≤ 1 - ((2 : ℝ) ^ (3 * t))⁻¹ := by
  classical
  intro G G' T B pOut pIn combine Xi q
  let pRest : {j : Fin k // j ∉ S} → PMF Bool := fun j ↦ p j.1
  let μρ : PMF ((Fin n ⊕ Fin m) → Bool) := (pi pRest).map (restrictFun f S ρ)
  let joint : PMF (({j : {j : Fin k // j ∉ S} // j ∉ B} → Bool) ×
      ({j : {j : Fin k // j ∉ S} // j ∈ B} → Bool) ×
      ({j : {j : Fin k // j ∉ S} // j ∈ B} → Bool)) :=
    (pi pOut).bind fun τ ↦ (pi pIn).bind fun z₁ ↦ (pi pIn).map fun z₂ ↦ (τ, z₁, z₂)
  have hsq_le (τ : {j : {j : Fin k // j ∉ S} // j ∉ B} → Bool) :
      (q τ) ^ 2 ≤
        (((pi pIn).bind fun z₁ ↦ (pi pIn).map fun z₂ ↦ (z₁, z₂)).toOuterMeasure
          {zz | parityBool (Xi τ zz.1) = parityBool (Xi τ zz.2)}).toReal := by
    have hprob_b (b : Bool) :
        (((pi pIn).toOuterMeasure {z | parityBool (Xi τ z) = b}).toReal) ^ 2 ≤
          (((pi pIn).bind fun z₁ ↦ (pi pIn).map fun z₂ ↦ (z₁, z₂)).toOuterMeasure
            {zz | parityBool (Xi τ zz.1) = parityBool (Xi τ zz.2)}).toReal := by
      have hsq : (((pi pIn).toOuterMeasure {z | parityBool (Xi τ z) = b}).toReal) ^ 2 =
          (((pi pIn).bind fun z₁ ↦ (pi pIn).map fun z₂ ↦ (z₁, z₂)).toOuterMeasure
            ({z | parityBool (Xi τ z) = b} ×ˢ {z | parityBool (Xi τ z) = b})).toReal := by
        rw [sq, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Fintype.sum_prod_type,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
        rw [bind_map_prodMk_apply, ENNReal.toReal_mul]
        by_cases h1 : parityBool (Xi τ z₁) = b <;> by_cases h2 : parityBool (Xi τ z₂) = b <;>
          simp [h1, h2]
      rw [hsq]
      refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono ?_)
      rintro ⟨z₁, z₂⟩ ⟨h1, h2⟩
      exact h1.trans h2.symm
    rcases max_choice
        (((pi pIn).toOuterMeasure {z | parityBool (Xi τ z) = false}).toReal)
        (((pi pIn).toOuterMeasure {z | parityBool (Xi τ z) = true}).toReal) with hmax | hmax
    · dsimp only [q]; rw [hmax]; exact hprob_b false
    · dsimp only [q]; rw [hmax]; exact hprob_b true
  have hE_le : expectReal (pi pOut) (fun τ ↦ (q τ) ^ 2) ≤
      (joint.toOuterMeasure
        {w | parityBool (Xi w.1 w.2.1) = parityBool (Xi w.1 w.2.2)}).toReal := by
    have hrhs :
        (joint.toOuterMeasure {w | parityBool (Xi w.1 w.2.1) = parityBool (Xi w.1 w.2.2)}).toReal =
        expectReal (pi pOut) (fun τ ↦
          (((pi pIn).bind fun z₁ ↦ (pi pIn).map fun z₂ ↦ (z₁, z₂)).toOuterMeasure
            {zz | parityBool (Xi τ zz.1) = parityBool (Xi τ zz.2)}).toReal) := by
      rw [toOuterMeasure_apply_toReal, expectReal_eq]
      have hjoint_toReal (τ : {j : {j : Fin k // j ∉ S} // j ∉ B} → Bool)
          (z₁ z₂ : {j : {j : Fin k // j ∉ S} // j ∈ B} → Bool) :
          (joint (τ, z₁, z₂)).toReal =
            (pi pOut τ).toReal * ((pi pIn z₁).toReal * (pi pIn z₂).toReal) := by
        have h1 : joint (τ, z₁, z₂) = pi pOut τ * (pi pIn z₁ * pi pIn z₂) := by
          dsimp only [joint]
          rw [PMF.bind_apply, tsum_eq_single τ]
          · rw [PMF.bind_apply, tsum_eq_single z₁]
            · rw [PMF.map_apply, tsum_eq_single z₂] <;> simp +contextual [Ne.symm]
            · intro z₁' hz₁'
              simp [PMF.map_apply, Ne.symm hz₁']
          · intro τ' hτ'
            simp [PMF.bind_apply, PMF.map_apply, Ne.symm hτ']
        rw [h1, ENNReal.toReal_mul, ENNReal.toReal_mul]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [toOuterMeasure_apply_toReal, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
      have hpair : ((pi pIn).bind fun z₁' ↦ (pi pIn).map fun z₂' ↦ (z₁', z₂')) (z₁, z₂) =
          pi pIn z₁ * pi pIn z₂ := bind_map_prodMk_apply _ _ _
      by_cases hpar : parityBool (Xi τ z₁) = parityBool (Xi τ z₂) <;>
        simp [hpar, hjoint_toReal, hpair, ENNReal.toReal_mul]
    rw [hrhs]
    exact expectReal_mono (pi pOut) hsq_le
  -- Now reindex `T` so `i` is coordinate `0` and apply `lem_nc0_resample` at `k_T = T.card`.
  set kT : ℕ := T.card
  have hkT_pos : 1 ≤ kT := Finset.card_pos.mpr ⟨i, G'.mem_leftNbhd_self i⟩
  have hkT_le : kT ≤ t := hcard
  let iSub : T := ⟨i, G'.mem_leftNbhd_self i⟩
  let eT0 : T ≃ Fin kT := Fintype.equivFinOfCardEq (Fintype.card_coe T)
  let swap0 : Fin kT ≃ Fin kT := Equiv.swap (eT0 iSub) ⟨0, hkT_pos⟩
  let eT : T ≃ Fin kT := eT0.trans swap0
  have heT_i : eT iSub = ⟨0, hkT_pos⟩ := by simp [eT, swap0]
  have heT_symm_0 : eT.symm ⟨0, hkT_pos⟩ = iSub := eT.symm_apply_eq.mpr heT_i.symm
  let splitT (x : T → Bool) : Bool × (Fin (kT - 1) → Bool) :=
    (headTailEquiv kT hkT_pos).symm (x ∘ eT.symm)
  have hsplitT_fst (x : T → Bool) : (splitT x).1 = x iSub := by
    simp [splitT, heT_symm_0]
  have hsplitT_par (x : T → Bool) :
      ((splitT x).1 ^^ parityBool (splitT x).2) = parityBool x := by
    rw [← parityBool_headTailEquiv kT hkT_pos (splitT x),
      (headTailEquiv kT hkT_pos).apply_symm_apply]
    have hwt : hammingWeight (x ∘ eT.symm) = hammingWeight x := hammingWeight_comp_equiv _ _
    cases hp : parityBool x
    · exact (parityBool_eq_false_iff _).mpr
        ((congrArg (· % 2) hwt).trans ((parityBool_eq_false_iff x).mp hp))
    · exact (parityBool_eq_true_iff _).mpr
        ((congrArg (· % 2) hwt).trans ((parityBool_eq_true_iff x).mp hp))
  -- Key decoupling: `Xi τ z iSub` does NOT depend on `τ`.
  have hXi_i_indep (τ₁ τ₂ : {j : {j : Fin k // j ∉ S} // j ∉ B} → Bool)
      (z : {j : {j : Fin k // j ∉ S} // j ∈ B} → Bool) :
      Xi τ₁ z iSub = Xi τ₂ z iSub := by
    refine dependsOnCoord_iff.mp (dependsOnCoord_depInputs (restrictFun f S ρ) (.inl i))
      _ _ fun j hj ↦ ?_
    have hjB : j ∈ B := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsub := depInputs_restrictFun_subset f S ρ (.inl i)
      have hj_mem := hsub (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
      rw [Finset.mem_sdiff] at hj_mem
      rw [BipartiteDepGraph.deleteRight_adj, Finset.mem_sdiff, BipartiteDepGraph.ofFun_adj]
      exact ⟨(mem_depInputs_iff _ _ _).mpr ((mem_depInputs_iff _ _ _).mp hj_mem.1), hj_mem.2⟩
    simp [combine, hjB]
  let τ₀ : {j : {j : Fin k // j ∉ S} // j ∉ B} → Bool := fun _ ↦ false
  let coordA (z : {j : {j : Fin k // j ∉ S} // j ∈ B} → Bool) : Bool := Xi τ₀ z iSub
  have hXi_i_eq (τ : {j : {j : Fin k // j ∉ S} // j ∉ B} → Bool)
      (z : {j : {j : Fin k // j ∉ S} // j ∈ B} → Bool) :
      Xi τ z iSub = coordA z := hXi_i_indep τ τ₀ z
  let μ4 : PMF (Bool × Bool × (Fin (kT - 1) → Bool) × (Fin (kT - 1) → Bool)) :=
    joint.map fun w ↦
      ((splitT (Xi w.1 w.2.1)).1, (splitT (Xi w.1 w.2.2)).1,
       (splitT (Xi w.1 w.2.1)).2, (splitT (Xi w.1 w.2.2)).2)
  have hcombine_law : ((pi pOut).bind fun τ ↦ (pi pIn).map fun z ↦ combine τ z) = pi pRest :=
    (pi_split_subtype pRest B).symm
  have hjoint_swap : joint.map (fun w ↦ (w.1, w.2.2, w.2.1)) = joint := by
    dsimp only [joint]
    rw [PMF.map_bind]
    refine congrArg (PMF.bind (pi pOut)) (funext fun τ ↦ ?_)
    ext ⟨τ', z₁, z₂⟩
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_apply, PMF.map_apply, tsum_fintype,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h : (τ', z₁, z₂) = (τ, a, b) <;> simp [h, mul_comm]
  have hμ4_swap : μ4.map (fun q ↦ (q.2.1, q.1, q.2.2.2, q.2.2.1)) = μ4 := by
    dsimp only [μ4]
    rw [PMF.map_comp]
    conv_rhs => rw [← hjoint_swap, PMF.map_comp]
    rfl
  have hjoint_marg1 : joint.map (fun w ↦ combine w.1 w.2.1) = pi pRest := by
    dsimp only [joint]
    rw [PMF.map_bind]
    have h1 (τ : {j : {j : Fin k // j ∉ S} // j ∉ B} → Bool) :
        ((pi pIn).bind fun z₁ ↦ (pi pIn).map fun z₂ ↦ (τ, z₁, z₂)).map
          (fun w ↦ combine w.1 w.2.1) = (pi pIn).map (combine τ) := by
      rw [PMF.map_bind]
      have h2 (z₁ : {j : {j : Fin k // j ∉ S} // j ∈ B} → Bool) :
          ((pi pIn).map fun z₂ ↦ (τ, z₁, z₂)).map (fun w ↦ combine w.1 w.2.1) =
            PMF.pure (combine τ z₁) := by
        rw [PMF.map_comp]
        exact PMF.map_const (pi pIn) (combine τ z₁)
      simp_rw [h2]; rfl
    simp_rw [h1]; exact hcombine_law
  have hjoint_marg2 : joint.map (fun w ↦ combine w.1 w.2.2) = pi pRest := by
    have hcomp : (fun w : ({j : {j : Fin k // j ∉ S} // j ∉ B} → Bool) ×
        ({j : {j : Fin k // j ∉ S} // j ∈ B} → Bool) ×
        ({j : {j : Fin k // j ∉ S} // j ∈ B} → Bool) ↦ combine w.1 w.2.2) =
        (fun w ↦ combine w.1 w.2.1) ∘ fun w ↦ (w.1, w.2.2, w.2.1) := rfl
    rw [hcomp, ← PMF.map_comp, hjoint_swap, hjoint_marg1]
  have hIndA : μ4.map (fun q ↦ (q.1, (q.2.1, q.2.2.2))) =
      (μ4.map Prod.fst).bind fun a ↦ (μ4.map fun q ↦ (q.2.1, q.2.2.2)).map (a, ·) := by
    have hLHS : μ4.map (fun q ↦ (q.1, (q.2.1, q.2.2.2))) =
        ((pi pIn).map coordA).bind fun a ↦
          (((pi pOut).bind fun τ ↦ (pi pIn).map fun z₂ ↦ splitT (Xi τ z₂)).map (a, ·)) := by
      dsimp only [μ4, joint]
      rw [PMF.map_comp, PMF.map_bind]
      have hstep (τ : {j : {j : Fin k // j ∉ S} // j ∉ B} → Bool) :
          ((pi pIn).bind fun z₁ ↦ (pi pIn).map fun z₂ ↦ (τ, z₁, z₂)).map
            ((fun q ↦ (q.1, (q.2.1, q.2.2.2))) ∘ fun w ↦
              ((splitT (Xi w.1 w.2.1)).1, (splitT (Xi w.1 w.2.2)).1,
               (splitT (Xi w.1 w.2.1)).2, (splitT (Xi w.1 w.2.2)).2)) =
          (pi pIn).bind fun z₁ ↦ (pi pIn).map fun z₂ ↦ (coordA z₁, splitT (Xi τ z₂)) := by
        rw [PMF.map_bind]
        congr 1; funext z₁; rw [PMF.map_comp]
        congr 1; funext z₂
        exact Prod.ext ((hsplitT_fst _).trans (hXi_i_eq τ z₁)) rfl
      simp_rw [hstep]
      ext ⟨a, bd⟩
      simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype]
      trans (∑ z₁, if a = coordA z₁ then pi pIn z₁ else 0 : ℝ≥0∞) *
          (∑ τ, pi pOut τ * ∑ z₂, if bd = splitT (Xi τ z₂) then pi pIn z₂ else 0)
      · simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro τ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z₂ _
        apply Finset.sum_congr rfl; intro z₁ _
        by_cases h1 : a = coordA z₁ <;> by_cases h2 : bd = splitT (Xi τ z₂) <;>
          simp [h1, h2, mul_left_comm]
      · symm
        rw [Finset.sum_eq_single a]
        · refine congrArg₂ (· * ·)
            (Finset.sum_congr rfl fun z₁ _ ↦ by by_cases h : a = coordA z₁ <;> simp [h]) ?_
          rw [Finset.sum_eq_single bd]
          · simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun τ _ ↦ congrArg _
              (Finset.sum_congr rfl fun z₂ _ ↦ by by_cases h : bd = splitT (Xi τ z₂) <;> simp [h])
          · intro bd' _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ hne
          exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm])
        · intro h; exact absurd (Finset.mem_univ _) h
    have hfst : μ4.map Prod.fst = (pi pIn).map coordA := by
      have := congrArg (PMF.map Prod.fst) hLHS
      rw [PMF.map_comp, PMF.map_bind] at this
      have hc (a : Bool) :
          (((pi pOut).bind fun τ ↦ (pi pIn).map fun z₂ ↦ splitT (Xi τ z₂)).map (a, ·)).map
            Prod.fst = PMF.pure a := by
        rw [PMF.map_comp]; exact PMF.map_const _ a
      simp only [hc, PMF.bind_pure] at this
      exact this
    have hsnd : (μ4.map fun q ↦ (q.2.1, q.2.2.2)) =
        ((pi pOut).bind fun τ ↦ (pi pIn).map fun z₂ ↦ splitT (Xi τ z₂)) := by
      have := congrArg (PMF.map Prod.snd) hLHS
      rw [PMF.map_comp, PMF.map_bind] at this
      have hc (a : Bool) :
          (((pi pOut).bind fun τ ↦ (pi pIn).map fun z₂ ↦ splitT (Xi τ z₂)).map (a, ·)).map
            Prod.snd = (pi pOut).bind fun τ ↦ (pi pIn).map fun z₂ ↦ splitT (Xi τ z₂) := by
        rw [PMF.map_comp]; exact PMF.map_id _
      simp only [hc, PMF.bind_const] at this
      exact this
    rw [hLHS, hfst, hsnd]
  have hIndB : μ4.map (fun q ↦ (q.2.1, (q.1, q.2.2.1))) =
      (μ4.map fun q ↦ q.2.1).bind fun b ↦ (μ4.map fun q ↦ (q.1, q.2.2.1)).map (b, ·) := by
    have h1 : (μ4.map fun q ↦ (q.2.1, (q.1, q.2.2.1))) =
        (μ4.map fun q ↦ (q.2.1, q.1, q.2.2.2, q.2.2.1)).map (fun q ↦ (q.1, (q.2.1, q.2.2.2))) := by
      (conv_rhs => rw [PMF.map_comp]); rfl
    have h2 : μ4.map Prod.fst = μ4.map fun q ↦ q.2.1 := by
      (conv_lhs => rw [← hμ4_swap, PMF.map_comp]); rfl
    have h3 : (μ4.map fun q ↦ (q.2.1, q.2.2.2)) = (μ4.map fun q ↦ (q.1, q.2.2.1)) := by
      (conv_lhs => rw [← hμ4_swap, PMF.map_comp]); rfl
    rw [h1, hμ4_swap, hIndA, h2, h3]
  have hmarg_AC : (μ4.map fun q ↦ (q.1, q.2.2.1)) =
      (μρ.map fun y (u : T) ↦ y (.inl u.1)).map splitT := by
    rw [show (μ4.map fun q ↦ (q.1, q.2.2.1)) = (joint.map fun w ↦ combine w.1 w.2.1).map
      (fun z ↦ splitT (fun u : T ↦ restrictFun f S ρ z (.inl u.1))) by
      rw [PMF.map_comp, PMF.map_comp]; rfl, hjoint_marg1, PMF.map_comp, PMF.map_comp]; rfl
  have hmarg_BD : (μ4.map fun q ↦ (q.2.1, q.2.2.2)) =
      (μρ.map fun y (u : T) ↦ y (.inl u.1)).map splitT := by
    rw [show (μ4.map fun q ↦ (q.2.1, q.2.2.2)) = (joint.map fun w ↦ combine w.1 w.2.2).map
      (fun z ↦ splitT (fun u : T ↦ restrictFun f S ρ z (.inl u.1))) by
      rw [PMF.map_comp, PMF.map_comp]; rfl, hjoint_marg2, PMF.map_comp, PMF.map_comp]; rfl
  have hClose_kT : dist ((μ4.map fun q ↦ (q.1, q.2.2.1)).map (headTailEquiv kT hkT_pos))
      (quarterProductDist (Fin kT)) ≤ ((2 : ℝ) ^ (5 * kT))⁻¹ := by
    rw [hmarg_AC, PMF.map_comp]
    have hcomp_eq : (headTailEquiv kT hkT_pos ∘ splitT) = fun x : T → Bool ↦ x ∘ eT.symm := by
      funext x; exact (headTailEquiv kT hkT_pos).apply_symm_apply _
    rw [hcomp_eq]
    have hQ_reidx : (quarterProductDist T).map (fun x : T → Bool ↦ x ∘ eT.symm) =
        quarterProductDist (Fin kT) := by
      rw [quarterProductDist_eq_pi, quarterProductDist_eq_pi]
      exact pi_map_comp_injective _ eT.symm.injective
    rw [← hQ_reidx]
    refine (dist_map_le _ _ _).trans (htype2.trans ?_)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hres := lem_nc0_resample hkT_pos μ4 hIndA hIndB (hmarg_AC.trans hmarg_BD.symm) hClose_kT
  have hevent_eq :
      (joint.toOuterMeasure {w | parityBool (Xi w.1 w.2.1) = parityBool (Xi w.1 w.2.2)}).toReal =
      (μ4.toOuterMeasure
        {q | (q.1 ^^ parityBool q.2.2.1) = (q.2.1 ^^ parityBool q.2.2.2)}).toReal := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 2; ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hsplitT_par]
  have hpow_le : ((2 : ℝ) ^ (3 * t))⁻¹ ≤ ((2 : ℝ) ^ (3 * kT))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith [hE_le, hevent_eq, hres, hpow_le]

/-! ### Lemma 5.6 (`lem:nc0_type-2`): Sharp Repaired Bound and Counterexample -/

/-- **Lemma 5.6 (`lem:nc0_type-2`, sharp repaired form)**: if at least `|I| / 2` indices in `I`
are Type-2 under `ρ`, then
`‖𝔼_{f_ρ(Π)}[h]‖ ≤ 2 exp (- min (|I| / 2^{3t+7}) (|I|² / (m d² 2^{3t+9})))`. -/
theorem lem_nc0_type2 {d n m k t : ℕ} (hd : 1 ≤ d) (hm : 0 < m) (ht : 1 ≤ t)
    (f : (Fin k → Bool) → (Fin n ⊕ Fin m) → Bool) (hf : IsLocal d f)
    (p : Fin k → PMF Bool) (S : Finset (Fin k)) (ρ : S → Bool)
    (I I₂ : Finset (Fin n)) (hI₂_sub : I₂ ⊆ I) (hI₂_card : (I.card : ℝ) / 2 ≤ (I₂.card : ℝ))
    (hcard : let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
      ∀ i ∈ I, ((G.deleteRight S).leftNbhd i).card ≤ t)
    (hnc : let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
      ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬(G.deleteRight S).NbhdConnected i₁ i₂)
    (htype2 :
      let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
      let μρ := (pi fun j : {j : Fin k // j ∉ S} ↦ p j.1).map (restrictFun f S ρ)
      ∀ i ∈ I₂,
        dist (μρ.map fun y (u : (G.deleteRight S).leftNbhd i) ↦ y (.inl u.1))
          (quarterProductDist ((G.deleteRight S).leftNbhd i)) ≤ ((2 : ℝ) ^ (5 * t))⁻¹) :
    let μρ := (pi fun j : {j : Fin k // j ∉ S} ↦ p j.1).map (restrictFun f S ρ)
    ‖expectComplex μρ (potentialH ∘ pairEquiv n m)‖ ≤
      2 * Real.exp (- min ((I.card : ℝ) / (2 : ℝ) ^ (3 * t + 7))
        ((I.card : ℝ) ^ 2 / ((m : ℝ) * (d : ℝ) ^ 2 * (2 : ℝ) ^ (3 * t + 9)))) := by
  classical
  intro μρ
  let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
  let G' := G.deleteRight S
  let T : Fin n → Finset (Fin n) := fun i ↦ G'.leftNbhd i
  let T' : Fin n → Finset (Fin m) := fun i ↦
    Finset.univ.filter fun j : Fin m ↦ (G'.adj i ∩ (depInputs f (.inr j) \ S)).Nonempty
  set C : ℕ := min (I.card / 4) (I.card ^ 2 / (16 * m * d ^ 2))
  -- Trivial regime `C = 0`: `min (...) ≤ 1 / 2`, so `2 exp (-min ...) ≥ 1 ≥ ‖𝔼[h]‖`.
  rcases Nat.eq_zero_or_pos C with hC0 | hC_pos
  · have hnorm_le1 : ‖expectComplex μρ (potentialH ∘ pairEquiv n m)‖ ≤ 1 :=
      (norm_expectComplex_le _ _).trans (by simp [norm_potentialH, expectReal_const])
    have hmin_le : min ((I.card : ℝ) / (2 : ℝ) ^ (3 * t + 7))
        ((I.card : ℝ) ^ 2 / ((m : ℝ) * (d : ℝ) ^ 2 * (2 : ℝ) ^ (3 * t + 9))) ≤ 1 / 2 := by
      rcases min_choice (I.card / 4) (I.card ^ 2 / (16 * m * d ^ 2)) with h1 | h2
      · have hI4 : (I.card : ℝ) ≤ 4 := by
          exact_mod_cast (show I.card ≤ 4 by have : I.card / 4 = 0 := h1.symm.trans hC0; omega)
        have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (3 * t + 7) :=
          (show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num).le.trans
            (pow_le_pow_right₀ (by norm_num) (by omega))
        exact (min_le_left _ _).trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
      · have hI2 : (I.card : ℝ) ^ 2 ≤ 16 * (m : ℝ) * (d : ℝ) ^ 2 := by
          exact_mod_cast
            ((Nat.div_eq_zero_iff.mp (h2.symm.trans hC0)).resolve_left (by positivity)).le
        have hpow : (32 : ℝ) ≤ (2 : ℝ) ^ (3 * t + 9) :=
          (show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num).le.trans
            (pow_le_pow_right₀ (by norm_num) (by omega))
        refine (min_le_right _ _).trans ((div_le_iff₀ (by positivity)).mpr ?_)
        have hmd : (0 : ℝ) ≤ (m : ℝ) * (d : ℝ) ^ 2 := by positivity
        nlinarith
    linarith [Real.add_one_le_exp (- min ((I.card : ℝ) / (2 : ℝ) ^ (3 * t + 7))
      ((I.card : ℝ) ^ 2 / ((m : ℝ) * (d : ℝ) ^ 2 * (2 : ℝ) ^ (3 * t + 9))))]
  -- Main regime `C ≥ 1`.
  obtain ⟨K, hK_sub, hK_card, hK_T'_disj⟩ :=
    exists_disjoint_yNbhd_subset hd hm f hf S I I₂ hI₂_sub hI₂_card hnc
  have hK_I : K ⊆ I := hK_sub.trans hI₂_sub
  have hK_T_disj : ∀ i₁ ∈ K, ∀ i₂ ∈ K, i₁ ≠ i₂ → Disjoint (T i₁) (T i₂) := fun i₁ h1 i₂ h2 hne ↦
    disjoint_leftNbhd_of_not_nbhdConnected G' hne (hnc i₁ (hK_I h1) i₂ (hK_I h2) hne)
  let pRest : {j : Fin k // j ∉ S} → PMF Bool := fun j ↦ p j.1
  let B : Fin n → Finset {j : Fin k // j ∉ S} := fun i ↦
    Finset.univ.filter fun j ↦ j.1 ∈ G'.adj i
  have hB_disj : ∀ i₁ ∈ K, ∀ i₂ ∈ K, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂) := by
    intro i₁ h1 i₂ h2 hne
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact hnc i₁ (hK_I h1) i₂ (hK_I h2) hne (BipartiteDepGraph.nbhdConnected_iff.mpr
      ⟨i₁, G'.mem_leftNbhd_self i₁, i₂, G'.mem_leftNbhd_self i₂,
        ⟨j.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj1).2, (Finset.mem_filter.mp hj2).2⟩⟩⟩)
  let Bunion : Finset {j : Fin k // j ∉ S} := K.biUnion B
  let pJ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → PMF Bool := fun j ↦ p j.1.1
  let pU : {j : {j : Fin k // j ∉ S} // j ∈ Bunion} → PMF Bool := fun j ↦ p j.1.1
  let glue (σ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool)
      (u : {j : {j : Fin k // j ∉ S} // j ∈ Bunion} → Bool) :
      {j : Fin k // j ∉ S} → Bool := fun j ↦ if h : j ∈ Bunion then u ⟨j, h⟩ else σ ⟨j, h⟩
  have hsplit_rest : pi pRest = (pi pJ).bind fun σ ↦ (pi pU).map fun u ↦ glue σ u :=
    pi_split_subtype pRest Bunion
  -- Partition output coordinates into `K`-blocks `(T i, T' i)` and remainder `(R, R')`.
  let R : Finset (Fin n) := Finset.univ \ K.biUnion T
  let R' : Finset (Fin m) := Finset.univ \ K.biUnion T'
  have hpot_factor (s : (Fin n ⊕ Fin m) → Bool) :
      potentialH (pairEquiv n m s) =
        (∏ i : K, Complex.I ^ (hammingWeight (fun u : T i.1 ↦ s (.inl u.1)) +
            2 * hammingWeight (fun v : T' i.1 ↦ s (.inr v.1)))) *
        (Complex.I ^ (hammingWeight (fun u : R ↦ s (.inl u.1)) +
            2 * hammingWeight (fun v : R' ↦ s (.inr v.1)))) := by
    have hsplit_wt_n : hammingWeight (fun u : Fin n ↦ s (.inl u)) =
        (∑ i : K, hammingWeight (fun u : T i.1 ↦ s (.inl u.1))) +
          hammingWeight (fun u : R ↦ s (.inl u.1)) := by
      simp only [hammingWeight_eq_sum]
      have h1 : (∑ u : Fin n, if s (.inl u) then (1 : ℕ) else 0) =
          (∑ u ∈ K.biUnion T, if s (.inl u) then 1 else 0) +
          (∑ u ∈ R, if s (.inl u) then 1 else 0) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [h1, Finset.sum_biUnion (fun i₁ h1 i₂ h2 hne ↦ hK_T_disj i₁ h1 i₂ h2 hne)]
      congr 1
      · rw [← Finset.sum_coe_sort K]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_coe_sort (T i.1) _).symm
      · exact (Finset.sum_coe_sort R _).symm
    have hsplit_wt_m : hammingWeight (fun v : Fin m ↦ s (.inr v)) =
        (∑ i : K, hammingWeight (fun v : T' i.1 ↦ s (.inr v.1))) +
          hammingWeight (fun v : R' ↦ s (.inr v.1)) := by
      simp only [hammingWeight_eq_sum]
      have h1 : (∑ v : Fin m, if s (.inr v) then (1 : ℕ) else 0) =
          (∑ v ∈ K.biUnion T', if s (.inr v) then 1 else 0) +
          (∑ v ∈ R', if s (.inr v) then 1 else 0) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [h1, Finset.sum_biUnion (fun i₁ h1 i₂ h2 hne ↦ hK_T'_disj i₁ h1 i₂ h2 hne)]
      congr 1
      · rw [← Finset.sum_coe_sort K]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_coe_sort (T' i.1) _).symm
      · exact (Finset.sum_coe_sort R' _).symm
    rw [potentialH_eq, pairEquiv_apply_fst, pairEquiv_apply_snd, ← Complex.I_sq, ← pow_mul,
      ← pow_add, hsplit_wt_n, hsplit_wt_m, mul_add, Finset.mul_sum, add_add_add_comm,
      ← Finset.sum_add_distrib, pow_add, ← Finset.prod_pow_eq_pow_sum]
  -- Helper: `depInputs (restrictFun f S ρ)` membership in `G'.adj` / `depInputs f \ S`.
  have hdep_inl (u : Fin n) (j : {j : Fin k // j ∉ S})
      (hj : j ∈ depInputs (restrictFun f S ρ) (.inl u)) : j.1 ∈ G'.adj u := by
    have hsub := depInputs_restrictFun_subset f S ρ (.inl u)
    have hmem := hsub (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    rw [Finset.mem_sdiff] at hmem
    rw [BipartiteDepGraph.deleteRight_adj, Finset.mem_sdiff, BipartiteDepGraph.ofFun_adj]
    exact ⟨(mem_depInputs_iff _ _ _).mpr ((mem_depInputs_iff _ _ _).mp hmem.1), hmem.2⟩
  have hdep_inr (v : Fin m) (j : {j : Fin k // j ∉ S})
      (hj : j ∈ depInputs (restrictFun f S ρ) (.inr v)) : j.1 ∈ depInputs f (.inr v) \ S :=
    depInputs_restrictFun_subset f S ρ (.inr v) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  -- `R` and `R'` depend only on `σ` (not on `u`).
  have hR_const (σ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool)
      (u₁ u₂ : {j : {j : Fin k // j ∉ S} // j ∈ Bunion} → Bool) :
      (fun u : R ↦ restrictFun f S ρ (glue σ u₁) (.inl u.1)) =
      (fun u : R ↦ restrictFun f S ρ (glue σ u₂) (.inl u.1)) := by
    funext u
    refine dependsOnCoord_iff.mp (dependsOnCoord_depInputs (restrictFun f S ρ) (.inl u.1))
      _ _ fun j hj ↦ ?_
    have hj_notB : j ∉ Bunion := by
      intro hmem
      obtain ⟨i, hiK, hjBi⟩ := Finset.mem_biUnion.mp hmem
      have huTi : u.1 ∈ T i := G'.mem_leftNbhd_iff.mpr
        (Or.inr ⟨j.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hjBi).2, hdep_inl u.1 j hj⟩⟩)
      exact (Finset.mem_sdiff.mp u.2).2 (Finset.mem_biUnion.mpr ⟨i, hiK, huTi⟩)
    simp [glue, hj_notB]
  have hR'_const (σ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool)
      (u₁ u₂ : {j : {j : Fin k // j ∉ S} // j ∈ Bunion} → Bool) :
      (fun v : R' ↦ restrictFun f S ρ (glue σ u₁) (.inr v.1)) =
      (fun v : R' ↦ restrictFun f S ρ (glue σ u₂) (.inr v.1)) := by
    funext v
    refine dependsOnCoord_iff.mp (dependsOnCoord_depInputs (restrictFun f S ρ) (.inr v.1))
      _ _ fun j hj ↦ ?_
    have hj_notB : j ∉ Bunion := by
      intro hmem
      obtain ⟨i, hiK, hjBi⟩ := Finset.mem_biUnion.mp hmem
      have hvT'i : v.1 ∈ T' i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨j.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hjBi).2, hdep_inr v.1 j hj⟩⟩⟩
      exact (Finset.mem_sdiff.mp v.2).2 (Finset.mem_biUnion.mpr ⟨i, hiK, hvT'i⟩)
    simp [glue, hj_notB]
  -- For fixed `σ`, block `i : K` depends only on `BU i := {j : Bunion | j.1 ∈ B i.1}`.
  let BU : K → Finset {j : {j : Fin k // j ∉ S} // j ∈ Bunion} := fun i ↦
    Finset.univ.filter fun j ↦ j.1 ∈ B i.1
  have hBU_disj : ∀ i₁ i₂ : K, i₁ ≠ i₂ → Disjoint (BU i₁) (BU i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact Finset.disjoint_left.mp (hB_disj i₁.1 i₁.2 i₂.1 i₂.2 (fun h ↦ hne (Subtype.ext h)))
      (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
  let blockVal (σ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool) (i : K)
      (u : {j : {j : Fin k // j ∉ S} // j ∈ Bunion} → Bool) : ℕ :=
    hammingWeight (fun x : T i.1 ↦ restrictFun f S ρ (glue σ u) (.inl x.1)) +
      2 * hammingWeight (fun v : T' i.1 ↦ restrictFun f S ρ (glue σ u) (.inr v.1))
  have hblock_dep (σ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool) (i : K)
      (u₁ u₂ : {j : {j : Fin k // j ∉ S} // j ∈ Bunion} → Bool)
      (hagree : ∀ j ∈ BU i, u₁ j = u₂ j) :
      blockVal σ i u₁ = blockVal σ i u₂ := by
    have hX : (fun x : T i.1 ↦ restrictFun f S ρ (glue σ u₁) (.inl x.1)) =
        (fun x : T i.1 ↦ restrictFun f S ρ (glue σ u₂) (.inl x.1)) := by
      funext x
      refine dependsOnCoord_iff.mp (dependsOnCoord_depInputs (restrictFun f S ρ) (.inl x.1))
        _ _ fun j hj ↦ ?_
      by_cases hjU : j ∈ Bunion
      · simp only [glue, hjU, ↓reduceDIte]
        refine hagree ⟨j, hjU⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        obtain ⟨i', hi'K, hjBi'⟩ := Finset.mem_biUnion.mp hjU
        have hi'_eq : i' = i.1 := by
          by_contra hne
          exact hnc i.1 (hK_I i.2) i' (hK_I hi'K) (Ne.symm hne)
            (BipartiteDepGraph.nbhdConnected_iff.mpr
              ⟨x.1, x.2, i', G'.mem_leftNbhd_self i',
                ⟨j.1, Finset.mem_inter.mpr ⟨hdep_inl x.1 j hj, (Finset.mem_filter.mp hjBi').2⟩⟩⟩)
        rwa [← hi'_eq]
      · simp [glue, hjU]
    have hX' : (fun v : T' i.1 ↦ restrictFun f S ρ (glue σ u₁) (.inr v.1)) =
        (fun v : T' i.1 ↦ restrictFun f S ρ (glue σ u₂) (.inr v.1)) := by
      funext v
      refine dependsOnCoord_iff.mp (dependsOnCoord_depInputs (restrictFun f S ρ) (.inr v.1))
        _ _ fun j hj ↦ ?_
      by_cases hjU : j ∈ Bunion
      · simp only [glue, hjU, ↓reduceDIte]
        refine hagree ⟨j, hjU⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        obtain ⟨i', hi'K, hjBi'⟩ := Finset.mem_biUnion.mp hjU
        have hi'_eq : i' = i.1 := by
          by_contra hne
          have hv' : v.1 ∈ T' i' := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨j.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hjBi').2, hdep_inr v.1 j hj⟩⟩⟩
          exact Finset.disjoint_left.mp (hK_T'_disj i.1 i.2 i' hi'K (Ne.symm hne)) v.2 hv'
        rwa [← hi'_eq]
      · simp [glue, hjU]
    simp only [blockVal, hX, hX']
  -- Define `p_{σ, i}` and `q_{σ, i}`.
  let pSig (σ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool) (i : K) : ℝ :=
    max (max (((pi pU).toOuterMeasure {u | blockVal σ i u % 4 = 0}).toReal)
             (((pi pU).toOuterMeasure {u | blockVal σ i u % 4 = 1}).toReal))
        (max (((pi pU).toOuterMeasure {u | blockVal σ i u % 4 = 2}).toReal)
             (((pi pU).toOuterMeasure {u | blockVal σ i u % 4 = 3}).toReal))
  let qSig (σ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool) (i : K) : ℝ :=
    max (((pi pU).toOuterMeasure {u |
            parityBool (fun x : T i.1 ↦ restrictFun f S ρ (glue σ u) (.inl x.1)) = false}).toReal)
        (((pi pU).toOuterMeasure {u |
            parityBool (fun x : T i.1 ↦ restrictFun f S ρ (glue σ u) (.inl x.1)) = true}).toReal)
  -- `p_{σ, i} ≤ q_{σ, i}` (Eq. `eq:p_bound_via_q_bound`).
  have hp_le_q (σ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool) (i : K) :
      pSig σ i ≤ qSig σ i := by
    have hmod (r : Fin 4) :
        ((pi pU).toOuterMeasure {u | blockVal σ i u % 4 = r.1}).toReal ≤ qSig σ i := by
      have hsub : {u | blockVal σ i u % 4 = r.1} ⊆
          {u | parityBool (fun x : T i.1 ↦ restrictFun f S ρ (glue σ u) (.inl x.1)) =
            decide (r.1 % 2 = 1)} := by
        intro u hu
        simp only [Set.mem_ofPred_eq, blockVal] at hu ⊢
        cases hpar : decide (r.1 % 2 = 1)
        · rw [parityBool_eq_false_iff]
          have hr : ¬r.1 % 2 = 1 := decide_eq_false_iff_not.mp hpar
          omega
        · rw [parityBool_eq_true_iff]
          have hr : r.1 % 2 = 1 := decide_eq_true_iff.mp hpar
          omega
      have hle := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono (μ := (pi pU).toOuterMeasure) hsub)
      cases hb : decide (r.1 % 2 = 1)
      · rw [hb] at hle; exact hle.trans (le_max_left _ _)
      · rw [hb] at hle; exact hle.trans (le_max_right _ _)
    exact max_le (max_le (hmod 0) (hmod 1)) (max_le (hmod 2) (hmod 3))
  -- Conditional expectation bound for each `σ` (Eq. `eq:E_of_h_UB`).
  have hcond_bound (σ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool) :
      ‖expectComplex (pi pU) (fun u ↦ potentialH (pairEquiv n m (restrictFun f S ρ (glue σ u))))‖ ≤
        Real.exp (-(1 / 4 : ℝ) * ∑ i : K, (1 - qSig σ i)) := by
    let u₀ : {j : {j : Fin k // j ∉ S} // j ∈ Bunion} → Bool := fun _ ↦ false
    let cR : ℂ := Complex.I ^
      (hammingWeight (fun x : R ↦ restrictFun f S ρ (glue σ u₀) (.inl x.1)) +
        2 * hammingWeight (fun v : R' ↦ restrictFun f S ρ (glue σ u₀) (.inr v.1)))
    have hcR_norm : ‖cR‖ = 1 := by simp [cR]
    have hfac_u (u : {j : {j : Fin k // j ∉ S} // j ∈ Bunion} → Bool) :
        potentialH (pairEquiv n m (restrictFun f S ρ (glue σ u))) =
          (∏ i : K, Complex.I ^ blockVal σ i u) * cR := by
      rw [hpot_factor]
      congr 2; rw [hR_const σ u u₀, hR'_const σ u u₀]
    have hpull :
        expectComplex (pi pU) (fun u ↦ potentialH (pairEquiv n m (restrictFun f S ρ (glue σ u)))) =
        expectComplex (pi pU) (fun u ↦ ∏ i : K, Complex.I ^ blockVal σ i u) * cR := by
      simp_rw [hfac_u]
      rw [expectComplex_eq, expectComplex_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hpull, norm_mul, hcR_norm, mul_one]
    have hprod_indep :
        expectComplex (pi pU) (fun u ↦ ∏ i : K, Complex.I ^ blockVal σ i u) =
        ∏ i : K, expectComplex (pi pU) (fun u ↦ Complex.I ^ blockVal σ i u) := by
      have hImod (x : ℕ) : Complex.I ^ x = Complex.I ^ (x % 4) := by
        have hdiv : x = 4 * (x / 4) + x % 4 := (Nat.div_add_mod x 4).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, show Complex.I ^ 4 = 1 by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; norm_num, one_pow, one_mul]
      have h1 : expectComplex (pi pU) (fun u ↦ ∏ i : K, Complex.I ^ blockVal σ i u) =
          expectComplex ((pi pU).map fun u (i : K) ↦ (⟨blockVal σ i u % 4,
            Nat.mod_lt _ (by decide)⟩ : Fin 4)) (fun w ↦ ∏ i : K, Complex.I ^ (w i).1) := by
        rw [expectComplex_map, expectComplex_eq, expectComplex_eq]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1; refine Finset.prod_congr rfl fun i _ ↦ hImod _
      have hmap_fin4 := pi_map_disjoint_blocks pU BU hBU_disj
        (fun i u ↦ (⟨blockVal σ i u % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4))
        (fun i u₁ u₂ h ↦ Fin.ext (by dsimp; rw [hblock_dep σ i u₁ u₂ h]))
      rw [h1, hmap_fin4, expectComplex_pi_prod
        (p := fun i : K ↦ (pi pU).map fun u ↦
          (⟨blockVal σ i u % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4))
        (f := fun _ w ↦ Complex.I ^ w.1)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [expectComplex_map, expectComplex_eq, expectComplex_eq]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1; exact (hImod _).symm
    rw [hprod_indep, norm_prod]
    have heach (i : K) :
        ‖expectComplex (pi pU) (fun u ↦ Complex.I ^ blockVal σ i u)‖ ≤
          Real.exp (-(1 / 4 : ℝ) * (1 - pSig σ i)) := by
      have hdec := clm_nc0_single_decay (pi pU) (blockVal σ i) (η := 1 - pSig σ i) (fun r ↦ by
        have hr : ((pi pU).toOuterMeasure {u | blockVal σ i u % 4 = r.1}).toReal ≤ pSig σ i := by
          fin_cases r
          · exact le_max_of_le_left (le_max_left _ _)
          · exact le_max_of_le_left (le_max_right _ _)
          · exact le_max_of_le_right (le_max_left _ _)
          · exact le_max_of_le_right (le_max_right _ _)
        linarith)
      have hexp := Real.add_one_le_exp (-(1 / 4 : ℝ) * (1 - pSig σ i))
      linarith
    calc ∏ i : K, ‖expectComplex (pi pU) (fun u ↦ Complex.I ^ blockVal σ i u)‖
        ≤ ∏ i : K, Real.exp (-(1 / 4 : ℝ) * (1 - pSig σ i)) := by
          gcongr with i _; exact heach i
      _ = Real.exp (-(1 / 4 : ℝ) * ∑ i : K, (1 - pSig σ i)) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (-(1 / 4 : ℝ) * ∑ i : K, (1 - qSig σ i)) := by
          refine Real.exp_le_exp.mpr ?_
          have hsum : ∑ i : K, (1 - qSig σ i) ≤ ∑ i : K, (1 - pSig σ i) :=
            Finset.sum_le_sum fun i _ ↦ by linarith [hp_le_q σ i]
          linarith
  -- Independence of `qSig · i` across `i : K` over `σ ~ pi pJ`.
  let Jblk : K → Finset {j : {j : Fin k // j ∉ S} // j ∉ Bunion} := fun i ↦
    Finset.univ.filter fun j ↦ ∃ u ∈ T i.1, j.1.1 ∈ G'.adj u
  have hJblk_disj : ∀ i₁ i₂ : K, i₁ ≠ i₂ → Disjoint (Jblk i₁) (Jblk i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    obtain ⟨u₁, hu₁, he₁⟩ := (Finset.mem_filter.mp hj1).2
    obtain ⟨u₂, hu₂, he₂⟩ := (Finset.mem_filter.mp hj2).2
    exact hnc i₁.1 (hK_I i₁.2) i₂.1 (hK_I i₂.2) (fun h ↦ hne (Subtype.ext h))
      (BipartiteDepGraph.nbhdConnected_iff.mpr
        ⟨u₁, hu₁, u₂, hu₂, ⟨j.1.1, Finset.mem_inter.mpr ⟨he₁, he₂⟩⟩⟩)
  have hqSig_dep (i : K) (σ₁ σ₂ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool)
      (hagree : ∀ j ∈ Jblk i, σ₁ j = σ₂ j) :
      qSig σ₁ i = qSig σ₂ i := by
    have hX (u : {j : {j : Fin k // j ∉ S} // j ∈ Bunion} → Bool) :
        (fun x : T i.1 ↦ restrictFun f S ρ (glue σ₁ u) (.inl x.1)) =
        (fun x : T i.1 ↦ restrictFun f S ρ (glue σ₂ u) (.inl x.1)) := by
      funext x
      refine dependsOnCoord_iff.mp (dependsOnCoord_depInputs (restrictFun f S ρ) (.inl x.1))
        _ _ fun j hj ↦ ?_
      by_cases hjU : j ∈ Bunion
      · simp [glue, hjU]
      · simp only [glue, hjU, ↓reduceDIte]
        exact hagree ⟨j, hjU⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, x.2, hdep_inl x.1 j hj⟩)
    simp only [qSig, hX]
  -- Mean lower bound `𝔼_σ[1 - qSig σ i] ≥ 2^{-(3t+1)}` via `clm_nc0_type2_q_sq` + Cauchy-Schwarz.
  have hmean_ge (i : K) :
      ((2 : ℝ) ^ (3 * t + 1))⁻¹ ≤ expectReal (pi pJ) (fun σ ↦ 1 - qSig σ i) := by
    let pOut_i : {j : {j : Fin k // j ∉ S} // j ∉ B i.1} → PMF Bool := fun j ↦ p j.1.1
    let pIn_i : {j : {j : Fin k // j ∉ S} // j ∈ B i.1} → PMF Bool := fun j ↦ p j.1.1
    let comb_i (τ : {j : {j : Fin k // j ∉ S} // j ∉ B i.1} → Bool)
        (z : {j : {j : Fin k // j ∉ S} // j ∈ B i.1} → Bool) : {j : Fin k // j ∉ S} → Bool :=
      fun j ↦ if h : j ∈ B i.1 then z ⟨j, h⟩ else τ ⟨j, h⟩
    let Xi_i (τ : {j : {j : Fin k // j ∉ S} // j ∉ B i.1} → Bool)
        (z : {j : {j : Fin k // j ∉ S} // j ∈ B i.1} → Bool) : T i.1 → Bool :=
      fun x ↦ restrictFun f S ρ (comb_i τ z) (.inl x.1)
    let q_i (τ : {j : {j : Fin k // j ∉ S} // j ∉ B i.1} → Bool) : ℝ :=
      max (((pi pIn_i).toOuterMeasure {z | parityBool (Xi_i τ z) = false}).toReal)
          (((pi pIn_i).toOuterMeasure {z | parityBool (Xi_i τ z) = true}).toReal)
    have hq2_le : expectReal (pi pOut_i) (fun τ ↦ (q_i τ) ^ 2) ≤ 1 - ((2 : ℝ) ^ (3 * t))⁻¹ :=
      clm_nc0_type2_q_sq f p S ρ i.1 (hcard i.1 (hK_I i.2)) (htype2 i.1 (hK_sub i.2))
    -- Show `q_i τ = qSig (restrict τ to J) i` because `Xi_i` doesn't depend on `Bunion \ B i.1`.
    have hsub_Bi : B i.1 ⊆ Bunion := Finset.subset_biUnion_of_mem B i.2
    let restrJ (τ : {j : {j : Fin k // j ∉ S} // j ∉ B i.1} → Bool) :
        {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool :=
      fun j ↦ τ ⟨j.1, fun h ↦ j.2 (hsub_Bi h)⟩
    have hrestrJ_law : (pi pOut_i).map restrJ = pi pJ :=
      pi_map_comp_injective pOut_i (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    have hq_eq (τ : {j : {j : Fin k // j ∉ S} // j ∉ B i.1} → Bool) :
        q_i τ = qSig (restrJ τ) i := by
      let restrBi (u : {j : {j : Fin k // j ∉ S} // j ∈ Bunion} → Bool) :
          {j : {j : Fin k // j ∉ S} // j ∈ B i.1} → Bool :=
        fun j ↦ u ⟨j.1, hsub_Bi j.2⟩
      have hrestrBi_law : (pi pU).map restrBi = pi pIn_i :=
        pi_map_comp_injective pU (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      have hXi_eq (u : {j : {j : Fin k // j ∉ S} // j ∈ Bunion} → Bool) :
          (fun x : T i.1 ↦ restrictFun f S ρ (glue (restrJ τ) u) (.inl x.1)) =
            Xi_i τ (restrBi u) := by
        funext x
        refine dependsOnCoord_iff.mp (dependsOnCoord_depInputs (restrictFun f S ρ) (.inl x.1))
          _ _ fun j hj ↦ ?_
        by_cases hjBi : j ∈ B i.1
        · have hjU : j ∈ Bunion := hsub_Bi hjBi
          simp [glue, comb_i, restrBi, hjBi, hjU]
        · by_cases hjU : j ∈ Bunion
          · exfalso
            obtain ⟨i', hi'K, hjBi'⟩ := Finset.mem_biUnion.mp hjU
            have hne : i' ≠ i.1 := fun h ↦ hjBi (h ▸ hjBi')
            exact hnc i.1 (hK_I i.2) i' (hK_I hi'K) (Ne.symm hne)
              (BipartiteDepGraph.nbhdConnected_iff.mpr
                ⟨x.1, x.2, i', G'.mem_leftNbhd_self i',
                  ⟨j.1, Finset.mem_inter.mpr ⟨hdep_inl x.1 j hj, (Finset.mem_filter.mp hjBi').2⟩⟩⟩)
          · simp [glue, comb_i, restrJ, hjBi, hjU]
      have hprob_eq (b : Bool) :
          ((pi pIn_i).toOuterMeasure {z | parityBool (Xi_i τ z) = b}).toReal =
          ((pi pU).toOuterMeasure {u | parityBool
            (fun x : T i.1 ↦ restrictFun f S ρ (glue (restrJ τ) u) (.inl x.1)) = b}).toReal := by
        rw [← hrestrBi_law, PMF.toOuterMeasure_map_apply]
        congr 2; ext u; simp [hXi_eq u]
      simp only [q_i, qSig, hprob_eq]
    have hEq2 : expectReal (pi pJ) (fun σ ↦ (qSig σ i) ^ 2) ≤ 1 - ((2 : ℝ) ^ (3 * t))⁻¹ := by
      rw [← hrestrJ_law, expectReal_map]
      have hfun : ((fun σ ↦ (qSig σ i) ^ 2) ∘ restrJ) = fun τ ↦ (q_i τ) ^ 2 :=
        funext fun τ ↦ by simp only [Function.comp_apply, hq_eq τ]
      rwa [hfun]
    -- Jensen / variance: `(𝔼[q])² ≤ 𝔼[q²] ≤ 1 - 2^{-3t} ≤ (1 - 2^{-(3t+1)})²`.
    have hjensen : (expectReal (pi pJ) (fun σ ↦ qSig σ i)) ^ 2 ≤
        expectReal (pi pJ) (fun σ ↦ (qSig σ i) ^ 2) := by
      set μq := expectReal (pi pJ) (fun σ ↦ qSig σ i)
      have hvar : 0 ≤ expectReal (pi pJ) (fun σ ↦ (qSig σ i - μq) ^ 2) := by
        rw [expectReal_eq]
        exact Finset.sum_nonneg fun σ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      have hexp : expectReal (pi pJ) (fun σ ↦ (qSig σ i - μq) ^ 2) =
          expectReal (pi pJ) (fun σ ↦ (qSig σ i) ^ 2) - μq ^ 2 := by
        simp only [expectReal_eq, sub_sq, mul_sub, mul_add, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.sum_mul]
        have hmid : (∑ σ, (pi pJ σ).toReal * (2 * qSig σ i * μq)) = 2 * μq * μq := by
          have : (∑ σ, (pi pJ σ).toReal * (2 * qSig σ i * μq)) =
              2 * μq * ∑ σ, (pi pJ σ).toReal * qSig σ i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ by ring
          rw [this, ← expectReal_eq]
        rw [hmid, sum_toReal]; ring
      linarith
    have hq_nn : 0 ≤ expectReal (pi pJ) (fun σ ↦ qSig σ i) := by
      rw [expectReal_eq]
      exact Finset.sum_nonneg fun σ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (le_max_of_le_left ENNReal.toReal_nonneg)
    have hrhs_nn : 0 ≤ 1 - ((2 : ℝ) ^ (3 * t + 1))⁻¹ := by
      have : ((2 : ℝ) ^ (3 * t + 1))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
    have hsq_rhs : 1 - ((2 : ℝ) ^ (3 * t))⁻¹ ≤ (1 - ((2 : ℝ) ^ (3 * t + 1))⁻¹) ^ 2 := by
      have h2 : ((2 : ℝ) ^ (3 * t))⁻¹ = 2 * ((2 : ℝ) ^ (3 * t + 1))⁻¹ := by
        rw [pow_succ]; field_simp
      nlinarith [sq_nonneg (((2 : ℝ) ^ (3 * t + 1))⁻¹)]
    have hEq_le : expectReal (pi pJ) (fun σ ↦ qSig σ i) ≤ 1 - ((2 : ℝ) ^ (3 * t + 1))⁻¹ := by
      nlinarith
    rw [expectReal_sub, expectReal_const]
    linarith
  -- Apply `chernoff_lower_tail` to the independent `[0, 1]`-valued variables `1 - qSig σ i`.
  let X (σ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool) (i : K) : ℝ := 1 - qSig σ i
  have hX_range (σ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool) (i : K) :
      X σ i ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ qSig σ i := le_max_of_le_left ENNReal.toReal_nonneg
    have h1 : qSig σ i ≤ 1 := max_le
      (by simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _))
      (by simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _))
    exact ⟨by dsimp [X]; linarith, by dsimp [X]; linarith⟩
  -- Pull `X σ` through `pi_map_disjoint_blocks` on the finite range of `σ ↦ σ|_{Jblk i}`.
  have hbad_tail :
      ((pi pJ).toOuterMeasure {σ | ∑ i : K, X σ i ≤ (C : ℝ) / (2 : ℝ) ^ (3 * t + 2)}).toReal ≤
        Real.exp (-(C : ℝ) / (2 : ℝ) ^ (3 * t + 4)) := by
    let pBlk : ∀ i : K, PMF (Jblk i → Bool) :=
      fun i ↦ pi fun j : Jblk i ↦ pJ j.1
    let extJ (i : K) (w : Jblk i → Bool) :
        {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool :=
      fun j ↦ if h : j ∈ Jblk i then w ⟨j, h⟩ else false
    let Xblk (i : K) (w : Jblk i → Bool) : ℝ := X (extJ i w) i
    have hX_eq (σ : {j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool) (i : K) :
        X σ i = Xblk i (fun j : Jblk i ↦ σ j.1) := by
      dsimp only [X, Xblk]
      congr 1
      refine hqSig_dep i σ (extJ i fun j : Jblk i ↦ σ j.1) fun j hj ↦ ?_
      simp [extJ, hj]
    have hlaw_blk : (pi pJ).map (fun σ (i : K) (j : Jblk i) ↦ σ j.1) = pi pBlk :=
      pi_map_disjoint_coords pJ Jblk hJblk_disj
    have hmean_blk (i : K) :
        expectReal (pBlk i) (Xblk i) = expectReal (pi pJ) (fun σ ↦ X σ i) := by
      have hm : (pi pJ).map (fun σ (j : Jblk i) ↦ σ j.1) = pBlk i :=
        pi_map_comp_injective pJ Subtype.val_injective
      rw [← hm, expectReal_map, expectReal_eq, expectReal_eq]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Function.comp_apply, ← hX_eq]
    have hchern := chernoff_lower_tail pBlk Xblk (fun i w ↦ hX_range (extJ i w) i)
      (δ := (1 / 2 : ℝ)) (by norm_num)
    set μsum : ℝ := ∑ i : K, expectReal (pBlk i) (Xblk i)
    have hμ_ge : (C : ℝ) / (2 : ℝ) ^ (3 * t + 1) ≤ μsum := by
      calc (C : ℝ) / (2 : ℝ) ^ (3 * t + 1)
          = ∑ _i : K, ((2 : ℝ) ^ (3 * t + 1))⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hK_card, nsmul_eq_mul,
              div_eq_mul_inv]
        _ ≤ ∑ i : K, expectReal (pi pJ) (fun σ ↦ X σ i) := Finset.sum_le_sum fun i _ ↦ hmean_ge i
        _ = μsum := Finset.sum_congr rfl fun i _ ↦ (hmean_blk i).symm
    have hsub : {σ | ∑ i : K, X σ i ≤ (C : ℝ) / (2 : ℝ) ^ (3 * t + 2)} ⊆
        (fun σ (i : K) (j : Jblk i) ↦ σ j.1) ⁻¹'
          {ω | ∑ i : K, Xblk i (ω i) ≤ (1 - 1 / 2) * μsum} := by
      intro σ hσ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hσ ⊢
      have heq : (∑ i : K, Xblk i fun j : Jblk i ↦ σ j.1) = ∑ i : K, X σ i :=
        Finset.sum_congr rfl fun i _ ↦ (hX_eq σ i).symm
      rw [heq]
      have hhalf : (C : ℝ) / (2 : ℝ) ^ (3 * t + 2) =
          (1 - 1 / 2) * ((C : ℝ) / (2 : ℝ) ^ (3 * t + 1)) := by
        rw [pow_succ]; ring
      linarith
    calc ((pi pJ).toOuterMeasure {σ | ∑ i : K, X σ i ≤ (C : ℝ) / (2 : ℝ) ^ (3 * t + 2)}).toReal
        ≤ ((pi pJ).toOuterMeasure ((fun σ (i : K) (j : Jblk i) ↦ σ j.1) ⁻¹'
            {ω | ∑ i : K, Xblk i (ω i) ≤ (1 - 1 / 2) * μsum})).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
      _ = ((pi pBlk).toOuterMeasure {ω | ∑ i : K, Xblk i (ω i) ≤ (1 - 1 / 2) * μsum}).toReal := by
          rw [← hlaw_blk, PMF.toOuterMeasure_map_apply]
      _ ≤ Real.exp (-((1 / 2 : ℝ) ^ 2 * μsum / 2)) := hchern
      _ ≤ Real.exp (-(C : ℝ) / (2 : ℝ) ^ (3 * t + 4)) := by
          refine Real.exp_le_exp.mpr ?_
          have hrew : (C : ℝ) / (2 : ℝ) ^ (3 * t + 4) =
              (1 / 2 : ℝ) ^ 2 * ((C : ℝ) / (2 : ℝ) ^ (3 * t + 1)) / 2 := by
            rw [show 3 * t + 4 = (3 * t + 1) + 3 by omega, pow_add]; norm_num; ring
          rw [neg_div, hrew]; linarith
  -- Combine good and bad `σ` via triangle inequality.
  have hmain_C : ‖expectComplex μρ (potentialH ∘ pairEquiv n m)‖ ≤
      2 * Real.exp (-(C : ℝ) / (2 : ℝ) ^ (3 * t + 4)) := by
    have hrew : expectComplex μρ (potentialH ∘ pairEquiv n m) =
        expectComplex (pi pJ) (fun σ ↦ expectComplex (pi pU)
          (fun u ↦ potentialH (pairEquiv n m (restrictFun f S ρ (glue σ u))))) := by
      dsimp only [μρ]
      rw [hsplit_rest, PMF.map_bind, expectComplex_bind, expectComplex_eq, expectComplex_eq]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1; rw [PMF.map_comp, expectComplex_map]; rfl
    rw [hrew]
    set Bad : Set ({j : {j : Fin k // j ∉ S} // j ∉ Bunion} → Bool) :=
      {σ | ∑ i : K, X σ i ≤ (C : ℝ) / (2 : ℝ) ^ (3 * t + 2)}
    calc ‖expectComplex (pi pJ) (fun σ ↦ expectComplex (pi pU)
            (fun u ↦ potentialH (pairEquiv n m (restrictFun f S ρ (glue σ u)))))‖
        ≤ expectReal (pi pJ) (fun σ ↦ ‖expectComplex (pi pU)
            (fun u ↦ potentialH (pairEquiv n m (restrictFun f S ρ (glue σ u))))‖) :=
          norm_expectComplex_le _ _
      _ ≤ expectReal (pi pJ) (fun σ ↦
            if σ ∈ Bad then 1 else Real.exp (-(C : ℝ) / (2 : ℝ) ^ (3 * t + 4))) := by
          refine expectReal_mono (pi pJ) fun σ ↦ ?_
          by_cases hσ : σ ∈ Bad
          · rw [ite_eq_left hσ]
            calc ‖expectComplex (pi pU)
                    (fun u ↦ potentialH (pairEquiv n m (restrictFun f S ρ (glue σ u))))‖
                ≤ expectReal (pi pU)
                    (fun u ↦ ‖potentialH (pairEquiv n m (restrictFun f S ρ (glue σ u)))‖) :=
                  norm_expectComplex_le _ _
              _ = 1 := by simp [norm_potentialH, expectReal_const]
          · rw [ite_eq_right hσ]
            have hgood : (C : ℝ) / (2 : ℝ) ^ (3 * t + 2) < ∑ i : K, X σ i := by
              simp only [Bad, Set.mem_ofPred_eq, not_le] at hσ; exact hσ
            refine (hcond_bound σ).trans (Real.exp_le_exp.mpr ?_)
            have hrew2 : -(C : ℝ) / (2 : ℝ) ^ (3 * t + 4) =
                -(1 / 4 : ℝ) * ((C : ℝ) / (2 : ℝ) ^ (3 * t + 2)) := by
              rw [show 3 * t + 4 = (3 * t + 2) + 2 by omega, pow_add]; norm_num; ring
            rw [hrew2]; linarith
      _ ≤ ((pi pJ).toOuterMeasure Bad).toReal + Real.exp (-(C : ℝ) / (2 : ℝ) ^ (3 * t + 4)) := by
          rw [expectReal_eq, toOuterMeasure_apply_toReal]
          have hsum1 : ∑ σ, (pi pJ σ).toReal * Real.exp (-(C : ℝ) / (2 : ℝ) ^ (3 * t + 4)) =
              Real.exp (-(C : ℝ) / (2 : ℝ) ^ (3 * t + 4)) := by
            rw [← Finset.sum_mul, sum_toReal, one_mul]
          conv_rhs => rw [← hsum1, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          by_cases hσ : σ ∈ Bad
          · rw [ite_eq_left hσ, ite_eq_left hσ, mul_one]
            have hnn : 0 ≤ (pi pJ σ).toReal * Real.exp (-(C : ℝ) / (2 : ℝ) ^ (3 * t + 4)) :=
              mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
            linarith
          · rw [ite_eq_right hσ, ite_eq_right hσ, zero_add]
      _ ≤ 2 * Real.exp (-(C : ℝ) / (2 : ℝ) ^ (3 * t + 4)) := by linarith
  -- Compare `C / 2^(3t+4)` with `min (|I| / 2^(3t+7)) (|I|² / (m d² 2^(3t+9)))`.
  refine hmain_C.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  rw [neg_div, neg_le_neg_iff]
  have hnat_div_half (a b : ℕ) (hb : 0 < b) (hq : 1 ≤ a / b) :
      (a : ℝ) / (2 * (b : ℝ)) ≤ ((a / b : ℕ) : ℝ) := by
    have h1 : a < (a / b + 1) * b := by
      have := Nat.div_add_mod a b
      have := Nat.mod_lt a hb
      nlinarith
    have h2 : a ≤ 2 * (a / b) * b := by nlinarith
    have h2r : (a : ℝ) ≤ 2 * ((a / b : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]; linarith
  have hC1 : 1 ≤ I.card / 4 := le_trans hC_pos (min_le_left _ _)
  have hC2 : 1 ≤ I.card ^ 2 / (16 * m * d ^ 2) := le_trans hC_pos (min_le_right _ _)
  have hC_ge : min ((I.card : ℝ) / 8)
      ((I.card : ℝ) ^ 2 / (32 * (m : ℝ) * (d : ℝ) ^ 2)) ≤ (C : ℝ) := by
    rcases min_choice (I.card / 4) (I.card ^ 2 / (16 * m * d ^ 2)) with h1 | h2
    · dsimp only [C]; rw [h1]
      refine (min_le_left _ _).trans ?_
      simpa [show (2 : ℝ) * (4 : ℝ) = 8 by norm_num] using hnat_div_half I.card 4 (by omega) hC1
    · dsimp only [C]; rw [h2]
      refine (min_le_right _ _).trans ?_
      have := hnat_div_half (I.card ^ 2) (16 * m * d ^ 2) (by positivity) hC2
      push_cast at this
      have hrew : 2 * (16 * (m : ℝ) * (d : ℝ) ^ 2) = 32 * (m : ℝ) * (d : ℝ) ^ 2 := by ring
      rwa [hrew] at this
  have hdiv : min ((I.card : ℝ) / (2 : ℝ) ^ (3 * t + 7))
      ((I.card : ℝ) ^ 2 / ((m : ℝ) * (d : ℝ) ^ 2 * (2 : ℝ) ^ (3 * t + 9))) =
      min ((I.card : ℝ) / 8) ((I.card : ℝ) ^ 2 / (32 * (m : ℝ) * (d : ℝ) ^ 2)) /
        (2 : ℝ) ^ (3 * t + 4) := by
    rw [← min_div_div_right (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * t + 4))]
    congr 1
    · rw [div_div, show 3 * t + 7 = (3 * t + 4) + 3 by omega, pow_add]; norm_num; ring
    · rw [div_div, show 3 * t + 9 = (3 * t + 4) + 5 by omega, pow_add]; norm_num; ring
  rw [hdiv]
  exact div_le_div_of_nonneg_right hC_ge (by positivity)

/-- Under the natural regime `|I| ≤ 4 m d²`, Lemma 5.6 recovers the paper's exact formula
`2 exp (- |I|² / (m d² 2^{3t+9}))` verbatim. -/
theorem lem_nc0_type2_of_large_m {d n m k t : ℕ} (hd : 1 ≤ d) (hm : 0 < m) (ht : 1 ≤ t)
    (f : (Fin k → Bool) → (Fin n ⊕ Fin m) → Bool) (hf : IsLocal d f)
    (p : Fin k → PMF Bool) (S : Finset (Fin k)) (ρ : S → Bool)
    (I I₂ : Finset (Fin n)) (hI₂_sub : I₂ ⊆ I) (hI₂_card : (I.card : ℝ) / 2 ≤ (I₂.card : ℝ))
    (hm_ge : I.card ≤ 4 * m * d ^ 2)
    (hcard : let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
      ∀ i ∈ I, ((G.deleteRight S).leftNbhd i).card ≤ t)
    (hnc : let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
      ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬(G.deleteRight S).NbhdConnected i₁ i₂)
    (htype2 :
      let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
      let μρ := (pi fun j : {j : Fin k // j ∉ S} ↦ p j.1).map (restrictFun f S ρ)
      ∀ i ∈ I₂,
        dist (μρ.map fun y (u : (G.deleteRight S).leftNbhd i) ↦ y (.inl u.1))
          (quarterProductDist ((G.deleteRight S).leftNbhd i)) ≤ ((2 : ℝ) ^ (5 * t))⁻¹) :
    let μρ := (pi fun j : {j : Fin k // j ∉ S} ↦ p j.1).map (restrictFun f S ρ)
    ‖expectComplex μρ (potentialH ∘ pairEquiv n m)‖ ≤
      2 * Real.exp (-((I.card : ℝ) ^ 2 / ((m : ℝ) * (d : ℝ) ^ 2 * (2 : ℝ) ^ (3 * t + 9)))) := by
  have h := lem_nc0_type2 hd hm ht f hf p S ρ I I₂ hI₂_sub hI₂_card hcard hnc htype2
  have hmin : min ((I.card : ℝ) / (2 : ℝ) ^ (3 * t + 7))
      ((I.card : ℝ) ^ 2 / ((m : ℝ) * (d : ℝ) ^ 2 * (2 : ℝ) ^ (3 * t + 9))) =
      (I.card : ℝ) ^ 2 / ((m : ℝ) * (d : ℝ) ^ 2 * (2 : ℝ) ^ (3 * t + 9)) := by
    refine min_eq_right ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm_real : (I.card : ℝ) ≤ 4 * (m : ℝ) * (d : ℝ) ^ 2 := by exact_mod_cast hm_ge
    have hpow : (2 : ℝ) ^ (3 * t + 9) = 4 * (2 : ℝ) ^ (3 * t + 7) := by
      rw [show 3 * t + 9 = (3 * t + 7) + 2 by omega, pow_add]; norm_num; ring
    rw [hpow]
    have hnn : 0 ≤ (I.card : ℝ) * (2 : ℝ) ^ (3 * t + 7) := by positivity
    nlinarith
  simpa [hmin] using h

/-- **Counterexample to the literal uncapped bound of `lem:nc0_type-2`** (`main.tex:1096–1101`):
for `d = 1, t = 1, m = 1, n = r = 10000`, `S = ∅`, `Π = 𝒰_{1/4}^n`, and `f(z) = (z, 0)`, every
hypothesis of `lem:nc0_type-2` holds (with distance `0` on every `1`-element neighborhood), yet
`‖𝔼[h]‖ = (5/8)^{5000} > 2 exp (- 10000² / (1 · 1² · 2^{12}))`. -/
theorem lem_nc0_type2_counterexample :
    ∃ (n m k d t : ℕ) (f : (Fin k → Bool) → (Fin n ⊕ Fin m) → Bool)
      (p : Fin k → PMF Bool) (S : Finset (Fin k)) (ρ : S → Bool) (I I₂ : Finset (Fin n)),
      1 ≤ d ∧ 0 < m ∧ 1 ≤ t ∧
      IsLocal d f ∧
      I₂ ⊆ I ∧ (I.card : ℝ) / 2 ≤ (I₂.card : ℝ) ∧
      (let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
       (∀ i ∈ I, ((G.deleteRight S).leftNbhd i).card ≤ t) ∧
       (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬(G.deleteRight S).NbhdConnected i₁ i₂) ∧
       (let μρ := (pi fun j : {j : Fin k // j ∉ S} ↦ p j.1).map (restrictFun f S ρ)
        ∀ i ∈ I₂,
          dist (μρ.map fun y (u : (G.deleteRight S).leftNbhd i) ↦ y (.inl u.1))
            (quarterProductDist ((G.deleteRight S).leftNbhd i)) ≤ ((2 : ℝ) ^ (5 * t))⁻¹)) ∧
      2 * Real.exp (-((I.card : ℝ) ^ 2 / ((m : ℝ) * (d : ℝ) ^ 2 * (2 : ℝ) ^ (3 * t + 9)))) <
        ‖expectComplex ((pi fun j : {j : Fin k // j ∉ S} ↦ p j.1).map (restrictFun f S ρ))
          (potentialH ∘ pairEquiv n m)‖ := by
  classical
  let n : ℕ := 10000
  let f : (Fin n → Bool) → (Fin n ⊕ Fin 1) → Bool := fun z o ↦
    match o with | .inl i => z i | .inr _ => false
  let p : Fin n → PMF Bool := fun _ ↦ quarterBernoulli
  let S : Finset (Fin n) := ∅
  let ρ : S → Bool := fun j ↦ nomatch j.2
  have hf : IsLocal 1 f := by
    rw [isLocal_iff]
    rintro (i | j)
    · exact ⟨{i}, by simp, dependsOnCoord_iff.mpr fun x y h ↦ h i (Finset.mem_singleton_self i)⟩
    · exact ⟨∅, by simp, dependsOnCoord_iff.mpr fun _ _ _ ↦ rfl⟩
  let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
  have hG_adj (i : Fin n) : G.adj i = {i} := by
    ext j
    simp only [G, BipartiteDepGraph.ofFun_adj, mem_depInputs_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨x, y, hxy, hne⟩
      by_contra hji
      exact hne (hxy i (Ne.symm hji))
    · rintro rfl
      refine ⟨fun _ ↦ false, Function.update (fun _ ↦ false) j true, ?_, ?_⟩
      · intro k hk; simp [hk]
      · simp [f]
  have hnbhd (i : Fin n) : (G.deleteRight S).leftNbhd i = {i} := by
    ext u
    dsimp only [S]
    simp only [BipartiteDepGraph.mem_leftNbhd_iff, BipartiteDepGraph.deleteRight_empty,
      hG_adj, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨e, he⟩)
      · rfl
      · simp only [Finset.mem_inter, Finset.mem_singleton] at he
        exact he.2.symm.trans he.1
    · rintro rfl; exact Or.inl rfl
  let eS : {j : Fin n // j ∉ S} ≃ Fin n :=
    { toFun := Subtype.val
      invFun := fun j ↦ ⟨j, Finset.notMem_empty j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hμρ_eq :
      (pi fun j : {j : Fin n // j ∉ S} ↦ p j.1).map (restrictFun f S ρ) =
        (quarterProductDist (Fin n)).map f := by
    have hpi : (pi fun j : {j : Fin n // j ∉ S} ↦ p j.1).map (fun z i ↦ z (eS.symm i)) =
        quarterProductDist (Fin n) := by
      rw [quarterProductDist_eq_pi]
      exact pi_map_comp_injective _ eS.symm.injective
    rw [← hpi, PMF.map_comp]
    congr 1; funext z o
    rw [Function.comp_apply, restrictFun_apply]
    exact congrFun (congrArg f (funext fun j ↦ by simp [S, eS])) o
  refine ⟨n, 1, n, 1, 1, f, p, S, ρ, Finset.univ, Finset.univ,
    le_rfl, Nat.one_pos, le_rfl, hf, Finset.Subset.refl _, by simp,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i _; rw [hnbhd i]; simp
  · intro i₁ _ i₂ _ hne hconn
    obtain ⟨u, hu, v, hv, e, he⟩ := BipartiteDepGraph.nbhdConnected_iff.mp hconn
    rw [hnbhd i₁, Finset.mem_singleton] at hu
    rw [hnbhd i₂, Finset.mem_singleton] at hv
    subst hu; subst hv
    change e ∈ (G.deleteRight ∅).adj u ∩ (G.deleteRight ∅).adj v at he
    simp only [BipartiteDepGraph.deleteRight_empty, hG_adj, Finset.mem_inter,
      Finset.mem_singleton] at he
    exact hne (he.1.symm.trans he.2)
  · dsimp only
    intro i _
    rw [hμρ_eq, PMF.map_comp]
    have hmarg : (quarterProductDist (Fin n)).map
        ((fun y (u : (G.deleteRight S).leftNbhd i) ↦ y (.inl u.1)) ∘ f) =
        quarterProductDist ((G.deleteRight S).leftNbhd i) := by
      rw [quarterProductDist_eq_pi, quarterProductDist_eq_pi]
      exact pi_map_comp_injective _ Subtype.val_injective
    rw [hmarg, dist_self]
    positivity
  · rw [hμρ_eq, expectComplex_map]
    have hval : expectComplex (quarterProductDist (Fin n)) ((potentialH ∘ pairEquiv n 1) ∘ f) =
        ((3 / 4 : ℂ) + (1 / 4 : ℂ) * Complex.I) ^ n := by
      have hprod : ((potentialH ∘ pairEquiv n 1) ∘ f) =
          fun x : Fin n → Bool ↦ ∏ i : Fin n, (if x i then Complex.I else 1) := by
        funext x
        simp only [Function.comp_apply, potentialH_eq, pairEquiv_apply_fst, pairEquiv_apply_snd, f,
          hammingWeight_const_false, pow_zero, mul_one]
        rw [hammingWeight_eq_sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ ↦ by cases x i <;> simp
      rw [hprod, quarterProductDist_eq_pi,
        expectComplex_pi_prod (p := fun _ : Fin n ↦ quarterBernoulli)
          (f := fun _ b ↦ if b then Complex.I else 1)]
      have h1 : expectComplex quarterBernoulli (fun b ↦ if b then Complex.I else 1) =
          (3 / 4 : ℂ) + (1 / 4 : ℂ) * Complex.I := by
        rw [expectComplex_eq, Fintype.sum_bool]
        simp only [quarterBernoulli_true, quarterBernoulli_false, ↓reduceIte, Bool.false_eq_true,
          ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
        push_cast; ring
      simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hval, norm_pow, show ‖(3 / 4 : ℂ) + (1 / 4 : ℂ) * Complex.I‖ ^ n = (5 / 8 : ℝ) ^ 5000 by
      rw [show n = 2 * 5000 by rfl, pow_mul, Complex.sq_norm, Complex.normSq_apply]; norm_num]
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp_lt : 2 * Real.exp (-(((Finset.univ : Finset (Fin n)).card : ℝ) ^ 2 /
        (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (3 * 1 + 9)))) < (1 / 2 : ℝ) ^ 5000 := by
      rw [show ((Finset.univ : Finset (Fin n)).card : ℝ) = 10000 by simp [n]]
      have harg : -((10000 : ℝ) ^ 2 / (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 *
          (2 : ℝ) ^ (3 * 1 + 9))) ≤ -(20000 : ℝ) := by norm_num
      have he1 : Real.exp (-(20000 : ℝ)) < ((2 : ℝ) ^ 20000)⁻¹ := by
        rw [Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) (by positivity)]
        simpa [Real.exp_nat_mul] using
          pow_lt_pow_left₀ h2_lt_e (by norm_num) (by norm_num : 20000 ≠ 0)
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)).trans_lt ?_
      calc 2 * Real.exp (-(20000 : ℝ)) < 2 * ((2 : ℝ) ^ 20000)⁻¹ :=
            mul_lt_mul_of_pos_left he1 (by norm_num)
        _ = ((2 : ℝ) ^ 19999)⁻¹ := by rw [show (20000 : ℕ) = 19999 + 1 by rfl, pow_succ]; field_simp
        _ < ((2 : ℝ) ^ 5000)⁻¹ := inv_strictAnti₀ (by positivity)
            (pow_lt_pow_right₀ (by norm_num) (by norm_num))
        _ = (1 / 2 : ℝ) ^ 5000 := by rw [one_div_pow, one_div]
    exact hexp_lt.trans (pow_lt_pow_left₀ (n := 5000)
      (show (1 / 2 : ℝ) < 5 / 8 by norm_num) (by norm_num) (by norm_num))

/-! ### Theorem 5.1 / Theorem 2.5 (`thm:nc0`): Weak `NC⁰` Lower Bound -/

/-- Elementary bound `a ^ 2 ≤ 2 ^ a` for `a ≥ 4` (local alias for tower arithmetic). -/
private theorem sq_le_two_pow_4 : ∀ {a : ℕ}, 4 ≤ a → a ^ 2 ≤ 2 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k, mul_two]
    have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    omega

/-- Sharp version of Theorem 2.5 (`thm:nc0`) with threshold `tow (7 * d + 12)`.
This sharper exponent immediately implies both the verbatim `thm:nc0` (`tow (30 * d)`) and
the verbatim `cor:nc_iterated` (`tow (30 * (d + 5))` under `(2 * d + 3)`-local reduction). -/
theorem thm_nc0_sharp {d n m : ℕ} (hd : 1 ≤ d) (hm_pos : 0 < m)
    (hn : tow (7 * d + 12) ≤ n) (hm : (m : ℝ) ≤ (n : ℝ) ^ 2 / (tow (7 * d + 12) : ℝ))
    {μ : PMF ((Fin n ⊕ Fin m) → Bool)} (hμ : IsLocalDist d μ) :
    (24 / 100 : ℝ) ≤ dist μ (dHardBits n m hm_pos) := by
  classical
  obtain ⟨k, f, p, hf, rfl⟩ := isLocalDist_iff.mp hμ
  obtain ⟨S, I, t, ht1, ht_le, hS_le, hI_ge, hcard_nbhd, hnc⟩ := lem_nc0_structure_sharp hd f hf
  let G := BipartiteDepGraph.ofFun (fun z (u : Fin n) ↦ f z (.inl u))
  let pS : {j : Fin k // j ∈ S} → PMF Bool := fun j ↦ p j.1
  let μρ : ({j : Fin k // j ∈ S} → Bool) → PMF ((Fin n ⊕ Fin m) → Bool) := fun ρ ↦
    (pi fun j : {j : Fin k // j ∉ S} ↦ p j.1).map (restrictFun f S ρ)
  have hmix : (pi p).map f = (pi pS).bind μρ := pi_map_eq_bind_restrictFun p f S
  rw [hmix]
  let φ : ((Fin n ⊕ Fin m) → Bool) → ℝ := fun s ↦ (potentialH (pairEquiv n m s)).re
  have hφ_range (s : (Fin n ⊕ Fin m) → Bool) : φ s ∈ Set.Icc (-1 : ℝ) 1 :=
    re_potentialH_mem_Icc (pairEquiv n m s)
  let η₁ : ℝ := 2 * Real.exp (-(I.card : ℝ) / (2 : ℝ) ^ (12 * t))
  let M : ℝ := min ((I.card : ℝ) / (2 : ℝ) ^ (3 * t + 7))
    ((I.card : ℝ) ^ 2 / ((m : ℝ) * (d : ℝ) ^ 2 * (2 : ℝ) ^ (3 * t + 9)))
  let η₂ : ℝ := 1 / 2 - 2 * Real.exp (-M)
  have hη₁_nn : 0 ≤ η₁ := by positivity
  have hη₂_le : η₂ ≤ (1 : ℝ) - (-1 : ℝ) := by
    have : 0 < 2 * Real.exp (-M) := by positivity
    dsimp only [η₂]; linarith
  have hcase (ρ : {j : Fin k // j ∈ S} → Bool) :
      (1 - η₁ ≤ dist (μρ ρ) (dHardBits n m hm_pos)) ∨
      (η₂ ≤ expectReal (dHardBits n m hm_pos) φ - expectReal (μρ ρ) φ) := by
    let I₁ : Finset (Fin n) := I.filter fun i ↦
      ((2 : ℝ) ^ (5 * t))⁻¹ ≤
        dist ((μρ ρ).map fun y (u : (G.deleteRight S).leftNbhd i) ↦ y (.inl u.1))
          (quarterProductDist ((G.deleteRight S).leftNbhd i))
    let I₂ : Finset (Fin n) := I.filter fun i ↦
      ¬(((2 : ℝ) ^ (5 * t))⁻¹ ≤
        dist ((μρ ρ).map fun y (u : (G.deleteRight S).leftNbhd i) ↦ y (.inl u.1))
          (quarterProductDist ((G.deleteRight S).leftNbhd i)))
    have hsplit_I : I₁.card + I₂.card = I.card := Finset.card_filter_add_card_filter_not _
    by_cases h1 : (I.card : ℝ) / 2 ≤ (I₁.card : ℝ)
    · left
      exact lem_nc0_type1 hm_pos ht1 f p S ρ I I₁ (Finset.filter_subset _ _) h1 hnc
        (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    · right
      have h2 : (I.card : ℝ) / 2 ≤ (I₂.card : ℝ) := by
        have hsum : (I₁.card : ℝ) + (I₂.card : ℝ) = (I.card : ℝ) := by exact_mod_cast hsplit_I
        linarith
      have hQ_exp : (1 / 2 : ℝ) ≤ expectReal (dHardBits n m hm_pos) φ := by
        have h1 : expectReal (dHardBits n m hm_pos) φ =
            (expectComplex (dHard n m hm_pos) potentialH).re := by
          rw [← re_expectComplex, dHardBits_eq, expectComplex_map, expectComplex_eq,
            expectComplex_eq]
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ by simp [Function.comp_apply]
        rw [h1, clm_dhard_potential n m hm_pos]
        have hre : (1 / 2 + (1 / 2 : ℂ) ^ (n + 1)).re = 1 / 2 + (1 / 2 : ℝ) ^ (n + 1) := by
          rw [Complex.add_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]
        rw [hre]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity]
      have hP_exp : expectReal (μρ ρ) φ ≤ 2 * Real.exp (-M) := by
        rw [show expectReal (μρ ρ) φ = (expectComplex (μρ ρ) (potentialH ∘ pairEquiv n m)).re from
          (re_expectComplex _ _).symm]
        exact (Complex.re_le_norm _).trans (lem_nc0_type2 hd hm_pos ht1 f hf p S ρ I I₂
          (Finset.filter_subset _ _) h2 hcard_nbhd hnc
          (fun i hi ↦ le_of_not_ge (Finset.mem_filter.mp hi).2))
      dsimp only [η₂]; linarith
  have htv := tvDist_mixture_of_tv_or_expect μρ (pi pS) (dHardBits n m hm_pos) φ
    (a := -1) (b := 1) (by norm_num) hφ_range hη₁_nn hη₂_le hcase
  -- Tower numerical bounds (`T = tow (7 d + 9)`, `tow (7 d + 12) = 2^{2^{2^T}}`).
  have hT_ge16 : 16 ≤ tow (7 * d + 9) := le_trans (by decide : 16 ≤ tow 3) (tow_mono (by omega))
  have hd_lt_T : d < tow (7 * d + 9) := lt_of_lt_of_le (lt_tow d) (tow_mono (by omega))
  have hTsq : tow (7 * d + 9) ^ 2 ≤ 2 ^ tow (7 * d + 9) := sq_le_two_pow_4 (by omega)
  have htow10 : tow (7 * d + 10) = 2 ^ tow (7 * d + 9) := tow_succ (7 * d + 9)
  have htow11 : tow (7 * d + 11) = 2 ^ tow (7 * d + 10) := tow_succ (7 * d + 10)
  have htow12 : tow (7 * d + 12) = 2 ^ tow (7 * d + 11) := tow_succ (7 * d + 11)
  have hsq11 : tow (7 * d + 11) * tow (7 * d + 11) ≤ tow (7 * d + 12) := by
    rw [htow12, ← sq]
    exact sq_le_two_pow_4 (le_trans (by omega : 4 ≤ tow (7 * d + 9)) (tow_mono (by omega)))
  have hT12_le_tow12 :
      10 * tow (7 * d + 9) * 2 ^ (12 * tow (7 * d + 9) + 1) ≤ tow (7 * d + 12) := by
    have h4 : 10 * tow (7 * d + 9) ≤ tow (7 * d + 11) :=
      (by nlinarith only [hT_ge16, hTsq] : 10 * tow (7 * d + 9) ≤ 2 ^ tow (7 * d + 9)).trans
        (by rw [← htow10]; exact le_of_lt (tow_lt_tow_succ (7 * d + 10)))
    have h3 : 2 ^ (12 * tow (7 * d + 9) + 1) ≤ tow (7 * d + 11) := by
      rw [htow11, htow10]
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hT_ge16, hTsq])
    exact (Nat.mul_le_mul h4 h3).trans hsq11
  have hterm_m_le_tow12 :
      10 * tow (7 * d + 9) ^ 2 * d ^ 2 * 2 ^ (3 * tow (7 * d + 9) + 9) ≤ tow (7 * d + 12) := by
    have h2' : 10 * tow (7 * d + 9) ^ 2 * d ^ 2 ≤ tow (7 * d + 11) := by
      rw [htow11, htow10]
      have h4 : 10 * tow (7 * d + 9) ^ 2 * d ^ 2 ≤ 10 * tow (7 * d + 9) ^ 4 := by
        have := Nat.pow_le_pow_left hd_lt_T.le 2; nlinarith only [this]
      have hT4 : tow (7 * d + 9) ^ 4 ≤ 2 ^ (2 * tow (7 * d + 9)) := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, mul_comm 2 (tow (7 * d + 9)), pow_mul, pow_mul]
        exact Nat.pow_le_pow_left hTsq 2
      have h10 : 10 ≤ 2 ^ (3 * tow (7 * d + 9)) :=
        (by decide : 10 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h5 : 10 * tow (7 * d + 9) ^ 4 ≤ 2 ^ (5 * tow (7 * d + 9)) :=
        (Nat.mul_le_mul h10 hT4).trans (by rw [← pow_add, show 3 * tow (7 * d + 9) +
          2 * tow (7 * d + 9) = 5 * tow (7 * d + 9) by omega])
      exact (h4.trans h5).trans
        (Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hT_ge16, hTsq]))
    have h3 : 2 ^ (3 * tow (7 * d + 9) + 9) ≤ tow (7 * d + 11) := by
      rw [htow11, htow10]
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hT_ge16, hTsq])
    exact (Nat.mul_le_mul h2' h3).trans hsq11
  have hI_div_ge10 : (10 : ℝ) ≤ (I.card : ℝ) / (2 : ℝ) ^ (12 * t + 1) := by
    have h1 : (10 : ℝ) * (tow (7 * d + 9) : ℝ) *
        (2 : ℝ) ^ (12 * tow (7 * d + 9) + 1) ≤ (n : ℝ) := by
      exact_mod_cast hT12_le_tow12.trans hn
    have hpow : (2 : ℝ) ^ (12 * t + 1) ≤ (2 : ℝ) ^ (12 * tow (7 * d + 9) + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (10 : ℝ) * (2 : ℝ) ^ (12 * t + 1) ≤ (n : ℝ) / (tow (7 * d + 9) : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (tow (7 * d + 9) : ℝ))]
      have hnn : (0 : ℝ) ≤ 10 * (tow (7 * d + 9) : ℝ) := by positivity
      nlinarith only [h1, hpow, hnn]
    rw [le_div_iff₀ (by positivity)]; exact h2.trans hI_ge
  have hM_ge10 : (10 : ℝ) ≤ M := by
    refine le_min (hI_div_ge10.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega)))) ?_
    rw [le_div_iff₀ (by positivity)]
    have h1 : (10 : ℝ) * (tow (7 * d + 9) : ℝ) ^ 2 * (d : ℝ) ^ 2 *
        (2 : ℝ) ^ (3 * tow (7 * d + 9) + 9) ≤ (tow (7 * d + 12) : ℝ) := by
      exact_mod_cast hterm_m_le_tow12
    have hpow : (2 : ℝ) ^ (3 * t + 9) ≤ (2 : ℝ) ^ (3 * tow (7 * d + 9) + 9) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hm_mul : (m : ℝ) * (tow (7 * d + 12) : ℝ) ≤ (n : ℝ) ^ 2 :=
      (le_div_iff₀ (by exact_mod_cast tow_pos (7 * d + 12))).mp hm
    have hI_sq : (n : ℝ) ^ 2 / (tow (7 * d + 9) : ℝ) ^ 2 ≤ (I.card : ℝ) ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hI_ge 2
    have ha : (10 : ℝ) * (tow (7 * d + 9) : ℝ) ^ 2 * (d : ℝ) ^ 2 * (2 : ℝ) ^ (3 * t + 9) ≤
        (tow (7 * d + 12) : ℝ) :=
      (by gcongr : (10 : ℝ) * (tow (7 * d + 9) : ℝ) ^ 2 * (d : ℝ) ^ 2 * (2 : ℝ) ^ (3 * t + 9) ≤
        (10 : ℝ) * (tow (7 * d + 9) : ℝ) ^ 2 * (d : ℝ) ^ 2 *
          (2 : ℝ) ^ (3 * tow (7 * d + 9) + 9)).trans h1
    have hb := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m)
    exact ((le_div_iff₀ (by positivity : (0 : ℝ) < (tow (7 * d + 9) : ℝ) ^ 2)).mpr
      (by linarith)).trans hI_sq
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_neg10 : Real.exp (-10 : ℝ) ≤ (1 : ℝ) / 1024 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2_le_e 10
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have hterm1 : Real.exp (-M) ≤ (1 : ℝ) / 200 :=
    (Real.exp_le_exp.mpr (by linarith)).trans (hexp_neg10.trans (by norm_num))
  have hterm2 : (((Fintype.card ({j : Fin k // j ∈ S} → Bool) : ℝ) + 1) * η₁) ≤ (1 : ℝ) / 200 := by
    rw [show (Fintype.card ({j : Fin k // j ∈ S} → Bool) : ℝ) = (2 : ℝ) ^ S.card by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]; push_cast; rfl]
    have h2S_le_exp : (2 : ℝ) ^ S.card + 1 ≤ 2 * Real.exp (S.card : ℝ) := by
      have h1 : (2 : ℝ) ^ S.card ≤ Real.exp (S.card : ℝ) := by
        simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h2_le_e S.card
      linarith [Real.one_le_exp (Nat.cast_nonneg S.card)]
    have hS_half : (S.card : ℝ) ≤ (I.card : ℝ) / (2 : ℝ) ^ (12 * t + 1) :=
      hS_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))
    have hdiff : (S.card : ℝ) + -(I.card : ℝ) / (2 : ℝ) ^ (12 * t) ≤ -10 := by
      have h2x : (I.card : ℝ) / (2 : ℝ) ^ (12 * t) =
          2 * ((I.card : ℝ) / (2 : ℝ) ^ (12 * t + 1)) := by rw [pow_succ]; ring
      rw [neg_div, h2x]; linarith
    calc ((2 : ℝ) ^ S.card + 1) * (2 * Real.exp (-(I.card : ℝ) / (2 : ℝ) ^ (12 * t)))
        ≤ (2 * Real.exp (S.card : ℝ)) * (2 * Real.exp (-(I.card : ℝ) / (2 : ℝ) ^ (12 * t))) := by
          gcongr
      _ = 4 * Real.exp ((S.card : ℝ) + -(I.card : ℝ) / (2 : ℝ) ^ (12 * t)) := by
          rw [Real.exp_add]; ring
      _ ≤ 4 * (1 / 1024 : ℝ) := by gcongr; exact (Real.exp_le_exp.mpr hdiff).trans hexp_neg10
      _ ≤ 1 / 200 := by norm_num
  rw [show η₂ / ((1 : ℝ) - (-1 : ℝ)) = 1 / 4 - Real.exp (-M) by dsimp only [η₂]; ring] at htv
  linarith

/-- **Theorem 2.5 (`thm:nc0`)**: for any integer `d ≥ 1`, if `n ≥ tow (30 d)` and
`1 ≤ m ≤ n² / tow (30 d)`, then every `d`-local distribution has total variation distance at least
`0.24` from `dHardBits n m`. -/
theorem thm_nc0 {d n m : ℕ} (hd : 1 ≤ d) (hm_pos : 0 < m)
    (hn : tow (30 * d) ≤ n) (hm : (m : ℝ) ≤ (n : ℝ) ^ 2 / (tow (30 * d) : ℝ))
    {μ : PMF ((Fin n ⊕ Fin m) → Bool)} (hμ : IsLocalDist d μ) :
    (24 / 100 : ℝ) ≤ dist μ (dHardBits n m hm_pos) := by
  have htow : tow (7 * d + 12) ≤ tow (30 * d) := tow_mono (by omega)
  refine thm_nc0_sharp hd hm_pos (htow.trans hn) ?_ hμ
  exact hm.trans (div_le_div_of_nonneg_left (sq_nonneg _)
    (by exact_mod_cast tow_pos (7 * d + 12)) (by exact_mod_cast htow))

end Papers.arxiv_2510_07808
