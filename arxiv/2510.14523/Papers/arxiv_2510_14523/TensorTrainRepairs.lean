module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliezer da Silva, Arto Klami, Diego
   Mesquita, Iñigo Urteaga, "On the Identifiability of Tensor Ranks via Prior Predictive
   Matching", arXiv:2510.14523 (v2), https://arxiv.org/abs/2510.14523. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14523.TensorTrain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tensor Train Identifiability: Valid Laws, Errata Evaluations, and Sharp Repairs

Formalizes the Tensor Train identifiability theorems, exact rational evaluations of erroneous
claims, and sharp rank repairs from Section 4.2 (`sec:tt:main`), Appendix A.3 (`app:tensor_train`),
and the Tensor Train portion of Appendix B.1 of *On the Identifiability of Tensor Ranks via Prior
Predictive Matching* (`arXiv:2510.14523v2`):

* Valid TT identifiability laws: `tt_int_id2` (`eq:TT-int-id2`), `tt_left_id1`, `tt_left_id2`,
  `tt_left_boundary_identifiability` (`M ≥ 3`), `tt_right_boundary_identifiability` (`M ≥ 4`),
  and `tt_m4_r1_identifiability` (`M = 4`).
* Exact rational evaluations of the paper's erroneous TT claims: `tt_int_id1_true`,
  `tt_paper_interior_estimator_eq_ratio`, `tt_right_id1_true`, `tt_right_id2_true`,
  `tt_paper_m3_r2_eq_ratio`, `tt_paper_m4_r2_eq_ratio`, and `tt_paper_m4_r3_eq_r0`.
* Sharp TT rank repairs: pure-covariance interior estimator (`tt_sandwich_ratio`,
  `tt_interior_rank_repair`), universal mean-plus-covariance estimator
  (`tt_universal_mean_cov_identifiability`), and repaired `M = 3, 4` formulas (`tt_m3_r2_repair`,
  `tt_m4_r2_repair`, `tt_m4_r3_repair`).

Concrete `StandardBorelSpace` disproofs and the `M = 4`, `r = ![2, 3, 2]` joint non-vacuity
witness live in `Papers.arxiv_2510_14523.TensorTrainWitness`.
-/

public section

namespace Papers.arxiv_2510_14523

open MeasureTheory ProbabilityTheory
open scoped BigOperators

section ExponentHelpers

private lemma ttLeftMode_val {M : ℕ} (ℓ : Fin (M - 1)) : (ttLeftMode ℓ).1 = ℓ.1 := by
  rw [ttLeftMode_def]

private lemma ttRightMode_val {M : ℕ} (ℓ : Fin (M - 1)) : (ttRightMode ℓ).1 = ℓ.1 + 1 := by
  rw [ttRightMode_def]

private lemma ttAlpha_int_id1 {M : ℕ} (b : Fin (M - 1)) (hb1 : 1 ≤ b.1) (ℓ : Fin (M - 1)) :
    let mb : Fin M := ⟨b.1, by omega⟩
    let mb1 : Fin M := ⟨b.1 + 1, by omega⟩
    ttAlpha {mb, mb1} ℓ + (if ℓ = ⟨b.1 - 1, by omega⟩ then 1 else 0) = ttAlpha {mb1} ℓ := by
  intro mb mb1
  by_cases hℓ : ℓ.1 = b.1 - 1
  · have hℓeq : ℓ = ⟨b.1 - 1, by omega⟩ := Fin.ext hℓ
    have h2 : b.1 - 1 ≠ b.1 + 1 := by omega
    have h3 : b.1 - 1 + 1 = b.1 := by omega
    simp [ttAlpha_def, hℓeq, Fin.ext_iff, ttLeftMode_val, ttRightMode_val, mb, mb1, h2, h3]
  · have hℓne : ℓ ≠ ⟨b.1 - 1, by omega⟩ := fun h ↦ hℓ (congrArg Fin.val h)
    by_cases hℓb : ℓ.1 = b.1
    · simp [ttAlpha_def, hℓne, Fin.ext_iff, ttLeftMode_val, ttRightMode_val, mb, mb1, hℓb]
    · have h1 : ℓ.1 + 1 ≠ b.1 := by omega
      simp [ttAlpha_def, hℓne, Fin.ext_iff, ttLeftMode_val, ttRightMode_val, mb, mb1, hℓb, h1]

private lemma ttAlpha_int_id2 {M : ℕ} (b : Fin (M - 1)) (hb1 : 1 ≤ b.1) (hb2 : b.1 + 2 < M)
    (ℓ : Fin (M - 1)) :
    let m0 : Fin M := ⟨b.1 - 1, by omega⟩
    let m1 : Fin M := ⟨b.1, by omega⟩
    let m3 : Fin M := ⟨b.1 + 2, hb2⟩
    ttAlpha {m0, m1, m3} ℓ + (if ℓ = b then 1 else 0) = ttAlpha {m0, m3} ℓ := by
  intro m0 m1 m3
  by_cases hℓb : ℓ = b
  · rw [hℓb]
    have h1 : b.1 ≠ b.1 - 1 := by omega
    have h3 : b.1 + 1 ≠ b.1 - 1 := by omega
    simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, m0, m1, m3, Fin.ext_iff, h1, h3]
  · have hne : ℓ.1 ≠ b.1 := fun h ↦ hℓb (Fin.ext h)
    by_cases hℓ1 : ℓ.1 + 1 = b.1
    · have hL : ℓ.1 = b.1 - 1 := by omega
      simp [ttAlpha_def, hℓb, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m0, m1, m3, hL]
    · simp [ttAlpha_def, hℓb, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m0, m1, m3, hne, hℓ1]

private lemma ttAlpha_sandwich {M : ℕ} (b : Fin (M - 1)) (hb1 : 1 ≤ b.1) (hb2 : b.1 + 2 < M)
    (ℓ : Fin (M - 1)) :
    let m0 : Fin M := ⟨b.1 - 1, by omega⟩
    let m1 : Fin M := ⟨b.1, by omega⟩
    let m2 : Fin M := ⟨b.1 + 1, by omega⟩
    ttAlpha {m0, m1, m2} ℓ = ttAlpha {m0, m2} ℓ := by
  intro m0 m1 m2
  by_cases hℓ1 : ℓ.1 = b.1 - 1
  · simp [ttAlpha_def, ttLeftMode_val, Fin.ext_iff, m0, m1, m2, hℓ1]
  · by_cases hℓb : ℓ.1 = b.1
    · have h1 : ℓ.1 + 1 = b.1 + 1 := by omega
      simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m0, m1, m2, h1]
    · have h1 : ℓ.1 + 1 ≠ b.1 := by omega
      simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m0, m1, m2, hℓb, h1]

end ExponentHelpers

/-! ### 1. Valid Tensor Train Identifiability Laws -/

section TTGenericLaws

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
  {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
  {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
  (hθ : IsTTPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (ttRate θ) Y φ)
  (hN : ∀ m, 2 ≤ N m) (hr : ∀ ℓ, 0 < r ℓ) (hμ : ∀ m, μ m ≠ 0)
  (C_obs : Finset (Fin M) → ℝ)
  (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
    C_obs T = cov[Y i, Y j; P])

include hθ hobs hN hr hμ hC

/-- Second interior TT identity (`eq:TT-int-id2`): for `1 ≤ b.1` and `b.1 + 2 < M`,
`v_{b-1, b, b+2} / v_{b-1, b+2} = (1 / r b) * (σSq b / μ b ^ 2)`. -/
theorem tt_int_id2 (b : Fin (M - 1)) (hb1 : 1 ≤ b.1) (hb2 : b.1 + 2 < M)
    (hσ0 : σSq ⟨b.1 - 1, by omega⟩ ≠ 0) (hσ3 : σSq ⟨b.1 + 2, hb2⟩ ≠ 0) :
    let m0 : Fin M := ⟨b.1 - 1, by omega⟩
    let m1 : Fin M := ⟨b.1, by omega⟩
    let m3 : Fin M := ⟨b.1 + 2, hb2⟩
    pureTerm C_obs {m0, m1, m3} / pureTerm C_obs {m0, m3} =
      (1 / (r b : ℝ)) * (σSq m1 / μ m1 ^ 2) := by
  intro m0 m1 m3
  rw [tt_obsPureTerm_triple hθ hobs (by omega) hN C_obs hC m0 m1 m3,
    tt_obsPureTerm_pair hθ hobs (by omega) hN C_obs hC m0 m3,
    Finset.insert_comm m0 m1 {m3}]
  have hm1 : m1 ∉ ({m0, m3} : Finset (Fin M)) := by simp [m0, m1, m3, Fin.ext_iff]; omega
  have hα : ∀ ℓ : Fin (M - 1),
      ttAlpha (insert m1 {m0, m3}) ℓ + (if ℓ = b then 1 else 0) = ttAlpha {m0, m3} ℓ + 0 := by
    intro ℓ; rw [← Finset.insert_comm m0 m1 {m3}]; exact ttAlpha_int_id2 b hb1 hb2 ℓ
  have hσ : ∀ p ∈ ({m0, m3} : Finset (Fin M)), σSq p ≠ 0 := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  rw [ttMonomial_div_eq_of_insert hm1 hα hr hμ hσ,
    Finset.prod_eq_one (fun _ _ ↦ pow_zero _), ttProd_ite_eq_rank]

/-- First left-boundary TT identity (`eq:TT-left-id1`): `v_{0,1} / v_1 = σSq 0 / μ 0 ^ 2`. -/
theorem tt_left_id1 (hM : 3 ≤ M) (hσ1 : σSq ⟨1, by omega⟩ ≠ 0) :
    let m0 : Fin M := ⟨0, by omega⟩
    let m1 : Fin M := ⟨1, by omega⟩
    pureTerm C_obs {m0, m1} / pureTerm C_obs {m1} = σSq m0 / μ m0 ^ 2 := by
  intro m0 m1
  rw [tt_obsPureTerm_pair hθ hobs hM hN C_obs hC m0 m1,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC m1]
  have hm0 : m0 ∉ ({m1} : Finset (Fin M)) := by simp [m0, m1, Fin.ext_iff]
  have hα : ∀ ℓ : Fin (M - 1), ttAlpha (insert m0 {m1}) ℓ + 0 = ttAlpha {m1} ℓ + 0 := by
    intro ℓ
    by_cases h0 : ℓ.1 = 0
    · simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m0, m1, h0]
    · simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m0, h0]
  have hσ : ∀ p ∈ ({m1} : Finset (Fin M)), σSq p ≠ 0 := by
    intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact hσ1
  rw [show ({m0, m1} : Finset (Fin M)) = insert m0 {m1} from rfl,
    ttMonomial_div_eq_of_insert hm0 hα hr hμ hσ]
  simp [Finset.prod_eq_one]

/-- Second left-boundary TT identity (`eq:TT-left-id2`):
`v_{0,2} / v_2 = (1 / r 0) * (σSq 0 / μ 0 ^ 2)`. -/
theorem tt_left_id2 (hM : 3 ≤ M) (hσ2 : σSq ⟨2, by omega⟩ ≠ 0) :
    let m0 : Fin M := ⟨0, by omega⟩
    let m2 : Fin M := ⟨2, by omega⟩
    pureTerm C_obs {m0, m2} / pureTerm C_obs {m2} =
      (1 / (r ⟨0, by omega⟩ : ℝ)) * (σSq m0 / μ m0 ^ 2) := by
  intro m0 m2
  rw [tt_obsPureTerm_pair hθ hobs hM hN C_obs hC m0 m2,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC m2]
  have hm0 : m0 ∉ ({m2} : Finset (Fin M)) := by simp [m0, m2, Fin.ext_iff]
  have hα : ∀ ℓ : Fin (M - 1),
      ttAlpha (insert m0 {m2}) ℓ + (if ℓ = ⟨0, by omega⟩ then 1 else 0) = ttAlpha {m2} ℓ + 0 := by
    intro ℓ
    by_cases h0 : ℓ.1 = 0
    · have hℓ0 : ℓ = ⟨0, by omega⟩ := Fin.ext h0
      simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m0, m2, hℓ0]
    · have hℓ0 : ℓ ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
      simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m0, hℓ0, h0]
  have hσ : ∀ p ∈ ({m2} : Finset (Fin M)), σSq p ≠ 0 := by
    intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact hσ2
  rw [show ({m0, m2} : Finset (Fin M)) = insert m0 {m2} from rfl,
    ttMonomial_div_eq_of_insert hm0 hα hr hμ hσ,
    Finset.prod_eq_one (fun _ _ ↦ pow_zero _), ttProd_ite_eq_rank]

/-- Left-boundary TT rank identifiability (`M ≥ 3`):
`v_{0,1} * v_2 / (v_1 * v_{0,2}) = r 0`. -/
theorem tt_left_boundary_identifiability (hM : 3 ≤ M)
    (hσ0 : σSq ⟨0, by omega⟩ ≠ 0) (hσ1 : σSq ⟨1, by omega⟩ ≠ 0) (hσ2 : σSq ⟨2, by omega⟩ ≠ 0) :
    let m0 : Fin M := ⟨0, by omega⟩
    let m1 : Fin M := ⟨1, by omega⟩
    let m2 : Fin M := ⟨2, by omega⟩
    (pureTerm C_obs {m0, m1} * pureTerm C_obs {m2}) /
      (pureTerm C_obs {m1} * pureTerm C_obs {m0, m2}) = (r ⟨0, by omega⟩ : ℝ) := by
  intro m0 m1 m2
  rw [tt_obsPureTerm_pair hθ hobs hM hN C_obs hC m0 m1,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC m2,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC m1,
    tt_obsPureTerm_pair hθ hobs hM hN C_obs hC m0 m2]
  refine ttMonomial_ratio_eq_rank ⟨0, by omega⟩ (fun ℓ ↦ ?_) (fun p ↦ ?_) hr hμ ?_ ?_
  · by_cases h0 : ℓ.1 = 0
    · have hℓ0 : ℓ = ⟨0, by omega⟩ := Fin.ext h0
      simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m0, m1, m2, hℓ0]
    · have hℓ0 : ℓ ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
      simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m0, hℓ0, h0, add_comm]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, m0, m1, m2]
    by_cases hp0 : p.1 = 0 <;> by_cases hp1 : p.1 = 1 <;> by_cases hp2 : p.1 = 2 <;>
      simp [hp0, hp1, hp2]
  · intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact hσ1
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption

/-- Right-boundary TT rank identifiability (`M ≥ 4`):
`v_{M-2,M-1} * v_{M-4} / (v_{M-1} * v_{M-4,M-2}) = r (M - 2)`.
Holds for `M ≥ 4` because the omitted `1 / r (M - 3)` factors cancel in the ratio. -/
theorem tt_right_boundary_identifiability (hM : 4 ≤ M)
    (hσ4 : σSq ⟨M - 4, by omega⟩ ≠ 0) (hσ2 : σSq ⟨M - 2, by omega⟩ ≠ 0)
    (hσ1 : σSq ⟨M - 1, by omega⟩ ≠ 0) :
    let m4 : Fin M := ⟨M - 4, by omega⟩
    let m2 : Fin M := ⟨M - 2, by omega⟩
    let m1 : Fin M := ⟨M - 1, by omega⟩
    (pureTerm C_obs {m2, m1} * pureTerm C_obs {m4}) /
      (pureTerm C_obs {m1} * pureTerm C_obs {m4, m2}) = (r ⟨M - 2, by omega⟩ : ℝ) := by
  intro m4 m2 m1
  rw [tt_obsPureTerm_pair hθ hobs (by omega) hN C_obs hC m2 m1,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC m4,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC m1,
    tt_obsPureTerm_pair hθ hobs (by omega) hN C_obs hC m4 m2]
  refine ttMonomial_ratio_eq_rank ⟨M - 2, by omega⟩ (fun ℓ ↦ ?_) (fun p ↦ ?_) hr hμ ?_ ?_
  · by_cases hℓ2 : ℓ.1 = M - 2
    · have hℓeq : ℓ = ⟨M - 2, by omega⟩ := Fin.ext hℓ2
      have h0 : M - 2 + 1 = M - 1 := by omega
      have h1 : M - 2 ≠ M - 4 := by omega
      have h2 : M - 1 ≠ M - 4 := by omega
      have h3 : M - 2 ≠ M - 1 := by omega
      simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m4, m2, m1,
        hℓeq, h0, h1, h2, h3]
    · have hℓne : ℓ ≠ ⟨M - 2, by omega⟩ := fun h ↦ hℓ2 (congrArg Fin.val h)
      have hL1 : ℓ.1 ≠ M - 1 := by have := ℓ.2; omega
      have hR1 : ℓ.1 + 1 ≠ M - 1 := by omega
      by_cases hℓ3 : ℓ.1 = M - 3
      · have h1 : M - 3 ≠ M - 4 := by omega
        have h2 : M - 3 + 1 = M - 2 := by omega
        have h3 : M - 2 ≠ M - 4 := by omega
        have h4 : M - 3 ≠ M - 1 := by omega
        have h5 : M - 2 ≠ M - 1 := by omega
        simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m4, m2, m1,
          hℓne, hℓ3, h1, h2, h3, h4, h5]
      · have hL2 : ℓ.1 ≠ M - 2 := hℓ2
        have hR2 : ℓ.1 + 1 ≠ M - 2 := by omega
        simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, m4, m2, m1,
          hℓne, hL1, hR1, hL2, hR2, add_comm]
  · have h42 : M - 4 ≠ M - 2 := by omega
    have h41 : M - 4 ≠ M - 1 := by omega
    have h21 : M - 2 ≠ M - 1 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, m4, m2, m1]
    by_cases hp4 : p.1 = M - 4 <;> by_cases hp2 : p.1 = M - 2 <;>
      by_cases hp1 : p.1 = M - 1 <;>
      simp [hp4, hp2, hp1, h42, h41, h21, h42.symm, h41.symm, h21.symm]
  · intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact hσ1
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption

/-! ### 2. Exact Evaluations of the Paper's Erroneous TT Formulas -/

/-- Exact value of `eq:TT-int-id1`: for `1 ≤ b.1`,
`v_{b, b+1} / v_{b+1} = (1 / r ⟨b.1 - 1, _⟩) * (σSq b / μ b ^ 2)`. -/
theorem tt_int_id1_true (b : Fin (M - 1)) (hb1 : 1 ≤ b.1)
    (hσb1 : σSq ⟨b.1 + 1, by omega⟩ ≠ 0) :
    let mb : Fin M := ⟨b.1, by omega⟩
    let mb1 : Fin M := ⟨b.1 + 1, by omega⟩
    let bPrev : Fin (M - 1) := ⟨b.1 - 1, by omega⟩
    pureTerm C_obs {mb, mb1} / pureTerm C_obs {mb1} =
      (1 / (r bPrev : ℝ)) * (σSq mb / μ mb ^ 2) := by
  intro mb mb1 bPrev
  rw [tt_obsPureTerm_pair hθ hobs (by omega) hN C_obs hC mb mb1,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC mb1]
  have hmb : mb ∉ ({mb1} : Finset (Fin M)) := by simp [mb, mb1, Fin.ext_iff]
  rw [show ({mb, mb1} : Finset (Fin M)) = insert mb {mb1} from rfl,
    ttMonomial_div_eq_of_insert hmb (eNum := fun ℓ ↦ if ℓ = bPrev then 1 else 0)
      (eDen := fun _ ↦ 0) (ttAlpha_int_id1 b hb1) hr hμ
      (fun p hp ↦ by simp only [Finset.mem_singleton] at hp; rw [hp]; exact hσb1),
    Finset.prod_eq_one (fun _ _ ↦ pow_zero _), ttProd_ite_eq_rank]

/-- Exact value of the paper's interior estimator (`thm:TT-interior-estimator` / `eq:tt:closed`):
for `1 ≤ b.1` and `b.1 + 2 < M`, it equals `r b / r (b - 1)`, not `r b`. -/
theorem tt_paper_interior_estimator_eq_ratio (b : Fin (M - 1)) (hb1 : 1 ≤ b.1)
    (hb2 : b.1 + 2 < M) (hσ0 : σSq ⟨b.1 - 1, by omega⟩ ≠ 0) (hσ1 : σSq ⟨b.1, by omega⟩ ≠ 0)
    (hσ2 : σSq ⟨b.1 + 1, by omega⟩ ≠ 0) (hσ3 : σSq ⟨b.1 + 2, hb2⟩ ≠ 0) :
    let m0 : Fin M := ⟨b.1 - 1, by omega⟩
    let m1 : Fin M := ⟨b.1, by omega⟩
    let m2 : Fin M := ⟨b.1 + 1, by omega⟩
    let m3 : Fin M := ⟨b.1 + 2, hb2⟩
    let bPrev : Fin (M - 1) := ⟨b.1 - 1, by omega⟩
    (pureTerm C_obs {m1, m2} * pureTerm C_obs {m0, m3}) /
      (pureTerm C_obs {m2} * pureTerm C_obs {m0, m1, m3}) = (r b : ℝ) / (r bPrev : ℝ) := by
  intro m0 m1 m2 m3 bPrev
  rw [tt_obsPureTerm_pair hθ hobs (by omega) hN C_obs hC m1 m2,
    tt_obsPureTerm_pair hθ hobs (by omega) hN C_obs hC m0 m3,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC m2,
    tt_obsPureTerm_triple hθ hobs (by omega) hN C_obs hC m0 m1 m3]
  refine ttMonomial_ratio_eq_rank_div bPrev b (fun ℓ ↦ ?_) (fun p ↦ ?_) hr hμ ?_ ?_
  · have h1 := ttAlpha_int_id1 b hb1 ℓ
    have h2 := ttAlpha_int_id2 b hb1 hb2 ℓ
    dsimp only at h1 h2
    change ttAlpha {m1, m2} ℓ + ttAlpha {m0, m3} ℓ + (if ℓ = bPrev then 1 else 0) =
      ttAlpha {m2} ℓ + ttAlpha {m0, m1, m3} ℓ + (if ℓ = b then 1 else 0)
    dsimp only [m0, m1, m2, m3, bPrev]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, m0, m1, m2, m3]
    by_cases hp0 : p.1 = b.1 - 1 <;> by_cases hp1 : p.1 = b.1 <;>
      by_cases hp2 : p.1 = b.1 + 1 <;> by_cases hp3 : p.1 = b.1 + 2 <;>
      simp [hp0, hp1, hp2, hp3] <;> omega
  · intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact hσ2
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

/-- Exact value of `eq:TT-right-id1` (`M ≥ 3`):
`v_{M-2, M-1} / v_{M-1} = (1 / r (M - 3)) * (σSq (M - 2) / μ (M - 2) ^ 2)`. -/
theorem tt_right_id1_true (hM : 3 ≤ M) (hσ1 : σSq ⟨M - 1, by omega⟩ ≠ 0) :
    let m2 : Fin M := ⟨M - 2, by omega⟩
    let m1 : Fin M := ⟨M - 1, by omega⟩
    let bPrev : Fin (M - 1) := ⟨M - 3, by omega⟩
    pureTerm C_obs {m2, m1} / pureTerm C_obs {m1} =
      (1 / (r bPrev : ℝ)) * (σSq m2 / μ m2 ^ 2) := by
  have hb : 1 ≤ (⟨M - 2, by omega⟩ : Fin (M - 1)).1 := by dsimp; omega
  have h := tt_int_id1_true hθ hobs hN hr hμ C_obs hC ⟨M - 2, by omega⟩ hb
    (by simpa [show M - 2 + 1 = M - 1 by omega] using hσ1)
  simpa [show M - 2 + 1 = M - 1 by omega, show M - 2 - 1 = M - 3 by omega] using h

/-- Exact value of `eq:TT-right-id2` (`M ≥ 4`):
`v_{M-4, M-2} / v_{M-4} = (1 / (r (M - 3) * r (M - 2))) * (σSq (M - 2) / μ (M - 2) ^ 2)`. -/
theorem tt_right_id2_true (hM : 4 ≤ M) (hσ4 : σSq ⟨M - 4, by omega⟩ ≠ 0) :
    let m4 : Fin M := ⟨M - 4, by omega⟩
    let m2 : Fin M := ⟨M - 2, by omega⟩
    let bPrev : Fin (M - 1) := ⟨M - 3, by omega⟩
    let bLast : Fin (M - 1) := ⟨M - 2, by omega⟩
    pureTerm C_obs {m4, m2} / pureTerm C_obs {m4} =
      (1 / ((r bPrev : ℝ) * (r bLast : ℝ))) * (σSq m2 / μ m2 ^ 2) := by
  intro m4 m2 bPrev bLast
  rw [tt_obsPureTerm_pair hθ hobs (by omega) hN C_obs hC m4 m2,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC m4]
  have hm2 : m2 ∉ ({m4} : Finset (Fin M)) := by simp [m4, m2, Fin.ext_iff]; omega
  have hα : ∀ ℓ : Fin (M - 1),
      ttAlpha (insert m2 {m4}) ℓ + (if ℓ = bPrev ∨ ℓ = bLast then 1 else 0) =
        ttAlpha {m4} ℓ + 0 := by
    intro ℓ
    by_cases hℓ3 : ℓ.1 = M - 3
    · have hℓeq : ℓ = bPrev := Fin.ext hℓ3
      have h1 : M - 3 ≠ M - 4 := by omega
      have h2 : M - 3 + 1 = M - 2 := by omega
      have h3 : M - 2 ≠ M - 4 := by omega
      simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff,
        m4, m2, bPrev, hℓeq, h1, h2, h3]
    · by_cases hℓ2 : ℓ.1 = M - 2
      · have hℓeq : ℓ = bLast := Fin.ext hℓ2
        have h1 : M - 2 ≠ M - 4 := by omega
        have h2 : M - 2 + 1 ≠ M - 4 := by omega
        simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff,
          m4, m2, bLast, hℓeq, h1, h2]
      · have hne1 : ℓ ≠ bPrev := fun h ↦ hℓ3 (congrArg Fin.val h)
        have hne2 : ℓ ≠ bLast := fun h ↦ hℓ2 (congrArg Fin.val h)
        have hR : ℓ.1 + 1 ≠ M - 2 := by omega
        simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff,
          m4, m2, hne1, hne2, hℓ2, hR]
  have hσ : ∀ p ∈ ({m4} : Finset (Fin M)), σSq p ≠ 0 := by
    intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact hσ4
  rw [show ({m4, m2} : Finset (Fin M)) = insert m2 {m4} by ext x; simp [or_comm],
    ttMonomial_div_eq_of_insert hm2 hα hr hμ hσ,
    Finset.prod_eq_one (fun _ _ ↦ pow_zero _)]
  have hne : bPrev ≠ bLast := by simp [bPrev, bLast, Fin.ext_iff]; omega
  have hfun : (fun ℓ : Fin (M - 1) ↦
      (r ℓ : ℝ) ^ (if ℓ = bPrev ∨ ℓ = bLast then 1 else 0)) =
      fun ℓ ↦ if ℓ ∈ ({bPrev, bLast} : Finset (Fin (M - 1))) then (r ℓ : ℝ) else 1 := by
    ext ℓ; simp only [Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> simp
  rw [hfun, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pair hne]

/-! ### 3. Sharp Repairs for All TT Ranks -/

/-- Sharp sandwich ratio replacing `eq:TT-int-id1`: for `1 ≤ b.1` and `b.1 + 2 < M`,
`v_{b-1, b, b+1} / v_{b-1, b+1} = σSq b / μ b ^ 2`. -/
theorem tt_sandwich_ratio (b : Fin (M - 1)) (hb1 : 1 ≤ b.1) (hb2 : b.1 + 2 < M)
    (hσ0 : σSq ⟨b.1 - 1, by omega⟩ ≠ 0) (hσ2 : σSq ⟨b.1 + 1, by omega⟩ ≠ 0) :
    let m0 : Fin M := ⟨b.1 - 1, by omega⟩
    let m1 : Fin M := ⟨b.1, by omega⟩
    let m2 : Fin M := ⟨b.1 + 1, by omega⟩
    pureTerm C_obs {m0, m1, m2} / pureTerm C_obs {m0, m2} = σSq m1 / μ m1 ^ 2 := by
  intro m0 m1 m2
  rw [tt_obsPureTerm_triple hθ hobs (by omega) hN C_obs hC m0 m1 m2,
    tt_obsPureTerm_pair hθ hobs (by omega) hN C_obs hC m0 m2,
    Finset.insert_comm m0 m1 {m2}]
  have hm1 : m1 ∉ ({m0, m2} : Finset (Fin M)) := by simp [m0, m1, m2, Fin.ext_iff]; omega
  have hα : ∀ ℓ : Fin (M - 1), ttAlpha (insert m1 {m0, m2}) ℓ + 0 = ttAlpha {m0, m2} ℓ + 0 := by
    intro ℓ; rw [← Finset.insert_comm m0 m1 {m2}]; exact ttAlpha_sandwich b hb1 hb2 ℓ
  have hσ : ∀ p ∈ ({m0, m2} : Finset (Fin M)), σSq p ≠ 0 := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  rw [ttMonomial_div_eq_of_insert hm1 hα hr hμ hσ]
  simp [Finset.prod_eq_one]

/-- **Sharp pure-covariance interior TT rank repair** (`M ≥ 4`, `1 ≤ b.1`, `b.1 + 2 < M`):
`(v_{b-1, b, b+1} * v_{b-1, b+2}) / (v_{b-1, b+1} * v_{b-1, b, b+2}) = r b`. -/
theorem tt_interior_rank_repair (b : Fin (M - 1)) (hb1 : 1 ≤ b.1) (hb2 : b.1 + 2 < M)
    (hσ0 : σSq ⟨b.1 - 1, by omega⟩ ≠ 0) (hσ1 : σSq ⟨b.1, by omega⟩ ≠ 0)
    (hσ2 : σSq ⟨b.1 + 1, by omega⟩ ≠ 0) (hσ3 : σSq ⟨b.1 + 2, hb2⟩ ≠ 0) :
    let m0 : Fin M := ⟨b.1 - 1, by omega⟩
    let m1 : Fin M := ⟨b.1, by omega⟩
    let m2 : Fin M := ⟨b.1 + 1, by omega⟩
    let m3 : Fin M := ⟨b.1 + 2, hb2⟩
    (pureTerm C_obs {m0, m1, m2} * pureTerm C_obs {m0, m3}) /
      (pureTerm C_obs {m0, m2} * pureTerm C_obs {m0, m1, m3}) = (r b : ℝ) := by
  intro m0 m1 m2 m3
  rw [tt_obsPureTerm_triple hθ hobs (by omega) hN C_obs hC m0 m1 m2,
    tt_obsPureTerm_pair hθ hobs (by omega) hN C_obs hC m0 m3,
    tt_obsPureTerm_pair hθ hobs (by omega) hN C_obs hC m0 m2,
    tt_obsPureTerm_triple hθ hobs (by omega) hN C_obs hC m0 m1 m3]
  refine ttMonomial_ratio_eq_rank b (fun ℓ ↦ ?_) (fun p ↦ ?_) hr hμ ?_ ?_
  · have h1 := ttAlpha_sandwich b hb1 hb2 ℓ
    have h2 := ttAlpha_int_id2 b hb1 hb2 ℓ
    dsimp only at h1 h2
    change ttAlpha {m0, m1, m2} ℓ + ttAlpha {m0, m3} ℓ =
      ttAlpha {m0, m2} ℓ + ttAlpha {m0, m1, m3} ℓ + (if ℓ = b then 1 else 0)
    dsimp only [m0, m1, m2, m3]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, m0, m1, m2, m3]
    by_cases hp0 : p.1 = b.1 - 1 <;> by_cases hp1 : p.1 = b.1 <;>
      by_cases hp2 : p.1 = b.1 + 1 <;> by_cases hp3 : p.1 = b.1 + 2 <;>
      simp [hp0, hp1, hp2, hp3] <;> omega
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

/-- **Universal mean-plus-covariance TT rank estimator** (`M ≥ 3`, ALL `b : Fin (M - 1)`):
`(E[Y])^2 * v_{b, b+1} / (v_b * v_{b+1}) = r b`. -/
theorem tt_universal_mean_cov_identifiability (hM : 3 ≤ M) (i₀ : TensorIndex N)
    (b : Fin (M - 1)) (hσb : σSq ⟨b.1, by omega⟩ ≠ 0) (hσb1 : σSq ⟨b.1 + 1, by omega⟩ ≠ 0) :
    let mb : Fin M := ⟨b.1, by omega⟩
    let mb1 : Fin M := ⟨b.1 + 1, by omega⟩
    ((∫ ω, Y i₀ ω ∂P) ^ 2 * pureTerm C_obs {mb, mb1}) /
      (pureTerm C_obs {mb} * pureTerm C_obs {mb1}) = (r b : ℝ) := by
  intro mb mb1
  rw [tt_obsMean_sq hθ hobs i₀, tt_obsPureTerm_pair hθ hobs hM hN C_obs hC mb mb1,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC mb,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC mb1]
  refine ttMonomial_ratio_eq_rank b (fun ℓ ↦ ?_) (fun p ↦ ?_) hr hμ ?_ ?_
  · rw [ttAlpha_empty]
    by_cases hℓb : ℓ = b
    · rw [hℓb]
      simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, mb, mb1]
    · have hne : ℓ.1 ≠ b.1 := fun h ↦ hℓb (Fin.ext h)
      by_cases h1 : ℓ.1 + 1 = b.1
      · have h2 : ℓ.1 ≠ b.1 + 1 := by omega
        simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, mb, mb1,
          hℓb, hne, h1, h2]
      · by_cases h2 : ℓ.1 = b.1 + 1
        · have hne2 : b.1 + 1 + 1 ≠ b.1 := by omega
          simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, mb, mb1,
            hℓb, h2, hne2]
        · simp [ttAlpha_def, ttLeftMode_val, ttRightMode_val, Fin.ext_iff, mb, mb1,
            hℓb, hne, h1, h2]
  · simp only [Finset.notMem_empty, ↓reduceIte, zero_add, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, mb, mb1]
    by_cases hpb : p.1 = b.1 <;> by_cases hpb1 : p.1 = b.1 + 1 <;> simp [hpb, hpb1]
  · intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact hσb
  · intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact hσb1

end TTGenericLaws

section TTFixedCases

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Exact value of the Appendix B.1 `M = 3` formula for `r_2` (`r 1`): it equals `r 1 / r 0`. -/
theorem tt_paper_m3_r2_eq_ratio {N : Fin 3 → ℕ} {r : Fin 2 → ℕ}
    {θ : (p : Fin 3) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin 3 → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (ttRate θ) Y φ)
    (hN : ∀ m, 2 ≤ N m) (hr : ∀ ℓ, 0 < r ℓ) (hμ : ∀ m, μ m ≠ 0)
    (C_obs : Finset (Fin 3) → ℝ)
    (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P])
    (hσ0 : σSq 0 ≠ 0) (hσ1 : σSq 1 ≠ 0) (hσ2 : σSq 2 ≠ 0) :
    (pureTerm C_obs {1, 2} * pureTerm C_obs {0}) /
      (pureTerm C_obs {2} * pureTerm C_obs {0, 1}) = (r 1 : ℝ) / (r 0 : ℝ) := by
  rw [tt_obsPureTerm_pair hθ hobs le_rfl hN C_obs hC 1 2,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC 0,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC 2,
    tt_obsPureTerm_pair hθ hobs le_rfl hN C_obs hC 0 1]
  refine ttMonomial_ratio_eq_rank_div (0 : Fin 2) (1 : Fin 2) (fun ℓ ↦ ?_) (fun p ↦ ?_) hr hμ ?_ ?_
  · have hℓ : ℓ.1 = 0 ∨ ℓ.1 = 1 := by omega
    rcases hℓ with h | h <;> [have h' : ℓ = 0 := Fin.ext h; have h' : ℓ = 1 := Fin.ext h] <;>
      (subst h'; simp [ttAlpha_def, ttLeftMode_def, ttRightMode_def])
  · have hp : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 := by omega
    rcases hp with h | h | h <;> [have hp' : p = 0 := Fin.ext h;
      have hp' : p = 1 := Fin.ext h; have hp' : p = 2 := Fin.ext h] <;> (subst hp'; simp)
  · intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact hσ2
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption

/-- Sharp repair for `M = 3`, `r_2` (`r 1`): `v_{1,2} * v_0 / (v_1 * v_{0,2}) = r 1`. -/
theorem tt_m3_r2_repair {N : Fin 3 → ℕ} {r : Fin 2 → ℕ}
    {θ : (p : Fin 3) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin 3 → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (ttRate θ) Y φ)
    (hN : ∀ m, 2 ≤ N m) (hr : ∀ ℓ, 0 < r ℓ) (hμ : ∀ m, μ m ≠ 0)
    (C_obs : Finset (Fin 3) → ℝ)
    (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P])
    (hσ0 : σSq 0 ≠ 0) (hσ1 : σSq 1 ≠ 0) (hσ2 : σSq 2 ≠ 0) :
    (pureTerm C_obs {1, 2} * pureTerm C_obs {0}) /
      (pureTerm C_obs {1} * pureTerm C_obs {0, 2}) = (r 1 : ℝ) := by
  rw [tt_obsPureTerm_pair hθ hobs le_rfl hN C_obs hC 1 2,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC 0,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC 1,
    tt_obsPureTerm_pair hθ hobs le_rfl hN C_obs hC 0 2]
  refine ttMonomial_ratio_eq_rank (1 : Fin 2) (fun ℓ ↦ ?_) (fun p ↦ ?_) hr hμ ?_ ?_
  · have hℓ : ℓ.1 = 0 ∨ ℓ.1 = 1 := by omega
    rcases hℓ with h | h <;> [have h' : ℓ = 0 := Fin.ext h; have h' : ℓ = 1 := Fin.ext h] <;>
      (subst h'; simp [ttAlpha_def, ttLeftMode_def, ttRightMode_def])
  · have hp : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 := by omega
    rcases hp with h | h | h <;> [have hp' : p = 0 := Fin.ext h;
      have hp' : p = 1 := Fin.ext h; have hp' : p = 2 := Fin.ext h] <;> (subst hp'; simp)
  · intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact hσ1
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption

section M4Fixed

variable {N : Fin 4 → ℕ} {r : Fin 3 → ℕ} {θ : (p : Fin 4) → TTCoreIdx r N p → Ω → ℝ}
  {μ σSq : Fin 4 → ℝ} {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
  (hθ : IsTTPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (ttRate θ) Y φ)
  (hN : ∀ m, 2 ≤ N m) (hr : ∀ ℓ, 0 < r ℓ) (hμ : ∀ m, μ m ≠ 0) (C_obs : Finset (Fin 4) → ℝ)
  (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
    C_obs T = cov[Y i, Y j; P])
  (hσ0 : σSq 0 ≠ 0) (hσ2 : σSq 2 ≠ 0) (hσ3 : σSq 3 ≠ 0)

include hθ hobs hN hr hμ hC hσ0 hσ2 hσ3

/-- Appendix B.1 `M = 4` formula for `r_1` (`r 0`):
`v_{0,1} * v_{2,3} / (v_1 * v_{0,2,3}) = r 0`. -/
theorem tt_m4_r1_identifiability (hσ1 : σSq 1 ≠ 0) :
    (pureTerm C_obs {0, 1} * pureTerm C_obs {2, 3}) /
      (pureTerm C_obs {1} * pureTerm C_obs {0, 2, 3}) = (r 0 : ℝ) := by
  rw [tt_obsPureTerm_pair hθ hobs (by omega) hN C_obs hC 0 1,
    tt_obsPureTerm_pair hθ hobs (by omega) hN C_obs hC 2 3,
    tt_obsPureTerm_singleton hθ hobs (by omega) hN C_obs hC 1,
    tt_obsPureTerm_triple hθ hobs (by omega) hN C_obs hC 0 2 3]
  refine ttMonomial_ratio_eq_rank (0 : Fin 3) (fun ℓ ↦ ?_) (fun p ↦ ?_) hr hμ ?_ ?_
  · have hℓ : ℓ.1 = 0 ∨ ℓ.1 = 1 ∨ ℓ.1 = 2 := by omega
    rcases hℓ with h | h | h <;> [have h' : ℓ = 0 := Fin.ext h;
      have h' : ℓ = 1 := Fin.ext h; have h' : ℓ = 2 := Fin.ext h] <;>
      (subst h'; simp [ttAlpha_def, ttLeftMode_def, ttRightMode_def])
  · have hp : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 := by omega
    rcases hp with h | h | h | h <;> [have hp' : p = 0 := Fin.ext h;
      have hp' : p = 1 := Fin.ext h; have hp' : p = 2 := Fin.ext h;
      have hp' : p = 3 := Fin.ext h] <;> (subst hp'; simp)
  · intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact hσ1
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

/-- Exact value of the Appendix B.1 `M = 4` formula for `r_2` (`r 1`): it equals `r 1 / r 0`. -/
theorem tt_paper_m4_r2_eq_ratio (hσ1 : σSq 1 ≠ 0) :
    (pureTerm C_obs {1, 2} * pureTerm C_obs {0, 3}) /
      (pureTerm C_obs {2} * pureTerm C_obs {0, 1, 3}) = (r 1 : ℝ) / (r 0 : ℝ) := by
  simpa using tt_paper_interior_estimator_eq_ratio hθ hobs hN hr hμ C_obs hC (1 : Fin 3)
    (by decide) (by decide) hσ0 hσ1 hσ2 hσ3

/-- Exact value of the Appendix B.1 `M = 4` formula for `r_3` (`r 2`):
it equals `r 0`, not `r 2`. -/
theorem tt_paper_m4_r3_eq_r0 (hσ1 : σSq 1 ≠ 0) :
    (pureTerm C_obs {2, 3} * pureTerm C_obs {0, 1}) /
      (pureTerm C_obs {1} * pureTerm C_obs {0, 2, 3}) = (r 0 : ℝ) := by
  rw [mul_comm (pureTerm C_obs {2, 3}) (pureTerm C_obs {0, 1})]
  exact tt_m4_r1_identifiability hθ hobs hN hr hμ C_obs hC hσ0 hσ2 hσ3 hσ1

/-- Sharp repair for `M = 4`, `r_2` (`r 1`):
`(v_{0,1,2} * v_{0,3}) / (v_{0,2} * v_{0,1,3}) = r 1`. -/
theorem tt_m4_r2_repair (hσ1 : σSq 1 ≠ 0) :
    (pureTerm C_obs {0, 1, 2} * pureTerm C_obs {0, 3}) /
      (pureTerm C_obs {0, 2} * pureTerm C_obs {0, 1, 3}) = (r 1 : ℝ) := by
  simpa using tt_interior_rank_repair hθ hobs hN hr hμ C_obs hC (1 : Fin 3)
    (by decide) (by decide) hσ0 hσ1 hσ2 hσ3

/-- Sharp repair for `M = 4`, `r_3` (`r 2`):
`v_{2,3} * v_0 / (v_3 * v_{0,2}) = r 2`. -/
theorem tt_m4_r3_repair :
    (pureTerm C_obs {2, 3} * pureTerm C_obs {0}) /
      (pureTerm C_obs {3} * pureTerm C_obs {0, 2}) = (r 2 : ℝ) := by
  simpa using tt_right_boundary_identifiability hθ hobs hN hr hμ C_obs hC (M := 4) le_rfl
    hσ0 hσ2 hσ3

end M4Fixed

end TTFixedCases

end Papers.arxiv_2510_14523
