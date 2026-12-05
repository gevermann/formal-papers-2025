module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12579.Defs
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Complexity.Classes.SharpP.ApproximateCounting
public import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Finset.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Granularity and Classical-Hardness Reduction (Section 6.1)

This module formalizes Section 6.1 (`main.tex:906-1015`) of Bravyi–Gosset–Havlicek–Schatzki
(`arXiv:2501.12579`):

* Column-sampling granularity `γ = 1` (`main.tex:922-924`).
* The dummy zero-algorithm lower bound `|{x : P(x) = 0}| / |Ω| ≥ 1 - 1 / γ` (`main.tex:1005-1013`).
* **Lemma 4 (`lemma:david`, `main.tex:930-981`)**: both the pure quantitative rounding theorem
  (`granular_rounding_recovery`, proving `Eq. ScapT` and `Eq. P_2`) and the full
  `Cslib.Complexity` `BPP^{NP}` oracle reduction (`lemma_david_bpp_np`) built directly on
  Stockmeyer's approximate counting (`Cslib.Complexity.SharpP.exists_approxCount_SAT`).
* **Conjecture 1 (`main.tex:983-986`)** (`QuantumAdvantageConjecture`) and the conditional
  implication from granularity and average-case hardness outside `BPP^{NP}` to hardness of
  classical `BPP` sampling (`main.tex:987-1003`).

## Main definitions

* `l1Dist`: `ℓ₁` (total variation) distance `‖P₀ - P₁‖₁ = ∑ x, |P₀(x) - P₁(x)|`.
* `roundNatDiv`: nearest-integer rounding `(2 * a + b) / (2 * b)` of a rational `a / b`.
* `PHDoesNotCollapse`: non-collapse of the polynomial hierarchy (`∀ k, Σₖ ≠ PH`).
* `QuantumAdvantageConjecture`: **Conjecture 1 (`main.tex:983-986`)**.

## Main results

* `colSamplingPMF_isGranularWith_one`, `colSamplingPMF_isGranular`: `P_λ` has granularity `1`.
* `granular_zero_set_card_ge`: zero-set density `≥ 1 - 1 / γ` (`main.tex:1005-1013`).
* `granular_markov_good_set`, `granular_rounding_recovery`: `Eq. ScapT` and `Eq. P_2` of Lemma 4.
* `lemma_david_bpp_np`: **Lemma 4 (`lemma:david`, `main.tex:930-981`)** — full `BPP^{NP}` oracle
  algorithm recovering exact `k(x)` with `P₀(x) = γ k(x) / |Ω|` on `≥ max(0, 1 - 20 ε)` fraction
  of `Ω` with error probability `≤ 2^{-|enc(a, x)|}`.
* `no_classical_bpp_sampler_of_granular_and_hard`: conditional classical sampling hardness
  (`main.tex:987-1003`).
-/

public section

namespace Papers.arxiv_2501_12579

open scoped BigOperators
open Finset Turing.MultiTapeTM Cslib Cslib.BitString Cslib.Complexity

/-! ### Part 1: Total variation distance, column granularity, and zero-set bound -/

/-- The `ℓ₁` distance `‖P₀ - P₁‖₁ = ∑_{x ∈ Ω} |P₀(x) - P₁(x)|` between two probability
distributions on a finite sample space `Ω` (`main.tex:908`). -/
noncomputable def l1Dist {Ω : Type*} [Fintype Ω] (P₀ P₁ : PMF Ω) : ℝ :=
  ∑ x : Ω, |(P₀ x).toReal - (P₁ x).toReal|

theorem l1Dist_eq_sum {Ω : Type*} [Fintype Ω] (P₀ P₁ : PMF Ω) :
    l1Dist P₀ P₁ = ∑ x : Ω, |(P₀ x).toReal - (P₁ x).toReal| := by rfl

theorem l1Dist_nonneg {Ω : Type*} [Fintype Ω] (P₀ P₁ : PMF Ω) : 0 ≤ l1Dist P₀ P₁ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sum_pmf_toReal_eq_one {Ω : Type*} [Fintype Ω] (P : PMF Ω) :
    ∑ x : Ω, (P x).toReal = 1 := by
  have hsum : ∑ x : Ω, P x = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _), P.tsum_coe]
  have hne : ∀ x ∈ (Finset.univ : Finset Ω), P x ≠ ⊤ := fun x _ => P.apply_ne_top x
  have h1 := ENNReal.toReal_sum hne
  rw [hsum, ENNReal.toReal_one] at h1
  exact h1.symm

/-- **Column sampling granularity (`main.tex:922-924`)**: the column sampling distribution
`P_λ(g) = χ_λ(g)² / n!` on `Sₙ` has granularity `γ = 1`. -/
theorem colSamplingPMF_isGranularWith_one {n : ℕ} (lam : n.Partition) :
    IsGranularWith (colSamplingPMF lam) 1 := by
  rw [isGranularWith_iff]
  refine ⟨le_rfl, fun g => ⟨(TauCeti.spechtChar lam g) ^ 2, ?_⟩⟩
  rw [colSamplingPMF_apply_toReal, Fintype.card_perm, Fintype.card_fin]
  push_cast
  ring

theorem colSamplingPMF_isGranular {n : ℕ} (lam : n.Partition) :
    IsGranular (colSamplingPMF lam) :=
  (isGranular_iff _).mpr ⟨1, colSamplingPMF_isGranularWith_one lam⟩

/-- **Dummy zero-algorithm bound (`main.tex:1005-1013`)**: for any probability distribution `P`
with granularity `γ ≥ 1` on a nonempty finite set `Ω`, the zero set `S = {x ∈ Ω : P(x) = 0}`
satisfies `|S| / |Ω| ≥ 1 - 1 / γ`. -/
theorem granular_zero_set_card_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : PMF Ω} {γ : ℝ}
    (hP : IsGranularWith P γ) :
    ((Finset.univ.filter fun x : Ω => (P x).toReal = 0).card : ℝ) / (Fintype.card Ω : ℝ) ≥
      1 - 1 / γ := by
  classical
  rcases (isGranularWith_iff P γ).mp hP with ⟨hγ1, hk⟩
  have hγ_pos : (0 : ℝ) < γ := lt_of_lt_of_le zero_lt_one hγ1
  have hN_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let S : Finset Ω := Finset.univ.filter fun x => (P x).toReal = 0
  have hge_nz : ∀ x ∈ Sᶜ, γ / (Fintype.card Ω : ℝ) ≤ (P x).toReal := by
    intro x hx
    have hne : (P x).toReal ≠ 0 := by
      simpa [S, Finset.mem_compl, Finset.mem_filter] using hx
    rcases hk x with ⟨k, hkx⟩
    have hnn : 0 ≤ (P x).toReal := ENNReal.toReal_nonneg
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have hpos : 0 < (P x).toReal := lt_of_le_of_ne hnn hne.symm
      rw [hkx] at hpos
      have hmul : 0 < γ * (k : ℝ) := by
        have := mul_pos hpos hN_pos
        rwa [div_mul_cancel₀ _ hN_pos.ne'] at this
      exact pos_of_mul_pos_right hmul hγ_pos.le
    have hk_ge1 : (1 : ℤ) ≤ k := by
      have : (0 : ℤ) < k := by exact_mod_cast hk_pos
      omega
    have hk_ge1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    rw [hkx]
    have h1 : γ * 1 ≤ γ * (k : ℝ) := mul_le_mul_of_nonneg_left hk_ge1R hγ_pos.le
    rw [mul_one] at h1
    exact div_le_div_of_nonneg_right h1 hN_pos.le
  have hsum_le : (Sᶜ.card : ℝ) * (γ / (Fintype.card Ω : ℝ)) ≤ 1 := by
    calc (Sᶜ.card : ℝ) * (γ / (Fintype.card Ω : ℝ))
        = ∑ _x ∈ Sᶜ, (γ / (Fintype.card Ω : ℝ)) := by simp
      _ ≤ ∑ x ∈ Sᶜ, (P x).toReal := Finset.sum_le_sum hge_nz
      _ ≤ ∑ x : Ω, (P x).toReal := Finset.sum_le_univ_sum_of_nonneg (fun _ => ENNReal.toReal_nonneg)
      _ = 1 := sum_pmf_toReal_eq_one P
  have hSc : (Sᶜ.card : ℝ) = (Fintype.card Ω : ℝ) - (S.card : ℝ) := by
    have h1 : S.card + Sᶜ.card = Fintype.card Ω := by
      rw [Finset.card_add_card_compl]
    have h2 : (S.card : ℝ) + (Sᶜ.card : ℝ) = (Fintype.card Ω : ℝ) := by exact_mod_cast h1
    linarith
  rw [hSc] at hsum_le
  have hdiv : ((Fintype.card Ω : ℝ) - (S.card : ℝ)) / (Fintype.card Ω : ℝ) ≤ 1 / γ := by
    rw [le_div_iff₀ hγ_pos]
    calc ((Fintype.card Ω : ℝ) - (S.card : ℝ)) / (Fintype.card Ω : ℝ) * γ
        = ((Fintype.card Ω : ℝ) - (S.card : ℝ)) * (γ / (Fintype.card Ω : ℝ)) := by ring
      _ ≤ 1 := hsum_le
  rw [sub_div, div_self hN_pos.ne'] at hdiv
  linarith

/-! ### Part 2: Quantitative Markov & rounding core of Lemma 4 (`Eq. ScapT`, `Eq. P_2`) -/

/-- Exact integer rounding of a nonnegative rational `a / b`: `(2 * a + b) / (2 * b)`. -/
def roundNatDiv (a b : ℕ) : ℕ :=
  (2 * a + b) / (2 * b)

theorem roundNatDiv_eq_of_abs_sub_lt_half {a b k : ℕ} (hb : 0 < b)
    (hdist : |(a : ℝ) / (b : ℝ) - (k : ℝ)| < 1 / 2) :
    roundNatDiv a b = k := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [abs_lt] at hdist
  have hlo : (k : ℝ) - 1 / 2 < (a : ℝ) / (b : ℝ) := by linarith
  have hhi : (a : ℝ) / (b : ℝ) < (k : ℝ) + 1 / 2 := by linarith
  have hlo' : 2 * (k : ℝ) * (b : ℝ) < 2 * (a : ℝ) + (b : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hlo hbR
    rw [div_mul_cancel₀ _ hbR.ne'] at h1
    linarith
  have hhi' : 2 * (a : ℝ) + (b : ℝ) < 2 * ((k : ℝ) + 1) * (b : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hhi hbR
    rw [div_mul_cancel₀ _ hbR.ne'] at h1
    linarith
  have hloN : 2 * b * k < 2 * a + b := by
    have : ((2 * b * k : ℕ) : ℝ) < ((2 * a + b : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hhiN : 2 * a + b < 2 * b * (k + 1) := by
    have : ((2 * a + b : ℕ) : ℝ) < ((2 * b * (k + 1) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  unfold roundNatDiv
  have h2b : 0 < 2 * b := by omega
  have h1 : k ≤ (2 * a + b) / (2 * b) := (Nat.le_div_iff_mul_le h2b).mpr (by rw [mul_comm]; omega)
  have h2 : (2 * a + b) / (2 * b) < k + 1 :=
    (Nat.div_lt_iff_lt_mul h2b).mpr (by rw [mul_comm (k + 1)]; exact hhiN)
  omega

/-- **Markov & union bound (`Eq. ScapT`, `main.tex:946-958`)**: for `P₀, P₁ : PMF Ω` with
`‖P₀ - P₁‖₁ ≤ ε` (`0 < ε`), the sets `S = {x | P₀(x) ≤ 1 / (10 N ε)}` and
`T = {x | |P₀(x) - P₁(x)| ≤ 1 / (10 N)}` satisfy `|S ∩ T| ≥ (1 - 20 ε) N`. -/
theorem granular_markov_good_set {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (P₀ P₁ : PMF Ω) {ε : ℝ} (hε : 0 < ε) (hl1 : l1Dist P₀ P₁ ≤ ε) :
    let N : ℝ := (Fintype.card Ω : ℝ)
    let S : Finset Ω := Finset.univ.filter fun x => (P₀ x).toReal ≤ 1 / (10 * N * ε)
    let T : Finset Ω := Finset.univ.filter fun x => |(P₀ x).toReal - (P₁ x).toReal| ≤ 1 / (10 * N)
    (1 - 20 * ε) * N ≤ ((S ∩ T).card : ℝ) := by
  classical
  intro N S T
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hSc_le : (Sᶜ.card : ℝ) ≤ 10 * ε * N := by
    have hgt : ∀ x ∈ Sᶜ, 1 / (10 * N * ε) ≤ (P₀ x).toReal := by
      intro x hx
      have hnot : ¬ (P₀ x).toReal ≤ 1 / (10 * N * ε) := by
        simpa [S, Finset.mem_compl, Finset.mem_filter] using hx
      exact le_of_lt (lt_of_not_ge hnot)
    have hsum : (Sᶜ.card : ℝ) * (1 / (10 * N * ε)) ≤ 1 := by
      calc (Sᶜ.card : ℝ) * (1 / (10 * N * ε))
          = ∑ _x ∈ Sᶜ, (1 / (10 * N * ε)) := by simp
        _ ≤ ∑ x ∈ Sᶜ, (P₀ x).toReal := Finset.sum_le_sum hgt
        _ ≤ ∑ x : Ω, (P₀ x).toReal :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => ENNReal.toReal_nonneg)
        _ = 1 := sum_pmf_toReal_eq_one P₀
    have hden : 0 < 10 * N * ε := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsum hden.le
    rw [mul_assoc, one_div_mul_cancel hden.ne', mul_one, one_mul] at hmul
    linarith
  have hTc_le : (Tᶜ.card : ℝ) ≤ 10 * ε * N := by
    have hgt : ∀ x ∈ Tᶜ, 1 / (10 * N) ≤ |(P₀ x).toReal - (P₁ x).toReal| := by
      intro x hx
      have hnot : ¬ |(P₀ x).toReal - (P₁ x).toReal| ≤ 1 / (10 * N) := by
        simpa [T, Finset.mem_compl, Finset.mem_filter] using hx
      exact le_of_lt (lt_of_not_ge hnot)
    have hsum : (Tᶜ.card : ℝ) * (1 / (10 * N)) ≤ ε := by
      calc (Tᶜ.card : ℝ) * (1 / (10 * N))
          = ∑ _x ∈ Tᶜ, (1 / (10 * N)) := by simp
        _ ≤ ∑ x ∈ Tᶜ, |(P₀ x).toReal - (P₁ x).toReal| := Finset.sum_le_sum hgt
        _ ≤ ∑ x : Ω, |(P₀ x).toReal - (P₁ x).toReal| :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
        _ = l1Dist P₀ P₁ := rfl
        _ ≤ ε := hl1
    have hden : 0 < 10 * N := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsum hden.le
    rw [mul_assoc, one_div_mul_cancel hden.ne', mul_one] at hmul
    linarith
  have hunion : ((S ∩ T)ᶜ.card : ℝ) ≤ (Sᶜ.card : ℝ) + (Tᶜ.card : ℝ) := by
    have h1 : (S ∩ T)ᶜ.card ≤ Sᶜ.card + Tᶜ.card := by
      rw [Finset.compl_inter]
      exact Finset.card_union_le Sᶜ Tᶜ
    exact_mod_cast h1
  have hcompl : ((S ∩ T).card : ℝ) + ((S ∩ T)ᶜ.card : ℝ) = N := by
    have h1 : (S ∩ T).card + (S ∩ T)ᶜ.card = Fintype.card Ω := Finset.card_add_card_compl _
    dsimp only [N]
    exact_mod_cast h1
  linarith

/-- **Quantitative core of Lemma 4 (`Eq. P_2` and nearest-integer recovery, `main.tex:962-980`)**:
given a granular distribution `P₀` (granularity `γ ≥ 1`), `P₁` within `ℓ₁`-distance `ε > 0`, and
any multiplicative `(1 ± ε)`-approximation `P₂` to `P₁`, rounding `(N / γ) · P₂(x)` recovers the
exact integer `k(x)` with `P₀(x) = γ k(x) / N` on at least `max(0, 1 - 20 ε) · N` points of `Ω`. -/
theorem granular_rounding_recovery {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P₀ P₁ : PMF Ω} {γ ε : ℝ} (hP₀ : IsGranularWith P₀ γ) (hε : 0 < ε)
    (hl1 : l1Dist P₀ P₁ ≤ ε) {P₂ : Ω → ℝ}
    (hP₂ : ∀ x : Ω, |P₂ x - (P₁ x).toReal| ≤ ε * (P₁ x).toReal) :
    let N : ℝ := (Fintype.card Ω : ℝ)
    ∃ G : Finset Ω,
      max 0 (1 - 20 * ε) * N ≤ (G.card : ℝ) ∧
      ∀ x ∈ G,
        |P₂ x - (P₀ x).toReal| ≤ 1 / (3 * N) ∧
        (P₀ x).toReal = γ * (round (N / γ * P₂ x) : ℝ) / N := by
  classical
  intro N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  rcases (isGranularWith_iff P₀ γ).mp hP₀ with ⟨hγ1, hk⟩
  have hγ_pos : (0 : ℝ) < γ := lt_of_lt_of_le zero_lt_one hγ1
  by_cases hbig : 1 ≤ 20 * ε
  · refine ⟨∅, ?_, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    have hmax : max 0 (1 - 20 * ε) = 0 := max_eq_left (by linarith)
    simp [hmax]
  · have hε_lt1 : ε < 1 := by linarith
    let S : Finset Ω := Finset.univ.filter fun x => (P₀ x).toReal ≤ 1 / (10 * N * ε)
    let T : Finset Ω := Finset.univ.filter fun x => |(P₀ x).toReal - (P₁ x).toReal| ≤ 1 / (10 * N)
    refine ⟨S ∩ T, ?_, fun x hx => ?_⟩
    · have hmax : max 0 (1 - 20 * ε) = 1 - 20 * ε := max_eq_right (by linarith)
      rw [hmax]
      exact granular_markov_good_set P₀ P₁ hε hl1
    · rcases Finset.mem_inter.mp hx with ⟨hxS, hxT⟩
      have hS : (P₀ x).toReal ≤ 1 / (10 * N * ε) := (Finset.mem_filter.mp hxS).2
      have hT : |(P₀ x).toReal - (P₁ x).toReal| ≤ 1 / (10 * N) := (Finset.mem_filter.mp hxT).2
      have hP1_le : (P₁ x).toReal ≤ 1 / (5 * N * ε) := by
        have hdiff : (P₁ x).toReal - (P₀ x).toReal ≤ 1 / (10 * N) :=
          le_trans (le_abs_self _) (by rwa [abs_sub_comm])
        have hinv : 1 / (10 * N) ≤ 1 / (10 * N * ε) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        have hsum : 1 / (10 * N * ε) + 1 / (10 * N * ε) = 1 / (5 * N * ε) := by field_simp; ring
        linarith
      have hP2_P1 : |P₂ x - (P₁ x).toReal| ≤ 1 / (5 * N) := by
        calc |P₂ x - (P₁ x).toReal|
            ≤ ε * (P₁ x).toReal := hP₂ x
          _ ≤ ε * (1 / (5 * N * ε)) := mul_le_mul_of_nonneg_left hP1_le hε.le
          _ = 1 / (5 * N) := by field_simp
      have hP2_P0 : |P₂ x - (P₀ x).toReal| ≤ 1 / (3 * N) := by
        have htri : |P₂ x - (P₀ x).toReal| ≤
            |P₂ x - (P₁ x).toReal| + |(P₀ x).toReal - (P₁ x).toReal| := by
          have := abs_sub_le (P₂ x) (P₁ x).toReal (P₀ x).toReal
          rwa [abs_sub_comm (P₁ x).toReal (P₀ x).toReal] at this
        have h310 : 1 / (5 * N) + 1 / (10 * N) ≤ 1 / (3 * N) := by
          have h1 : 1 / (5 * N) + 1 / (10 * N) = 3 / (10 * N) := by field_simp; ring
          rw [h1]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
      refine ⟨hP2_P0, ?_⟩
      rcases hk x with ⟨k, hkx⟩
      have hdist_k : |N / γ * P₂ x - (k : ℝ)| < 1 / 2 := by
        have heq : N / γ * P₂ x - (k : ℝ) = (N / γ) * (P₂ x - (P₀ x).toReal) := by
          rw [hkx]; dsimp only [N]; field_simp
        rw [heq, abs_mul, abs_of_pos (div_pos hN_pos hγ_pos)]
        calc (N / γ) * |P₂ x - (P₀ x).toReal|
            ≤ (N / γ) * (1 / (3 * N)) := mul_le_mul_of_nonneg_left hP2_P0 (by positivity)
          _ = 1 / (3 * γ) := by field_simp
          _ ≤ 1 / 3 := by
              apply one_div_le_one_div_of_le (by positivity)
              linarith
          _ < 1 / 2 := by norm_num
      have hround : round (N / γ * P₂ x) = k := by
        rw [round_eq]
        have h1 := (abs_lt.mp hdist_k).1
        have h2 := (abs_lt.mp hdist_k).2
        have hfl : Int.floor (N / γ * P₂ x + 1 / 2) = k :=
          Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        exact hfl
      rw [hround, hkx]

/-! ### Part 3: Full `BPP^{NP}` Lemma 4 via Stockmeyer's approximate counting (`main.tex:930-981`)
-/

/-- **Lemma 4 (`lemma:david`, `main.tex:930-981`)**:
Let `P₀` be a family of granular distributions over finite sample spaces `Ω a ⊆ β` with rational
granularity `γ a = γNum a / γDen a ≥ 1` and sample-space size `N a = (Ω a).card` computable in
polynomial time, and let `S` be an efficient classical (`BPP`) sampler using `m a` uniform coins
whose induced distribution `P₁ a` satisfies `‖P₀ a - P₁ a‖₁ ≤ ε a` for an inverse-polynomial
tolerance `ε a ≥ 1 / q(|enc(a, x)|)`.

Then there exists a **`BPP^{NP}` algorithm** (`ComputableInPolyTimeWithOracle (encCNF '' SAT)`
with polynomially many random bits `ℓ`) that takes `(a, x)` and outputs an integer `k(x) : ℕ`
such that on at least `max(0, 1 - 20 ε a)` fraction of `x ∈ Ω a`, `P₀(x) = γ · k(x) / |Ω a|`
holds with failure probability at most `2^{-|enc(a, x)|}`. -/
theorem lemma_david_bpp_np {α β : Type} [BEq β] [LawfulBEq β]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (Ω : α → Finset β) (hΩ_ne : ∀ a, (Ω a).Nonempty)
    (P₀ : (a : α) → PMF (Ω a)) (P₁ : (a : α) → PMF (Ω a))
    (γNum γDen : α → ℕ) (hγDen_pos : ∀ a, 0 < γDen a) (hγ_ge : ∀ a, γDen a ≤ γNum a)
    (hγNum_poly : ComputableInPolyTime γNum encA encNat)
    (hγDen_poly : ComputableInPolyTime γDen encA encNat)
    (hN_poly : ComputableInPolyTime (fun a => (Ω a).card) encA encNat)
    (hgran : ∀ a, IsGranularWith (P₀ a) ((γNum a : ℝ) / (γDen a : ℝ)))
    (ε : α → ℝ) (hε_pos : ∀ a, 0 < ε a)
    (q : Polynomial ℕ) (hq_ne : ∀ n, q.eval n ≠ 0)
    (hq_le : ∀ a (x : β), (1 : ℝ) / ((q.eval (encPair encA encB (a, x)).length : ℕ) : ℝ) ≤ ε a)
    (S : α × List Bool → β) (m : α → ℕ)
    (hS_poly : ComputableInPolyTime S (encPair encA encBits) encB)
    (hm_poly : ComputableInPolyTime m encA encUnary)
    (hP₁_eq : ∀ a (x : Ω a),
      (P₁ a x).toReal =
        (acceptCount (fun p : (α × β) × List Bool => S (p.1.1, p.2) == p.1.2)
          (a, x.1) (m a) : ℝ) / (2 ^ m a : ℝ))
    (hl1 : ∀ a, l1Dist (P₀ a) (P₁ a) ≤ ε a) :
    ∃ (ℓ : Polynomial ℕ) (K : (α × β) × List Bool → ℕ),
      ComputableInPolyTimeWithOracle (encCNF '' SAT) K (encPair (encPair encA encB) encBits)
        encNat ∧
      ∀ a : α,
        ∃ G : Finset (Ω a),
          max 0 (1 - 20 * ε a) * ((Ω a).card : ℝ) ≤ (G.card : ℝ) ∧
          ∀ x ∈ G,
            dens {r : BitString (ℓ.eval (encPair encA encB (a, x.1)).length) |
              (P₀ a x).toReal ≠
                ((γNum a : ℝ) / (γDen a : ℝ)) * (K ((a, x.1), List.ofFn r) : ℝ) /
                  ((Ω a).card : ℝ)} ≤
              (2 ^ (encPair encA encB (a, x.1)).length)⁻¹ := by
  classical
  let encAB := encPair encA encB
  let V : (α × β) × List Bool → Bool := fun p => S (p.1.1, p.2) == p.1.2
  have hV_poly : ComputableInPolyTime V (encPair encAB encBits) encBool := by
    have hS' : ComputableInPolyTime (fun p : (α × β) × List Bool => S (p.1.1, p.2))
        (encPair encAB encBits) encB :=
      hS_poly.comp (((ComputableInPolyTime.fst encA encB).comp
        (ComputableInPolyTime.fst encAB encBits)).prod (ComputableInPolyTime.snd encAB encBits))
    have hx' : ComputableInPolyTime (fun p : (α × β) × List Bool => p.1.2)
        (encPair encAB encBits) encB :=
      (ComputableInPolyTime.snd encA encB).comp (ComputableInPolyTime.fst encAB encBits)
    exact ComputableInPolyTime.beq hS' hx'
  have hm_AB : ComputableInPolyTime (fun p : α × β => m p.1) encAB encUnary :=
    hm_poly.comp (ComputableInPolyTime.fst encA encB)
  let f : α × β → ℕ := fun p => acceptCount V p (m p.1)
  have hf_sharpP : f ∈ SharpP encAB := mem_SharpP_of_polyTime_length hV_poly hm_AB
  obtain ⟨ℓ, E, hE_oracle, hE_acc⟩ := SharpP.exists_approxCount_SAT hf_sharpP q hq_ne
  -- Polynomial-time post-processing: round `(N * γDen * E) / (γNum * 2^m)` via `roundNatDiv`.
  let post : ((α × β) × List Bool) → ℕ → ℕ := fun inp est =>
    let a := inp.1.1
    roundNatDiv ((Ω a).card * γDen a * est) (γNum a * 2 ^ m a)
  have hpost_poly : ComputableInPolyTime (fun p : ((α × β) × List Bool) × ℕ => post p.1 p.2)
      (encPair (encPair encAB encBits) encNat) encNat := by
    let encIn := encPair (encPair encAB encBits) encNat
    have ha : ComputableInPolyTime (fun p : ((α × β) × List Bool) × ℕ => p.1.1.1) encIn encA :=
      (ComputableInPolyTime.fst encA encB).comp
        ((ComputableInPolyTime.fst encAB encBits).comp (ComputableInPolyTime.fst _ _))
    have hN : ComputableInPolyTime (fun p : ((α × β) × List Bool) × ℕ => (Ω p.1.1.1).card)
        encIn encNat := hN_poly.comp ha
    have hγD : ComputableInPolyTime (fun p : ((α × β) × List Bool) × ℕ => γDen p.1.1.1)
        encIn encNat := hγDen_poly.comp ha
    have hγN : ComputableInPolyTime (fun p : ((α × β) × List Bool) × ℕ => γNum p.1.1.1)
        encIn encNat := hγNum_poly.comp ha
    have h2m : ComputableInPolyTime (fun p : ((α × β) × List Bool) × ℕ => 2 ^ m p.1.1.1)
        encIn encNat := ComputableInPolyTime.binary_two_pow.comp (hm_poly.comp ha)
    have hest : ComputableInPolyTime (fun p : ((α × β) × List Bool) × ℕ => p.2) encIn encNat :=
      ComputableInPolyTime.snd _ _
    have hA : ComputableInPolyTime
        (fun p : ((α × β) × List Bool) × ℕ => (Ω p.1.1.1).card * γDen p.1.1.1 * p.2)
        encIn encNat :=
      (ComputableInPolyTime.binary_mul.comp
        (((ComputableInPolyTime.binary_mul.comp (hN.prod hγD)).of_enc_eq fun _ => rfl).prod
          hest)).of_enc_eq fun _ => rfl
    have hB : ComputableInPolyTime
        (fun p : ((α × β) × List Bool) × ℕ => γNum p.1.1.1 * 2 ^ m p.1.1.1) encIn encNat :=
      (ComputableInPolyTime.binary_mul.comp (hγN.prod h2m)).of_enc_eq fun _ => rfl
    have h2A : ComputableInPolyTime
        (fun p : ((α × β) × List Bool) × ℕ =>
          2 * ((Ω p.1.1.1).card * γDen p.1.1.1 * p.2)) encIn encNat :=
      (ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.const 2).prod hA)).of_enc_eq fun _ => rfl
    have hnum : ComputableInPolyTime
        (fun p : ((α × β) × List Bool) × ℕ =>
          2 * ((Ω p.1.1.1).card * γDen p.1.1.1 * p.2) + γNum p.1.1.1 * 2 ^ m p.1.1.1)
        encIn encNat :=
      ComputableInPolyTime.binary_add' h2A hB
    have hden : ComputableInPolyTime
        (fun p : ((α × β) × List Bool) × ℕ => 2 * (γNum p.1.1.1 * 2 ^ m p.1.1.1))
        encIn encNat :=
      (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hB)).of_enc_eq
        fun _ => rfl
    exact (ComputableInPolyTime.binary_div' hnum hden).of_enc_eq fun _ => rfl
  let K : (α × β) × List Bool → ℕ := fun inp => post inp (E inp)
  have hK_oracle : ComputableInPolyTimeWithOracle (encCNF '' SAT) K
      (encPair encAB encBits) encNat :=
    hE_oracle.map_with hpost_poly
  refine ⟨ℓ, K, hK_oracle, fun a => ?_⟩
  have : Nonempty (Ω a) := (hΩ_ne a).to_subtype
  have hcard_eq : Fintype.card (Ω a) = (Ω a).card := Fintype.card_coe (Ω a)
  let N : ℝ := ((Ω a).card : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hΩ_ne a).card_pos
  let γ : ℝ := (γNum a : ℝ) / (γDen a : ℝ)
  have hγDen_posR : (0 : ℝ) < (γDen a : ℝ) := Nat.cast_pos.mpr (hγDen_pos a)
  have hγNum_pos : 0 < γNum a := lt_of_lt_of_le (hγDen_pos a) (hγ_ge a)
  have hγ1 : 1 ≤ γ := by
    rw [le_div_iff₀ hγDen_posR, one_mul]
    exact_mod_cast hγ_ge a
  have hγ_pos : (0 : ℝ) < γ := lt_of_lt_of_le zero_lt_one hγ1
  by_cases hbig : 1 ≤ 20 * ε a
  · refine ⟨∅, ?_, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    have hmax : max 0 (1 - 20 * ε a) = 0 := max_eq_left (by linarith)
    simp [hmax]
  · have hε_lt1 : ε a < 1 := by linarith
    let Sset : Finset (Ω a) := Finset.univ.filter fun x =>
      (P₀ a x).toReal ≤ 1 / (10 * (Fintype.card (Ω a) : ℝ) * ε a)
    let Tset : Finset (Ω a) := Finset.univ.filter fun x =>
      |(P₀ a x).toReal - (P₁ a x).toReal| ≤ 1 / (10 * (Fintype.card (Ω a) : ℝ))
    refine ⟨Sset ∩ Tset, ?_, fun x hx => ?_⟩
    · have hmax : max 0 (1 - 20 * ε a) = 1 - 20 * ε a := max_eq_right (by linarith)
      rw [hmax, ← hcard_eq]
      exact granular_markov_good_set (P₀ a) (P₁ a) (hε_pos a) (hl1 a)
    · -- On `x ∈ Sset ∩ Tset`, whenever Stockmeyer succeeds, `K` outputs the exact integer `k(x)`.
      have hsub :
          ({r : BitString (ℓ.eval (encAB (a, x.1)).length) |
            (P₀ a x).toReal ≠ γ * (K ((a, x.1), List.ofFn r) : ℝ) / N} : Finset _) ⊆
          ({r : BitString (ℓ.eval (encAB (a, x.1)).length) |
            (f (a, x.1) : ℚ) / q.eval (encAB (a, x.1)).length <
              |(E ((a, x.1), List.ofFn r) : ℚ) - f (a, x.1)|} : Finset _) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        by_contra hgood_r
        push Not at hgood_r
        apply hr
        -- Cast the rational Stockmeyer accuracy bound into `ℝ`.
        have hgood_R :
            |(E ((a, x.1), List.ofFn r) : ℝ) - (f (a, x.1) : ℝ)| ≤
              (f (a, x.1) : ℝ) / ((q.eval (encAB (a, x.1)).length : ℕ) : ℝ) := by
          have hcast := (Rat.cast_le (K := ℝ)).mpr hgood_r
          simpa using hcast
        let P2r : ℝ := (E ((a, x.1), List.ofFn r) : ℝ) / (2 ^ m a : ℝ)
        have h2m_pos : (0 : ℝ) < (2 ^ m a : ℝ) := by positivity
        have hP2_P1_rel : |P2r - (P₁ a x).toReal| ≤ ε a * (P₁ a x).toReal := by
          have hP1x : (P₁ a x).toReal = (f (a, x.1) : ℝ) / (2 ^ m a : ℝ) := hP₁_eq a x
          rw [hP1x]
          have hdiff : P2r - (f (a, x.1) : ℝ) / (2 ^ m a : ℝ) =
              ((E ((a, x.1), List.ofFn r) : ℝ) - (f (a, x.1) : ℝ)) / (2 ^ m a : ℝ) := by
            dsimp only [P2r]; ring
          rw [hdiff, abs_div, abs_of_pos h2m_pos]
          calc |(E ((a, x.1), List.ofFn r) : ℝ) - (f (a, x.1) : ℝ)| / (2 ^ m a : ℝ)
              ≤ ((f (a, x.1) : ℝ) / ((q.eval (encAB (a, x.1)).length : ℕ) : ℝ)) /
                  (2 ^ m a : ℝ) :=
                div_le_div_of_nonneg_right hgood_R h2m_pos.le
            _ = (1 / ((q.eval (encAB (a, x.1)).length : ℕ) : ℝ)) *
                  ((f (a, x.1) : ℝ) / (2 ^ m a : ℝ)) := by
                ring
            _ ≤ ε a * ((f (a, x.1) : ℝ) / (2 ^ m a : ℝ)) :=
                mul_le_mul_of_nonneg_right (hq_le a x.1) (by positivity)
        rcases Finset.mem_inter.mp hx with ⟨hxS, hxT⟩
        have hS : (P₀ a x).toReal ≤ 1 / (10 * N * ε a) := by
          have := (Finset.mem_filter.mp hxS).2; rwa [hcard_eq] at this
        have hT : |(P₀ a x).toReal - (P₁ a x).toReal| ≤ 1 / (10 * N) := by
          have := (Finset.mem_filter.mp hxT).2; rwa [hcard_eq] at this
        have hP1_le : (P₁ a x).toReal ≤ 1 / (5 * N * ε a) := by
          have hdiff : (P₁ a x).toReal - (P₀ a x).toReal ≤ 1 / (10 * N) :=
            le_trans (le_abs_self _) (by rwa [abs_sub_comm])
          have hinv : 1 / (10 * N) ≤ 1 / (10 * N * ε a) := by
            have hεa : 0 < ε a := hε_pos a
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          have hsum : 1 / (10 * N * ε a) + 1 / (10 * N * ε a) = 1 / (5 * N * ε a) := by
            field_simp [hε_pos a |>.ne']; ring
          linarith
        have hP2_P1 : |P2r - (P₁ a x).toReal| ≤ 1 / (5 * N) := by
          calc |P2r - (P₁ a x).toReal|
              ≤ ε a * (P₁ a x).toReal := hP2_P1_rel
            _ ≤ ε a * (1 / (5 * N * ε a)) := mul_le_mul_of_nonneg_left hP1_le (hε_pos a).le
            _ = 1 / (5 * N) := by field_simp [(hε_pos a).ne']
        have hP2_P0 : |P2r - (P₀ a x).toReal| ≤ 1 / (3 * N) := by
          have htri : |P2r - (P₀ a x).toReal| ≤
              |P2r - (P₁ a x).toReal| + |(P₀ a x).toReal - (P₁ a x).toReal| := by
            have := abs_sub_le P2r (P₁ a x).toReal (P₀ a x).toReal
            rwa [abs_sub_comm (P₁ a x).toReal (P₀ a x).toReal] at this
          have h310 : 1 / (5 * N) + 1 / (10 * N) ≤ 1 / (3 * N) := by
            have h1 : 1 / (5 * N) + 1 / (10 * N) = 3 / (10 * N) := by field_simp; ring
            rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          linarith
        rcases ((isGranularWith_iff (P₀ a) γ).mp (hgran a)).2 x with ⟨kZ, hkZ⟩
        rw [hcard_eq] at hkZ
        have hkZ_nn : 0 ≤ kZ := by
          have hnn : 0 ≤ (P₀ a x).toReal := ENNReal.toReal_nonneg
          rw [hkZ] at hnn
          have h1 : 0 ≤ γ * (kZ : ℝ) := by
            have := mul_nonneg hnn hN_pos.le
            rwa [div_mul_cancel₀ _ hN_pos.ne'] at this
          have h2 : (0 : ℝ) ≤ (kZ : ℝ) := nonneg_of_mul_nonneg_right h1 hγ_pos
          exact_mod_cast h2
        let kN : ℕ := kZ.toNat
        have hkN_eq : (kN : ℝ) = (kZ : ℝ) := by
          have : (kN : ℤ) = kZ := Int.toNat_of_nonneg hkZ_nn
          exact_mod_cast this
        have hratio_eq :
            (((Ω a).card * γDen a * E ((a, x.1), List.ofFn r) : ℕ) : ℝ) /
              ((γNum a * 2 ^ m a : ℕ) : ℝ) = N / γ * P2r := by
          dsimp only [N, γ, P2r]
          push_cast
          rw [div_div_eq_mul_div]
          ring
        have hdist_k :
            |(((Ω a).card * γDen a * E ((a, x.1), List.ofFn r) : ℕ) : ℝ) /
                ((γNum a * 2 ^ m a : ℕ) : ℝ) - (kN : ℝ)| < 1 / 2 := by
          rw [hratio_eq, hkN_eq]
          have heq : N / γ * P2r - (kZ : ℝ) = (N / γ) * (P2r - (P₀ a x).toReal) := by
            rw [hkZ]; dsimp only [N]; field_simp
          rw [heq, abs_mul, abs_of_pos (div_pos hN_pos hγ_pos)]
          calc (N / γ) * |P2r - (P₀ a x).toReal|
              ≤ (N / γ) * (1 / (3 * N)) := mul_le_mul_of_nonneg_left hP2_P0 (by positivity)
            _ = 1 / (3 * γ) := by field_simp
            _ ≤ 1 / 3 := one_div_le_one_div_of_le (by positivity) (by linarith)
            _ < 1 / 2 := by norm_num
        have hK_eq : K ((a, x.1), List.ofFn r) = kN :=
          roundNatDiv_eq_of_abs_sub_lt_half (Nat.mul_pos hγNum_pos (Nat.two_pow_pos _)) hdist_k
        rw [hK_eq, hkN_eq, hkZ]
      have hmono := Finset.dens_mono hsub
      have hacc := hE_acc (a, x.1)
      have h1 :
          ({r : BitString (ℓ.eval (encAB (a, x.1)).length) |
            (P₀ a x).toReal ≠ γ * (K ((a, x.1), List.ofFn r) : ℝ) / N} : Finset _).dens ≤
          (2 ^ (encAB (a, x.1)).length)⁻¹ :=
        hmono.trans (by convert hacc using 2)
      convert h1 using 2

/-! ### Part 4: Conjecture 1 and conditional hardness reduction (`main.tex:982-1003`) -/

/-- Non-collapse of the Polynomial Hierarchy (`main.tex:984`): no level `Σₖ` equals all of `PH`. -/
def PHDoesNotCollapse : Prop :=
  ∀ k : ℕ, SigmaP k encBits ≠ PH encBits

/-- A family of finite distributions `(Ω, P₀)` admits an efficient classical `BPP` sampler within
`ℓ₁`-error `ε` if there is a polynomial-time function `S(a, r)` reading `m(a)` uniform coins
whose induced distribution `P₁` satisfies `‖P₀ a - P₁ a‖₁ ≤ ε a` (`main.tex:908, 933-934`). -/
def HasClassicalBPPSampler {α β : Type} [BEq β] (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (Ω : α → Finset β) (P₀ : (a : α) → PMF (Ω a)) (ε : α → ℝ) : Prop :=
  ∃ (S : α × List Bool → β) (m : α → ℕ) (P₁ : (a : α) → PMF (Ω a)),
    ComputableInPolyTime S (encPair encA encBits) encB ∧
    ComputableInPolyTime m encA encUnary ∧
    (∀ a (x : Ω a),
      (P₁ a x).toReal =
        (acceptCount (fun p : (α × β) × List Bool => S (p.1.1, p.2) == p.1.2)
          (a, x.1) (m a) : ℝ) / (2 ^ m a : ℝ)) ∧
    ∀ a, l1Dist (P₀ a) (P₁ a) ≤ ε a

/-- A family `(Ω, P₀)` with rational granularity `γNum / γDen` has an average-case `BPP^{NP}`
exact probability algorithm succeeding on `≥ max(0, 1 - 20 ε)` fraction of `Ω` (`main.tex:936-941,
997-1000`). -/
def HasBPPNPExactProbAlgorithm {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (Ω : α → Finset β) (P₀ : (a : α) → PMF (Ω a)) (γNum γDen : α → ℕ) (ε : α → ℝ) : Prop :=
  ∃ (ℓ : Polynomial ℕ) (K : (α × β) × List Bool → ℕ),
    ComputableInPolyTimeWithOracle (encCNF '' SAT) K (encPair (encPair encA encB) encBits)
      encNat ∧
    ∀ a : α,
      ∃ G : Finset (Ω a),
        max 0 (1 - 20 * ε a) * ((Ω a).card : ℝ) ≤ (G.card : ℝ) ∧
        ∀ x ∈ G,
          dens {r : BitString (ℓ.eval (encPair encA encB (a, x.1)).length) |
            (P₀ a x).toReal ≠
              ((γNum a : ℝ) / (γDen a : ℝ)) * (K ((a, x.1), List.ofFn r) : ℝ) /
                ((Ω a).card : ℝ)} ≤
            (2 ^ (encPair encA encB (a, x.1)).length)⁻¹

/-- **Conjecture 1 (Quantum Advantage Conjecture, `main.tex:983-986`)**:
assuming the Polynomial Hierarchy does not collapse, there exists a sampling problem indexed by
bit-string inputs `a : List Bool` solvable efficiently on a quantum computer (by a polynomial-time
uniform quantum circuit family `F : Cslib.Quantum.UniformCircuitFamily` over `{H, NOT, CNOT,
Toffoli}` outputting its first `outLen |a|` measured qubits) that admits no efficient classical
`BPP` sampler within inverse-polynomial `ℓ₁`-error `1 / q(|a|)`. -/
def QuantumAdvantageConjecture : Prop :=
  PHDoesNotCollapse →
    ∃ (F : Cslib.Quantum.UniformCircuitFamily) (outLen : ℕ → ℕ) (q : Polynomial ℕ)
      (P₀ : (a : List Bool) →
        PMF ((Finset.univ : Finset (Fin (outLen a.length) → Bool)).image List.ofFn)),
      ComputableInPolyTime outLen encUnary encUnary ∧
      (∀ n, outLen n ≤ F.width n) ∧
      (∀ n, q.eval n ≠ 0) ∧
      (∀ (a : List Bool)
          (x : (Finset.univ : Finset (Fin (outLen a.length) → Bool)).image List.ofFn),
        (P₀ a x).toReal =
          ∑ z : Fin (F.width a.length) → Bool,
            if (List.ofFn z).take (outLen a.length) = x.1 then
              ‖(Cslib.Quantum.Circuit.run
                  (Cslib.Quantum.Circuit.ofCodes (F.width a.length) (F.gates a.length))
                  (Cslib.Quantum.inputState (F.width a.length) a)).ofLp z‖ ^ 2
            else 0) ∧
      ¬ HasClassicalBPPSampler encBits encBits
          (fun a => (Finset.univ : Finset (Fin (outLen a.length) → Bool)).image List.ofFn) P₀
          (fun a => (1 : ℝ) / ((q.eval a.length : ℕ) : ℝ))

/-- **Conditional classical-hardness implication (`main.tex:987-1003`)**:
for any family of granular distributions `(Ω, P₀)` with polynomial-time computable `|Ω|` and
granularity `γNum / γDen ≥ 1` and inverse-polynomial error `ε`, if computing exact probabilities
`P₀(x)` on `≥ max(0, 1 - 20 ε)` fraction of `Ω` is outside `BPP^{NP}` (property (3)), then no
efficient classical `BPP` sampler can sample within `ℓ₁`-error `ε`. -/
theorem no_classical_bpp_sampler_of_granular_and_hard
    {α β : Type} [BEq β] [LawfulBEq β]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (Ω : α → Finset β) (hΩ_ne : ∀ a, (Ω a).Nonempty)
    (P₀ : (a : α) → PMF (Ω a))
    (γNum γDen : α → ℕ) (hγDen_pos : ∀ a, 0 < γDen a) (hγ_ge : ∀ a, γDen a ≤ γNum a)
    (hγNum_poly : ComputableInPolyTime γNum encA encNat)
    (hγDen_poly : ComputableInPolyTime γDen encA encNat)
    (hN_poly : ComputableInPolyTime (fun a => (Ω a).card) encA encNat)
    (hgran : ∀ a, IsGranularWith (P₀ a) ((γNum a : ℝ) / (γDen a : ℝ)))
    (ε : α → ℝ) (hε_pos : ∀ a, 0 < ε a)
    (q : Polynomial ℕ) (hq_ne : ∀ n, q.eval n ≠ 0)
    (hq_le : ∀ a (x : β), (1 : ℝ) / ((q.eval (encPair encA encB (a, x)).length : ℕ) : ℝ) ≤ ε a)
    (hhard : ¬ HasBPPNPExactProbAlgorithm encA encB Ω P₀ γNum γDen ε) :
    ¬ HasClassicalBPPSampler encA encB Ω P₀ ε := by
  rintro ⟨S, m, P₁, hS_poly, hm_poly, hP₁_eq, hl1⟩
  exact hhard (lemma_david_bpp_np Ω hΩ_ne P₀ P₁ γNum γDen hγDen_pos hγ_ge hγNum_poly hγDen_poly
    hN_poly hgran ε hε_pos q hq_ne hq_le S m hS_poly hm_poly hP₁_eq hl1)

end Papers.arxiv_2501_12579
